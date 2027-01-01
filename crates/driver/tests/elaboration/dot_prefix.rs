//! A call by dot notation elaborates to the same term as its prefix form
//! (SW-129, docs/syntax.md, "Records"): `examples/accept/dot-prefix.sw` has
//! pairs of definitions `xDot` and `xPrefix` with the same hash.

use std::path::Path;

use stitchwort_core::DefId;
use stitchwort_core::hash::def_hash;
use stitchwort_driver::driver::Session;

#[test]
fn dot_calls_have_the_hash_of_their_prefix_forms() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept/dot-prefix.sw");
    let text = std::fs::read_to_string(&path).unwrap();
    let mut session = Session::with_test_library();
    if let Err(errors) = session.load(&path.display().to_string(), &text) {
        panic!("{errors:#?}");
    }
    let g = &session.elab.ev();
    let _op = g
        .machine
        .budget
        .operation(stitchwort_core::Limits::default());
    let hash = |name: &str| {
        let id = (0..g.env.defs().len())
            .map(DefId)
            .find(|d| &**g.def(*d).path() == name)
            .unwrap_or_else(|| panic!("no `{name}`"));
        def_hash(g, id).unwrap().unwrap().hex()
    };
    let mut pairs = 0;
    for i in 0..g.env.defs().len() {
        let path = &**g.env.defs()[i].path();
        if let Some(stem) = path.strip_suffix("Dot") {
            assert_eq!(
                hash(path),
                hash(&format!("{stem}Prefix")),
                "`{path}` elaborates differently from its prefix form"
            );
            pairs += 1;
        }
    }
    assert!(pairs >= 6, "only {pairs} pairs found");
}

/// A long chain of dot calls, each receiver itself a dot call, is checked in
/// time linear in its length. Each level once inferred its receiver twice
/// (and the parser computed a chain's span twice per field), so these took
/// time exponential in the length and never finished.
#[test]
fn long_dot_chains_are_cheap() {
    let chain = |n: usize, end: &str| {
        format!(
            "def xs: List Nat := [1, 2, 3]\ndef r: List Nat := xs{}{end}\n",
            ".reverse".repeat(n)
        )
    };
    let mut ok = Session::new();
    assert!(ok.load("chain.sw", &chain(60, "")).is_ok());
    // A failing last call, and a failing first one: each tried the prefix
    // form and then the dot reading again at every level.
    let mut bad = Session::new();
    assert!(bad.load("bad.sw", &chain(60, ".take \"a\"")).is_err());
    let mut inner = Session::new();
    let source = format!(
        "def xs: List Nat := [1, 2, 3]\ndef r: List Nat := xs.nope{}\n",
        ".reverse".repeat(60)
    );
    assert!(inner.load("inner.sw", &source).is_err());
}

/// A name misspelt at the start of a chain is reported once, in time that
/// doesn't double with each expression around the chain. Each of these was
/// tried as pure and then as performing, and each try elaborated the parts
/// inside it both ways again (SW-8704).
#[test]
fn a_misspelt_name_deep_inside_calls_is_cheap() {
    let mut programs = 0;
    let mut around = |n: usize, before: &str, after: &str| {
        // One session checks them all, so each defines another name.
        programs += 1;
        let (before, after) = (before.repeat(n), after.repeat(n));
        format!("def r{programs}: List Nat := {before}xs.nope.reverse{after}\n")
    };
    let mut session = Session::new();
    let names = "def xs: List Nat := [1, 2, 3]\ndef idl (ys: List Nat): List Nat := ys\n";
    assert!(session.load("names.sw", names).is_ok());
    let mut steps = |program: &str| {
        let before = session.elab.kernel.machine.budget.total_work();
        let errors = session
            .load("misspelt.sw", program)
            .expect_err("`nope` is no field of a list");
        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert_eq!(errors[0].code, "E-UNKNOWN-FIELD", "{errors:#?}");
        session.elab.kernel.machine.budget.total_work() - before
    };
    for (before, after) in [
        ("", ".reverse"),
        ("idl (", ")"),
        ("", " |> List.reverse"),
        ("(if xs.isEmpty then idl else idl) (", ")"),
        ("idl (if xs.isEmpty then xs else ", ")"),
        ("idl (match xs with | [] => xs | [y, ..ys] => ", ")"),
    ] {
        // The first checks what the shape uses of the library.
        let [_, four, eight] = [1, 4, 8].map(|n| steps(&around(n, before, after)));
        println!("`{before}…{after}`: 4 levels {four} steps, 8 levels {eight}");
        assert!(
            eight <= 5 * four,
            "`{before}…{after}`: 4 levels {four} steps, 8 levels {eight}"
        );
    }
}

/// A comparison inside a side of an equation waits for the other side, and is
/// read again if that doesn't decide. In equations inside equations only the
/// innermost few do, so the time doesn't double with each (SW-9319).
#[test]
fn equations_inside_equations_are_cheap() {
    let mut session = Session::new();
    let mut steps = |levels: usize| {
        let (before, after) = ("Some (".repeat(levels), ") = Some p".repeat(levels));
        let program = format!(
            "theorem t{levels} ∀ (a b: Nat) (p: Prop) (h: {before}a < b{after}): True = True := \
             byComputing\n"
        );
        let before = session.elab.kernel.machine.budget.total_work();
        assert!(session.load("nested.sw", &program).is_ok(), "{program}");
        session.elab.kernel.machine.budget.total_work() - before
    };
    let [_, eight, sixteen] = [1, 8, 16].map(&mut steps);
    assert!(
        sixteen <= 5 * eight,
        "8 levels {eight} steps, 16 levels {sixteen}"
    );
}

/// So is an argument of the wrong type, and a name misspelt in a lambda, in
/// steps that grow about as the nesting does, or for an `if`, whose branches
/// are compared again further out, as its square (SW-8725).
#[test]
fn an_error_deep_inside_an_argument_or_a_lambda_is_cheap() {
    let mut session = Session::new();
    let names = "def xs: List Nat := [1, 2, 3]\ndef xss: List (List Nat) := [xs]\n\
        def idl (ys: List Nat): List Nat := ys\n";
    assert!(session.load("names.sw", names).is_ok());
    let mut programs = 0;
    let mut steps = |n: usize, (before, after): (&str, &str), (inside, code): (&str, &str)| {
        // One session checks them all, so each defines another name.
        programs += 1;
        let (before, after) = (before.repeat(n), after.repeat(n));
        let program = format!("def r{programs}: List Nat := {before}{inside}{after}\n");
        let start = session.elab.kernel.machine.budget.total_work();
        let errors = session.load("wrong.sw", &program).expect_err(&program);
        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert_eq!(errors[0].code, code, "{errors:#?}");
        session.elab.kernel.machine.budget.total_work() - start
    };
    let argument = ("(xs.take \"a\")", "E-TYPE-MISMATCH");
    let field = ("(xs.map (x => x.nope)).reverse", "E-UNKNOWN-FIELD");
    let computed = ("(if xs.isEmpty then idl else idl) (", ")");
    let applied = ("((q: Nat) => ", ") 1");
    let branch = ("idl (if xs.isEmpty then xs else ", ")");
    // A name whose type only the receivers of what is matched tell.
    let bound = (
        "match xss.reverse.head with | None => [] | Some ys => (ys.map (x => x.nope)).reverse",
        "E-UNKNOWN-FIELD",
    );
    for (around, inside) in [
        (computed, argument),
        (applied, argument),
        (branch, argument),
        (computed, field),
        (applied, field),
        (branch, field),
        (("idl (", ")"), field),
        (("", ".reverse"), field),
        (("", ".reverse"), bound),
    ] {
        // The first checks what the shape uses of the library.
        let [_, four, eight, sixteen] = [1, 4, 8, 16].map(|n| steps(n, around, inside));
        let said = format!("{around:?} {inside:?}: 4, 8, 16 levels {four}, {eight}, {sixteen}");
        println!("{said}");
        assert!(eight <= 4 * four && sixteen <= 4 * eight, "{said}");
    }
}

/// So is one in the arguments of functions that are worked out and perform,
/// each result with a dot call on it. The receiver of each is elaborated to
/// find the call's function and, where that fails, is wanted again as the
/// call's: the error is kept for that (SW-8780). Elaborated twice, 8 levels
/// take 17 times the steps of 4, and 16 aren't done in a minute.
#[test]
fn an_error_deep_inside_computed_calls_that_perform_is_cheap() {
    let mut session = Session::new();
    let names = "\
import Std (List, Nat, Option)

ability Ask where
  ask: () → {Ask} Nat

def pick (o: Option a) (d: a): a := match o with
  | Some x => x
  | None => d

def asked (): {Ask} List Nat := [Ask.ask ()]

def more (xs: List Nat): {Ask} List Nat := [Ask.ask (), ..xs]
";
    if let Err(errors) = session.load("names.sw", names) {
        panic!("{errors:#?}");
    }
    let mut programs = 0;
    let mut steps = |n: usize, wrong: &str, code: &str| {
        // One session checks them all, so each defines another name.
        programs += 1;
        let before = "((pick (Some more) more) (".repeat(n);
        let after = ")).reverse".repeat(n);
        let program = format!(
            "def r{programs} (): {{Ask}} List Nat := {before}((pick (Some asked) asked) ()).{wrong}{after}\n"
        );
        let start = session.elab.kernel.machine.budget.total_work();
        let errors = session.load("wrong.sw", &program).expect_err(&program);
        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert_eq!(errors[0].code, code, "{errors:#?}");
        session.elab.kernel.machine.budget.total_work() - start
    };
    for (wrong, code) in [
        ("take \"a\"", "E-TYPE-MISMATCH"),
        ("nope", "E-UNKNOWN-FIELD"),
    ] {
        // The first checks what the shape uses of the library.
        let [_, four, eight] = [1, 4, 8].map(|n| steps(n, wrong, code));
        let said = format!("`{wrong}`: 4 levels {four} steps, 8 levels {eight}");
        println!("{said}");
        assert!(eight <= 5 * four, "{said}");
    }
}

/// So is one in calls given lambdas, one in the lambda of the last. A lambda is
/// checked where it stands, after what is expected of its call, with that
/// propagated and without, and run: its error, and that of a receiver, is known
/// from the first where the same is asked again (SW-8841), also where the type
/// expected has unknowns in it. Checked each time, 4 levels of the first took
/// 415,842 steps, and 8 weren't done in a minute.
#[test]
fn an_error_deep_inside_nested_lambdas_is_cheap() {
    let mut session = Session::new();
    let names = "import Std (List, Nat, Option)\n\
        def lf (xs: List Nat): List Nat := xs\n\
        def pick (o: Option a) (d: a): a := match o with\n  | Some x => x\n  | None => d\n";
    if let Err(errors) = session.load("names.sw", names) {
        panic!("{errors:#?}");
    }
    let mut programs = 0;
    let mut steps = |n: usize, before: &str, after: &str| {
        // One session checks them all, so each defines another name.
        programs += 1;
        let before: String = (0..n)
            .map(|i| before.replace('N', &i.to_string()))
            .collect();
        let after = after.repeat(n);
        let program = format!(
            "import Std (List)\n\ndef r{programs} (xs: List Nat): List Nat := {before}(xs.take \"a\"){after}\n"
        );
        let start = session.elab.kernel.machine.budget.total_work();
        let errors = session.load("wrong.sw", &program).expect_err(&program);
        assert_eq!(errors.len(), 1, "{errors:#?}");
        assert_eq!(errors[0].code, "E-TYPE-MISMATCH", "{errors:#?}");
        let at = errors[0].primary_span().expect("one of the source");
        assert_eq!(&program[at.start as usize..at.end as usize], "\"a\"");
        session.elab.kernel.machine.budget.total_work() - start
    };
    for (before, after) in [
        ("lf (xs.map (xN => (", ").length))"),
        ("(pick (Some lf) lf) (xs.map (xN => (", ").length))"),
        ("lf (xs.flatMap (xN => ", "))"),
        ("List.flatMap xs (xN => ", ")"),
        ("(xs.foldLeft [] (accN xN => accN ++ ", "))"),
    ] {
        // The first two check what the shape uses of the library.
        let [_, _, four, eight] = [1, 4, 4, 8].map(|n| steps(n, before, after));
        let said = format!("`{before}…{after}`: 4 levels {four} steps, 8 levels {eight}");
        println!("{said}");
        assert!(eight <= 5 * four, "{said}");
    }
}

/// So is one at the end of `if`s in each other, and a numeral where a list is
/// wanted, under lambdas. The whole of each is checked as a value and then run, by
/// each way of checking what is around it, and its error is known from the first
/// (SW-8750): also one that shows an unknown, while that is the same one. Checked
/// each time, 8 levels took 16 to 60 times the steps of 4.
#[test]
fn an_error_deep_inside_ifs_and_a_numeral_under_lambdas_are_cheap() {
    let mut session = Session::new();
    let names = "import Std (Bool, List, Nat)\n\ndef idl (ys: List Nat): List Nat := ys\n";
    if let Err(errors) = session.load("names.sw", names) {
        panic!("{errors:#?}");
    }
    let mut programs = 0;
    let mut steps = |n: usize, (before, after): (&str, &str), (inside, wrong): (&str, &str)| {
        // One session checks them all, so each defines another name.
        programs += 1;
        let before: String = (0..n)
            .map(|i| before.replace('N', &i.to_string()))
            .collect();
        let after = after.repeat(n);
        let program = format!(
            "import Std (Bool, List)\n\n\
             def r{programs} (c: Bool) (xs: List Nat): List Nat := {before}{inside}{after}\n"
        );
        let start = session.elab.kernel.machine.budget.total_work();
        let errors = session.load("wrong.sw", &program).expect_err(&program);
        assert_eq!(errors.len(), 1, "{errors:#?}");
        let at = errors[0].primary_span().expect("one of the source");
        assert_eq!(&program[at.start as usize..at.end as usize], wrong);
        session.elab.kernel.machine.budget.total_work() - start
    };
    let branch = ("if c then xs else (", ")");
    let passed = ("idl (if c then xs else ", ")");
    let lambda = ("xs.flatMap (qN => ", ")");
    let argument = ("xs.map (x => x + \"a\")", "\"a\"");
    let field = ("xs.map (x => x.nope)", "nope");
    for (around, inside) in [
        (branch, argument),
        (branch, field),
        (passed, argument),
        (passed, field),
        (lambda, ("5", "5")),
    ] {
        // The first checks what the shape uses of the library.
        let [_, four, eight] = [1, 4, 8].map(|n| steps(n, around, inside));
        let said = format!("{around:?} {inside:?}: 4 levels {four} steps, 8 levels {eight}");
        println!("{said}");
        assert!(eight <= 6 * four, "{said}");
    }
}

/// The same with code navigation on, as in an editor, in the same steps: what the
/// receiver had noted of its names and types is kept with its error (SW-8840).
/// Where it wasn't, 8 levels took ten times the steps of 4.
#[test]
fn an_error_deep_inside_dot_calls_is_as_cheap_in_an_editor() {
    let names = "\
import Std (List, Nat, Option)

ability Ask where
  ask: () → {Ask} Nat

def pick (o: Option a) (d: a): a := match o with
  | Some x => x
  | None => d

def asked (): {Ask} List Nat := [Ask.ask ()]

def more (xs: List Nat): {Ask} List Nat := [Ask.ask (), ..xs]
";
    let steps = |navigation: bool| {
        let mut session = Session::new();
        if navigation {
            session.elab.enable_navigation();
        }
        if let Err(errors) = session.load("names.sw", names) {
            panic!("{errors:#?}");
        }
        // The first checks what the shape uses of the library.
        [1, 4, 8].map(|n| {
            let before = "((pick (Some more) more) (".repeat(n);
            let after = ")).reverse".repeat(n);
            let program = format!(
                "def r{n} (): {{Ask}} List Nat := {before}((pick (Some asked) asked) ()).take \"a\"{after}\n"
            );
            let start = session.elab.kernel.machine.budget.total_work();
            let errors = session.load("wrong.sw", &program).expect_err(&program);
            assert_eq!(errors.len(), 1, "{errors:#?}");
            session.elab.kernel.machine.budget.total_work() - start
        })
    };
    let ([_, four, eight], [_, noted_four, noted_eight]) = (steps(false), steps(true));
    let said = format!("4, 8 levels: {four}, {eight} steps; noted {noted_four}, {noted_eight}");
    println!("{said}");
    assert!(
        10 * noted_eight <= 11 * eight && eight <= 5 * four,
        "{said}"
    );
}

/// What is told of a receiver that failed, whose error is given again: a call
/// in it whose prefix form is already known to fail (`xs.take "a"`, noted in
/// `Caches::dot_failed` as its receiver's head is looked for) is told about
/// its argument, and the warning that explains an error is there, once.
#[test]
fn a_receiver_that_failed_is_told_of_once() {
    let mut session = Session::new();
    let source = "\
import Std (Bool, List, Nat, Option)

def known (xs: List Nat): List Nat := ((xs.take \"a\").reverse).append xs

def look (rows: List Nat) (fromLeft: Bool) (n: Nat): Option Nat :=
  if fromLeft then rows.find (row => row == n) else rows.reverse.find (row => row == n)

def count (rows: List Nat) (n: Nat): Nat := match look rows False n with
  | None => 0
  | Some _ => 1

theorem warned (rows others: List Nat) (n m: Nat) (h: count rows n = 0): count rows n = 0 :=
  (match unrelated: look others False m with
    | None => byComputing
    | Some _ => h : count rows n = 0).flipped.flipped
";
    // Its warnings are among the errors, in the order of the source.
    let all = session.load("told.sw", source).expect_err("both are wrong");
    let told: Vec<(&str, &str)> = (all.iter())
        .map(|d| {
            let at = d.primary_span().expect("one of the source");
            (d.code, &source[at.start as usize..at.end as usize])
        })
        .collect();
    assert_eq!(
        told,
        [
            ("E-TYPE-MISMATCH", "\"a\""),
            ("W-MATCH-NOT-FOUND", "look others False m"),
            ("E-REFL", "byComputing"),
        ],
        "{all:#?}"
    );
}

/// A postponed dot call is checked again from a copy of its syntax. When
/// the dot-call caches were keyed by where syntax sat in memory, a copy put
/// where an earlier, freed one had been found what that one left, so this
/// file took 20 steps fewer on some runs (SW-1797, SW-1800); they are keyed
/// by syntax ids now (SW-1803). Loaded 102 times on three threads at once,
/// from varied heap layouts, it takes the same steps every time.
#[test]
#[ignore = "about 30 s: run by name, or in the all tier"]
fn a_postponed_dot_call_takes_the_same_steps_every_time() {
    same_steps_every_time("reject/postponed-lambda-second-error.sw");
}

/// Another file whose steps varied with the heap's layout (SW-1797).
#[test]
#[ignore = "about 3 min: run by name, or in the all tier"]
fn reads_weaken_takes_the_same_steps_every_time() {
    same_steps_every_time("reject/reads-weaken-over-map-implicits.sw");
}

/// The third file SW-1797 found varying (SW-1803).
#[test]
#[ignore = "about 3 min: run by name, or in the all tier"]
fn a_pure_fold_in_a_parse_function_takes_the_same_steps_every_time() {
    same_steps_every_time("accept/pure-fold-in-parse-function.sw");
}

fn same_steps_every_time(file: &str) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(file);
    let text = std::fs::read_to_string(path).unwrap();
    let steps = || {
        let mut session = Session::new();
        let _ = session.load(file, &text);
        session.elab.kernel.machine.budget.total_work()
    };
    let first = steps();
    let counts: Vec<u64> = std::thread::scope(|s| {
        let loaders: Vec<_> = (0..3)
            .map(|_| {
                s.spawn(|| {
                    (0..34)
                        .map(|k| {
                            // Freed blocks of varied sizes, so that loads
                            // start from different heap layouts.
                            let noise: Vec<Vec<u8>> =
                                (0..64).map(|j| vec![0; 16 + 48 * ((j + k) % 7)]).collect();
                            drop(noise);
                            steps()
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        loaders
            .into_iter()
            .flat_map(|l| l.join().unwrap())
            .collect()
    });
    let differing: Vec<&u64> = counts.iter().filter(|c| **c != first).collect();
    assert!(
        differing.is_empty(),
        "{file}: {first} steps first, then {} of {} loads differed: {differing:?}",
        differing.len(),
        counts.len()
    );
}
