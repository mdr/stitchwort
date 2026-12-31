//! Running out of resources is an error with no answer, never a crash, a
//! type error, a passed test or a failed one
//! (docs/proposals/stack-safe-evaluation.md).
//!
//! These run in ordinary test threads (2 MiB of stack) with the default
//! limits, which are sized for them.

use stitchwort_core::{Limits, ResourceError};
use stitchwort_driver::driver::{Cache, Outcome, Session, tier_sample, with_stack};

#[path = "support/diagnostics.rs"]
mod diagnostics;

// mimalloc, the CLI's allocator, and so the language server's. With macOS's own,
// `running_out_at_any_point_only_ever_means_no_answer` grew to 6.7 GB,
// though every session's memory is freed when it's dropped (SW-921): at
// about 30 of its limits about 50 of the library's theorems fail, the
// counterexample searches on them grow the fast runtime's registers to as
// much as 162 MB, and the
// system allocator kept those freed blocks, 229 MB more for each such
// session (with `MallocLargeCache=0` the same run stays at 61 MB). With
// mimalloc it stays under 400 MB.
use stitchwort_test_alloc as _;

const REPLICATE: &str = "
import Std (List)

def replicate : Nat -> a -> List a
  | Zero,   x => Nil
  | Succ n, x => Cons x (replicate n x)

-- In `List.length (replicate n 1) == n`, the computation appears in a type (the
-- decision's, `Decidable (List.length … = n)`), so checking a test written that
-- way would compute it. Inside a function, `n` is a variable when checked.
def replicateHasLength (n : Nat) : Bool := List.length (replicate n 1) == n
";

fn codes(
    result: Result<stitchwort_syntax::FileId, Vec<stitchwort_syntax::Diagnostic>>,
) -> Vec<&'static str> {
    match result {
        Ok(_) => Vec::new(),
        Err(diagnostics) => diagnostics::error_codes(&diagnostics),
    }
}

/// The code of the first error among `diagnostics`. Warnings may come before
/// it: the library's declarations that were checked before one ran out report
/// theirs (the library's own are dropped when it loads as usual).
fn first_error(diagnostics: &[stitchwort_syntax::Diagnostic]) -> &'static str {
    diagnostics::first_error_code(diagnostics).unwrap_or("no error")
}

/// The evaluator keeps its pending work on the heap, so recursion a million
/// deep runs in a test thread's 2 MiB of stack.
#[test]
fn deep_recursion_runs_without_using_the_stack() {
    let mut session = Session::new();
    let source = format!(
        "{REPLICATE}\n\
         test \"deep\" := replicateHasLength 1000000\n\n\
         theorem deep : List.length (replicate 1000000 1) = 1000000 := byComputing\n"
    );
    session.load("deep.sw", &source).expect("checks");
    let results = session.run_tests(&Cache::disabled());
    assert_eq!(results[0].outcome, Outcome::Passed);
}

/// With fewer frames allowed, the same program has no result.
fn with_few_frames() -> Session {
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        frames: 10_000,
        ..Limits::default()
    };
    session
}

#[test]
fn a_test_that_recurses_too_deeply_has_no_result() {
    let mut session = with_few_frames();
    let source = format!("{REPLICATE}\ntest \"deep\" := replicateHasLength 100000\n");
    session.load("deep.sw", &source).expect("checks");
    let results = session.run_tests(&Cache::disabled());
    assert_eq!(
        results[0].outcome,
        Outcome::OutOfResources(ResourceError::Depth)
    );
}

#[test]
fn a_proof_that_recurses_too_deeply_is_rejected_for_that_reason() {
    let mut session = with_few_frames();
    // `flip` must see the inner call's answer before it can answer, so the
    // recursion keeps a frame per level on both the strict and the glued
    // route. (A non-tail recursion that builds a constructor, like
    // `replicate`, is accepted by the glued route, which compares one
    // constructor at a time: SW-4896.)
    let source = "
import Std (Eq, Nat)

def flip : Bool -> Bool
  | True => False
  | False => True

def isEven : Nat -> Bool
  | Zero => True
  | Succ n => flip (isEven n)

theorem deep : isEven 100000 = True := byComputing
";
    // Not `E-REFL`: the kernel didn't find the sides different.
    let diagnostics = session.load("deep.sw", source).unwrap_err();
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].code, "E-RESOURCE");
    // It points at the declaration.
    assert_eq!(diagnostics[0].labels.len(), 1, "{diagnostics:?}");
}

#[test]
fn too_much_work_has_no_result() {
    let mut session = Session::new();
    session.load("work.sw", REPLICATE).expect("checks");
    session
        .load("test.sw", "test \"long\" := replicateHasLength 100\n")
        .expect("checks");
    session.elab.options.limits = Limits {
        work: 50,
        ..Limits::default()
    };
    let results = session.run_tests(&Cache::disabled());
    assert_eq!(
        results[0].outcome,
        Outcome::OutOfResources(ResourceError::Work)
    );
}

/// What a derived `==` costs grows with the square of the constructor
/// count, so a type with many constructors, on its own budget with its
/// derivations, ran out on its `type` line for code its author never wrote
/// (SW-1929). Each derivation has a budget of its own now: the type checks,
/// and the one that ran out is reported where it was derived.
#[test]
fn a_derivation_that_runs_out_does_not_fail_its_type() {
    let mut source = String::from("type Big =\n");
    for i in 1..=50 {
        source.push_str(&format!("  | C{i} (a: Nat) (b: Text)\n"));
    }
    source.push_str("\ndef first : Big := C1 1 \"x\"\n");
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        work: 1_000_000,
        ..Limits::default()
    };
    let diagnostics = session.load("big.sw", &source).unwrap_err();
    let errors = diagnostics::errors(&diagnostics);
    // Only the derivation is reported: `Big` and `first` check.
    assert_eq!(errors.len(), 1, "{diagnostics:?}");
    assert_eq!(errors[0].code, "E-RESOURCE");
    assert!(
        errors[0]
            .notes
            .iter()
            .any(|n| n.contains("while deriving `==`")
                && n.ends_with("`Big` itself is checked, and is without `==`")),
        "{errors:?}"
    );
    assert_eq!(errors[0].labels.len(), 1, "{errors:?}");
    // With the default limits nothing runs out.
    let mut session = Session::new();
    session.load("big.sw", &source).expect("checks");
}

/// Loads two mutually recursive types of `n` constructors each, and a use
/// of `==` on each, with at most `work` steps for a derivation. The first
/// is whether the group's `==` ran out, the second how many of the two uses
/// found no `DecEq` instance.
fn mutual_pair_at(n: usize, work: u64) -> (bool, usize) {
    let mut source = String::new();
    for (this, other) in [("A", "B"), ("B", "A")] {
        source.push_str(&format!("type {this} =\n"));
        for i in 1..=n {
            source.push_str(&format!("  | {this}{i} (a: Nat) (b: Text)\n"));
        }
        source.push_str(&format!("  | {this}{other} (x: {other})\n\n"));
    }
    source.push_str("def ta (x: A) : Bool := x == x\ndef tb (x: B) : Bool := x == x\n");
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        work,
        ..Limits::default()
    };
    let Err(diagnostics) = session.load("mutual.sw", &source) else {
        return (false, 0);
    };
    let errors = diagnostics::errors(&diagnostics);
    let ran_out = errors.iter().any(|e| {
        e.code == "E-RESOURCE" && e.notes.iter().any(|n| n.contains("while deriving `==`"))
    });
    let missing = errors
        .iter()
        .filter(|e| e.code == "E-INSTANCE-NONE")
        .count();
    (ran_out, missing)
}

/// A derivation that runs out part way through a mutual group is dropped
/// for the whole group (SW-7078): the instances it had already declared
/// are taken back, so `==` is on both types or on neither, whatever the
/// limit. The instances are the last thing derived, so only a narrow band
/// of limits just below the one where the derivation succeeds stops
/// between them; the test finds that limit and tries the band.
#[test]
fn a_mutual_derivation_that_runs_out_is_dropped_for_the_whole_group() {
    let n = 12;
    // The least limit at which `==` isn't dropped, between one where it is
    // and one where it isn't.
    let (mut low, mut high) = (1_000, 5_000_000);
    assert!(mutual_pair_at(n, low).0 && !mutual_pair_at(n, high).0);
    while high - low > 100 {
        let middle = (low + high) / 2;
        if mutual_pair_at(n, middle).0 {
            low = middle;
        } else {
            high = middle;
        }
    }
    let mut work = low.saturating_sub(4_000);
    while work <= high {
        let (ran_out, missing) = mutual_pair_at(n, work);
        assert_eq!(
            missing,
            if ran_out { 2 } else { 0 },
            "limit {work}: ran out {ran_out}, uses without an instance {missing}"
        );
        work += 100;
    }
}

#[test]
fn printing_too_large_a_value_is_an_error() {
    let mut session = Session::new();
    session.load("size.sw", REPLICATE).expect("checks");
    session.elab.options.limits = Limits {
        size: 100,
        ..Limits::default()
    };
    let file = session.sources.add("<input>", "replicate 1000 1");
    let expr = stitchwort_syntax::parse_expression(file, "replicate 1000 1").unwrap();
    let error = session.elab.eval_expr(&expr).unwrap_err();
    assert_eq!(error.code, "E-RESOURCE");
}

/// "A value was too large to write out" in a theorem that unfolds an opaque
/// definition names the theorem and the definition it unfolds, so the
/// reader knows where the large value came from
/// (docs/proposals/opaque-definitions.md §6.10).
#[test]
fn a_value_too_large_to_show_names_the_declaration_and_what_it_unfolds() {
    let mut session = Session::new();
    session
        .load(
            "big.sw",
            "import Std (List, Nat)\n\n\
             def replicate : Nat -> a -> List a\n  | Zero,   x => Nil\n  \
             | Succ n, x => Cons x (replicate n x)\n\n\
             opaque def big (n: Nat): List Nat := replicate 5000 n\n",
        )
        .expect("checks");
    // A small limit. Std's own declarations (`Omega.Fact` reads back about
    // 3,300 nodes) are checked lazily, but not under it (SW-3711).
    session.elab.options.limits = Limits {
        size: 100,
        ..Limits::default()
    };
    let diagnostics = session
        .load(
            "use.sw",
            "theorem t (n: Nat): big n = big n unfolding big := rewrite Eq.refl (big n) then byComputing\n",
        )
        .unwrap_err();
    let resource = diagnostics
        .iter()
        .find(|d| d.code == "E-RESOURCE")
        .unwrap_or_else(|| panic!("{diagnostics:?}"));
    assert_eq!(
        resource.kind,
        stitchwort_syntax::Kind::Resource(stitchwort_syntax::Limit::Size),
        "{resource:?}"
    );
    let notes = resource.notes.join("\n");
    assert!(notes.contains("while checking `t`"), "{notes}");
    assert!(
        notes.contains("it unfolds `big`, so its opaque body was computed here"),
        "{notes}"
    );
}

/// A proof that runs out of steps names the definition it was unfolding,
/// so the reader knows which computation was too long.
#[test]
fn running_out_of_steps_names_the_definition_being_unfolded() {
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        work: 5_000,
        ..Limits::default()
    };
    let source = format!(
        "{REPLICATE}\ntheorem long : List.length (replicate 10000 1) = 10000 := byComputing\n"
    );
    let diagnostics = session.load("work.sw", &source).unwrap_err();
    let resource = diagnostics
        .iter()
        .find(|d| d.code == "E-RESOURCE")
        .unwrap_or_else(|| panic!("{diagnostics:?}"));
    let notes = resource.notes.join("\n");
    assert!(
        notes.contains("it ran out while unfolding `replicate`"),
        "{resource:?}"
    );
}

/// A program that exercises the elaborator's searches and retries: `auto`
/// arguments, `if h :`, `==` through decision procedures, text, abilities
/// with handlers, and proofs by computation.
const PROGRAM: &str = r#"
import Std (Pair, Text)

def half (n : Nat) : Nat := n / 2

def safeDiv (n : Nat) (d : Nat) : Nat := if h : d != 0 then n / d else 0

theorem halfTen : half 10 = 5 := byComputing

ability Count where
  tick : () -> {Count} ()

def ticks : Nat -> {Count} Nat
  | Zero   => 0
  | Succ n =>
    tick ()
    Succ (ticks n)

def counted (prog : () -> {Count | e} a) : {e} Pair Nat a :=
  handle prog () with
    | return x     => MkPair 0 x
    | tick u, k    =>
      let r := k ()
      MkPair (Succ (Pair.fst r)) (Pair.snd r)

test "half"     := half 9 == 4
test "safeDiv"  := safeDiv 7 0 == 0
test "text"     := Text.join (Text.splitList "a,,b" ',') '-' == "a--b"
test "trim"     := Text.trim "  x " == "x"
test "count"    := Pair.fst (counted (u => ticks 3)) == 3
"#;

/// With every work limit from 1 up to enough for everything: loading either
/// gives the same result as with no limit, or is rejected, and then the first
/// error is running out (nothing else is wrong with the program). Tests that
/// run either pass, as they do without a limit, or have no result.
///
/// The limits are every one while they're small, then in growing steps, 161
/// up to enough for everything. The library loads under at least the default
/// limits (SW-3711), so only the program's own declarations run out; outside
/// the all tier the test takes a corpus sweep's sample of them, every 4th in
/// the broad tier (docs/testing.md).
#[test]
fn running_out_at_any_point_only_ever_means_no_answer() {
    let mut limits = Vec::new();
    let mut work = 1;
    while work < Limits::default().work {
        limits.push(work);
        work += 1 + work / 20;
    }
    let mut finished = false;
    for work in tier_sample(limits, 4) {
        let mut session = Session::new();
        session.elab.options.limits = Limits {
            work,
            ..Limits::default()
        };
        match session.load("program.sw", PROGRAM) {
            Err(diagnostics) => {
                assert_eq!(
                    first_error(&diagnostics),
                    "E-RESOURCE",
                    "work {work}: {diagnostics:?}"
                );
            }
            Ok(_) => {
                let results = session.run_tests(&Cache::disabled());
                assert_eq!(results.len(), 5);
                finished = true;
                for r in &results {
                    match r.outcome {
                        Outcome::Passed => {}
                        Outcome::OutOfResources(ResourceError::Work) => finished = false,
                        other => panic!("work {work}: test {:?} gave {other:?}", r.name),
                    }
                }
            }
        }
        if finished {
            break;
        }
    }
    assert!(finished, "the program never ran within the limits");
}

#[test]
fn running_out_leaves_nothing_behind() {
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        work: 200,
        ..Limits::default()
    };
    // The program's own declarations run out; the library, loaded under at
    // least the default limits (SW-3711), doesn't.
    let diagnostics = session.load("first.sw", PROGRAM).unwrap_err();
    assert_eq!(first_error(&diagnostics), "E-RESOURCE", "{diagnostics:?}");
    assert!(session.elab.metas().metas.borrow().is_empty());
    assert_eq!(session.elab.kernel.machine.budget.exhausted(), None);
    // The same session, with enough resources, checks a new file as usual.
    session.elab.options.limits = Limits::default();
    session
        .load(
            "second.sw",
            "def double (n : Nat) : Nat := n + n\n\ntest \"double\" := double 21 == 42\n",
        )
        .expect("checks");
    let results = session.run_tests(&Cache::disabled());
    assert!(results.iter().all(|r| r.outcome == Outcome::Passed));
}

/// Checking `f a` needs `a`'s value only when `f`'s result type depends on it.
/// These arguments would run out of resources if they were computed.
#[test]
fn checking_does_not_compute_arguments_the_types_ignore() {
    let mut session = Session::new();
    let source = format!(
        "{REPLICATE}
def constant (x : a) (y : b) : a := x

def ignored : Nat := constant 0 (List.length (replicate 1000000 1))

def inField : Pair Nat Nat := MkPair 0 (List.length (replicate 1000000 1))

def inList : List Nat := [List.length (replicate 1000000 1)]
"
    );
    assert_eq!(codes(session.load("lazy.sw", &source)), Vec::<&str>::new());
}

/// When the result type does depend on an argument, its value is still used:
/// here a wrong proof is still rejected.
#[test]
fn arguments_the_types_need_are_still_computed() {
    let mut session = Session::new();
    let source = format!(
        "{REPLICATE}
theorem three : List.length (replicate 3 1) = 3 := byComputing

def ok : Pair Nat Nat := MkPair (List.length (replicate 3 1)) 0

-- `Eq.cong`'s result type mentions its arguments.
theorem wrong : List.length (replicate 3 1) = 4 := Std.Eq.cong (x => x) byComputing
"
    );
    // `byComputing` is checked after the rest of its call (postponement stage 7),
    // against `List.length (replicate 3 1) = 4`: computing the left side
    // gives 3, so `byComputing` itself is refused (before stage 7, the call's
    // result type was: `E-TYPE-MISMATCH`).
    assert_eq!(codes(session.load("needed.sw", &source)), ["E-REFL"]);
}

const LISTS: &str = "
def allOnes : Nat -> List Nat
  | Zero   => [1]
  | Succ n => Cons 1 (allOnes n)

def endsInTwo : Nat -> List Nat
  | Zero   => [2]
  | Succ n => Cons 1 (endsInTwo n)

def startsWithTwo (n : Nat) : List Nat := Cons 2 (allOnes n)
";

/// Comparing long values, as checking a proof does, walks them with a work
/// list: two lists of 100,000 elements, built separately (so they share
/// nothing), compared equal, differing at the head and differing only at the
/// end.
#[test]
fn comparing_long_values_runs_without_using_the_stack() {
    use stitchwort_core::value::{conv, eval};
    let mut session = Session::new();
    session.load("lists.sw", LISTS).expect("checks");
    let g = &session.elab.ev();
    let def = |name: &str| {
        stitchwort_core::DefId(
            g.env
                .defs()
                .iter()
                .position(|d| &**d.name() == name)
                .unwrap(),
        )
    };
    let call = |name: &str| {
        let term = stitchwort_core::Term::app(
            stitchwort_core::Term::Def(def(name)),
            stitchwort_core::Term::Nat(std::rc::Rc::new(100_000u32.into())),
        );
        eval(g, &[], &term).unwrap()
    };
    let _op = g.machine.budget.operation(Limits::default());
    let ones = call("allOnes");
    assert!(conv(g, 0, &ones, &call("allOnes")).unwrap());
    assert!(!conv(g, 0, &ones, &call("startsWithTwo")).unwrap());
    assert!(!conv(g, 0, &ones, &call("endsInTwo")).unwrap());
}

/// Printing a long value quotes it with a work list.
#[test]
fn printing_long_values_runs_without_using_the_stack() {
    let mut session = Session::new();
    session.load("lists.sw", LISTS).expect("checks");
    let file = session.sources.add("<input>", "allOnes 100000");
    let expr = stitchwort_syntax::parse_expression(file, "allOnes 100000").unwrap();
    let (value, ty) = session.elab.eval_expr(&expr).unwrap();
    assert_eq!(ty, "List Nat");
    // `[1, 1, …, 1]`: 100,001 ones, with ", " between them.
    assert_eq!(value.len(), 2 + 100_001 + 2 * 100_000);
}

/// A proof that compares two long lists.
#[test]
fn proofs_about_long_values_check() {
    let mut session = Session::new();
    let source = format!(
        "{LISTS}\n\
         theorem same : allOnes 20000 = allOnes 20000 := byComputing\n\n\
         theorem differ : Not (allOnes 20000 = endsInTwo 20000) := p => p\n"
    );
    let codes: Vec<_> = match session.load("proofs.sw", &source) {
        Ok(_) => Vec::new(),
        Err(ds) => ds.iter().map(|d| d.code).collect(),
    };
    // `differ` is wrong on purpose: its body isn't a proof. It must be
    // rejected as a type error, after comparing the lists, not run out.
    assert_eq!(codes, ["E-TYPE-MISMATCH"]);
}

/// The counterexample search reads a hypothesis's side, and matches a value
/// against it, with work lists: here a list of 10,001 items, each a level of
/// nesting, whose last is the variable the hypothesis gives (SW-8192).
#[test]
fn a_counterexample_is_taken_from_a_long_list_without_using_the_stack() {
    let mut session = Session::new();
    let source = format!(
        "{LISTS}\n\
         def endsIn (x : Nat) : Nat -> List Nat\n  \
           | Zero   => [x]\n  \
           | Succ n => Cons 1 (endsIn x n)\n\n\
         theorem wrong (x : Nat) (h : allOnes 10000 = endsIn x 10000) : x = 2 := byComputing\n"
    );
    let diagnostics = session.load("search.sw", &source).unwrap_err();
    assert_eq!(diagnostics::error_codes(&diagnostics), ["E-REFL"]);
    let notes = diagnostics[0].notes.join("\n");
    assert!(notes.contains("a counterexample:\n  x = 1"), "{notes}");
}

/// The errors of checking `source`, with the default limits and stack.
fn errors_of(source: &str) -> Vec<&'static str> {
    codes(Session::new().load("computed.sw", source))
}

/// `algebra` and `arithmetic` read a sum as long as a short goal computes it
/// to, on either side of its `+`, without a level of stack for each term
/// (SW-8211). The kernel then checks it, or runs out.
#[test]
fn tactics_read_long_computed_sums_without_using_the_stack() {
    // 10,001 terms, nested on the right.
    let right = "import Std (Nat)\n\n\
         def right (x y: Nat): Nat → Nat\n  \
           | Zero => x\n  \
           | Succ n => x + (y + right x y n)\n\n\
         theorem t (x y: Nat): right x y 5000 * x = x * right x y 5000 := algebra\n";
    assert_eq!(errors_of(right), [""; 0]);
    let left = |ty: &str, goal: &str| {
        format!(
            "import Std (Nat, Int)\n\n\
             def left (x: {ty}): Nat → {ty}\n  \
               | Zero => x\n  \
               | Succ n => left x n + x\n\n\
             theorem t (x y: {ty}): {goal}\n"
        )
    };
    for (ty, goal, expected) in [
        (
            "Nat",
            "left (x * y) 2500 = left (y * x) 2500 := algebra",
            &[][..],
        ),
        (
            "Int",
            "left (x * y) 4000 = left (y * x) 4000 := algebra",
            &["E-RESOURCE"],
        ),
        (
            "Int",
            "left x 2500 ≤ left x 2500 + 1 := arithmetic",
            &["E-RESOURCE"],
        ),
    ] {
        assert_eq!(errors_of(&left(ty, goal)), expected, "{ty}: {goal}");
    }
}

/// The counterexample search tells types apart without a level of stack for
/// each type inside another: here a variable's type is computed, 6,000 lists
/// deep (SW-8211).
#[test]
fn a_search_over_a_deep_computed_type_does_not_use_the_stack() {
    let source = "def nest: Nat → Type\n  \
           | Zero => Nat\n  \
           | Succ n => List (nest n)\n\n\
         theorem t (xs: nest 6000): 1 = 2 := byComputing\n";
    assert_eq!(errors_of(source), ["E-REFL"]);
}

/// The adversarial `let` (docs/proposals/let.md §A.5, "Compile-time cost"),
/// through the elaborator: 20 nested `let`s on an unknown, each the previous
/// one used twice, in a type that is compared (and, for the false claim,
/// printed). Each must finish, or stop with `E-RESOURCE`, under the default
/// limits. A neutral value's spine isn't shared, so `x20`'s value is a tree
/// of 2^20 nodes: about 6 s in a release build, so it's skipped in debug
/// builds (the gate runs release).
#[test]
#[cfg_attr(debug_assertions, ignore = "slow in a debug build")]
fn nested_lets_finish_under_the_budget() {
    use std::time::{Duration, Instant};
    let mut lets = String::from("def nested (a : Nat) : Nat :=\n  let x0 := a\n");
    for i in 1..=20 {
        lets += &format!("  let x{i} := x{} + x{}\n", i - 1, i - 1);
    }
    for (claim, allowed) in [
        ("x20 = x20", ["ok", "E-RESOURCE"]),
        ("x20 = 0", ["E-REFL", "E-RESOURCE"]),
    ] {
        let source = format!("{lets}  let p : {claim} := byComputing\n  x20\n");
        let mut session = Session::new();
        let started = Instant::now();
        let codes = codes(session.load("nested.sw", &source));
        let elapsed = started.elapsed();
        let code = codes.first().copied().unwrap_or("ok");
        assert!(allowed.contains(&code), "{claim}: unexpected {codes:?}");
        assert!(
            elapsed < Duration::from_secs(60),
            "{claim}: took {elapsed:?}"
        );
        eprintln!("nested lets, {claim}: {code} in {elapsed:?}");
    }
}

/// The elaborator defers a `let` whose value isn't quick to compute: it's
/// computed while checking only if a type needs it (docs/proposals/let.md
/// §A.7), and then correctly.
#[test]
fn a_large_let_is_computed_only_when_a_type_needs_it() {
    let work = |body: &str| {
        let mut session = Session::new();
        let before = session.elab.kernel.machine.budget.total_work();
        let source = format!(
            "import Std (List)\ndef f : Nat :=\n  let xs := List.range 0 200000\n{body}  List.length xs\n"
        );
        let result = codes(session.load("big.sw", &source));
        assert!(result.is_empty(), "{result:?}");
        session.elab.kernel.machine.budget.total_work() - before
    };
    let unused = work("");
    let used = work("  let p : List.length xs = 200000 := byComputing\n");
    eprintln!("a large let: {unused} steps unused, {used} used");
    assert!(
        unused * 4 < used,
        "{unused} steps when no type needs it, {used} when one does"
    );
}

/// Comparing a large `let` with `==` doesn't compute it while checking: the
/// decision is made about a bound variable, so the kernel's types never
/// mention the `let` (SW-412: a real-input test computed its answer in the
/// kernel, then again when it ran). Its effectful form is the same: the
/// computation is run in place as a `let`.
#[test]
fn comparing_a_large_let_does_not_compute_it_while_checking() {
    let work = |decl: &str| {
        let mut session = Session::new();
        let before = session.elab.kernel.machine.budget.total_work();
        let source = format!("import Std (List)\n{decl}\n");
        let result = codes(session.load("big.sw", &source));
        assert!(result.is_empty(), "{result:?}");
        session.elab.kernel.machine.budget.total_work() - before
    };
    for decl in [
        "test \"let\" :=\n  let n := (List.range 0 200000).length\n  n == 200000",
        "def f (b: Bool): Bool :=\n  let n := (List.range 0 200000).length\n  b && n == 200000",
        "import Std (Fail)\n\
         test \"effectful\" := Fail.orElse 0 (() => (List.range 0 200000).length) == 200000",
    ] {
        // The baseline is the same declaration over a two-element list, so
        // the comparison is the let's cost and not the library's loading.
        let small = work(&decl.replace("200000", "2"));
        let large = work(decl);
        eprintln!("{decl:?}: {large} steps (a small one: {small})");
        // Computing the list while checking takes about 3 times what
        // loading the library does.
        assert!(
            large < small * 2,
            "{decl:?}: {large} steps, {small} for a small one"
        );
    }
}

/// Freeing a deeply nested term doesn't recurse.
#[test]
fn freeing_deep_terms_runs_without_using_the_stack() {
    use stitchwort_core::{DataId, Term};
    let mut term = Term::Refl;
    for _ in 0..1_000_000 {
        term = Term::ctor(DataId(0), 1, vec![Term::Refl, term]);
    }
    drop(term);
    let mut term = Term::Refl;
    for _ in 0..1_000_000 {
        term = Term::app(Term::Refl, term);
    }
    drop(term);
}

/// Checking nested calls of `List.map` in a pure function takes work that
/// grows with the depth of the nesting, not exponentially in it (SW-439):
/// with pure callbacks, and with an effectful one, which is refused. The
/// work is the elaborator's (`Budget::total_visits`); doubling with each
/// level, depth 30 would take a billion times depth 0's.
#[test]
fn nested_maps_check_in_work_polynomial_in_their_depth() {
    let visits = |callback: &str, depth: usize| {
        let mut nested = "xs".to_string();
        for _ in 0..depth {
            nested = format!("List.map ({nested}) {callback}");
        }
        let source = format!(
            "import Std (List, Fail)\n\
             def pure (n: Nat): Nat := n + 1\n\
             def fails (n: Nat): {{Fail}} Nat := if n == 0 then Fail.fail \"zero\" else n\n\
             def g (xs: List Nat): Nat := List.length ({nested})\n"
        );
        let mut session = Session::new();
        let before = session.elab.kernel.machine.budget.total_visits();
        let result = codes(session.load("nested.sw", &source));
        let expected: &[&str] = match (callback, depth) {
            ("fails", 1..) => &["E-ABILITY"],
            _ => &[],
        };
        assert_eq!(result, expected, "{callback} at depth {depth}");
        session.elab.kernel.machine.budget.total_visits() - before
    };
    for callback in ["pure", "fails"] {
        let base = visits(callback, 0);
        let d10 = visits(callback, 10) - base;
        let d20 = visits(callback, 20) - base;
        // Asked before depth 30, which work that doubles with each level
        // wouldn't finish in hours: it makes depth 20 a thousand times
        // depth 10, where cubic work makes it 8 times.
        assert!(
            d20 < 10 * d10,
            "{callback}: {d10}, {d20} visits at depths 10, 20"
        );
        let d30 = visits(callback, 30) - base;
        eprintln!("nested maps of {callback}: {d10}, {d20}, {d30} visits at depths 10, 20, 30");
        // Linear work adds as much from depth 20 to 30 as from 10 to 20,
        // quadratic 5/3 as much, cubic 2.7 times as much.
        assert!(
            d30 - d20 < 3 * (d20 - d10),
            "{callback}: {d10}, {d20}, {d30} visits at depths 10, 20, 30"
        );
    }
}

/// Checking `%` of a number with an unknown in it, `(x + k) % 2`, takes time
/// linear in `k` (SW-2572). Its quotient `(x + k) / 2` is `k / 2` `Succ`s
/// around a stuck step, and `%` multiplies it back; `*` took one `Succ` off
/// a step and walked the rest of the chain each time to see it wasn't a
/// number, so `k = 16000` took 10 s and the effect fuzzer's programs, with
/// constants near a million, over ten minutes. Its time, not its steps, is
/// what's measured: the walk took no steps, only forced calls already
/// unfolded. `y` unknown takes the case tree one `Succ` at a time, which
/// was quadratic for the same reason.
#[test]
#[cfg_attr(debug_assertions, ignore = "slow in a debug build")]
fn remainders_of_long_numbers_check_in_linear_time() {
    use std::time::{Duration, Instant};
    let source = "import Std (Nat)\n\n\
                  def remainder (x: Nat): Nat := if (x + 40000) % 2 == 0 then 1 else 2\n\
                  def times (x: Nat) (y: Nat): Nat := if ((x + 40000) / 2) * y == 0 then 1 else 2\n\
                  def twice (x: Nat): Nat :=\n  \
                  let a := if (x + 40000) % 2 == 0 then 4 else 4\n  \
                  if a % 2 == 0 then 1 else 2\n";
    let mut session = Session::new();
    let started = Instant::now();
    let result = codes(session.load("long.sw", source));
    let elapsed = started.elapsed();
    assert!(result.is_empty(), "{result:?}");
    eprintln!("remainders of long numbers: {elapsed:?}");
    // Quadratic, this was minutes; linear, it's about a second, most of it
    // loading the library.
    assert!(elapsed < Duration::from_secs(10), "took {elapsed:?}");
}

/// `x * t` with `x` unknown is stuck on `x` at once, and `*`'s shortcut for
/// unknowns (SW-2572) doesn't compute `t` either, as `Nat.mul`'s definition
/// never looks at it then: `count 100000000` would take 10^8 steps.
#[test]
fn a_product_stuck_on_its_left_does_not_compute_its_right() {
    let mut session = Session::new();
    let before = session.elab.kernel.machine.budget.total_work();
    let source = "def count: (n: Nat) → Nat\n  | Zero => 0\n  | Succ n => Succ (count n)\n\n\
                  def f (x: Nat): Nat := x * count 100000000\n\n\
                  theorem t (x: Nat): f x = x * count 100000000 := byComputing\n";
    let result = codes(session.load("stuck.sw", source));
    assert!(result.is_empty(), "{result:?}");
    let work = session.elab.kernel.machine.budget.total_work() - before;
    assert!(work < 1_000_000, "{work} steps");
}

/// A definition that is a chain of 200 `if … else if …` has a branch
/// equation for each of its 201 branches, each going down the chain to its
/// branch. Each `if` of the chain shares the rest as one `let` in the
/// equation's proof, so a proof is about as large as the chain, and the
/// equations together quadratic in it: about 33M steps. Written out at
/// every `if`, the rest made the proofs cubic, over 800M steps (SW-7098).
#[test]
fn a_long_if_chain_has_equations_quadratic_in_it() {
    let mut session = Session::new();
    let before = session.elab.kernel.machine.budget.total_work();
    let chain: String = (1..=200)
        .map(|i| format!("if n == {i} then {i} else "))
        .collect();
    // An equation of the chain is used, so its statement is the one stated.
    let seventh = format!("f.eq{}.ifTrue", ".ifFalse".repeat(6));
    let facts = ["byComputing"; 7].join(" ");
    let source = format!(
        "def f (n: Nat): Nat :=\n  {chain}0\n\n\
         theorem g: f 7 = 7 := {seventh} 7 {facts}\n"
    );
    let result = codes(session.load("chain.sw", &source));
    assert!(result.is_empty(), "{result:?}");
    let work = session.elab.kernel.machine.budget.total_work() - before;
    assert!(work < 100_000_000, "{work} steps");
}

/// `byFacts then t` checks `t` in one search only, so a chain of them that
/// fails costs steps in proportion to its length. With a second search at
/// each (SW-8265) every level doubled them.
#[test]
fn a_failing_chain_of_by_facts_then_does_not_double() {
    let mut session = Session::new();
    let mut work = |depth: usize| {
        let chain = "byFacts then (".repeat(depth);
        let source = format!(
            "theorem chain{depth} ∀ (free: Nat → Bool) (saved: Nat → Nat → Prop) (fine: Prop) (b: Nat)\n    \
             (rule: ∀ (k j: Nat) => free (k + j) = True → saved k j → fine) (out: free b = True):\n    \
             fine := {chain}byFacts{}\n",
            ")".repeat(depth)
        );
        let before = session.elab.kernel.machine.budget.total_work();
        let result = codes(session.load(&format!("chain{depth}.sw"), &source));
        assert_eq!(result, ["E-FACTS"]);
        session.elab.kernel.machine.budget.total_work() - before
    };
    // The first loads what the library needs, millions of steps.
    work(1);
    let (short, long) = (work(6), work(12));
    eprintln!("byFacts then …: {short} steps at depth 6, {long} at 12");
    assert!(long < 3 * short, "{short} steps at depth 6, {long} at 12");
}

/// Two different calls whose unfoldings are the same huge computation,
/// `f x` against `g x`, unify without running it: `byComputing`'s unglued
/// comparison, which would, is only for sides with no variable in them,
/// and can't spend the steps unification needs (SW-4561).
#[test]
fn two_different_huge_calls_that_unify_are_not_computed() {
    let mut session = Session::new();
    let before = session.elab.kernel.machine.budget.total_work();
    let source = "def count: (n: Nat) → Nat\n  | Zero => 0\n  | Succ n => Succ (count n)\n\n\
                  def f (x: Nat): Nat := x * count 100000000\n\n\
                  def g (x: Nat): Nat := x * count 100000000\n\n\
                  theorem t (x: Nat): f x = g x := byComputing\n";
    let result = codes(session.load("stuck.sw", source));
    assert!(result.is_empty(), "{result:?}");
    let work = session.elab.kernel.machine.budget.total_work() - before;
    assert!(work < 1_000_000, "{work} steps");
}

/// Whatever a check ran out of, the error says which declaration it was
/// checking, and points at it (SW-843).
#[test]
fn running_out_of_steps_names_the_declaration_being_checked() {
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        work: 5_000,
        ..Limits::default()
    };
    let source = format!(
        "{REPLICATE}\ntheorem long : List.length (replicate 10000 1) = 10000 := byComputing\n"
    );
    let diagnostics = session.load("work.sw", &source).unwrap_err();
    let resource = diagnostics
        .iter()
        .find(|d| d.code == "E-RESOURCE")
        .unwrap_or_else(|| panic!("{diagnostics:?}"));
    let notes = resource.notes.join("\n");
    assert!(
        notes.contains("it happened while checking `long`"),
        "{notes}"
    );
    assert_eq!(resource.labels.len(), 1, "{resource:?}");
}

/// A declaration that ran out while it made time functions says nothing
/// about them to the next one, which has limits of its own (SW-8542):
/// `both` runs out of stack down a chain of callees whose times aren't made
/// yet, before it gets to `simple.time`, and `alone` only needs that.
#[test]
fn running_out_while_making_a_time_function_is_not_kept_for_the_next_declaration() {
    let mut source = String::from(
        "import Std (Nat)\n\ndef simple (n: Nat): Nat := n + 1\n\n\
         def c0 (n: Nat): Nat := n + 1\n",
    );
    for i in 1..=5000 {
        source.push_str(&format!("def c{i} (n: Nat): Nat := c{} n\n", i - 1));
    }
    let made = "def alone: Nat := simple.time 1\n";
    let both = "def both: Nat := c5000.time 1 + simple.time 1\n";
    let errors = |last: &str| {
        let mut session = Session::new();
        codes(session.load("times.sw", &format!("{source}{last}")))
    };
    assert_eq!(errors(&format!("{made}{both}")), ["E-RESOURCE"]);
    assert_eq!(errors(&format!("{both}{made}")), ["E-RESOURCE"]);
}

/// A declaration that checks for long is reported while it runs: when its
/// steps pass the first count and each time they double, naming it and the
/// definition being unfolded (SW-2009). The notes change nothing: the
/// declaration still checks, in the same steps.
#[test]
fn a_long_check_says_what_it_is_computing_while_it_runs() {
    static NOTES: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
    let steps = |n: u32, progress: bool| {
        let source = format!(
            "{REPLICATE}\ntheorem long : List.length (replicate {n} 1) = {n} := byComputing\n"
        );
        let mut session = Session::new();
        if progress {
            stitchwort_elab::progress::report_to(|note| NOTES.lock().unwrap().push(note.into()));
            // More than `POLL` steps, how often the budget looks.
            session.elab.options.progress_after = Some(20_000);
        }
        let before = session.elab.kernel.machine.budget.total_work();
        session.load("long.sw", &source).expect("checks");
        session.elab.kernel.machine.budget.total_work() - before
    };
    // Long enough for the notes looked for, whatever an element costs.
    let (n, quiet) = (0..6)
        .map(|doublings| 2000 << doublings)
        .map(|n| (n, steps(n, false)))
        .find(|(_, steps)| *steps > 300_000)
        .expect("a list long enough");
    assert!(NOTES.lock().unwrap().is_empty());
    assert_eq!(steps(n, true), quiet);
    let notes = NOTES.lock().unwrap();
    let long: Vec<&String> = notes.iter().filter(|n| n.contains("long`")).collect();
    assert!(long.len() >= 3, "{notes:?}");
    assert!(
        long[0].starts_with("still checking `")
            && long[0].contains("`: over 20,000 evaluation steps so far, unfolding `")
            && long[1].contains("over 40,000 evaluation steps"),
        "{long:?}"
    );
    assert!(
        long.iter().any(|n| n.contains("unfolding `replicate`")),
        "{long:?}"
    );
    assert!(
        long.iter().any(|note| note.contains(&format!(
            "`replicate` is unfolded a step at a time, counting down from {n}, written at long.sw:"
        ))),
        "{long:?}"
    );
}

/// SW-8757: an unknown solved with a program that has a number in it is given
/// the program as written, not the program written out for that many rounds
/// (21 thousand steps for 5,000 rounds; written out, 391 million).
#[test]
fn a_solution_with_a_literal_in_it_is_written_folded() {
    stitchwort_syntax::record_sources();
    let mut session = Session::new();
    session.elab.options.limits.work = 1_000_000;
    let source = "import Std (Clock, Instant, List, Nat)\n\n\
         def pages (left: Nat): {Clock} List Instant := match left with\n  \
         | 0 => []\n  \
         | Succ left =>\n    \
         let now := Clock.now ()\n    \
         let rest := pages left\n    \
         [now, ..rest]\n\n\
         type Held (prog: () → {Clock} List Instant) = { size: Nat }\n\n\
         def size [prog: () → {Clock} List Instant] (held: Held prog): Nat := 1\n\n\
         def used (held: Held (() => pages 5000)): Nat := size held\n";
    if let Err(errors) = session.load("a.sw", source) {
        panic!("{errors:?}");
    }
}

/// SW-8747: a proof about a program with a large number in it runs out of
/// steps where the same proof about any number takes few, and the error
/// names the recursion and the number it began at.
#[test]
fn a_proof_that_unrolls_a_literal_says_which() {
    let source = |theorem: &str| {
        format!(
            "import Std (Clock, Instant, List, Nat)\n\n\
             def pages (left: Nat): {{Clock}} List Instant := match left with\n  \
             | 0 => []\n  \
             | Succ left =>\n    \
             let now := Clock.now ()\n    \
             let rest := pages left\n    \
             [now, ..rest]\n\n\
             def Fine (prog: () → {{Clock}} a): Prop :=\n  \
             ∀ (at: Instant) => Clock.fixed at prog = Clock.fixed at prog\n\n\
             theorem Fine.bind ∀ [a: Type] [b: Type]\n    \
             [first: () → {{Clock}} a] [next: a → {{Clock}} b]\n    \
             (one: Fine first) (other: ∀ (x: a) => Fine (() => next x)):\n    \
             Fine (() => next (first ())) := _ => byComputing\n\n\
             def sync (most: Nat): {{Clock}} Nat :=\n  \
             let all := pages most\n  \
             all.length\n\n\
             {theorem}\n"
        )
    };
    stitchwort_syntax::record_sources();
    let check = |theorem: &str| {
        let mut session = Session::new();
        session.elab.options.limits.work = 5_000_000;
        session.load("a.sw", &source(theorem))
    };
    let proof = |most: &str| {
        format!("Fine.bind [first := () => pages {most}] (_ => byComputing) (_ _ => byComputing)")
    };
    check(&format!(
        "theorem fine ∀ (most: Nat): Fine (() => sync most) := {}",
        proof("most")
    ))
    .expect("any number is quick");
    let errors = check(&format!(
        "theorem fine: Fine (() => sync 1000) := {}",
        proof("1000")
    ))
    .expect_err("a thousand is not");
    assert!(
        errors[0].is_resource()
            && (errors[0].notes.iter()).any(|note| note.starts_with(
                "`pages` is unfolded a step at a time, counting down from 1000, written at a.sw:"
            )),
        "{errors:?}"
    );
}

const SEARCH: &str = "import Std (List, Nat, Option)\n\n\
    def search (xs: List Nat) (number: Nat): Nat → Option Nat\n  \
    | 0 => None\n  \
    | Succ more =>\n    \
    if xs.all (x => x == 0) then Some number\n    \
    else search (xs.map (x => x - 1)) (Succ number) more\n\n\
    def answer (xs: List Nat): Option Nat := search xs 1 1000\n\n\
    def isSome: Option Nat → Bool\n  | Some _ => True\n  | None => False\n";

/// A `match` on a bounded search reads its scrutinee back only as far as
/// the largest term it could occur in (SW-982): here the type `Nat`, so it
/// checks under a size limit far below the size of the search unfolded
/// through its 1000 steps, each stuck on `xs`.
#[test]
fn a_match_reads_its_scrutinee_back_only_as_far_as_it_could_occur() {
    let mut session = Session::new();
    session.load("search.sw", SEARCH).expect("checks");
    session.elab.options.limits = Limits {
        size: 1_000,
        ..Limits::default()
    };
    session
        .load(
            "use.sw",
            "def describe (xs: List Nat): Nat :=\n  \
             match answer xs with\n    | Some n => n\n    | None => 0\n",
        )
        .expect("checks within the size limit");
}

/// A `match` whose goal does mention a scrutinee that large can't read the
/// goal back unfolded; it generalises the goal as written instead, with a
/// warning that copies hidden inside calls weren't looked for (SW-1630).
#[test]
fn a_match_whose_goal_is_too_large_to_read_back_uses_the_goal_as_written() {
    let mut session = Session::new();
    session.load("search.sw", SEARCH).expect("checks");
    session.elab.options.limits = Limits {
        size: 1_000,
        ..Limits::default()
    };
    session
        .load(
            "use.sw",
            "theorem same (xs: List Nat): isSome (answer xs) = isSome (answer xs) :=\n  \
             match answer xs with\n    | Some n => byComputing\n    | None => byComputing\n",
        )
        .expect("checks with the goal as written");
    assert!(
        session
            .warnings
            .iter()
            .any(|w| w.code == "W-MATCH-UNCONFIRMED"),
        "{:?}",
        session.warnings
    );
}

/// A proposition that doubles at each level, `P(i) x := P(i-1) x ∧ P(i-1) x`,
/// is 2^40 conjuncts unfolded but 41 calls glued. A hypothesis of it costs
/// nothing to bind in the kernel's signature check, nor in scope of an
/// `auto` argument decided by search (SW-1779: each of these once unfolded
/// it all, so depth 25 took minutes).
#[test]
fn a_doubling_hypothesis_is_never_unfolded_in_full() {
    let mut source = String::from("def P0 (x: Nat): Prop := x = x\n");
    for i in 1..=40 {
        source.push_str(&format!(
            "def P{i} (x: Nat): Prop := P{j} x ∧ P{j} x\n",
            j = i - 1
        ));
    }
    source.push_str(
        "def needs (k: Nat) [auto ok: k ≠ 0]: Nat := k\n\
         def f (n: Nat) (h: P40 n): Nat := needs 3\n",
    );
    let mut session = Session::new();
    session.elab.options.limits = Limits {
        work: 5_000_000,
        ..Limits::default()
    };
    session.load("doubling.sw", &source).expect("checks");
}

/// A proof that splits a list and rewrites in each arm: running out of stack
/// inside it, at any depth, leaves the elaborator's contexts and lifted
/// terms consistent for what is checked next.
const SPLIT_PROOF: &str = "
import Std (Add, Eq, List)

theorem sumByFlatMapAgain [auto add: Add c] (xs: List a) (f: b → c) (g: a → List b): List.sumBy (List.flatMap xs g) f = List.sumBy xs (x => List.sumBy (g x) f) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Eq.trans (List.sumByAppend (g x) (List.flatMap xs g) f)
        (Eq.trans (Eq.cong (t => List.sumBy (g x) f + t) (sumByFlatMapAgain xs f g)) (Eq.flipped (List.sumByCons xs x (x => List.sumBy (g x) f))))

def afterwards (n : Nat) : Nat := n + 1
";

/// With the stack guard at sizes from a few kilobytes up, a quarter again each time, loading either
/// succeeds or fails, and the first error is running out of resources; a
/// session that ran out checks a later file as usual. Debug builds run it
/// too: their arithmetic overflow checks are what notice contexts that
/// disagree after an error unwinds.
#[test]
fn running_out_of_stack_at_any_point_only_ever_means_no_answer() {
    const STACK: usize = 64 * 1024 * 1024;
    with_stack(STACK, || {
        let roomy = Limits::for_stack(STACK);
        let mut stack = 16 * 1024;
        loop {
            let mut session = Session::new();
            session.elab.options.limits = Limits { stack, ..roomy };
            let finished = match session.load("proof.sw", SPLIT_PROOF) {
                Err(diagnostics) => {
                    assert_eq!(
                        first_error(&diagnostics),
                        "E-RESOURCE",
                        "stack {stack}: {diagnostics:?}"
                    );
                    false
                }
                Ok(_) => true,
            };
            session.elab.options.limits = roomy;
            session
                .load(
                    "later.sw",
                    "def double (n : Nat) : Nat := n + n\n\ntest \"double\" := double 21 == 42\n",
                )
                .unwrap_or_else(|d| panic!("stack {stack}: a later file: {d:?}"));
            if finished {
                break;
            }
            stack += 1 + stack / 4;
            assert!(stack < roomy.stack, "never checked");
        }
    });
}

/// Visits of the checker's passes (`Budget::total_visits`) for
/// `def t … := head (head (… bottom))` at `depth` levels.
fn nested_call_visits(defs: &str, head: &str, signature: &str, bottom: &str, depth: usize) -> u64 {
    let nested = format!(
        "{}{bottom}{}",
        format!("{head} (").repeat(depth),
        ")".repeat(depth)
    );
    let source = format!("{defs}\ndef t{signature} := {nested}\n");
    with_stack(256 << 20, move || {
        let mut session = Session::for_stack(256 << 20);
        let before = session.elab.kernel.machine.budget.total_visits();
        let c = codes(session.load("nested.sw", &source));
        assert!(c.is_empty(), "{c:?}");
        session.elab.kernel.machine.budget.total_visits() - before
    })
}

/// Checking `f (f (… 0))` asks the effects pre-pass about each argument
/// once: its answers are remembered for the declaration
/// (docs/proposals/effects-prepass-cost.md, option B). Asked afresh at each
/// level, the visits grew as the square of the depth, 3.6 times from 200
/// levels to 400 (SW-4885).
#[test]
fn nested_calls_check_in_visits_linear_in_their_depth() {
    let ask = "ability Ask where\n  ask: () → {Ask} Nat\ndef g (x: Nat): Nat := x";
    let counts: Vec<_> = [
        ("def f (x: Nat): Nat := x", "f", ": Nat", "0"),
        ("def same (x: a): a := x", "same", ": Nat", "0"),
        (ask, "g", "(): {Ask} Nat", "ask()"),
    ]
    .into_iter()
    .map(|(defs, head, signature, bottom)| {
        let base = nested_call_visits(defs, head, signature, bottom, 0);
        let d200 = nested_call_visits(defs, head, signature, bottom, 200) - base;
        let d400 = nested_call_visits(defs, head, signature, bottom, 400) - base;
        eprintln!("nested {head}: {d200}, {d400} visits at depths 200, 400");
        (head, d200, d400)
    })
    .collect();
    for (head, d200, d400) in counts {
        // Linear work doubles from 200 levels to 400, quadratic quadruples.
        assert!(
            d400 * 2 < d200 * 5,
            "{head}: {d200}, {d400} visits at depths 200, 400"
        );
    }
}

/// While a failed attempt is being elaborated again (here the run-mode pass
/// after the plain one failed on `xs.map`), a note says it is re-checking
/// after that error, and where it was, instead of only naming what the
/// retry unfolds (SW-6292; SW-6256's type error was re-elaborated at every
/// enclosing `match`).
#[test]
fn a_note_during_a_retry_names_the_error_being_retried() {
    static NOTES: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
    let source = format!(
        "{REPLICATE}\n\
         def bad (xs: List Nat): List Nat :=\n  \
         let p: List.length (replicate 2000 1) = 2000 := byComputing\n  \
         xs.map (x => True)\n"
    );
    let mut session = Session::new();
    stitchwort_elab::progress::report_to(|note| NOTES.lock().unwrap().push(note.into()));
    session.elab.options.progress_after = Some(20_000);
    assert!(session.load("retry.sw", &source).is_err());
    let notes = NOTES.lock().unwrap();
    assert!(
        notes
            .iter()
            .any(|n| n.contains("trying other ways after one failed at retry.sw:")),
        "{notes:?}"
    );
}

/// The step limit is for each way of checking a declaration (SW-8800): one
/// that failed is tried again with as many steps, so that a second way never
/// costs it the first one's error. The two may take more than the limit
/// between them, as the note says, and the note counts both. Like the other
/// tests of notes, it needs a process of its own.
#[test]
fn a_note_counts_every_way_and_says_that_the_limit_is_for_each() {
    static NOTES: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
    let library = "import Std (List, Nat)\n\n\
                   theorem right ∀ (n m: Nat) (h: ¬(n < m ∧ m < 5)) (k: n < m): 5 ≤ m :=\n  \
                   arithmetic\n";
    let source = format!(
        "{REPLICATE}\n\
         theorem wrong ∀ (n m: Nat) (h: ¬(n < m ∧ m < 5)): n = m + 1 :=\n  \
         let p: List.length (replicate 20000 1) = 20000 := byComputing\n  \
         arithmetic\n"
    );
    let check = |limit: Option<u64>, progress_after: Option<u64>| {
        let mut session = Session::new();
        // So that the library it uses isn't in the count.
        session.load("library.sw", library).expect("checks");
        session.elab.options.progress_after = progress_after;
        if let Some(limit) = limit {
            session.elab.options.limits.work = limit;
        }
        let before = session.elab.kernel.machine.budget.total_work();
        let errors = session.load("ways.sw", &source).expect_err("it's wrong");
        let steps = session.elab.kernel.machine.budget.total_work() - before;
        (steps, errors)
    };
    let (steps, errors) = check(None, None);
    let limit = steps / 4 * 3;
    // Past what either way takes, so the second is running.
    let due = steps / 8 * 5;
    stitchwort_elab::progress::report_to(|note| NOTES.lock().unwrap().push(note.into()));
    let (again, limited) = check(Some(limit), Some(due));
    assert!(again > limit, "{again} steps, with a limit of {limit}");
    assert_eq!(limited, errors);
    let notes = NOTES.lock().unwrap();
    let with_commas = stitchwort_core::budget::with_commas;
    let (due, limit) = (with_commas(due), with_commas(limit));
    assert!(
        notes.iter().any(|note| {
            note.contains(&format!("over {due} evaluation steps so far"))
                && note.contains(&format!(
                    "(each way of checking it stops at {limit}, so the total may be more)"
                ))
        }),
        "{notes:?}"
    );
}

/// An error a declaration met, while it is tried in other ways, is given to
/// the host whole, once, before the check ends; and if one of those ways
/// succeeds, so is that (SW-8376). `tried` says which. The check takes the
/// same steps and gives the same errors as one that shows nothing. Like the
/// other tests of notes, it needs a process of its own.
#[test]
fn an_error_held_back_is_shown_while_other_ways_are_tried() {
    use stitchwort_elab::progress::{self, Held};
    static SEEN: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());
    let slow = "let p: List.length (replicate 2000 1) = 2000 := byComputing\n  ";
    let refused =
        format!("{REPLICATE}\ndef bad (xs: List Nat): List Nat :=\n  {slow}xs.map (x => True)\n");
    let accepted = format!(
        "{REPLICATE}\n\
         ability Src (t: Type) where\n  next: () → {{Src t}} t\n\n\
         def Ph (u: Type) (n: Nat): Prop := n = n\n\n\
         theorem ph ∀ (p: () → {{Src t}} a) (n: Nat): Ph t n := byComputing\n\n\
         def natSrc(): {{Src Nat}} Nat := Src.next()\n\n\
         theorem anotherWay: Ph Bool 0 :=\n  {slow}ph natSrc 0\n"
    );
    let check = |source: &str| {
        let mut session = Session::new();
        session.elab.options.progress_after = Some(20_000);
        let before = session.elab.kernel.machine.budget.total_work();
        let errors = session.load("held.sw", source).err().unwrap_or_default();
        let steps = session.elab.kernel.machine.budget.total_work() - before;
        (steps, errors)
    };
    let (quiet_refused, quiet_accepted) = (check(&refused), check(&accepted));
    progress::report_to(|_| {});
    progress::show_held_errors(|held| {
        SEEN.lock().unwrap().push(match held {
            Held::Found {
                declaration,
                sources,
                error,
                ..
            } => {
                let at = sources.place(error.primary_span().unwrap()).unwrap();
                format!("{declaration} {at} {}", error.message)
            }
            Held::Accepted {
                declaration,
                errors,
            } => format!("{declaration} accepted after {}", errors.len()),
        });
    });
    let seen = || std::mem::take(&mut *SEEN.lock().unwrap());

    assert_eq!(check(&refused), quiet_refused);
    let shown = seen();
    let error = (quiet_refused.1.iter())
        .find(|d| d.severity == stitchwort_syntax::Severity::Error)
        .expect("refused");
    assert_eq!(shown.len(), 1, "{shown:?}");
    assert!(
        shown[0].contains("bad held.sw:") && shown[0].ends_with(&error.message),
        "{shown:?}, of {error:?}"
    );

    assert_eq!(quiet_accepted.1, []);
    assert_eq!(check(&accepted), quiet_accepted);
    let shown = seen();
    assert_eq!(shown.len(), 2, "{shown:?}");
    assert!(shown[0].contains("anotherWay held.sw:"), "{shown:?}");
    assert!(
        shown[1].ends_with("anotherWay accepted after 1"),
        "{shown:?}"
    );
}

/// A `cases` that can't close is searched once for each question it is
/// asked, not once for each way the proof around it is tried (SW-8137): a
/// `match` that failed is elaborated again without the partial unfold, and a
/// pattern `let` as projections and then as a `match`, so three `let`s asked
/// this `cases` five times, and a newcomer's seven `match`es seventy times,
/// at 20 million steps each. `alone` is the search on its own; inside the
/// `let`s it is another question once, where the innermost is a `match`.
#[test]
fn a_cases_that_failed_is_not_searched_again_for_the_same_goal() {
    let steps = |lets: &str| {
        let source = format!(
            "import Std (List, Nat)\n\n\
             def tally (xs: List Bool): Nat := (xs.filter (x => x)).length\n\n\
             theorem near ∀ (row: Nat): ∃ (n: Nat) => n = row ∧ n < row + 1 :=\n  \
             (row, byComputing, arithmetic)\n\n\
             theorem never ∀ (row: Nat) (a b c d e f g h: Bool):\n    \
             tally [a, b, c, d, e, f, g, h] = 9 :=\n{lets}  cases\n"
        );
        let mut session = Session::new();
        let before = session.elab.kernel.machine.budget.total_work();
        assert_eq!(codes(session.load("never.sw", &source)), ["E-CASES-BUDGET"]);
        session.elab.kernel.machine.budget.total_work() - before
    };
    let alone = steps("");
    let inside = steps(
        "  let (k, isRow, under) := near row\n  \
         let (l, isNext, under2) := near (row + k)\n  \
         let (m, isLast, under3) := near (row + l)\n",
    );
    eprintln!("alone {alone}, inside three `let`s {inside}");
    assert!(
        inside < 3 * alone && inside < 40_000_000,
        "{inside} steps inside three `let`s, {alone} alone"
    );
}

/// A `cases` whose last try runs out of steps reports what the tries before
/// it met, which says what is wrong with the proof (SW-8324).
#[test]
fn a_cases_whose_last_try_runs_out_reports_the_error_before_it() {
    let source = "\
def sumMap (g: Nat -> Nat): Nat -> Nat
  | Zero => 0
  | Succ n => g (Succ n) + sumMap g n

def long (g: Nat -> Nat) (x: Nat): Nat := sumMap g 24000 + x

def hidden (run: (Nat -> Nat) -> Nat) (g: Nat -> Nat): Nat := run (x => long g x)

theorem casesNot (run: (Nat -> Nat) -> Nat) (g: Nat -> Nat) (h: [f: Nat -> Nat] -> run f = 0)
    (b: Bool) (q: Nat -> Bool -> Prop) (k: ∀ (b: Bool) => q 1 b): q (hidden run g) b :=
  cases then (rewrite h then k _)
";
    let errors = Session::new().load("casesNot.sw", source).unwrap_err();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_ne!(errors[0].code, "E-CASES-BUDGET", "{errors:?}");
}

/// The errors a check has found are there for the host before it ends, to
/// print if it is stopped (SW-8137): here, at a note that a later
/// declaration is taking long, the error of the one before it, and the
/// error the later one is being tried again after. The first sink installed
/// stays, so like the other tests of notes it needs a process of its own,
/// which nextest gives it.
#[test]
fn the_errors_found_so_far_are_there_while_a_check_runs() {
    use stitchwort_elab::progress;
    static SEEN: std::sync::Mutex<Vec<(String, Option<String>)>> =
        std::sync::Mutex::new(Vec::new());
    let source = format!(
        "{REPLICATE}\n\
         theorem wrong: 1 = 2 := byComputing\n\n\
         def bad (xs: List Nat): List Nat :=\n  \
         let p: List.length (replicate 2000 1) = 2000 := byComputing\n  \
         xs.map (x => True)\n"
    );
    let mut session = Session::new();
    progress::report_to(|_| {
        for (sources, errors) in progress::found_so_far().errors {
            let error = &errors[0];
            let at = sources
                .to_source_map()
                .get(error.labels[0].span.file)
                .name
                .clone();
            let retried = progress::current_error().map(|(_, _, e)| e.code.to_string());
            SEEN.lock()
                .unwrap()
                .push((format!("{at} {}", error.code), retried));
        }
    });
    session.elab.options.progress_after = Some(20_000);
    let errors = codes(session.load("sofar.sw", &source));
    assert_eq!(errors.len(), 2, "{errors:?}");
    let seen = SEEN.lock().unwrap();
    assert!(
        seen.contains(&("sofar.sw E-REFL".into(), Some(errors[1].into()))),
        "{seen:?}, of {errors:?}"
    );
    progress::found_reported();
    assert!(progress::found_so_far().errors.is_empty());
}

/// The notes of a failed comparison are read within a step limit, and left
/// out past it (SW-7924). `(count 2^128).length` unfolds `Succ` by `Succ`
/// without end, a chain of `Succ`s reads back as one node, so a node cap
/// doesn't stop it, and every step keeps memory: the "is opaque" note, made
/// only in a project that has an opaque definition, and `byComputing`'s
/// "computing gives" each read a side towards the declaration's 10 billion
/// steps, 61 GB at 4 billion. A read that runs the declaration out of steps
/// is dropped like one cut short, so the error is the same either way: what
/// shows a read with no limit of its own is the steps the check took.
#[test]
fn a_failed_comparisons_notes_are_read_within_a_step_limit() {
    const HEAD: &str = "import Std (Eq, List, Nat)\n\n\
        opaque def combine (a b: Nat): Nat := a + b\n\n\
        def count: Nat → List Nat\n  | Zero => []\n  | Succ n => [n, ..count n]\n\n";
    const DEEP: &str = "(count 340282366920938463463374607431768211456).length";
    // What a check may take here (each read 2 million steps, `READ_STEPS`,
    // and a message makes over a dozen), and where a read with no limit is
    // stopped instead: at about 3 GB, a million of these steps keeping 30 MB
    // or so.
    const MOST: u64 = 70_000_000;
    const STOP: u64 = 100_000_000;
    let cases = [
        (
            format!("theorem deep (h: (count 5).length = 0): {DEEP} = 0 := h\n"),
            "E-TYPE-MISMATCH",
        ),
        (
            format!("theorem used (h: {DEEP} = 0): 1 = 2 := h\n"),
            "E-TYPE-MISMATCH",
        ),
        (
            format!("theorem computed: {DEEP} = 5 := byComputing\n"),
            "E-REFL",
        ),
        (
            format!(
                "theorem split (n: Nat): {DEEP} = n :=\n  \
                 match n with\n    | Zero => byComputing\n    | Succ m => byComputing\n"
            ),
            "E-REFL",
        ),
    ];
    let mut steps = Vec::new();
    for (theorem, code) in cases {
        let mut session = Session::new();
        session.load("head.sw", HEAD).expect("checks");
        session.elab.options.limits = Limits {
            work: STOP,
            ..Limits::default()
        };
        let before = session.elab.kernel.machine.budget.total_work();
        let found = codes(session.load("deep.sw", &theorem));
        let took = session.elab.kernel.machine.budget.total_work() - before;
        assert!(
            !found.is_empty() && found.iter().all(|c| *c == code),
            "{theorem}: {found:?}"
        );
        steps.push((theorem, took));
    }
    assert!(steps.iter().all(|(_, took)| *took <= MOST), "{steps:#?}");
    eprintln!("{steps:#?}");
}

/// Visits of checking `rewrite h` where the rule is about any `run f x` at any
/// type, and `run`'s function is a sum of `terms` calls of another parameter.
fn rewrite_visits(terms: usize) -> u64 {
    let source = format!(
        "def sumMap (g: Nat -> Nat): Nat -> Nat
  | Zero => 0
  | Succ n => g (Succ n) + sumMap g n

def long (g: Nat -> Nat) (x: Nat): Nat := sumMap g {terms} + x

def hiddenAt [a: Type] (run: [a: Type] -> (Nat -> Nat) -> a -> a) (g: Nat -> Nat) (x: a): a := run (x => long g x) x

theorem t (run: [a: Type] -> (Nat -> Nat) -> a -> a) (g: Nat -> Nat)
    (h: [a: Type] -> [f: Nat -> Nat] -> [x: a] -> run f x = x)
    (q: Nat -> Bool -> Prop) (k: q 3 (hiddenAt run g True)): q (hiddenAt run g 3) (hiddenAt run g True) :=
  rewrite h then k
"
    );
    with_stack(256 << 20, move || {
        let mut session = Session::for_stack(256 << 20);
        let before = session.elab.kernel.machine.budget.total_visits();
        let c = codes(session.load("rewrite.sw", &source));
        assert!(c.is_empty(), "{c:?}");
        session.elab.kernel.machine.budget.total_visits() - before
    })
}

/// Looking for a rule's place inside functions takes one pass over the goal.
/// In `x => g n + …`, the index of `g` is the one the rule's `run` has outside
/// the function: taken for `run`, each of the nested sums was copied whole,
/// which no budget covers, and 24,000 terms ran for minutes (SW-8325).
#[test]
fn rewriting_inside_a_long_sum_visits_it_linearly() {
    let (short, long) = (rewrite_visits(400), rewrite_visits(800));
    let added = long.saturating_sub(short);
    eprintln!("rewrite in a sum of 400 terms: {short} visits, {added} more for 800");
    // About 44 visits a term; copied, the 400 terms more were over 240,000.
    assert!(added < 400 * 100, "{added} visits more for 400 terms more");
}

/// Two trees of `levels` levels, `raised`'s from `args`, each leaf different
/// from the others, in a proof by `cases` where `auto` says no at first and
/// proves each case.
fn iff_of_trees(levels: usize, args: &str) -> String {
    format!(
        "
import Std (Bool, Nat, auto)

type Tree = | Leaf (path: Nat) (last: Bool) | Node (left right: Tree)

def grown: (levels: Nat) → (path: Nat) → (last other: Bool) → Tree
  | Zero, path, last, _ => Leaf path last
  | Succ n, path, last, other => Node (grown n (path + path) other other) (grown n (Succ (path + path)) last other)

def raised: (levels: Nat) → (path: Nat) → (last other: Bool) → Tree
  | Zero, path, last, _ => Leaf path last
  | Succ n, path, last, other => Node (raised n (path + path) other other) (raised n (Succ (path + path)) last other)

def never (way: Bool): Bool := if way then False else False

theorem split ∀ (holds: Tree → Prop) (a b way: Bool)
    (none: never way = True):
    holds (grown {levels} 0 a a) ↔ holds (raised {levels} 0 {args}) := cases then auto
"
    )
}

/// `auto` proves `p ↔ p` by comparing the two sides, which isn't counted as
/// the declaration's work: its proof may be another one, found after `auto`
/// has said no. So trees that differ only at their last leaf need no more
/// steps than trees that differ at the first (SW-8878).
#[test]
fn comparing_the_sides_of_an_iff_costs_the_proof_nothing() {
    let checks = |args: &str, work: u64| {
        let mut session = Session::new();
        session.elab.options.limits = Limits {
            work,
            ..Limits::default()
        };
        session.load("trees.sw", &iff_of_trees(10, args)).is_ok()
    };
    let (mut low, mut high) = (0, 1_600_000);
    assert!(checks("a b", high));
    while high - low > 12_500 {
        let middle = (low + high) / 2;
        if checks("a b", middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    let allowed = high + high / 25;
    assert!(checks("b a", allowed), "takes over {allowed} steps");
}

/// Sides that take more steps to compare than the comparison has are not the
/// same, as far as `auto` can tell: that is no error, and the proof goes on.
#[test]
fn sides_of_an_iff_too_large_to_compare_are_only_not_proved() {
    let mut session = Session::new();
    session
        .load("trees.sw", &iff_of_trees(14, "b a"))
        .expect("checks");
}

/// A call that isn't a rule's left side is compared with it once, however
/// often the calls opened to look for the left side hold it (SW-9273): each
/// part of `date.firstOfMonth` holds the `date.civil` it began with, and
/// telling that from `date.firstOfMonth.civil` takes 700,000 steps. Compared
/// at each of its places, it took over 50 million, and the same with
/// `Date.of year month day` for `date` five thousand million.
#[test]
fn a_call_that_a_rule_is_not_about_is_compared_with_it_once() {
    let mut session = Session::new();
    // So that the library it uses isn't in the count.
    let library = "import Std (Date)\n\n\
                   theorem used ∀ (date: Date): date.firstOfMonth.civil = (date.year, date.month, 1) :=\n  \
                   Date.civilFirstOfMonth date\n";
    session.load("library.sw", library).expect("checks");
    let before = session.elab.kernel.machine.budget.total_work();
    let source = "import Std (Date)\n\n\
                  theorem first ∀ (date: Date): date.firstOfMonth.day = 1 :=\n  \
                  rewrite Date.civilFirstOfMonth\n";
    session.load("first.sw", source).expect("checks");
    let took = session.elab.kernel.machine.budget.total_work() - before;
    assert!(took < 10_000_000, "{took} steps");
}
