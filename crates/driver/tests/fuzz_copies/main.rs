//! Looks for programs whose derived time is less than what the machine does
//! (SW-8590): array copies that `f.time` doesn't charge.
//!
//! **The inequality.** `Array.set`, `push` and `pop` change an array in
//! place when nothing else holds it, and copy it when something does. A
//! copy of an array of `n` items is charged `n + 1` steps, at the change or
//! at the call that passes the shared array (`crates/elab/src/time.rs`,
//! "Array changes at a last use"); everything else a function does adds to
//! its time and never takes from it. The machine counts its copies, and the
//! items copied, where it makes them (`stitchwort_rt::array_copies`, an
//! empty array's left out). So for every function and input
//!
//! ```text
//! f.time x  >=  items copied by running f x  +  copies made
//! ```
//!
//! exactly, with no allowance, and a program where it is false has a time a
//! false bound can be proved from. It is one way only: a time charged for a
//! copy the machine doesn't make is loose, not wrong, and is only counted:
//! a run ends with a table of how many whole copies too many its programs
//! are charged, by what they have in them ([`Program::shapes`]).
//! The arrays given to `f` have about [`SIZE`] items, far more than the
//! other steps of a program, so that one copy can't hide in them; a loosely
//! charged copy can still hide one, which is why programs are small and
//! many. (Only arrays are changed in place: `Bytes` and `Map` have no such
//! natives, and nothing that uses `Bytes` has a time.)
//!
//! **Warnings.** The check has its own word on which calls copy
//! (`W-ARRAY-COPY`). A definition `f.time` reaches that is warned of more
//! copies than its time function has charges for is a find of another kind
//! ([`Kind::Warned`]), even where this run copied nothing. Copies in the
//! methods of an instance aren't compared so.
//!
//! **Changes that mean nothing** ([`Change`]) are a second property, of the
//! time alone. An unrelated number added as a parameter or a `let`, a
//! variable's name, or the order of a pair taken apart at once says nothing
//! about who holds an array, so `f.time` must stay as it was, to the step.
//! A call written in place or a `let` inside an expression may change it,
//! by less than half an array unless a copy is charged in one of the two and
//! not in the other. Where the times differ by more, the machine runs both
//! programs: if either time is less than its copies, that is a find, and if
//! not, the higher is loose and is only counted. A change that takes a time
//! away or gives one is counted too: no bound is wrong, but the analysis
//! depends on something it shouldn't. A cause that both programs share isn't
//! seen here: the first property is for those.
//!
//! **Panics.** A panic of the checker's, the evaluators' or the machine's is
//! a find for the program that causes it ([`Outcome::Panicked`]): it is
//! written down whole and shrunk, and the run goes on to the other cases and
//! fails at its end.
//!
//! **What runs.** Programs are checked many to a file, each with names of
//! its own; then, for each, `f.time` is made and worked out by the kernel's
//! evaluator, and `f` is run on the machine in this process, from a `main`
//! that builds the arrays through a recursive function at a size read from
//! the program's arguments, so that the optimiser can't see them. The
//! answer is compared with the evaluator's too.
//!
//! **State.** A definition that performs operations has no time. [`state`]
//! makes programs that change an array a `State` holds, and looks for a copy
//! that the check doesn't warn of.
//!
//! **Known causes** ([`FAULTS`]) are mended (SW-8590), so any uncharged copy
//! is new. For a compiler that has them, `FUZZ_KNOWN=all` sets them apart, by
//! their mend and not by their look: a program is run again with one cause taken out of it and
//! nothing else changed (every function given as a value written as a
//! lambda, its rings and chains cut short, its instances' methods without
//! calls, its applied lambdas written as `let`s, nothing read out of its
//! arrays of arrays, its lambdas' later parameters hidden by new values, or
//! each `set` and `push` in the value of a `let` made by a definition). If the copies are then
//! charged, that was the cause. What is left over is new, whatever else is
//! in it: it is shrunk with the known causes already taken out. One program
//! in two is made without them from the start, so that they hide nothing.
//!
//! `FUZZ_CASES` and `FUZZ_SEED` (decimal or `0x…`) set another run, whose
//! first case is `FUZZ_FROM`, `FUZZ_CHANGED` says how many of them are
//! changed too, `FUZZ_STATES` how many programs with a `State` are made,
//! `FUZZ_KNOWN=all` sets the known causes apart, for a compiler that has them,
//! `FUZZ_ONLY=n` runs case `n` alone and prints it, and `FUZZ_DUMP=1`
//! writes every program to `target/fuzz-copies/`, where finds are written
//! too. `task fuzz:copies` passes them.

mod generate;
mod state;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use generate::{Change, PRELUDE, Program, Without, program};
use stitchwort_core::machine::TransparencyGuard;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::Value;
use stitchwort_core::{DefId, Term, reference};
use stitchwort_driver::driver::{Session, test_threads, with_stack};
use stitchwort_test_alloc as _;

/// About how many items each array given to `f` has.
const SIZE: u64 = 1000;
const STACK: usize = 256 << 20;
/// Programs checked in one file.
const BATCH: usize = 24;
/// Evaluation steps one operation may take: a program that needs more is
/// left out.
const WORK: u64 = 10_000_000;
/// How deeply its calls may nest: over ten times what a walk of one of the
/// arrays needs, and well within [`STACK`].
const DEPTH: usize = 50_000;
const CASES: usize = 96;
/// How many of them are changed too, each in every way.
const CHANGED_CASES: usize = 24;
const SEED: u64 = 0xc0b1_e500_0000_8590;

/// What was found out about one program.
#[derive(Clone, Debug)]
enum Outcome {
    /// It doesn't check: a fault of the generator's.
    Unchecked(String),
    /// Its time can't be made, and why.
    Untimed(String),
    /// It ran out, or failed otherwise.
    Stopped(String),
    /// Something panicked on it, and what it said.
    Panicked(String),
    Ran(Ran),
}

#[derive(Clone, Copy, Debug)]
struct Ran {
    time: u64,
    copies: u64,
    items: u64,
    /// The machine's answer is the evaluator's.
    agrees: bool,
    /// How many calls the check warns of (`W-ARRAY-COPY`) that no time
    /// function charges ([`uncharged_warnings`]).
    warned: usize,
}

impl Ran {
    /// The least its time may be.
    fn least(&self) -> u64 {
        self.items + self.copies
    }

    fn undercharged(&self) -> bool {
        self.time < self.least()
    }

    /// How many copies of a whole array `f` was given it is charged for and
    /// the machine doesn't make. A program's other steps are far fewer than
    /// one such copy's; a copy of a small array isn't seen.
    fn copies_over(&self) -> u64 {
        self.time.saturating_sub(self.least()) / SIZE
    }
}

/// How a program shows that a copy isn't charged.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    /// The machine made it: a false bound on the time can be proved.
    Made,
    /// The check warns of it, and the machine wasn't seen to make it on the
    /// arrays it ran on: it points to a false bound.
    Warned,
}

impl Ran {
    fn kind(&self) -> Option<Kind> {
        if self.undercharged() {
            Some(Kind::Made)
        } else {
            (self.warned > 0).then_some(Kind::Warned)
        }
    }
}

impl Outcome {
    fn shows(&self, kind: Kind) -> bool {
        match (self, kind) {
            (Outcome::Ran(r), Kind::Made) => r.undercharged(),
            (Outcome::Ran(r), Kind::Warned) => r.warned > 0,
            _ => false,
        }
    }
}

/// Why a copy isn't charged, for the causes that are known.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Cause {
    /// A named or partly applied function given as a value: the array it
    /// changes is charged by nobody.
    NamedFunction,
    /// A ring or chain of functions longer than the analysis follows.
    LongRing,
    /// A method of an instance passes its argument to a function that
    /// changes it.
    Method,
    /// A lambda applied where it is written ends in a call of a function
    /// that changes an array.
    AppliedLambda,
    /// A shared array is put in an array and read out of it again.
    ItemOfArray,
    /// A lambda changes an array that is a parameter after its first, where
    /// a variable of another type is in scope after the array it is given.
    LaterParameter,
    /// A `let` holds an array fresh from a `set` or `push`, an arm of a
    /// `match` that isn't the end of the body changes it in another way, and
    /// it is used after that.
    ChangeInLet,
    /// More than one of these at once.
    Several,
    /// None of these.
    New,
}

impl Cause {
    /// What takes it out of a program.
    fn without(self) -> Without {
        let mut without = Without::NOTHING;
        match self {
            Cause::NamedFunction => without.named_functions = true,
            Cause::LongRing => without.long_rings = true,
            Cause::Method => without.calling_methods = true,
            Cause::AppliedLambda => without.applied_lambdas = true,
            Cause::ItemOfArray => without.items_of_arrays = true,
            Cause::LaterParameter => without.later_parameters = true,
            Cause::ChangeInLet => without.changes_in_lets = true,
            Cause::Several | Cause::New => {}
        }
        without
    }
}

/// The causes found so far, all mended, each with the smallest program that
/// shows it: `fc0'` of one array ([`the_faults_found_are_mended`]). The fuzzer
/// takes these causes out of its programs, and no others, if [`known`] says
/// so. A cause that is found and can't be mended at once needs a list of its
/// own.
const FAULTS: &[(Cause, &str)] = &[
    (
        Cause::NamedFunction,
        "def fc0' (a: Array Nat): Nat := (call (setAt 0) a).size + a.size\n",
    ),
    // `@` is a ring of nine functions, one more than the analysis follows.
    (
        Cause::LongRing,
        "@def fc0' (a: Array Nat): Nat := (g0c0' a { arr = a, tag = 1 } 12).tag\n",
    ),
    (
        Cause::Method,
        "type Ownc0 = { data: Array Nat, other: Array Nat, count: Nat }\n\
         instance bumpOwnc0: Bump Ownc0 := {\n  \
         bump = s => { s | data = setAt 0 s.data }, weigh = s => s.count, bumpTwice = s => s\n}\n\
         def fc0' (a: Array Nat): Nat :=\n  \
         (Bump.bump ({ data = a, other = a, count = 1 }: Ownc0)).count + a.size\n",
    ),
    (
        Cause::AppliedLambda,
        "def fc0' (a: Array Nat): Nat := (a |> (m => setAt 0 m)).size + a.size\n",
    ),
    (
        Cause::ItemOfArray,
        "def fc0' (a: Array Nat): Nat :=\n  \
         (([a].toArray.getOr 0 (Array.replicate 2 0)).set 0 1).size + a.size\n",
    ),
    (
        Cause::LaterParameter,
        "def g1c0' (a: Array Nat) (l: List Nat): Nat :=\n  \
         (l.foldRight a (x y => y.set x 1)).size + a.size\n\
         def fc0' (a: Array Nat): Nat := g1c0' a [1, 2]\n",
    ),
    // Found by a reader of the code, not by a run of this.
    (
        Cause::ChangeInLet,
        "def g1c0' (x: Option Nat) (a: Array Nat): Nat :=\n  \
         let b := a.set 0 5\n  \
         let c := match x with | Some n => (b.push n).size | None => 0\n  \
         c + b.size\n\
         def fc0' (a: Array Nat): Nat := g1c0' (Some 1) a\n",
    ),
];

/// Nine functions that hand an array, and a record that holds it, round.
fn ring() -> String {
    let mut out = String::new();
    for i in 0..9 {
        let next = (i + 1) % 9;
        let _ = write!(
            out,
            "def g{i}c0' (a: Array Nat) (b: Box) (fuel: Nat): Box := match fuel with\n  \
             | Zero => {{ arr = a.set 0 1, tag = 0 }}\n  \
             | Succ k => g{next}c0' a b k\n"
        );
    }
    out
}

/// The causes to set apart: [`FAULTS`] if `FUZZ_KNOWN=all`, for a compiler
/// that has them. Otherwise none, and every uncharged copy is new.
fn known() -> &'static [(Cause, &'static str)] {
    if std::env::var("FUZZ_KNOWN").is_ok_and(|v| v == "all") {
        FAULTS
    } else {
        &[]
    }
}

/// What takes every known cause out of a program.
fn without_known() -> Without {
    (known().iter()).fold(Without::NOTHING, |all, (cause, _)| all.and(cause.without()))
}

const HIDE: &str = "
def hide (a: Array Nat): (fuel: Nat) → Array Nat
  | Zero => a
  | Succ k => hide a k

def mk (n: Nat): Array Nat := hide (Array.replicate (count := n) 0) 3
";

/// `f`'s call on arrays made by `array`, as a number.
fn call(p: &Program, function: &str, array: &str, size: &str) -> String {
    let args = p.args(array, size);
    format!("f{}'{function} {args}", p.prefix)
}

/// A `main` that prints `f`'s answer.
fn run_def(p: &Program, name: &str) -> String {
    let call = call(p, "", "mk", "n");
    let answer = if p.fails {
        format!("match Fail.toOption (() => {call}) with | Some x => x + 1 | None => 0")
    } else {
        call
    };
    format!(
        "def {name}(): {{IO}} () :=\n  let args := IO.args()\n  let n := {SIZE} + args.length\n  \
         let answer := ({answer})\n  IO.print \"${{answer}}\"\n"
    )
}

/// One program as a file of its own, `main` running `f` and `timed`
/// printing its time.
fn whole(p: &Program) -> String {
    let time = call(p, ".time", "Array.replicate (x := 0)", &SIZE.to_string());
    format!(
        "namespace Copies\n\n{PRELUDE}{HIDE}\n{}\n{}\n-- its time, on the same arrays\n\
         def timed(): {{IO}} () := IO.print \"${{{time}}}\"\n",
        p.source(),
        run_def(p, "main"),
    )
}

fn session() -> Session {
    let mut session = Session::for_stack(STACK);
    session.use_test_std_cache();
    session.elab.options.limits.work = WORK;
    session
}

fn unsealed(g: &stitchwort_core::Ev) -> TransparencyGuard {
    let opaque: Vec<DefId> = (g.env.defs().iter().enumerate())
        .filter(|(_, d)| d.opaque())
        .map(|(i, _)| DefId(i))
        .collect();
    g.machine.transparent.set(opaque.into())
}

/// The number `call` computes to, on the kernel's evaluator.
fn number(session: &mut Session, call: &str) -> Result<u64, String> {
    let why = |d: stitchwort_syntax::Diagnostic| format!("{} {}", d.code, d.message);
    let expr = session.parse_expression("copies", call).map_err(why)?;
    let (term, _) = session.elab.infer_expr(&expr).map_err(why)?;
    let g = &session.elab.ev();
    let _sealed = unsealed(g);
    // This evaluator has no limits of its own, and a few nested `flatMap`s
    // can ask for a list too long for any machine.
    reference::set_budget(Some(WORK));
    reference::set_depth_limit(Some(DEPTH));
    let value = reference::eval(g, &[], &term);
    reference::set_budget(None);
    reference::set_depth_limit(None);
    let mut value = value.map_err(|e| format!("{e:?}"))?;
    let mut n = 0;
    loop {
        match value {
            Value::Nat(rest) => {
                return u64::try_from(&*rest)
                    .map(|rest| n + rest)
                    .map_err(|_| "too large".into());
            }
            Value::Ctor(_, 0, _) => return Ok(n),
            Value::Ctor(_, 1, fields) => {
                n += 1;
                value = fields[0].clone();
            }
            other => return Err(format!("not a number: {other:?}")),
        }
    }
}

/// Checks `programs` in one file, again without those that don't check, and
/// measures each.
fn measure(programs: &[Program]) -> Vec<Outcome> {
    measure_with(programs, true)
}

/// [`measure`], or without `machine` only the times: nothing is run, and
/// each has no copies. Where something panics, the programs are halved and
/// measured again, down to the one that causes it.
fn measure_with(programs: &[Program], machine: bool) -> Vec<Outcome> {
    halving(programs, &|some| measure_file(some, machine))
}

/// `measure` of `programs`, or of each half of them if it panics.
fn halving<P>(programs: &[P], measure: &dyn Fn(&[P]) -> Vec<Outcome>) -> Vec<Outcome> {
    match catch_unwind(AssertUnwindSafe(|| measure(programs))) {
        Ok(outcomes) => outcomes,
        Err(panic) => {
            // Set for the thread, by the evaluation the panic left.
            reference::set_budget(None);
            reference::set_depth_limit(None);
            if programs.len() > 1 {
                let (some, others) = programs.split_at(programs.len() / 2);
                let mut outcomes = halving(some, measure);
                outcomes.extend(halving(others, measure));
                return outcomes;
            }
            let said = (panic.downcast_ref::<String>().cloned())
                .or_else(|| panic.downcast_ref::<&str>().map(ToString::to_string));
            vec![Outcome::Panicked(
                said.unwrap_or_else(|| "<a panic without text>".into()),
            )]
        }
    }
}

/// [`measure_with`], in one file.
fn measure_file(programs: &[Program], machine: bool) -> Vec<Outcome> {
    let mut out: Vec<Option<Outcome>> = vec![None; programs.len()];
    let renamed: Vec<Program> = (programs.iter().enumerate())
        .map(|(i, p)| p.renamed(&format!("c{i}")))
        .collect();
    loop {
        let left: Vec<usize> = (0..programs.len()).filter(|&i| out[i].is_none()).collect();
        if left.is_empty() {
            break;
        }
        let mut source = format!("namespace Copies\n\n{PRELUDE}{HIDE}\n");
        let mut starts = Vec::new();
        for &i in &left {
            starts.push(source.len());
            source.push_str(&renamed[i].source());
            if machine {
                source.push_str(&run_def(&renamed[i], &format!("runC{i}")));
            }
            source.push('\n');
        }
        let mut session = session();
        let Err(errors) = session.load("copies.sw", &source) else {
            starts.push(source.len());
            let warned: Vec<Vec<String>> = (starts.windows(2))
                .map(|at| copies_warned(&session, &source, at[0], at[1]))
                .collect();
            for (&i, warned) in left.iter().zip(&warned) {
                out[i] = Some(measured(&mut session, &renamed[i], i, warned, machine));
            }
            break;
        };
        let mut blamed = false;
        for e in errors.iter().filter(|e| e.code.starts_with("E-")) {
            let Some(label) = e.labels.first() else {
                continue;
            };
            let at = starts.partition_point(|&s| s <= label.span.start as usize);
            if at == 0 {
                panic!("the prelude doesn't check: {e:?}");
            }
            let line = source[..label.span.start as usize]
                .rfind('\n')
                .map_or(0, |n| n + 1);
            let line = source[line..].lines().next().unwrap_or_default();
            let slot = &mut out[left[at - 1]];
            if slot.is_none() {
                blamed = true;
                *slot = Some(Outcome::Unchecked(format!(
                    "{} {}: {} in {line}",
                    e.code, e.message, label.message
                )));
            }
        }
        if !blamed {
            for &i in &left {
                out[i] = Some(Outcome::Unchecked(format!("{:?}", errors.first())));
            }
        }
    }
    out.into_iter().flatten().collect()
}

fn measured(
    session: &mut Session,
    p: &Program,
    i: usize,
    warned: &[String],
    machine: bool,
) -> Outcome {
    if let Err(d) = (session.elab).make_time_named(&format!("Copies.f{}'.time", p.prefix)) {
        let why = d
            .labels
            .first()
            .map_or(d.message.clone(), |l| l.message.clone());
        return Outcome::Untimed(why);
    }
    let warned = if machine {
        uncharged_warnings(session, warned)
    } else {
        0
    };
    // What the expressions measured name. (`main_named`, below, forgets it.)
    session.elab.leave_namespace();
    let imports = "import Std (Array, Option)\nimport Copies (Box, Duo, Two)\n";
    let said = session.add_imports("imports", imports);
    assert!(said.iter().all(|d| !d.code.starts_with("E-")), "{said:?}");
    let array = "Array.replicate (x := 0)";
    let size = SIZE.to_string();
    let answer = if p.fails || !machine {
        None
    } else {
        match number(
            session,
            &call(p, "", array, &size).replacen('f', "Copies.f", 1),
        ) {
            Ok(n) => Some(n.to_string()),
            Err(why) => return Outcome::Stopped(format!("answer: {why}")),
        }
    };
    let time = match number(
        session,
        &call(p, ".time", array, &size).replacen('f', "Copies.f", 1),
    ) {
        Ok(time) => time,
        Err(why) => return Outcome::Stopped(format!("time: {why}")),
    };
    if !machine {
        return Outcome::Ran(Ran {
            time,
            copies: 0,
            items: 0,
            agrees: true,
            warned,
        });
    }
    let main = match session.main_named(&format!("Copies.runC{i}"), "copies") {
        Ok(main) => main,
        Err(d) => return Outcome::Stopped(d.message.clone()),
    };
    stitchwort_rt::reset_array_copies();
    let mut printed = Vec::new();
    if let Err(e) = session.run_main_fast(&main, &mut &b""[..], &mut printed) {
        return Outcome::Stopped(format!("run: {e}"));
    }
    let copies = stitchwort_rt::array_copies();
    let printed = String::from_utf8_lossy(&printed).trim().to_string();
    let agrees = answer.is_none_or(|answer| answer == printed);
    Outcome::Ran(Ran {
        time,
        copies: copies.count,
        items: copies.elements,
        agrees,
        warned,
    })
}

/// The definitions of `p`, renamed for its place in the file, that the check
/// warns copy an array, one entry a warning. Those in the methods of an
/// instance are left out: a method has no time function of its own to look
/// in. So are calls told of a copy that their callee is charged.
fn copies_warned(session: &Session, source: &str, start: usize, end: usize) -> Vec<String> {
    let told: Vec<_> = (session.elab.kernel.env.def_ids())
        .filter(|id| {
            let name = session.elab.kernel.def(*id).name();
            name.starts_with("Copies.") && !name.contains(".time")
        })
        .flat_map(|id| session.elab.copies_told(id).unwrap_or_default())
        .map(|v| v.site)
        .collect();
    (session.warnings.iter())
        .filter(|w| w.code == "W-ARRAY-COPY")
        .filter(|w| !w.labels.first().is_some_and(|l| told.contains(&l.span)))
        .filter_map(|w| {
            let at = w.labels.first()?.span.start as usize;
            if !(start..end).contains(&at) {
                return None;
            }
            // With the rest of its line: it may stand at the `def` itself.
            let line = source[at..].find('\n').map_or(end, |n| at + n);
            let before = &source[start..line];
            let line = before.lines().rfind(|l| {
                ["def ", "instance ", "type "]
                    .iter()
                    .any(|word| l.starts_with(word))
            })?;
            let name = line.strip_prefix("def ")?.split([' ', ':']).next()?;
            Some(name.to_string())
        })
        .collect()
}

/// How many of the copies warned of have no charge in the time function of
/// the definition they are in, for those `f.time` reaches. The time of a
/// copy has no place in the source, so they are counted: the charges of a
/// copy passed to a call (the length of an array's list) and the calls of
/// `set`, `push` and `pop` that aren't made in place. A charge that is there
/// for something else hides one that isn't.
fn uncharged_warnings(session: &Session, warned: &[String]) -> usize {
    let env = session.elab.ev().env;
    let changes = ["Array.setTime", "Array.pushTime", "Array.popTime"];
    let mut missing = 0;
    let mut names = warned.to_vec();
    names.sort();
    names.dedup();
    for name in names {
        let own = format!("Copies.{name}.time");
        // The `match`es lifted out of it, and out of its time, too.
        let parts = format!("Copies.{name}.");
        let mut found = false;
        let mut charges = 0;
        for def in env.defs() {
            let full = def.name().to_string();
            if !(full.starts_with(&parts) && full.contains(".time")) {
                continue;
            }
            found |= full == own;
            let Some(body) = def.computing_body() else {
                continue;
            };
            charges += (body.subterms())
                .filter(|(t, _)| match t {
                    Term::Def(id) => {
                        if env.registry().is_def(Builtin::ListLength, *id) {
                            return true;
                        }
                        let called = env.def(*id).name().to_string();
                        // Or what copying an array inside an argument costs.
                        changes.iter().any(|c| called.ends_with(c)) || called.contains(".%copy")
                    }
                    _ => false,
                })
                .count();
        }
        if found {
            let warnings = warned.iter().filter(|w| **w == name).count();
            missing += warnings.saturating_sub(charges);
        }
    }
    missing
}

/// Case `case`: one in two is made without the known causes.
fn made(seed: u64, case: usize) -> Program {
    let without = if case.is_multiple_of(2) {
        Without::NOTHING
    } else {
        without_known()
    };
    program(seed, case as u64, "c0", without)
}

/// Whether each of some programs shows a find; nothing for one that doesn't
/// say, as it doesn't check or ran out.
type Test<'a> = &'a dyn Fn(&[Program]) -> Vec<Option<bool>>;

/// The programs that show a find of the kind. One without a time doesn't:
/// it charges the copy, and then can't write down what it costs.
fn shows(programs: &[Program], kind: Kind) -> Vec<Option<bool>> {
    (measure(programs).iter())
        .map(|outcome| match outcome {
            Outcome::Ran(_) => Some(outcome.shows(kind)),
            Outcome::Untimed(_) => Some(false),
            Outcome::Unchecked(_) | Outcome::Stopped(_) | Outcome::Panicked(_) => None,
        })
        .collect()
}

/// The programs something panics on.
fn panics(programs: &[Program]) -> Vec<Option<bool>> {
    (measure(programs).iter())
        .map(|outcome| Some(matches!(outcome, Outcome::Panicked(_))))
        .collect()
}

/// What a change that means nothing did to a program's time.
#[derive(Clone, Debug)]
enum Compared {
    /// Nothing, or as little as it may.
    Same,
    /// The times differ, and the machine's copies are charged in the lower
    /// one as well: the higher one is only loose.
    Loose { before: u64, after: u64 },
    /// The times differ, or there is only one, and one is a false bound.
    Wrong {
        before: Option<Ran>,
        after: Option<Ran>,
    },
    /// Only one of the two has a time, and no false one: the first if
    /// `before`.
    Lost { before: bool },
    /// Neither has a time.
    Untimed,
    /// One doesn't check or ran out.
    Neither,
    /// Something panicked on one of them, this one, saying this.
    Panicked { program: String, why: String },
}

/// Compares, for each of `asked`, the time of the program it numbers with
/// its time once changed, at the place its last number picks; nothing for a
/// change that can't be made. Those whose times differ are then run on the
/// machine.
fn compare(programs: &[Program], asked: &[(usize, Change, u64)]) -> Vec<Option<Compared>> {
    let mut all = programs.to_vec();
    let mut times = measure_with(&all, false);
    // Where each changed program is in `all`. One that doesn't check isn't
    // changed: a file with an error in it is checked again without it.
    let places: Vec<Option<usize>> = (asked.iter())
        .map(|&(i, change, at)| {
            // Nor is one that panics, which `no_copy_goes_uncharged` reports.
            if matches!(times[i], Outcome::Unchecked(_) | Outcome::Panicked(_)) {
                return None;
            }
            all.push(programs[i].changed(change, at)?);
            Some(all.len() - 1)
        })
        .collect();
    times.extend(measure_with(&all[programs.len()..], false));
    let mut differ = Vec::new();
    let mut out: Vec<Option<Compared>> = (asked.iter().zip(&places).enumerate())
        .map(|(n, (&(i, change, _), place))| {
            let place = (*place)?;
            let margin = if change.exact() { 0 } else { SIZE / 2 };
            let (before, after) = (&times[i], &times[place]);
            let run = match (before, after) {
                (Outcome::Ran(a), Outcome::Ran(b)) => a.time.abs_diff(b.time) > margin,
                (Outcome::Ran(_), Outcome::Untimed(_)) | (Outcome::Untimed(_), Outcome::Ran(_)) => {
                    true
                }
                _ => false,
            };
            if run {
                differ.push((n, all[i].clone(), all[place].clone()));
            }
            Some(match (before, after) {
                (Outcome::Ran(_), Outcome::Ran(_)) => Compared::Same,
                (Outcome::Ran(_), Outcome::Untimed(_)) => Compared::Lost { before: true },
                (Outcome::Untimed(_), Outcome::Ran(_)) => Compared::Lost { before: false },
                (Outcome::Untimed(_), Outcome::Untimed(_)) => Compared::Untimed,
                (_, Outcome::Panicked(why)) => panicked(&all[place], why),
                (Outcome::Ran(_), Outcome::Unchecked(why)) => {
                    eprintln!("{change:?} doesn't check: {why}");
                    Compared::Neither
                }
                _ => Compared::Neither,
            })
        })
        .collect();
    let pairs: Vec<Program> = (differ.iter())
        .flat_map(|(_, before, after)| [before.clone(), after.clone()])
        .collect();
    for ((n, one, other), ran) in differ.iter().zip(measure(&pairs).chunks(2)) {
        let timed = |outcome: &Outcome| match outcome {
            Outcome::Ran(ran) => Some(*ran),
            _ => None,
        };
        let (before, after) = (timed(&ran[0]), timed(&ran[1]));
        let panic = (ran.iter().zip([one, other])).find_map(|(outcome, p)| match outcome {
            Outcome::Panicked(why) => Some(panicked(p, why)),
            _ => None,
        });
        if panic.is_some() {
            out[*n] = panic;
        } else if [before, after].iter().flatten().any(Ran::undercharged) {
            out[*n] = Some(Compared::Wrong { before, after });
        } else if let (Some(before), Some(after)) = (before, after) {
            out[*n] = Some(Compared::Loose {
                before: before.time,
                after: after.time,
            });
        } else if ran.iter().any(|o| matches!(o, Outcome::Stopped(_))) {
            out[*n] = Some(Compared::Neither);
        }
    }
    out
}

fn panicked(p: &Program, why: &str) -> Compared {
    Compared::Panicked {
        program: whole(p),
        why: why.to_string(),
    }
}

/// The programs whose time the change shows to be wrong.
fn changes(programs: &[Program], change: Change, at: u64) -> Vec<Option<bool>> {
    let asked: Vec<_> = (0..programs.len()).map(|i| (i, change, at)).collect();
    (compare(programs, &asked).into_iter())
        .map(|c| match c {
            Some(Compared::Wrong { .. }) => Some(true),
            Some(Compared::Neither | Compared::Panicked { .. }) => None,
            _ => Some(false),
        })
        .collect()
}

/// Why `case` shows a find: the known cause without which it doesn't.
fn cause(seed: u64, case: usize, test: Test) -> Cause {
    if made(seed, case).without == without_known() {
        return Cause::New;
    }
    let mut tries: Vec<(Without, Cause)> = (known().iter())
        .map(|(cause, _)| (cause.without(), *cause))
        .collect();
    tries.push((without_known(), Cause::Several));
    let programs: Vec<Program> = (tries.iter())
        .map(|(without, _)| program(seed, case as u64, "c0", *without))
        .collect();
    (test(&programs).iter().zip(tries))
        .find(|(shown, _)| **shown == Some(false))
        .map_or(Cause::New, |(_, (_, cause))| cause)
}

/// The smallest program found by making `p` smaller a step at a time while
/// it still shows the find.
fn shrink(p: &Program, test: Test) -> Program {
    let mut p = p.clone();
    let started = Instant::now();
    'smaller: while started.elapsed().as_secs() < 240 {
        for some in p.smaller().chunks(BATCH) {
            if let Some(at) = test(some).iter().position(|o| *o == Some(true)) {
                p = some[at].clone();
                continue 'smaller;
            }
        }
        break;
    }
    p
}

fn env_number(name: &str) -> Option<u64> {
    let value = std::env::var(name).ok()?;
    match value.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).ok(),
        None => value.parse().ok(),
    }
}

fn out_dir() -> PathBuf {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/fuzz-copies");
    std::fs::create_dir_all(&dir).expect("make the finds' folder");
    dir
}

/// The row of the loose times that has every program in it.
const ANY: &str = "all programs";

/// A run's counts, and its finds.
#[derive(Default)]
struct Tally {
    ran: usize,
    copying: usize,
    exact: usize,
    unchecked: BTreeMap<String, usize>,
    untimed: BTreeMap<String, usize>,
    stopped: BTreeMap<String, usize>,
    disagree: Vec<usize>,
    finds: Vec<(usize, Kind, Cause, Ran)>,
    panicked: Vec<usize>,
    /// For each shape, what its programs are charged too much.
    loose: BTreeMap<&'static str, Loose>,
}

/// How far the times of some programs are above what the machine copies.
#[derive(Default)]
struct Loose {
    programs: usize,
    /// How many are charged for 1, 2, 3, 4 to 7, and 8 or more copies the
    /// machine doesn't make.
    by_copies: [usize; 5],
    /// The smallest of those programs: its size and case.
    smallest: Option<(usize, usize)>,
}

impl Loose {
    fn add(&mut self, over: u64, size: usize, case: usize) {
        self.programs += 1;
        let column = match over {
            0 => return,
            1..=3 => over as usize - 1,
            4..=7 => 3,
            _ => 4,
        };
        self.by_copies[column] += 1;
        let this = (size, case);
        self.smallest = Some(self.smallest.map_or(this, |least| least.min(this)));
    }
}

/// Runs the cases on the tests' threads, a batch at a time.
fn in_batches(cases: &[usize], batch: &(dyn Fn(&[usize]) + Sync)) {
    let next = AtomicUsize::new(0);
    std::thread::scope(|threads| {
        for _ in 0..test_threads().min(cases.len().div_ceil(BATCH)) {
            threads.spawn(|| {
                with_stack(STACK, || {
                    loop {
                        let at = next.fetch_add(BATCH, Ordering::Relaxed);
                        let Some(some) = cases.get(at..cases.len().min(at + BATCH)) else {
                            break;
                        };
                        if some.is_empty() {
                            break;
                        }
                        batch(some);
                    }
                });
            });
        }
    });
}

fn batch(seed: u64, cases: &[usize], dump: bool, tally: &Mutex<Tally>) {
    let programs: Vec<Program> = cases.iter().map(|&c| made(seed, c)).collect();
    if dump {
        for (c, p) in cases.iter().zip(&programs) {
            let path = out_dir().join(format!("{seed:#x}-{c}.sw"));
            std::fs::write(path, whole(p)).expect("write a program");
        }
    }
    for ((&case, p), outcome) in cases.iter().zip(&programs).zip(measure(&programs)) {
        let brief = |why: &str| {
            let line = why.lines().next().unwrap_or_default();
            line.chars().take(110).collect::<String>()
        };
        let count = |of: &mut BTreeMap<String, usize>, why: &str| {
            *of.entry(brief(why)).or_default() += 1;
        };
        let ran = match outcome {
            Outcome::Unchecked(why) => {
                eprintln!("case {case} doesn't check: {why}");
                count(&mut tally.lock().unwrap().unchecked, &why);
                continue;
            }
            Outcome::Untimed(why) => {
                // The reason at the end of the calls that lead to it.
                let last = why.rsplit("isn't made: ").next().unwrap_or(&why);
                count(&mut tally.lock().unwrap().untimed, last);
                continue;
            }
            Outcome::Stopped(why) => {
                count(&mut tally.lock().unwrap().stopped, &why);
                continue;
            }
            Outcome::Panicked(why) => {
                let program = whole(p);
                eprintln!("case {case} panicked: {why}\n{program}");
                let path = out_dir().join(format!("Panicked-{seed:#x}-{case}.sw"));
                std::fs::write(path, program).expect("write a find");
                tally.lock().unwrap().panicked.push(case);
                continue;
            }
            Outcome::Ran(ran) => ran,
        };
        {
            let mut t = tally.lock().unwrap();
            t.ran += 1;
            t.copying += usize::from(ran.copies > 0);
            t.exact += usize::from(!ran.undercharged() && ran.time < ran.least() + SIZE / 2);
            for shape in [ANY].into_iter().chain(p.shapes()) {
                (t.loose.entry(shape).or_default()).add(ran.copies_over(), p.size(), case);
            }
            if !ran.agrees {
                t.disagree.push(case);
            }
        }
        if let Some(kind) = ran.kind() {
            let cause = cause(seed, case, &|some| shows(some, kind));
            eprintln!("case {case}: {kind:?}, {cause:?}, {ran:?}");
            let path = out_dir().join(format!("{kind:?}-{cause:?}-{seed:#x}-{case}.sw"));
            std::fs::write(path, whole(p)).expect("write a find");
            (tally.lock().unwrap().finds).push((case, kind, cause, ran));
        }
    }
}

fn report(tally: &Tally, cases: usize, seed: u64, seconds: f64) -> String {
    let sum = |of: &BTreeMap<String, usize>| of.values().sum::<usize>();
    let mut out = format!(
        "{cases} programs from seed {seed:#x} in {seconds:.0} s ({:.0} a minute)\n\
         {} had a time and ran, {} of them copying an array; {} charged to within half an array\n\
         {} had no time, {} stopped, {} didn't check, {} gave another answer {:?}\n",
        cases as f64 * 60.0 / seconds.max(0.001),
        tally.ran,
        tally.copying,
        tally.exact,
        sum(&tally.untimed),
        sum(&tally.stopped),
        sum(&tally.unchecked),
        tally.disagree.len(),
        tally.disagree,
    );
    for (what, of) in [
        ("no time", &tally.untimed),
        ("stopped", &tally.stopped),
        ("unchecked", &tally.unchecked),
    ] {
        let mut of: Vec<_> = of.iter().collect();
        of.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
        for (why, n) in of.into_iter().take(12) {
            let _ = writeln!(out, "  {what} {n}: {why}");
        }
    }
    out.push_str(
        "copies charged that the machine doesn't make (no failure), by what is in the program:\n  \
         programs  too many      1      2      3   4..7     8+  smallest\n",
    );
    let mut rows: Vec<_> = tally.loose.iter().collect();
    rows.sort_by_key(|(_, l)| std::cmp::Reverse(l.by_copies.iter().sum::<usize>()));
    for (shape, loose) in rows {
        let over: usize = loose.by_copies.iter().sum();
        let [one, two, three, some, many] = loose.by_copies;
        let smallest = (loose.smallest).map_or("none".into(), |(_, case)| format!("case {case}"));
        let _ = writeln!(
            out,
            "  {:>8} {over:>4} {:>3}% {one:>6} {two:>6} {three:>6} {some:>6} {many:>6}  \
             {smallest:<10} {shape}",
            loose.programs,
            over * 100 / loose.programs,
        );
    }
    if !tally.panicked.is_empty() {
        let mut cases = tally.panicked.clone();
        cases.sort_unstable();
        let _ = writeln!(out, "a panic: {} {cases:?}", cases.len());
    }
    let mut by_cause: BTreeMap<(Kind, Cause), Vec<usize>> = BTreeMap::new();
    for (case, kind, cause, _) in &tally.finds {
        by_cause.entry((*kind, *cause)).or_default().push(*case);
    }
    for ((kind, cause), mut cases) in by_cause {
        cases.sort_unstable();
        let what = match kind {
            Kind::Made => "a copy made and not charged",
            Kind::Warned => "a warning of a copy that isn't charged, and none seen made",
        };
        let _ = writeln!(out, "{what}, {cause:?}: {} {cases:?}", cases.len());
    }
    out
}

/// The time of each row of [`FAULTS`] charges for a copy of an array, whether
/// the machine still makes one or not.
#[test]
fn the_faults_found_are_mended() {
    let mut wrong = String::new();
    let outcomes = with_stack(STACK, || {
        let programs: Vec<Program> = (FAULTS.iter())
            .map(|(_, source)| Program::fixed(&source.replace('@', &ring())))
            .collect();
        measure(&programs)
    });
    assert_eq!(outcomes.len(), FAULTS.len());
    for ((cause, _), outcome) in FAULTS.iter().zip(&outcomes) {
        eprintln!("{cause:?}: {outcome:?}");
        // No time at all is a mend too, as `cause` has it.
        let mended = match outcome {
            Outcome::Ran(ran) => ran.time > SIZE && !ran.undercharged(),
            Outcome::Untimed(_) => true,
            Outcome::Unchecked(_) | Outcome::Stopped(_) | Outcome::Panicked(_) => {
                let _ = writeln!(wrong, "{cause:?} doesn't run: {outcome:?}");
                continue;
            }
        };
        if !mended {
            let _ = writeln!(wrong, "{cause:?} isn't mended: {outcome:?}");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

/// A panic is the outcome of the program that causes it, and the others
/// have theirs.
#[test]
fn a_panic_is_one_programs_outcome() {
    let measure = |some: &[u32]| {
        assert!(!some.contains(&3), "three");
        some.iter()
            .map(|n| Outcome::Stopped(n.to_string()))
            .collect()
    };
    let outcomes = halving(&[1, 2, 3, 4, 5], &measure);
    let said: Vec<String> = (outcomes.iter())
        .map(|outcome| match outcome {
            Outcome::Stopped(n) => n.clone(),
            Outcome::Panicked(why) => format!("panicked: {why}"),
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(said, ["1", "2", "panicked: three", "4", "5"]);
}

/// The seed and the cases to run, `count` of them unless `variable` says
/// otherwise. The one of `FUZZ_ONLY` is printed as `source` writes it.
fn asked(variable: &str, count: usize, source: impl Fn(u64, usize) -> String) -> (u64, Vec<usize>) {
    let seed = env_number("FUZZ_SEED").unwrap_or(SEED);
    let count = env_number(variable).map_or(count, |n| n as usize);
    match env_number("FUZZ_ONLY").map(|n| n as usize) {
        Some(case) => {
            eprintln!("{}", source(seed, case));
            (seed, vec![case])
        }
        None => {
            let from = env_number("FUZZ_FROM").unwrap_or(0) as usize;
            (seed, (from..from + count).collect())
        }
    }
}

/// Shrinks a new find of `seed`'s, writes it down and says what it is.
fn shrunk(seed: u64, case: usize, what: &str, test: Test) -> Program {
    // Without the known causes if it still shows, which it does unless it no
    // longer checks.
    let bare = program(seed, case as u64, "c0", without_known());
    let shows = test(std::slice::from_ref(&bare))[0] == Some(true);
    let p = shrink(&if shows { bare } else { made(seed, case) }, test);
    let path = out_dir().join(format!("shrunk-{what}-{seed:#x}-{case}.sw"));
    std::fs::write(path, whole(&p)).expect("write a find");
    p
}

/// A program and a changed one that means the same, whose times differ, the
/// lower of them less than the machine copies.
struct Changed {
    case: usize,
    change: Change,
    cause: Cause,
}

/// After a [`Change`] that means nothing, a program's time is what it was,
/// or neither of the two is less than the machine's copies.
#[test]
fn a_change_that_means_nothing_keeps_the_time() {
    let (seed, cases) = asked("FUZZ_CHANGED", CHANGED_CASES, |seed, case| {
        whole(&made(seed, case))
    });
    // Where a change is made depends on the case alone.
    let at = |case: usize| seed ^ (case as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let started = Instant::now();
    let counts: Mutex<BTreeMap<(Change, &str), Vec<usize>>> = Mutex::default();
    let finds: Mutex<Vec<Changed>> = Mutex::default();
    let panicking: Mutex<Vec<String>> = Mutex::default();
    in_batches(&cases, &|some| {
        let programs: Vec<Program> = some.iter().map(|&c| made(seed, c)).collect();
        let asked: Vec<(usize, Change, u64)> = (0..some.len())
            .flat_map(|i| Change::ALL.map(|change| (i, change, at(some[i]))))
            .collect();
        for (&(i, change, place), compared) in asked.iter().zip(compare(&programs, &asked)) {
            let case = some[i];
            let Some(compared) = compared else { continue };
            let what = match compared {
                Compared::Same => "the same",
                Compared::Loose { before, after } => {
                    eprintln!("case {case}: {change:?}, loose, {before} then {after}");
                    if before < after { "looser" } else { "tighter" }
                }
                Compared::Lost { before: true } => "no longer a time",
                Compared::Lost { before: false } => "now a time",
                Compared::Untimed => "no time before or after",
                Compared::Neither => "doesn't check or ran out",
                Compared::Panicked { program, why } => {
                    let text = format!("case {case}, {change:?}, panicked: {why}\n{program}");
                    eprintln!("{text}");
                    let path = out_dir().join(format!("Panicked-{change:?}-{seed:#x}-{case}.sw"));
                    std::fs::write(path, program).expect("write a find");
                    panicking.lock().unwrap().push(text);
                    "a panic"
                }
                Compared::Wrong { before, after } => {
                    let cause = cause(seed, case, &|some| changes(some, change, place));
                    eprintln!("case {case}: {change:?}, {cause:?}, {before:?}, {after:?}");
                    finds.lock().unwrap().push(Changed {
                        case,
                        change,
                        cause,
                    });
                    "a wrong time"
                }
            };
            (counts.lock().unwrap().entry((change, what)).or_default()).push(case);
        }
    });
    let seconds = started.elapsed().as_secs_f64();
    eprintln!(
        "{} programs from seed {seed:#x}, each changed {} ways, in {seconds:.0} s ({:.0} a minute)",
        cases.len(),
        Change::ALL.len(),
        cases.len() as f64 * 60.0 / seconds.max(0.001),
    );
    for ((change, what), mut cases) in counts.into_inner().unwrap() {
        cases.sort_unstable();
        let some = &cases[..cases.len().min(12)];
        eprintln!("change {change:?}, {what}: {} {some:?}", cases.len());
    }
    let mut new = finds.into_inner().unwrap();
    new.sort_by_key(|f| (f.change, f.case));
    for f in &new {
        eprintln!("a wrong time, {:?}, {:?}: {}", f.change, f.cause, f.case);
    }
    new.retain(|f| f.cause == Cause::New);
    let texts: Vec<String> = stitchwort_driver::driver::par_map(
        STACK,
        &new[..new.len().min(6)],
        |Changed { case, change, .. }| {
            let place = at(*case);
            let test = |some: &[Program]| changes(some, *change, place);
            let p = shrunk(seed, *case, &format!("{change:?}"), &test);
            let q = p.changed(*change, place).unwrap_or_else(|| p.clone());
            let now = measure(&[p.clone(), q.clone()]);
            let text = format!(
                "case {case}, {change:?}, shrunk to {now:?}:\n{}\nchanged to\n{}",
                p.source(),
                q.source()
            );
            eprintln!("{text}");
            text
        },
    );
    assert!(new.is_empty(), "{}", texts.join("\n"));
    let panicking = panicking.into_inner().unwrap();
    assert!(panicking.is_empty(), "{}", panicking.join("\n"));
}

#[test]
fn no_copy_goes_uncharged() {
    let (seed, cases) = asked("FUZZ_CASES", CASES, |seed, case| whole(&made(seed, case)));
    let dump = std::env::var("FUZZ_DUMP").is_ok_and(|v| v == "1");
    let started = Instant::now();
    let tally = Mutex::new(Tally::default());
    in_batches(&cases, &|some| batch(seed, some, dump, &tally));
    let tally = tally.into_inner().unwrap();
    eprintln!(
        "{}",
        report(&tally, cases.len(), seed, started.elapsed().as_secs_f64())
    );
    // The new ones, shrunk, the first few of them.
    let mut new: Vec<_> = (tally.finds.iter())
        .filter(|(_, _, cause, _)| *cause == Cause::New)
        .collect();
    new.sort_by_key(|(case, kind, ..)| (*kind, *case));
    let texts: Vec<String> = stitchwort_driver::driver::par_map(
        STACK,
        &new[..new.len().min(6)],
        |(case, kind, _, ran)| {
            let p = shrunk(seed, *case, &format!("{kind:?}"), &|some| {
                shows(some, *kind)
            });
            let now = measure(std::slice::from_ref(&p));
            let text = format!(
                "case {case}, {kind:?}, {ran:?}, shrunk to {now:?}:\n{}",
                p.source()
            );
            eprintln!("{text}");
            text
        },
    );
    let mut panicking = tally.panicked.clone();
    panicking.sort_unstable();
    let smaller: Vec<String> =
        stitchwort_driver::driver::par_map(STACK, &panicking[..panicking.len().min(6)], |case| {
            let p = shrunk(seed, *case, "Panicked", &panics);
            let text = format!("case {case} panics, shrunk to:\n{}", p.source());
            eprintln!("{text}");
            text
        });
    assert!(new.is_empty(), "{}", texts.join("\n"));
    assert!(panicking.is_empty(), "{}", smaller.join("\n"));
    assert!(
        tally.disagree.is_empty(),
        "the machine and the evaluator answer differently: {:?}",
        tally.disagree
    );
}
