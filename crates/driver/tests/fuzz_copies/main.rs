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
//! copy the machine doesn't make is loose, not wrong, and is only counted.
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
//! **What runs.** Programs are checked many to a file, each with names of
//! its own; then, for each, `f.time` is made and worked out by the kernel's
//! evaluator, and `f` is run on the machine in this process, from a `main`
//! that builds the arrays through a recursive function at a size read from
//! the program's arguments, so that the optimiser can't see them. The
//! answer is compared with the evaluator's too.
//!
//! **Known causes** ([`KNOWN_GAPS`]) are set apart by their mend, not by
//! their look: a program is run again with one cause taken out of it and
//! nothing else changed (every function given as a value written as a
//! lambda, its rings and chains cut short, its instances' methods without
//! calls, its applied lambdas written as `let`s, nothing read out of its
//! arrays of arrays, or its lambdas' later parameters hidden by new
//! values). If the copies are then
//! charged, that was the cause. What is left over is new, whatever else is
//! in it: it is shrunk with the known causes already taken out. One program
//! in two is made without them from the start, so that they hide nothing.
//!
//! `FUZZ_CASES` and `FUZZ_SEED` (decimal or `0x…`) set another run,
//! `FUZZ_KNOWN=none` counts every cause as new and makes every program with
//! all of them, for a compiler that has them mended,
//! `FUZZ_ONLY=n` runs case `n` alone and prints it, and `FUZZ_DUMP=1`
//! writes every program to `target/fuzz-copies/`, where finds are written
//! too. `task fuzz:copies` passes them.

mod generate;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use generate::{PRELUDE, Program, Without, program};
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
const WORK: u64 = 200_000_000;
const CASES: usize = 96;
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
            Cause::Several | Cause::New => {}
        }
        without
    }
}

/// The causes that are known and not mended, each with the smallest program
/// that shows it: `fc0'` of one array. The fuzzer takes these causes out of
/// its programs and no others. A program here that is charged for its
/// copies fails [`the_known_gaps_are_still_there`], and its row goes.
const KNOWN_GAPS: &[(Cause, &str)] = &[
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

/// The known causes: none if `FUZZ_KNOWN=none`, which counts every uncharged
/// copy as new.
fn known() -> &'static [(Cause, &'static str)] {
    if std::env::var("FUZZ_KNOWN").is_ok_and(|v| v == "none") {
        &[]
    } else {
        KNOWN_GAPS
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
    let mut value = reference::eval(g, &[], &term).map_err(|e| format!("{e:?}"))?;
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
            source.push_str(&run_def(&renamed[i], &format!("runC{i}")));
            source.push('\n');
        }
        let mut session = session();
        let Err(errors) = session.load("copies.sw", &source) else {
            starts.push(source.len());
            let warned: Vec<Vec<String>> = (starts.windows(2))
                .map(|at| copies_warned(&session, &source, at[0], at[1]))
                .collect();
            for (&i, warned) in left.iter().zip(&warned) {
                out[i] = Some(measured(&mut session, &renamed[i], i, warned));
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

fn measured(session: &mut Session, p: &Program, i: usize, warned: &[String]) -> Outcome {
    if let Err(d) = (session.elab).make_time_named(&format!("Copies.f{}'.time", p.prefix)) {
        let why = d
            .labels
            .first()
            .map_or(d.message.clone(), |l| l.message.clone());
        return Outcome::Untimed(why);
    }
    let warned = uncharged_warnings(session, warned);
    // What the expressions measured name. (`main_named`, below, forgets it.)
    session.elab.leave_namespace();
    let imports = "import Std (Array, Option)\nimport Copies (Box, Duo, Two)\n";
    let said = session.add_imports("imports", imports);
    assert!(said.iter().all(|d| !d.code.starts_with("E-")), "{said:?}");
    let array = "Array.replicate (x := 0)";
    let size = SIZE.to_string();
    let answer = if p.fails {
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
/// in.
fn copies_warned(session: &Session, source: &str, start: usize, end: usize) -> Vec<String> {
    (session.warnings.iter())
        .filter(|w| w.code == "W-ARRAY-COPY")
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

/// Why `case`'s copies aren't charged.
fn cause(seed: u64, case: usize, kind: Kind) -> Cause {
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
    // No time at all is mended too: it charges the copy, and then can't
    // write down what it costs.
    let mended = |outcome: &Outcome| match outcome {
        Outcome::Ran(_) => !outcome.shows(kind),
        Outcome::Untimed(_) => true,
        Outcome::Unchecked(_) | Outcome::Stopped(_) => false,
    };
    (measure(&programs).iter().zip(tries))
        .find(|(outcome, _)| mended(outcome))
        .map_or(Cause::New, |(_, (_, cause))| cause)
}

/// The smallest program found by making `p` smaller a step at a time while
/// it still shows a find of the kind.
fn shrink(p: &Program, kind: Kind) -> Program {
    let mut p = p.clone();
    let started = Instant::now();
    'smaller: while started.elapsed().as_secs() < 240 {
        for some in p.smaller().chunks(BATCH) {
            if let Some(at) = measure(some).iter().position(|o| o.shows(kind)) {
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
}

/// Runs cases `from..to` of `seed` on the tests' threads.
fn run(seed: u64, cases: &[usize], dump: bool) -> Tally {
    let next = AtomicUsize::new(0);
    let tally = Mutex::new(Tally::default());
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
                        batch(seed, some, dump, &tally);
                    }
                });
            });
        }
    });
    tally.into_inner().unwrap()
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
            Outcome::Ran(ran) => ran,
        };
        {
            let mut t = tally.lock().unwrap();
            t.ran += 1;
            t.copying += usize::from(ran.copies > 0);
            t.exact += usize::from(!ran.undercharged() && ran.time < ran.least() + SIZE / 2);
            if !ran.agrees {
                t.disagree.push(case);
            }
        }
        if let Some(kind) = ran.kind() {
            let cause = cause(seed, case, kind);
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

/// Each row of [`KNOWN_GAPS`] copies an array nobody is charged for; with
/// `FUZZ_KNOWN=none`, each is charged. One that says otherwise after a mend
/// is a row to take out.
#[test]
fn the_known_gaps_are_still_there() {
    let mut wrong = String::new();
    let outcomes = with_stack(STACK, || {
        let programs: Vec<Program> = (KNOWN_GAPS.iter())
            .map(|(_, source)| Program::fixed(&source.replace('@', &ring())))
            .collect();
        measure(&programs)
    });
    assert_eq!(outcomes.len(), KNOWN_GAPS.len());
    for ((cause, _), outcome) in KNOWN_GAPS.iter().zip(&outcomes) {
        eprintln!("{cause:?}: {outcome:?}");
        // No time at all is a mend too, as `cause` has it.
        let mended = match outcome {
            Outcome::Ran(ran) => ran.copies > 0 && !ran.undercharged(),
            Outcome::Untimed(_) => true,
            Outcome::Unchecked(_) | Outcome::Stopped(_) => {
                let _ = writeln!(wrong, "{cause:?} doesn't run: {outcome:?}");
                continue;
            }
        };
        if known().is_empty() && !mended {
            let _ = writeln!(wrong, "{cause:?} isn't mended: {outcome:?}");
        } else if !known().is_empty() && mended {
            let _ = writeln!(wrong, "{cause:?} is mended: take its row out of KNOWN_GAPS");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
fn no_copy_goes_uncharged() {
    let seed = env_number("FUZZ_SEED").unwrap_or(SEED);
    let count = env_number("FUZZ_CASES").map_or(CASES, |n| n as usize);
    let only = env_number("FUZZ_ONLY").map(|n| n as usize);
    let dump = std::env::var("FUZZ_DUMP").is_ok_and(|v| v == "1");
    let cases: Vec<usize> = only.map_or_else(|| (0..count).collect(), |n| vec![n]);
    if let Some(case) = only {
        eprintln!("{}", whole(&made(seed, case)));
    }
    let started = Instant::now();
    let tally = run(seed, &cases, dump);
    eprintln!(
        "{}",
        report(&tally, cases.len(), seed, started.elapsed().as_secs_f64())
    );
    // The new ones, shrunk, the first few of them.
    let mut new: Vec<_> = (tally.finds.iter())
        .filter(|(_, _, cause, _)| *cause == Cause::New)
        .collect();
    new.sort_by_key(|(case, kind, ..)| (*kind, *case));
    let shrunk: Vec<String> = stitchwort_driver::driver::par_map(
        STACK,
        &new[..new.len().min(6)],
        |(case, kind, _, ran)| {
            // Without the known causes if it still falls short, which it does
            // unless it no longer checks.
            let bare = program(seed, *case as u64, "c0", without_known());
            let shows = measure(std::slice::from_ref(&bare))[0].shows(*kind);
            let p = shrink(&if shows { bare } else { made(seed, *case) }, *kind);
            let path = out_dir().join(format!("shrunk-{seed:#x}-{case}.sw"));
            std::fs::write(path, whole(&p)).expect("write a find");
            let now = measure(std::slice::from_ref(&p));
            let text = format!(
                "case {case}, {kind:?}, {ran:?}, shrunk to {now:?}:\n{}",
                p.source()
            );
            eprintln!("{text}");
            text
        },
    );
    assert!(new.is_empty(), "{}", shrunk.join("\n"));
    assert!(
        tally.disagree.is_empty(),
        "the machine and the evaluator answer differently: {:?}",
        tally.disagree
    );
}
