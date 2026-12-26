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
//! **What runs.** Programs are checked many to a file, each with names of
//! its own; then, for each, `f.time` is made and worked out by the kernel's
//! evaluator, and `f` is run on the machine in this process, from a `main`
//! that builds the arrays through a recursive function at a size read from
//! the program's arguments, so that the optimiser can't see them. The
//! answer is compared with the evaluator's too.
//!
//! **Known causes** ([`Cause`]) are set apart by their mend, not by their
//! look: a program is run again with one cause taken out of it and nothing
//! else changed (every function given as a value written as a lambda, or
//! its rings and chains cut short). If the copies are then charged, that
//! was the cause. What is left over is new, whatever else is in it: it is
//! shrunk with the known causes already taken out. One program in two is
//! made without them from the start, so that they hide nothing.
//!
//! `FUZZ_CASES` and `FUZZ_SEED` (decimal or `0x…`) set another run,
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

use generate::{PRELUDE, Program, Style, program};
use stitchwort_core::machine::TransparencyGuard;
use stitchwort_core::value::Value;
use stitchwort_core::{DefId, reference};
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
const CASES: usize = 240;
const SEED: u64 = 0xc0b1_e500_0000_8590;
/// Rings and chains in a program made without the known causes: shorter
/// than any bound on them the analysis could have.
const SHORT: usize = 3;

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

impl Outcome {
    fn undercharged(&self) -> bool {
        matches!(self, Outcome::Ran(r) if r.undercharged())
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
    /// Both at once.
    Both,
    /// None of these.
    New,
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
fn whole(p: &Program, style: Style) -> String {
    let time = call(p, ".time", "Array.replicate (x := 0)", &SIZE.to_string());
    format!(
        "namespace Copies\n\n{PRELUDE}{HIDE}\n{}\n{}\n-- its time, on the same arrays\n\
         def timed(): {{IO}} () := IO.print \"${{{time}}}\"\n",
        p.source(style),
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

/// Checks `programs` in one file, or in two halves if one of them doesn't
/// check and can't be told, and measures each.
fn measure(programs: &[(&Program, Style)]) -> Vec<Outcome> {
    let mut out: Vec<Option<Outcome>> = vec![None; programs.len()];
    let renamed: Vec<Program> = (programs.iter().enumerate())
        .map(|(i, (p, _))| p.renamed(&format!("c{i}")))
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
            source.push_str(&renamed[i].source(programs[i].1));
            source.push_str(&run_def(&renamed[i], &format!("runC{i}")));
            source.push('\n');
        }
        let mut session = session();
        let Err(errors) = session.load("copies.sw", &source) else {
            for &i in &left {
                out[i] = Some(measured(&mut session, &renamed[i], i));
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

fn measured(session: &mut Session, p: &Program, i: usize) -> Outcome {
    if let Err(d) = (session.elab).make_time_named(&format!("Copies.f{}'.time", p.prefix)) {
        let why = d
            .labels
            .first()
            .map_or(d.message.clone(), |l| l.message.clone());
        return Outcome::Untimed(why);
    }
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
    })
}

/// The style a case is made in: one in two without the known causes.
fn made(seed: u64, case: usize) -> (Program, Style) {
    let known = case.is_multiple_of(2);
    let p = program(
        seed,
        case as u64,
        "c0",
        if known { usize::MAX } else { SHORT },
    );
    (p, Style { lambdas: !known })
}

/// Why `case`'s copies aren't charged.
fn cause(seed: u64, case: usize) -> Cause {
    let (whole, style) = made(seed, case);
    if style.lambdas {
        return Cause::New;
    }
    let short = program(seed, case as u64, "c0", SHORT);
    let lambdas = Style { lambdas: true };
    let tried = measure(&[(&whole, lambdas), (&short, style), (&short, lambdas)]);
    // No time at all is mended too: it charges the copy, and then can't
    // write down what it costs.
    let mended = |i: usize| match &tried[i] {
        Outcome::Ran(r) => !r.undercharged(),
        Outcome::Untimed(_) => true,
        Outcome::Unchecked(_) | Outcome::Stopped(_) => false,
    };
    if mended(0) {
        Cause::NamedFunction
    } else if mended(1) {
        Cause::LongRing
    } else if mended(2) {
        Cause::Both
    } else {
        Cause::New
    }
}

/// The smallest program found by making `p` smaller a step at a time while
/// it stays undercharged.
fn shrink(p: &Program, style: Style) -> Program {
    let mut p = p.clone();
    let started = Instant::now();
    'smaller: while started.elapsed().as_secs() < 240 {
        for some in p.smaller().chunks(BATCH) {
            let tried: Vec<_> = some.iter().map(|q| (q, style)).collect();
            if let Some(at) = measure(&tried).iter().position(Outcome::undercharged) {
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
    finds: Vec<(usize, Cause, Ran)>,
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
    let programs: Vec<(Program, Style)> = cases.iter().map(|&c| made(seed, c)).collect();
    if dump {
        for (c, (p, style)) in cases.iter().zip(&programs) {
            let path = out_dir().join(format!("{seed:#x}-{c}.sw"));
            std::fs::write(path, whole(p, *style)).expect("write a program");
        }
    }
    let refs: Vec<_> = programs.iter().map(|(p, s)| (p, *s)).collect();
    for ((&case, (p, style)), outcome) in cases.iter().zip(&programs).zip(measure(&refs)) {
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
        if ran.undercharged() {
            let cause = cause(seed, case);
            eprintln!("case {case}: {cause:?}, {ran:?}");
            let path = out_dir().join(format!("{cause:?}-{seed:#x}-{case}.sw"));
            std::fs::write(path, whole(p, *style)).expect("write a find");
            tally.lock().unwrap().finds.push((case, cause, ran));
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
    let mut by_cause: BTreeMap<Cause, Vec<usize>> = BTreeMap::new();
    for (case, cause, _) in &tally.finds {
        by_cause.entry(*cause).or_default().push(*case);
    }
    for (cause, mut cases) in by_cause {
        cases.sort_unstable();
        let _ = writeln!(out, "undercharged, {cause:?}: {} {cases:?}", cases.len());
    }
    out
}

#[test]
fn no_copy_goes_uncharged() {
    let seed = env_number("FUZZ_SEED").unwrap_or(SEED);
    let count = env_number("FUZZ_CASES").map_or(CASES, |n| n as usize);
    let only = env_number("FUZZ_ONLY").map(|n| n as usize);
    let dump = std::env::var("FUZZ_DUMP").is_ok_and(|v| v == "1");
    let cases: Vec<usize> = only.map_or_else(|| (0..count).collect(), |n| vec![n]);
    if let Some(case) = only {
        let (p, style) = made(seed, case);
        eprintln!("{}", whole(&p, style));
    }
    let started = Instant::now();
    let tally = run(seed, &cases, dump);
    eprintln!(
        "{}",
        report(&tally, cases.len(), seed, started.elapsed().as_secs_f64())
    );
    // The new ones, shrunk, the first few of them.
    let mut new: Vec<_> = (tally.finds.iter())
        .filter(|(_, cause, _)| *cause == Cause::New)
        .collect();
    new.sort_by_key(|(case, ..)| *case);
    let style = Style { lambdas: true };
    let shrunk: Vec<String> = with_stack(STACK, || {
        (new.iter().take(6))
            .map(|(case, _, ran)| {
                let p = program(seed, *case as u64, "c0", SHORT);
                let p = shrink(&p, style);
                let text = whole(&p, style);
                let now = measure(&[(&p, style)]);
                let path = out_dir().join(format!("shrunk-{seed:#x}-{case}.sw"));
                std::fs::write(path, &text).expect("write a find");
                let source = p.source(style);
                format!("case {case}, {ran:?}, shrunk to {now:?}:\n{source}")
            })
            .collect()
    });
    assert!(new.is_empty(), "{}", shrunk.join("\n"));
}
