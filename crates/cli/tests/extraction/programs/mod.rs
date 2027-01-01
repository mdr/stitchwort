//! Random programs that must be accepted and must print the same on every
//! runner (SW-688): the reference evaluator, the machine with handler
//! removal on and off, native code and JavaScript under Node, and for one
//! batch in [`BUILT_EVERY`] of a run that is asked for, also built
//! executables.
//!
//! [`super::effect_differential`] does this for handlers of every shape;
//! the programs here ([`generate`]) are about everything else: data types,
//! nested matches with literals, or-patterns and guards, records, closures,
//! recursion on data, text, numbers past 2^64, arrays, and `State`, `Fail`
//! and `Throw` handled in all six orders.
//!
//! `FUZZ_CASES` programs are made from `FUZZ_SEED` (`task fuzz:runners
//! CASES=600 SEED=2`), or only case `FUZZ_ONLY`. One that is refused,
//! crashes the compiler or prints two things is made smaller while that
//! stays so, and printed as a file to run by itself. `FUZZ_DUMP=DIR` writes
//! each program there before it runs. The cases being run are always named in
//! `target/tmp/fuzz-runners-running.txt`, which a run that is killed leaves
//! behind.
//!
//! In a run that is asked for, a program whose check takes over a minute, or
//! `FUZZ_LIMIT` seconds, is named, set aside and listed apart at the end: it
//! has neither agreed nor failed (SW-9271).

mod generate;

use std::collections::{BTreeMap, BTreeSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::{Mutex, mpsc};
use std::time::{Duration, Instant};

use stitchwort_cli::driver::{par_map, with_stack};

use crate::effect_differential::{
    BUILT, Ran, Rng, STACK, agree, have_cc, inconclusive, run_all, run_all_within, show_runs,
};
use generate::Program;

/// Programs per module: starting a session and Node costs more than a
/// program does.
const PER_BATCH: u64 = 8;
const DEFAULT_CASES: u64 = 24;
/// One whose first programs are all accepted: a refusal in [`KNOWN`] has the
/// whole batch run again, a program at a time.
const DEFAULT_SEED: u64 = 3;
const BUILT_EVERY: u64 = 16;
/// How long one failure may be made smaller.
const SHRINKING: Duration = Duration::from_secs(40);
/// How long a program's check may take in a run that is asked for.
const DEFAULT_LIMIT: u64 = 60;
/// How much longer a check that doesn't stop at its limit is waited for: one
/// that takes no steps then doesn't look at the time.
const GRACE: Duration = Duration::from_secs(5);

/// How a program went wrong. Shrinking keeps the kind, so a refused program
/// isn't turned into another that is refused for being ill typed.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Fault {
    /// Refused, with this code.
    Refused(String),
    Crashed,
    Differs,
}

/// Refusals of well-typed programs that are known, as a part of the message:
/// they are counted, and don't fail the test. Each row's comment is a small
/// program with the fault; a row goes when that is accepted.
const KNOWN: &[&str] = &[
    // An honest limit (`E-MATCH-SIZE`), met by a guarded arm over three values
    // whose or-patterns multiply:
    // `| (Dot | Line 3 _), (0 | 7), ([_, 2] | [4, _, ..]) if c => …`.
    "conditions would copy its arms too many times",
];

enum Outcome {
    Agreed,
    /// It ran out of steps or time somewhere.
    Stopped,
    /// Its check took longer than the limit.
    Slow,
    /// It is refused, for one of [`KNOWN`].
    Known,
    Wrong(Fault, String),
}

/// `FUZZ_<name>`, in decimal or as `0x…`.
fn setting(name: &str) -> Option<u64> {
    let value = std::env::var(format!("FUZZ_{name}")).ok()?;
    let value = value.trim();
    if value.is_empty() {
        return None;
    }
    let number = match value.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => value.parse(),
    };
    Some(number.unwrap_or_else(|_| panic!("FUZZ_{name}={value} isn't a number")))
}

fn case_rng(seed: u64, case: u64) -> Rng {
    Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ case.wrapping_mul(0xD6E8_FEB8_6659_FD93))
}

/// The codes and messages of the errors among `diagnostics`, rendered.
fn errors(diagnostics: &str) -> Vec<(&str, &str)> {
    (diagnostics.lines())
        .filter_map(|line| line.strip_prefix('[')?.split_once("] Error: "))
        .collect()
}

/// What `work` gives, run on a thread of its own, or `None` if it hasn't
/// called what it is given within `patience`. That thread is then left to
/// itself: nothing stops it before the process ends.
fn unless_stuck<T: Send + 'static>(
    patience: Duration,
    work: impl FnOnce(&dyn Fn()) -> T + Send + 'static,
) -> Option<T> {
    let (tell, told) = mpsc::channel();
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let done = work(&|| {
                let _ = tell.send(None);
            });
            let _ = tell.send(Some(done));
        })
        .expect("can't start a thread");
    match told.recv_timeout(patience) {
        Ok(Some(done)) => Some(done),
        Ok(None) => told.recv().ok().flatten(),
        Err(_) => None,
    }
}

/// What came of `source`, whose check may take `limit`, if it has one.
fn outcome(source: &str, limit: Option<Duration>) -> Outcome {
    let Some(limit) = limit else {
        return outcome_of(|| run_all(source));
    };
    let (source, built) = (source.to_string(), BUILT.get());
    unless_stuck(limit + GRACE, move |checked| {
        BUILT.set(built);
        let start = Instant::now();
        let accepted = std::cell::Cell::new(false);
        let outcome = outcome_of(|| {
            run_all_within(&source, limit, || {
                accepted.set(true);
                checked();
            })
        });
        match outcome {
            Outcome::Stopped if !accepted.get() && start.elapsed() >= limit => Outcome::Slow,
            outcome => outcome,
        }
    })
    .unwrap_or(Outcome::Slow)
}

fn outcome_of(run: impl FnOnce() -> Ran) -> Outcome {
    match catch_unwind(AssertUnwindSafe(run)) {
        Err(panic) => {
            let said = (panic.downcast_ref::<String>().cloned())
                .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()));
            Outcome::Wrong(Fault::Crashed, said.unwrap_or_default())
        }
        Ok(Ran::Exhausted(_)) => Outcome::Stopped,
        Ok(Ran::Rejected(shown)) => {
            let known = |text: &str| KNOWN.iter().any(|known| text.contains(known));
            let errors = errors(&shown);
            match errors.iter().find(|(_, message)| !known(message)) {
                Some((code, _)) => Outcome::Wrong(Fault::Refused(code.to_string()), shown),
                None => Outcome::Known,
            }
        }
        Ok(Ran::Runs(runs)) if agree(&runs) => Outcome::Agreed,
        Ok(Ran::Runs(runs)) if inconclusive(&runs) => Outcome::Stopped,
        Ok(Ran::Runs(runs)) => Outcome::Wrong(Fault::Differs, show_runs(&runs)),
    }
}

/// The smallest program found with the same fault, and what it did.
fn shrink(
    mut program: Program,
    fault: &Fault,
    mut shown: String,
    limit: Option<Duration>,
) -> (Program, String) {
    let start = Instant::now();
    // The next cut to try goes on from the last that worked, since those
    // before it mostly fail again; at the end, all are tried once more if any
    // worked.
    let (mut from, mut cut) = (0, false);
    loop {
        let candidates = program.shrinks();
        let next = (candidates.into_iter().enumerate().skip(from)).find_map(|(i, candidate)| {
            if candidate.size() == program.size() || start.elapsed() > SHRINKING {
                return None;
            }
            match outcome(&generate::module(&[&candidate]), limit) {
                Outcome::Wrong(found, now) if found == *fault => Some((i, candidate, now)),
                _ => None,
            }
        });
        match next {
            Some((i, candidate, now)) => {
                (program, shown) = (candidate, now);
                (from, cut) = (i, true);
            }
            None if cut && start.elapsed() < SHRINKING => (from, cut) = (0, false),
            None => return (program, shown),
        }
    }
}

/// Writes `source` where `FUZZ_DUMP` says, if it does.
fn dump(name: impl std::fmt::Display, source: &str) {
    if let Ok(folder) = std::env::var("FUZZ_DUMP")
        && !folder.is_empty()
    {
        let _ = std::fs::create_dir_all(&folder);
        let _ = std::fs::write(PathBuf::from(folder).join(format!("{name}.sw")), source);
    }
}

#[derive(Default)]
struct Batch {
    agreed: u64,
    stopped: Vec<u64>,
    slow: Vec<u64>,
    known: u64,
    failures: Vec<(Fault, String)>,
}

/// Which cases are being run, kept in a file: a run that is killed, for the
/// memory it takes, says nothing else of them.
struct Running {
    file: PathBuf,
    now: Mutex<BTreeSet<String>>,
}

/// One of the lines of [`Running`], until it is dropped.
struct Named<'r>(&'r Running, String);

impl Running {
    /// `file` is a name in the build folder's `tmp`.
    fn new(file: &str) -> Running {
        Running {
            file: PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(file),
            now: Mutex::default(),
        }
    }

    fn start(&self, seed: u64, cases: &[u64]) -> Named<'_> {
        let what = match cases {
            [case] => format!("case {case} of seed {seed}"),
            _ => format!("cases {cases:?} of seed {seed}, as one program"),
        };
        self.write(|now| now.insert(what.clone()));
        Named(self, what)
    }

    fn write(&self, change: impl FnOnce(&mut BTreeSet<String>) -> bool) {
        let mut now = self.now.lock().unwrap_or_else(|e| e.into_inner());
        change(&mut now);
        let lines: String = now.iter().map(|line| format!("{line}\n")).collect();
        let _ = std::fs::write(&self.file, lines);
    }
}

impl Drop for Named<'_> {
    fn drop(&mut self) {
        self.0.write(|now| now.remove(&self.1));
    }
}

fn batch(
    seed: u64,
    cases: &[u64],
    built: bool,
    limit: Option<Duration>,
    running: &Running,
) -> Batch {
    BUILT.set(built && have_cc());
    let mut result = Batch::default();
    if cases.len() > 1 {
        let _named = running.start(seed, cases);
        let numbered: Vec<Program> = (cases.iter().enumerate())
            .map(|(i, &case)| generate::program(case_rng(seed, case), i))
            .collect();
        let source = generate::module(&numbered.iter().collect::<Vec<_>>());
        dump(format!("batch{}", cases[0]), &source);
        // Longer than one may take, but not so long that one that never ends
        // holds up the others.
        if let Outcome::Agreed = outcome(&source, limit.map(|limit| limit * 2)) {
            result.agreed = cases.len() as u64;
            return result;
        }
    }
    for &case in cases {
        let _named = running.start(seed, &[case]);
        let program = generate::program(case_rng(seed, case), 0);
        let source = generate::module(&[&program]);
        dump(case, &source);
        match outcome(&source, limit) {
            Outcome::Agreed => result.agreed += 1,
            Outcome::Stopped => result.stopped.push(case),
            Outcome::Slow => {
                let secs = limit.unwrap_or_default().as_secs_f64();
                eprintln!("slow: case {case} of seed {seed} takes over {secs} s to check");
                result.slow.push(case);
            }
            Outcome::Known => result.known += 1,
            Outcome::Wrong(fault, shown) => {
                let (program, shown) = shrink(program, &fault, shown, limit);
                let source = generate::module(&[&program]);
                let report = format!(
                    "case {case} of seed {seed}: {fault:?}\n{shown}\n--- the program ---\n{source}"
                );
                eprintln!("{report}");
                result.failures.push((fault, report));
            }
        }
    }
    result
}

/// Programs that are well typed by construction are accepted, and print the
/// same on every runner.
#[test]
fn random_programs_agree_on_every_runner() {
    let asked = setting("CASES");
    let seed = setting("SEED").unwrap_or(DEFAULT_SEED);
    let cases: Vec<u64> = match setting("ONLY") {
        Some(case) => vec![case],
        None => (0..asked.unwrap_or(DEFAULT_CASES)).collect(),
    };
    // Not in the default run, which may share the machine with any others.
    let limit = setting("LIMIT").or(asked.map(|_| DEFAULT_LIMIT));
    let limit = limit.map(Duration::from_secs);
    let start = Instant::now();
    let batches: Vec<(usize, &[u64])> = cases.chunks(PER_BATCH as usize).enumerate().collect();
    let running = Running::new("fuzz-runners-running.txt");
    if asked.is_some() {
        eprintln!(
            "the cases being run are named in {}",
            running.file.display()
        );
    }
    let results = par_map(STACK, &batches, |&(n, cases)| {
        let built = asked.is_some() && (n as u64).is_multiple_of(BUILT_EVERY);
        batch(seed, cases, built, limit, &running)
    });
    let agreed: u64 = results.iter().map(|r| r.agreed).sum();
    let known: u64 = results.iter().map(|r| r.known).sum();
    let stopped: Vec<u64> = results.iter().flat_map(|r| r.stopped.clone()).collect();
    let slow: Vec<u64> = results.iter().flat_map(|r| r.slow.clone()).collect();
    let failures: Vec<(Fault, String)> = results.into_iter().flat_map(|r| r.failures).collect();
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    for (fault, _) in &failures {
        *kinds.entry(format!("{fault:?}")).or_default() += 1;
    }
    eprintln!(
        "{agreed} of {} programs of seed {seed} agreed in {:.1} s; refused as KNOWN has it: \
         {known}; ran out of steps: {stopped:?}; wrong: {kinds:?}",
        cases.len(),
        start.elapsed().as_secs_f64()
    );
    if let Some(limit) = limit {
        eprintln!(
            "{} took over {} s to check, neither agreed nor wrong: {slow:?}",
            slow.len(),
            limit.as_secs()
        );
    }
    let shown: Vec<&str> = failures.iter().map(|(_, report)| report.as_str()).collect();
    assert!(failures.is_empty(), "{}", shown.join("\n\n"));
    if asked.is_none() {
        assert!(stopped.is_empty(), "programs ran out of steps: {stopped:?}");
    }
}

/// A program whose check takes longer than it may has neither agreed nor
/// failed, and those after it still run.
#[test]
fn a_slow_check_is_counted_apart() {
    let result = with_stack(STACK, || {
        let running = Running::new("fuzz-runners-slow.txt");
        batch(DEFAULT_SEED, &[0, 1], false, Some(Duration::ZERO), &running)
    });
    assert_eq!((result.agreed, result.slow), (0, vec![0, 1]));
    assert!(result.failures.is_empty() && result.stopped.is_empty());
}

/// Also one that never looks at the time, while a slow run after a quick
/// check is waited for.
#[test]
fn a_check_that_never_ends_is_left() {
    let short = Duration::from_millis(200);
    let long = Duration::from_millis(600);
    assert_eq!(unless_stuck(short, |_| std::thread::park()), None);
    let slow_run = move |checked: &dyn Fn()| {
        checked();
        std::thread::sleep(long);
        1
    };
    assert_eq!(unless_stuck(short, slow_run), Some(1));
}

/// The cases being run are named, with their seed, for as long as they run.
#[test]
fn the_cases_being_run_are_named() {
    let running = Running::new("fuzz-runners-named.txt");
    let named = || std::fs::read_to_string(&running.file).expect("it is written");
    let first = running.start(7, &[8, 9]);
    let second = running.start(7, &[3]);
    let both = "case 3 of seed 7\ncases [8, 9] of seed 7, as one program\n";
    assert_eq!(named(), both);
    drop(first);
    assert_eq!(named(), "case 3 of seed 7\n");
    drop(second);
    assert_eq!(named(), "");
}

/// A guard may not perform, so none has a call of an effectful function.
#[test]
fn no_guard_performs() {
    for case in 0..4000 {
        let program = generate::program(case_rng(DEFAULT_SEED, case), 0);
        let source = generate::module(&[&program]);
        let guards = source.lines().filter_map(|line| {
            let (_, guard) = line.trim_start().strip_prefix("| ")?.split_once(" if ")?;
            guard.strip_suffix(" =>")
        });
        for guard in guards {
            assert!(
                !guard.contains("(p0e "),
                "case {case}: a guard performs: {guard}"
            );
        }
    }
}

/// A call is given nothing that can double at each step: a list twice as long
/// at each of a function's calls of itself took all the memory there was.
#[test]
fn what_a_call_is_given_is_cut_to_a_size() {
    for case in 0..400 {
        let program = generate::program(case_rng(DEFAULT_SEED, case), 0);
        if let Some(argument) = program.grown_argument() {
            panic!("case {case}: a call is given what may grow: {argument}");
        }
    }
}

/// The same seed makes the same program, so a report can be run again.
#[test]
fn a_case_is_the_same_each_time() {
    let text = |case| generate::module(&[&generate::program(case_rng(1, case), 0)]);
    assert_eq!(text(5), text(5));
    assert_ne!(text(5), text(6));
}
