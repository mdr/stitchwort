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
//! each program there before it runs, for one that never ends.

mod generate;

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::time::{Duration, Instant};

use stitchwort_cli::driver::par_map;

use crate::effect_differential::{
    BUILT, Ran, Rng, STACK, agree, have_cc, inconclusive, run_all, show_runs,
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
const KNOWN: [&str; 2] = [
    // def f (n: Nat): {State (List Nat)} Nat :=
    //   State.modify (v => (v.map (x => x + 1)).reverse)
    //   n
    // def g (xs: List Nat): {State (List Nat)} (List Nat) := xs.map (i =>
    //   State.modify (v => (v.map (x => x + 1)).reverse)
    //   i)
    // `f` is accepted and `g` isn't.
    "the value is a computation that hasn't been run, so it has no",
    // def f (n: Nat) (k: Nat) (p: (Nat, Nat)): Nat := match n with
    //   | 0 => 0
    //   | Succ (Succ m) => 0
    //   | Succ m =>
    //     let z := 0
    //     match k, p with
    //       | 1, (Succ _, _) => 0
    //       | _, _ => f m 0 p
    // The generator's functions call themselves on parts of their first
    // argument alone, so each of them ends.
    "can't show that `p",
];

enum Outcome {
    Agreed,
    /// It ran out of steps or time somewhere.
    Stopped,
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

fn outcome(source: &str) -> Outcome {
    match catch_unwind(AssertUnwindSafe(|| run_all(source))) {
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
fn shrink(mut program: Program, fault: &Fault, mut shown: String) -> (Program, String) {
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
            match outcome(&generate::module(&[&candidate])) {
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
    known: u64,
    failures: Vec<(Fault, String)>,
}

fn batch(seed: u64, cases: &[u64], built: bool) -> Batch {
    BUILT.set(built && have_cc());
    let mut result = Batch::default();
    if cases.len() > 1 {
        let numbered: Vec<Program> = (cases.iter().enumerate())
            .map(|(i, &case)| generate::program(case_rng(seed, case), i))
            .collect();
        let source = generate::module(&numbered.iter().collect::<Vec<_>>());
        dump(format!("batch{}", cases[0]), &source);
        if let Outcome::Agreed = outcome(&source) {
            result.agreed = cases.len() as u64;
            return result;
        }
    }
    for &case in cases {
        let program = generate::program(case_rng(seed, case), 0);
        let source = generate::module(&[&program]);
        dump(case, &source);
        match outcome(&source) {
            Outcome::Agreed => result.agreed += 1,
            Outcome::Stopped => result.stopped.push(case),
            Outcome::Known => result.known += 1,
            Outcome::Wrong(fault, shown) => {
                let (program, shown) = shrink(program, &fault, shown);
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
    let start = Instant::now();
    let batches: Vec<(usize, &[u64])> = cases.chunks(PER_BATCH as usize).enumerate().collect();
    let results = par_map(STACK, &batches, |&(n, cases)| {
        let built = asked.is_some() && (n as u64).is_multiple_of(BUILT_EVERY);
        batch(seed, cases, built)
    });
    let agreed: u64 = results.iter().map(|r| r.agreed).sum();
    let known: u64 = results.iter().map(|r| r.known).sum();
    let stopped: Vec<u64> = results.iter().flat_map(|r| r.stopped.clone()).collect();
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
    let shown: Vec<&str> = failures.iter().map(|(_, report)| report.as_str()).collect();
    assert!(failures.is_empty(), "{}", shown.join("\n\n"));
    if asked.is_none() {
        assert!(stopped.is_empty(), "programs ran out of steps: {stopped:?}");
    }
}

/// The same seed makes the same program, so a report can be run again.
#[test]
fn a_case_is_the_same_each_time() {
    let text = |case| generate::module(&[&generate::program(case_rng(1, case), 0)]);
    assert_eq!(text(5), text(5));
    assert_ne!(text(5), text(6));
}
