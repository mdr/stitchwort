//! Recorded benchmarks (docs/testing.md, "Benchmarks").
//!
//! Each benchmark is measured in two ways:
//!
//! - **Counts**, the regression signal: evaluation steps (the resource
//!   budget's work counter), visits (levels of the recursive passes, like
//!   the elaborator and type checker, which aren't evaluation), heap
//!   allocations, and peak heap in use. They depend only on the program and
//!   the compiler, and a change in them is a change in the compiler. Steps,
//!   visits and machine instructions are the same on every run however busy
//!   the machine is, and the check requires that exactly. Allocations and
//!   peak heap may wobble by up to ten parts in a million between runs (a
//!   container's capacity can depend on allocation addresses), so that much
//!   is allowed between runs; a larger difference is a change. They don't see
//!   everything: a loop that neither evaluates, recurses through a guarded
//!   pass nor allocates costs time without changing them.
//!
//!   The `run-machine-*` benchmarks run the runtime's machine
//!   (`stitchwort-rt`), not the checker: their `steps` and `visits` are 0,
//!   and they record the machine's bytecode instructions instead
//!   (`machine instructions`, `machine_instructions` in the baseline).
//!   The older `run-` benchmarks run the reference evaluator, and their
//!   `steps` are the checker's budget counter.
//! - **Time**, the median of several runs. It's what matters in the end, but
//!   other builds on the same machine make it noisy, so its threshold is
//!   loose and it's never checked automatically.
//!
//! Results are compared with `bench/baseline.toml` ([`baseline`]).

pub mod alloc;
pub mod baseline;
pub mod programs;

use std::time::{Duration, Instant};

use stitchwort_driver::driver::with_stack;

#[global_allocator]
static GLOBAL: alloc::Counting = alloc::Counting;

/// Benchmarks run with this much stack, and the matching resource limits:
/// the command line's.
pub const STACK: usize = 64 * 1024 * 1024;

/// Why this process's counts can't be compared with the baseline, if they
/// can't: `STITCHWORT_SHADOW_MEMO=1` works out every effects-memo answer
/// again without the memo, which makes `check-nested-apps` quadratic (visits
/// ×77) and adds visits elsewhere, so a run with it set reports regressions
/// the compiler doesn't have (SW-7147).
pub fn counts_disturbed() -> Option<String> {
    let set = std::env::var_os("STITCHWORT_SHADOW_MEMO").is_some_and(|v| v == "1");
    set.then(|| {
        "STITCHWORT_SHADOW_MEMO=1 is set: the shadow mode redoes every effects-memo answer, \
         so the counts aren't comparable with the baseline; unset it"
            .to_string()
    })
}

pub struct Benchmark {
    pub name: &'static str,
    pub about: &'static str,
    /// Sets up the inputs, which isn't measured, and returns the work to
    /// measure.
    pub prepare: fn() -> Result<Prepared, String>,
}

/// A benchmark, ready to run.
pub struct Prepared {
    /// For inputs read from files that change as the project grows (like
    /// `examples/`): a fingerprint of them. Counts for other inputs aren't
    /// comparable.
    pub inputs: Option<String>,
    /// The names of the parts the work records counts for ([`Parts`]), in
    /// the order it records them: none for most benchmarks.
    pub parts: Vec<String>,
    /// The work to measure. Returns the steps and visits it took.
    pub run: Run,
}

/// The work a benchmark measures ([`Prepared::run`]).
pub type Run = Box<dyn FnOnce(&mut Parts) -> Result<Work, String>>;

/// What one part of a benchmark (one example file, say) counted: when a
/// benchmark's counts differ between runs, these say where.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartCounts {
    pub steps: u64,
    pub visits: u64,
    pub allocations: u64,
    /// The most heap the part had in use at once, on its thread.
    pub peak_bytes: u64,
}

/// Where a benchmark's work records its parts' counts, in the order of
/// [`Prepared::parts`]. A benchmark with parts measures them on threads of
/// its own, so its totals are the parts' (see [`measure`]). Room for them
/// all is made before measuring starts, so recording them doesn't allocate.
pub struct Parts(Vec<PartCounts>);

impl Parts {
    /// Records the next part.
    pub fn record(&mut self, counts: PartCounts) {
        // Past the room made for them, recording would allocate: drop it.
        if self.0.len() < self.0.capacity() {
            self.0.push(counts);
        }
    }
}

/// What the resource budget counted: see [`Counts`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    pub steps: u64,
    pub visits: u64,
    /// Bytecode instructions the runtime's machine executed
    /// (`stitchwort_rt::machine::instructions_executed`): the `run-machine-*`
    /// benchmarks only, and 0 for the rest. Not the checker's `steps`.
    pub machine_instructions: u64,
}

impl std::ops::Add for Work {
    type Output = Work;
    fn add(self, other: Work) -> Work {
        Work {
            steps: self.steps + other.steps,
            visits: self.visits + other.visits,
            machine_instructions: self.machine_instructions + other.machine_instructions,
        }
    }
}

impl std::ops::Sub for Work {
    type Output = Work;
    fn sub(self, other: Work) -> Work {
        Work {
            steps: self.steps - other.steps,
            visits: self.visits - other.visits,
            machine_instructions: self.machine_instructions - other.machine_instructions,
        }
    }
}

impl Prepared {
    pub fn new(run: impl FnOnce() -> Result<Work, String> + 'static) -> Prepared {
        Prepared {
            inputs: None,
            parts: Vec::new(),
            run: Box::new(move |_| run()),
        }
    }
}

/// The deterministic measures of one run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    /// Evaluation steps (`Budget::total_work`).
    pub steps: u64,
    /// Levels of recursive passes (`Budget::total_visits`).
    pub visits: u64,
    pub allocations: u64,
    pub peak_bytes: u64,
    /// The runtime machine's bytecode instructions ([`Work`]); 0 unless the
    /// benchmark runs the machine.
    pub machine_instructions: u64,
}

impl Counts {
    fn named(&self) -> [(&'static str, u64); 5] {
        [
            ("steps", self.steps),
            ("visits", self.visits),
            ("allocations", self.allocations),
            ("peak bytes", self.peak_bytes),
            ("machine instructions", self.machine_instructions),
        ]
    }
}

impl PartCounts {
    fn named(&self) -> [(&'static str, u64); 4] {
        [
            ("steps", self.steps),
            ("visits", self.visits),
            ("allocations", self.allocations),
            ("peak bytes", self.peak_bytes),
        ]
    }
}

/// Ten parts in a million: how much allocations and peak heap may differ
/// between runs, relative to the first run's value.
const NOISE_PARTS: u64 = 100_000;

/// Whether `then` differs from `first` by no more than [`NOISE_PARTS`].
fn within_noise(first: u64, then: u64) -> bool {
    first.abs_diff(then) <= first / NOISE_PARTS
}

/// Whether two runs' counts are the same signal: steps, visits and machine
/// instructions exactly, allocations and peak heap within [`NOISE_PARTS`].
fn counts_agree(first: &Counts, then: &Counts) -> bool {
    first.steps == then.steps
        && first.visits == then.visits
        && first.machine_instructions == then.machine_instructions
        && within_noise(first.allocations, then.allocations)
        && within_noise(first.peak_bytes, then.peak_bytes)
}

/// The counters that differ between `first` and `then`, with both values.
fn differences(first: &[(&'static str, u64)], then: &[(&'static str, u64)]) -> String {
    first
        .iter()
        .zip(then)
        .filter(|(a, b)| a.1 != b.1)
        .map(|((name, a), (_, b))| format!("{name} {a} then {b}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// One run of one benchmark.
pub struct Measurement {
    pub counts: Counts,
    pub inputs: Option<String>,
    pub time: Duration,
    /// Each part's name and counts ([`Prepared::parts`]).
    pub parts: Vec<(String, PartCounts)>,
}

/// Runs `benchmark` once, on a thread of its own with [`STACK`] bytes of
/// stack.
pub fn measure(benchmark: &Benchmark) -> Result<Measurement, String> {
    with_stack(STACK, || {
        let prepared = (benchmark.prepare)()?;
        let mut parts = Parts(Vec::with_capacity(prepared.parts.len()));
        let before = alloc::start();
        let start = Instant::now();
        let work = (prepared.run)(&mut parts);
        let time = start.elapsed();
        let (mut allocations, mut peak_bytes) = alloc::since(before);
        let work = work?;
        // Parts run on threads of their own: the benchmark's totals are
        // theirs, and its peak the heaviest part's, since the heap in use
        // overall would depend on how the threads interleave.
        if !parts.0.is_empty() {
            allocations = parts.0.iter().map(|p| p.allocations).sum();
            peak_bytes = parts.0.iter().map(|p| p.peak_bytes).max().unwrap_or(0);
        }
        Ok(Measurement {
            counts: Counts {
                steps: work.steps,
                visits: work.visits,
                allocations,
                peak_bytes,
                machine_instructions: work.machine_instructions,
            },
            inputs: prepared.inputs,
            time,
            parts: prepared.parts.into_iter().zip(parts.0).collect(),
        })
    })
}

/// What a benchmark measured over several runs.
#[derive(Clone, Debug, PartialEq)]
pub struct Record {
    /// From the first run.
    pub counts: Counts,
    pub inputs: Option<String>,
    /// The median, in milliseconds, if time was measured.
    pub time_ms: Option<f64>,
}

/// The result of running a benchmark `runs` times.
pub struct Outcome {
    pub record: Record,
    /// If the counts differed between runs beyond what the check allows
    /// ([`counts_agree`]), how: steps, visits and machine instructions must
    /// match exactly; allocations and peak heap may differ by at most ten
    /// parts in a million of run 1's.
    pub variation: Option<String>,
    /// Each part's counts from the first run ([`Prepared::parts`]).
    pub parts: Vec<(String, PartCounts)>,
}

/// Runs `benchmark` `runs` times (at least once), timing it if `timed`.
pub fn run(benchmark: &Benchmark, runs: usize, timed: bool) -> Result<Outcome, String> {
    let first = measure(benchmark)?;
    let mut times = vec![first.time];
    let mut variations = Vec::new();
    for run in 2..=runs.max(1) {
        let m = measure(benchmark)?;
        if !counts_agree(&first.counts, &m.counts) {
            variations.push(variation(&first, &m, run));
        }
        times.push(m.time);
    }
    times.sort();
    let median = times[times.len() / 2];
    Ok(Outcome {
        record: Record {
            counts: first.counts,
            inputs: first.inputs,
            time_ms: timed.then_some(median.as_secs_f64() * 1000.0),
        },
        variation: (!variations.is_empty()).then(|| variations.concat()),
        parts: first.parts,
    })
}

/// How run number `run`, `then`, differed from the first: its counters,
/// then its parts'.
fn variation(first: &Measurement, then: &Measurement, run: usize) -> String {
    let mut out = format!(
        "run {run} differed from run 1: {}\n  \
         (steps, visits and machine instructions must match exactly; allocations and peak \
         bytes may differ by at most ten parts in a million, relative to run 1)\n",
        differences(&first.counts.named(), &then.counts.named())
    );
    for ((name, a), (_, b)) in first.parts.iter().zip(&then.parts) {
        if a != b {
            out += &format!("  {name}: {}\n", differences(&a.named(), &b.named()));
        }
    }
    if first.parts.len() != then.parts.len() {
        out += &format!(
            "  {} parts recorded, then {}\n",
            first.parts.len(),
            then.parts.len()
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn counts(steps: u64, visits: u64, allocations: u64, peak_bytes: u64) -> Counts {
        Counts {
            steps,
            visits,
            allocations,
            peak_bytes,
            machine_instructions: 0,
        }
    }

    #[test]
    fn steps_must_be_exactly_equal() {
        let first = counts(1234, 56, 344_727_290, 310_185_308);
        let then = counts(1235, 56, 344_727_290, 310_185_308);
        assert!(!counts_agree(&first, &then));
    }

    #[test]
    fn a_few_allocations_may_differ() {
        let first = counts(1234, 56, 344_727_290, 310_185_308);
        let then = counts(1234, 56, 344_727_285, 310_185_308);
        assert!(counts_agree(&first, &then));
    }

    #[test]
    fn a_hundredth_of_a_percent_may_not() {
        let first = counts(1234, 56, 344_727_290, 310_185_308);
        // 0.01% more allocations: 34,472, well over the 344 allowed.
        let then = counts(1234, 56, 344_761_763, 310_185_308);
        assert!(!counts_agree(&first, &then));
    }
}
