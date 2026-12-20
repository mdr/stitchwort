//! The machine's profiler, for `stitchwort run --profile`
//! (docs/proposals/run-profiler.md): exact calls per definition, and
//! sampled self and total time.
//!
//! - **Rows.** Every code of the [`Image`] belongs to a row, named in
//!   source terms: a global's code by the global (the optimiser's copies,
//!   `Std.Map.insertWith[2]`, by the function they copy), a lambda's by the
//!   definition that makes it with `.λ` after, the entry as `(entry)`.
//! - **Calls** are counted at every frame entry, a tail call included.
//! - **Time** is sampled: a timer thread raises a flag every interval, and
//!   at the next frame entry the machine charges the real time since the
//!   last sample to the stack it has then: to the top frame's row as self
//!   time, and once (however deep the recursion) to every row on the stack
//!   as total time.
//! - **Tail calls.** A tail call replaces its caller's frame, which would
//!   drop the caller from the stack. Each frame depth keeps the rows that
//!   have run in it since its frame was pushed (up to [`CHAIN`]), and a
//!   sample counts them all as on the stack.
//!
//! - **Callers.** Each frame entry also counts the edge from the row that
//!   called it (the row current in the frame below; for a tail call, the
//!   one it replaces), so a report can say who called a hot definition. A
//!   row's calls from itself are left out: recursion is not a caller.
//!   A row remembers [`CALLERS`] distinct callers; calls from any further
//!   ones are counted together as "others".
//! - **First arguments.** Each frame entry from a different function with
//!   at least one runtime argument records the first one in its row: by
//!   pointer for heap values, by value for immediates. A row remembers up
//!   to [`ARG_VALUES`] distinct ones. A function's calls of itself (a
//!   loop, or a tail call replacing its own frame) are left out, so the
//!   report can hint definitions called often from elsewhere on few
//!   distinct arguments to compute the result once.
//!
//! The counters are relaxed atomics in a [`Profile`] shared with the
//! caller, written only by the machine's thread, so a signal handler on
//! another thread can report the profile of an interrupted run.

use std::fmt::Write as _;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering::Relaxed};
use std::time::{Duration, Instant};

use smallvec::SmallVec;
use stitchwort_core::collections::HashMap;

use crate::code::{Image, Instr};
use crate::ir::Program;
use crate::natives::TextNative;
use crate::value::Value;

/// Every `Text` native, in declaration order, so that `op as usize` is its
/// place.
const _: () = assert!(TextNative::TextConcat as usize + 1 == TEXT_NATIVES.len());
const TEXT_NATIVES: [TextNative; 23] = [
    TextNative::TextToList,
    TextNative::TextFromList,
    TextNative::TextAppend,
    TextNative::TextLength,
    TextNative::TextIsEmpty,
    TextNative::DecEqText,
    TextNative::TextCompare,
    TextNative::TextUncons,
    TextNative::TextFold,
    TextNative::TextTrim,
    TextNative::TextTake,
    TextNative::TextDrop,
    TextNative::TextContains,
    TextNative::TextSplit,
    TextNative::TextJoin,
    TextNative::NatToText,
    TextNative::TextToNat,
    TextNative::TextRepeat,
    TextNative::TextGet,
    TextNative::TextGetOr,
    TextNative::TextGetLt,
    TextNative::TextSlice,
    TextNative::TextConcat,
];

/// The most rows a frame depth remembers having run in it, through tail
/// calls; past this the middle of a tail-call chain is lost.
const CHAIN: usize = 8;

/// The distinct callers each row remembers.
const CALLERS: usize = 6;

/// How many rows of a report say who called them, and how many callers
/// each names.
const CALLER_ROWS: usize = 5;
const CALLERS_SHOWN: usize = 3;

/// The distinct first runtime arguments a row remembers; past this it stops
/// counting them. Only rows with at most [`HINT_VALUES`] are reported, so
/// the set stays small.
const ARG_VALUES: usize = 64;

/// Rows called at least this many times from another function on at most
/// [`HINT_VALUES`] distinct first arguments get a "compute once" hint.
const HINT_CALLS: u64 = 1000;
const HINT_VALUES: u64 = 8;

/// When the profiler samples.
#[derive(Clone, Copy, Debug)]
pub enum Sampling {
    /// Every so often, by a timer thread: what `--profile` uses.
    Every(Duration),
    /// At every frame entry, each sample weighing one: deterministic, for
    /// tests of the accounting.
    EachEntry,
}

/// What a run's profile has counted: per row, the calls and the time.
/// Shared between the machine's thread, which writes it, and whoever
/// reports it.
pub struct Profile {
    names: Vec<Box<str>>,
    calls: Vec<AtomicU64>,
    /// Per row, calls from a different function: a function's calls of
    /// itself are left out. The compute-once hint counts these.
    external_calls: Vec<AtomicU64>,
    /// Nanoseconds, or samples with [`Sampling::EachEntry`].
    self_time: Vec<AtomicU64>,
    total_time: Vec<AtomicU64>,
    /// Per row, [`CALLERS`] slots: a caller's row plus one (0 for a free
    /// slot) and the calls from it.
    caller_row: Vec<AtomicU64>,
    caller_calls: Vec<AtomicU64>,
    /// Per row, the calls from callers that didn't fit in its slots.
    other_calls: Vec<AtomicU64>,
    /// Per row, the distinct first arguments seen ([`ARG_VALUES`] + 1 once
    /// more than [`ARG_VALUES`] were seen).
    arg_distinct: Vec<AtomicU64>,
    /// Per row and slot, the kind and value of a distinct first argument
    /// (kind 0 is a free slot).
    arg_kind: Vec<AtomicU8>,
    arg_value: Vec<AtomicU64>,
    samples: AtomicU64,
    sampling: Sampling,
    /// The run's array copies, set once the run ends.
    copies: std::sync::Mutex<Option<CopySummary>>,
    /// What handler removal made, and what the effect runtime still did.
    removal: std::sync::Mutex<Option<RemovalSummary>>,
}

/// Handler removal's twins ([`crate::direct::handlers::stats`]) and, on
/// the machine, the effect runtime's work in the run: the operations that
/// still went through it are the ones no twin answered directly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RemovalSummary {
    pub stats: crate::direct::handlers::Stats,
    pub effect_work: Option<crate::effect::EffectCounts>,
}

/// The array copies a run made ([`crate::prims::ArrayCopies`]) and which
/// definitions made them: name, copies, elements, the one that copied the
/// most elements first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CopySummary {
    pub copies: crate::prims::ArrayCopies,
    pub sites: Vec<(String, u64, u64)>,
}

/// One row of a profile, for tests and reports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub name: String,
    pub calls: u64,
    /// Calls from another function, leaving out a function's calls of
    /// itself: what the compute-once hint counts.
    pub external_calls: u64,
    /// Nanoseconds, or samples with [`Sampling::EachEntry`].
    pub self_time: u64,
    pub total_time: u64,
    /// Distinct first runtime arguments, up to [`ARG_VALUES`], or
    /// [`ARG_VALUES`] + 1 if more were seen; 0 for a row that takes none.
    pub distinct_args: u64,
}

impl Profile {
    /// An empty profile for rows named `names`.
    fn new(names: Vec<Box<str>>, sampling: Sampling) -> Profile {
        let n = names.len();
        let counters = || (0..n).map(|_| AtomicU64::new(0)).collect::<Vec<_>>();
        Profile {
            names,
            calls: counters(),
            external_calls: counters(),
            self_time: counters(),
            total_time: counters(),
            caller_row: (0..n * CALLERS).map(|_| AtomicU64::new(0)).collect(),
            caller_calls: (0..n * CALLERS).map(|_| AtomicU64::new(0)).collect(),
            other_calls: counters(),
            arg_distinct: counters(),
            arg_kind: (0..n * ARG_VALUES).map(|_| AtomicU8::new(0)).collect(),
            arg_value: (0..n * ARG_VALUES).map(|_| AtomicU64::new(0)).collect(),
            samples: AtomicU64::new(0),
            sampling,
            copies: std::sync::Mutex::new(None),
            removal: std::sync::Mutex::new(None),
        }
    }

    /// Counts a call of `row` from `caller`.
    #[inline]
    fn call_from(&self, row: u32, caller: u32) {
        let base = row as usize * CALLERS;
        let want = u64::from(caller) + 1;
        for slot in base..base + CALLERS {
            let held = self.caller_row[slot].load(Relaxed);
            if held == want {
                let n = &self.caller_calls[slot];
                n.store(n.load(Relaxed) + 1, Relaxed);
                return;
            }
            if held == 0 {
                self.caller_row[slot].store(want, Relaxed);
                self.caller_calls[slot].store(1, Relaxed);
                return;
            }
        }
        let other = &self.other_calls[row as usize];
        other.store(other.load(Relaxed) + 1, Relaxed);
    }

    /// Records that `row` was entered with `arg` as its first runtime
    /// argument.
    #[inline]
    fn record_arg(&self, row: usize, arg: &Value) {
        let count = self.arg_distinct[row].load(Relaxed);
        if count > ARG_VALUES as u64 {
            return;
        }
        let (kind, value) = arg_identity(arg);
        let base = row * ARG_VALUES;
        for slot in base..base + ARG_VALUES {
            let held_kind = self.arg_kind[slot].load(Relaxed);
            if held_kind == 0 {
                self.arg_value[slot].store(value, Relaxed);
                self.arg_kind[slot].store(kind, Relaxed);
                self.arg_distinct[row].store(count + 1, Relaxed);
                return;
            }
            if held_kind == kind && self.arg_value[slot].load(Relaxed) == value {
                return;
            }
        }
        self.arg_distinct[row].store(ARG_VALUES as u64 + 1, Relaxed);
    }

    /// The rows with anything counted, most self time first (then most
    /// calls, then by name).
    pub fn rows(&self) -> Vec<Row> {
        let mut rows: Vec<Row> = (0..self.names.len())
            .map(|i| Row {
                name: self.names[i].to_string(),
                calls: self.calls[i].load(Relaxed),
                external_calls: self.external_calls[i].load(Relaxed),
                self_time: self.self_time[i].load(Relaxed),
                total_time: self.total_time[i].load(Relaxed),
                distinct_args: self.arg_distinct[i].load(Relaxed),
            })
            .filter(|row| row.calls > 0 || row.total_time > 0)
            .collect();
        rows.sort_by(|a, b| (b.self_time, b.calls, &a.name).cmp(&(a.self_time, a.calls, &b.name)));
        rows
    }

    /// The callers of row `name`, most calls first, and the calls from
    /// callers the profile no longer tells apart.
    pub fn callers(&self, name: &str) -> (Vec<(String, u64)>, u64) {
        match self.names.iter().position(|n| &**n == name) {
            Some(row) => self.callers_of(row),
            None => (Vec::new(), 0),
        }
    }

    fn callers_of(&self, row: usize) -> (Vec<(String, u64)>, u64) {
        let mut out: Vec<(String, u64)> = (row * CALLERS..(row + 1) * CALLERS)
            .filter_map(|slot| {
                let caller = self.caller_row[slot].load(Relaxed);
                (caller > 0).then(|| {
                    let name = self.names[caller as usize - 1].to_string();
                    (name, self.caller_calls[slot].load(Relaxed))
                })
            })
            .collect();
        out.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        (out, self.other_calls[row].load(Relaxed))
    }

    /// Records the run's array copies, for [`Profile::report`].
    pub fn set_copies(&self, summary: CopySummary) {
        *self.copies.lock().unwrap_or_else(|e| e.into_inner()) = Some(summary);
    }

    /// Records handler removal's summary, for [`Profile::report`].
    pub fn set_removal(&self, summary: RemovalSummary) {
        *self.removal.lock().unwrap_or_else(|e| e.into_inner()) = Some(summary);
    }

    /// The samples taken.
    pub fn samples(&self) -> u64 {
        self.samples.load(Relaxed)
    }

    /// The table `--profile` prints: a heading, then the first `top` rows
    /// (all of them if `top` is 0).
    pub fn report(&self, top: usize) -> String {
        let rows = self.rows();
        let all: u64 = rows.iter().map(|row| row.self_time).sum();
        let mut out = String::new();
        let timed = matches!(self.sampling, Sampling::Every(_));
        match self.sampling {
            Sampling::Every(every) => {
                let _ = writeln!(
                    out,
                    "profile: {} s in the program, {} samples every {} ms",
                    seconds(all),
                    grouped(self.samples()),
                    every.as_secs_f64() * 1000.0
                );
            }
            Sampling::EachEntry => {
                let _ = writeln!(out, "profile: {} samples, one per call", self.samples());
            }
        }
        let unit = if timed { "s" } else { "n" };
        let _ = writeln!(
            out,
            "  self %    self {unit}   total %   total {unit}          calls  definition"
        );
        let shown = if top == 0 { rows.len() } else { top };
        for (at, row) in rows.iter().take(shown).enumerate() {
            let (own, total) = if timed {
                (seconds(row.self_time), seconds(row.total_time))
            } else {
                (row.self_time.to_string(), row.total_time.to_string())
            };
            let _ = writeln!(
                out,
                "{:>7.1}%  {:>8}  {:>7.1}%  {:>8}  {:>13}  {}",
                percent(row.self_time, all),
                own,
                percent(row.total_time, all),
                total,
                grouped(row.calls),
                row.name
            );
            if at < CALLER_ROWS {
                out.push_str(&self.caller_line(&row.name));
            }
        }
        if rows.len() > shown {
            let _ = writeln!(
                out,
                "  ({} more; --profile-top 0 shows them all)",
                rows.len() - shown
            );
        }
        out.push_str(&hint_lines(&rows));
        let copies = self.copies.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(summary) = copies.as_ref() {
            out.push_str(&copy_lines(summary));
        }
        let removal = self.removal.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(summary) = removal.as_ref() {
            out.push_str(&removal_lines(summary));
        }
        out
    }
}

impl Profile {
    /// `called from: A 60%, B 40%` under a row: the callers with the most
    /// calls, as shares of the row's calls that came from another row (a
    /// row's calls from itself are left out); empty for a row nobody else
    /// called.
    fn caller_line(&self, name: &str) -> String {
        let (callers, other) = self.callers(name);
        let calls = callers.iter().map(|c| c.1).sum::<u64>() + other;
        if calls == 0 {
            return String::new();
        }
        let named: u64 = callers.iter().take(CALLERS_SHOWN).map(|c| c.1).sum();
        let mut parts: Vec<String> = callers
            .iter()
            .take(CALLERS_SHOWN)
            .map(|(caller, n)| format!("{caller} {}", share(*n, calls)))
            .collect();
        if calls > named {
            parts.push(format!("others {}", share(calls - named, calls)));
        }
        format!("{:>57}called from: {}\n", "", parts.join(", "))
    }
}

/// A hint line for each of the program's own rows called at least
/// [`HINT_CALLS`] times from another function on at most [`HINT_VALUES`]
/// distinct first arguments, most calls first. Library rows are left out:
/// a user can't compute a standard-library function once.
fn hint_lines(rows: &[Row]) -> String {
    let mut hints: Vec<&Row> = rows
        .iter()
        .filter(|row| {
            !row.name.starts_with("Std.")
                && row.external_calls >= HINT_CALLS
                && row.distinct_args >= 1
                && row.distinct_args <= HINT_VALUES
        })
        .collect();
    hints.sort_by(|a, b| {
        b.external_calls
            .cmp(&a.external_calls)
            .then_with(|| a.name.cmp(&b.name))
    });
    if hints.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    for row in hints {
        let values = if row.distinct_args == 1 {
            "value"
        } else {
            "values"
        };
        let _ = writeln!(
            out,
            "compute once: `{}`: {} calls on {} {values}; compute it once (guide: Keeping a derived value)",
            row.name,
            grouped(row.external_calls),
            row.distinct_args
        );
    }
    out
}

/// A first argument's identity for [`Profile::record_arg`]: its kind and,
/// for heavy values, the heap pointer it holds, otherwise its value.
fn arg_identity(value: &Value) -> (u8, u64) {
    let pointer = |p: *const ()| p as usize as u64;
    match value {
        Value::Erased => (1, 0),
        Value::Nat(n) => (2, *n),
        Value::BigNat(n) => (3, pointer(Rc::as_ptr(n).cast())),
        Value::Int(n) => (4, *n as u64),
        Value::BigInt(n) => (5, pointer(Rc::as_ptr(n).cast())),
        Value::Text(t) => (6, pointer(t.units_address().cast())),
        // -0.0 and 0.0 are the same number; every NaN is the one NaN.
        Value::Float(f) => (7, if *f == 0.0 { 0 } else { f.to_bits() }),
        Value::Tag(t) => (8, u64::from(*t)),
        Value::Data(_, fields) => (9, pointer(Rc::as_ptr(&fields.0).cast())),
        Value::Fun(f) => (10, pointer(Rc::as_ptr(f).cast())),
        Value::Delay(d) => (11, pointer(Rc::as_ptr(d).cast())),
        Value::Array(a) => (12, pointer(Rc::as_ptr(a).cast())),
    }
}

/// How many arrays the run copied because something else held them, and
/// the three definitions that copied the most elements. A run that never
/// copied says so too: then every `set`, `push` and `pop` was in place.
fn copy_lines(summary: &CopySummary) -> String {
    let c = summary.copies;
    if c.count == 0 {
        return "array copies: none\n".to_string();
    }
    let mut out = format!(
        "array copies: {} ({} elements in all, the largest {})\n",
        grouped(c.count),
        grouped(c.elements),
        grouped(c.largest)
    );
    for (name, count, elements) in summary.sites.iter().take(3) {
        let _ = writeln!(
            out,
            "  {name}: {} copies, {} elements",
            grouped(*count),
            grouped(*elements)
        );
    }
    if summary.sites.len() > 3 {
        let _ = writeln!(out, "  ({} more definitions)", summary.sites.len() - 3);
    }
    out
}

/// What handler removal did (docs/proposals/handler-removal.md §4, Q2):
/// the twins and how much of their allowance they spent, the residual folds
/// left in them, the twins the allowance refused, and, on the machine, the
/// operations and binds the effect runtime still did. Nothing if the pass
/// made no twin.
fn removal_lines(summary: &RemovalSummary) -> String {
    let s = summary.stats;
    if s.allowance == 0 {
        return String::new();
    }
    let mut out = format!(
        "handler removal: {} twins ({} nodes, allowance {}), {} residual folds in twins",
        grouped(s.twins as u64),
        grouped(s.size as u64),
        grouped(s.allowance as u64),
        grouped(s.folds as u64)
    );
    if s.refused > 0 {
        let _ = write!(
            out,
            "; {} twins refused: the allowance ran out, so their calls are residual folds",
            grouped(s.refused as u64)
        );
    }
    out.push('\n');
    if let Some(work) = summary.effect_work {
        let _ = writeln!(
            out,
            "  still on the effect runtime: {} operations routed, {} binds",
            grouped(work.routes),
            grouped(work.binds)
        );
    }
    out
}

fn percent(part: u64, all: u64) -> f64 {
    if all == 0 {
        0.0
    } else {
        part as f64 * 100.0 / all as f64
    }
}

/// `part` of `all` as a whole percent, `<1%` for less.
fn share(part: u64, all: u64) -> String {
    let p = percent(part, all);
    if p < 1.0 {
        "<1%".to_string()
    } else {
        format!("{p:.0}%")
    }
}

fn seconds(ns: u64) -> String {
    format!("{:.3}", ns as f64 / 1e9)
}

/// `n` with commas between thousands.
pub fn grouped(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

/// The machine's side of a profile: what it needs at each frame entry.
pub(crate) struct Profiler {
    shared: Arc<Profile>,
    /// The row of the first of [`TEXT_NATIVES`]; the rest follow in order.
    native_base: usize,
    /// Each code's row.
    row_of: Vec<u32>,
    /// Per frame depth, the code running there: what a call's caller is,
    /// to tell a function's calls of itself from calls from elsewhere.
    frame_codes: Vec<u32>,
    /// Per frame depth, the rows that have run in that frame, the current
    /// one last.
    chains: Vec<SmallVec<[u32; 4]>>,
    /// Per row, the last sample that counted it in its total.
    stamp: Vec<u64>,
    /// Raised by the timer thread; `None` samples at every entry.
    due: Option<Arc<AtomicBool>>,
    last: Instant,
}

impl Profiler {
    pub(crate) fn new(program: &Program, image: &Image, sampling: Sampling) -> Profiler {
        let (mut names, row_of) = rows(program, image);
        let native_base = names.len();
        names.extend(
            TEXT_NATIVES
                .iter()
                .map(|op| format!("{op:?} (native)").into()),
        );
        let n = names.len();
        let (sampling, due) = sampling_and_timer(sampling, |run| {
            std::thread::Builder::new()
                .name("profile timer".into())
                .spawn(run)
        });
        let shared = Arc::new(Profile::new(names, sampling));
        Profiler {
            shared,
            native_base,
            row_of,
            frame_codes: Vec::new(),
            chains: Vec::new(),
            stamp: vec![0; n],
            due,
            last: Instant::now(),
        }
    }

    pub(crate) fn profile(&self) -> Arc<Profile> {
        self.shared.clone()
    }

    /// A `Text` native has just been run. It has no frame, so it gets a
    /// row of calls only: its time stays in its caller's self time.
    #[inline(never)]
    pub(crate) fn native(&mut self, op: TextNative) {
        let calls = &self.shared.calls[self.native_base + op as usize];
        calls.store(calls.load(Relaxed) + 1, Relaxed);
    }

    /// A frame for `code` has just been pushed at `depth` (0 for the
    /// bottom frame), or (`tail`) has replaced the frame there, with its
    /// first runtime argument `first_arg` if it takes any.
    #[inline(never)]
    pub(crate) fn entered(
        &mut self,
        code: u32,
        depth: usize,
        tail: bool,
        first_arg: Option<&Value>,
    ) {
        let row = self.row_of[code as usize];
        let calls = &self.shared.calls[row as usize];
        calls.store(calls.load(Relaxed) + 1, Relaxed);
        if self.frame_codes.len() <= depth {
            self.frame_codes.resize(depth + 1, u32::MAX);
        }
        let caller_code = if tail {
            self.frame_codes[depth]
        } else {
            depth
                .checked_sub(1)
                .map_or(u32::MAX, |d| self.frame_codes[d])
        };
        self.frame_codes[depth] = code;
        if caller_code != code {
            let external = &self.shared.external_calls[row as usize];
            external.store(external.load(Relaxed) + 1, Relaxed);
            if let Some(arg) = first_arg {
                self.shared.record_arg(row as usize, arg);
            }
        }
        if self.chains.len() <= depth {
            self.chains.resize_with(depth + 1, SmallVec::new);
        }
        // The caller: the row current in the frame below, or, for a tail
        // call, in the frame it replaces. A row calling itself (a loop, or
        // recursion that isn't a tail call) is not its own caller.
        let caller = if !tail {
            depth.checked_sub(1).and_then(|d| self.chains[d].last())
        } else {
            self.chains[depth].last()
        }
        .filter(|r| **r != row);
        if let Some(&caller) = caller {
            self.shared.call_from(row, caller);
        }
        let chain = &mut self.chains[depth];
        if !tail {
            chain.clear();
            chain.push(row);
        } else if let Some(at) = chain.iter().position(|r| *r == row) {
            // Current again (a loop): last, without growing the chain.
            chain.remove(at);
            chain.push(row);
        } else {
            if chain.len() == CHAIN {
                // The middle goes: the frame's first row stays.
                chain.remove(1);
            }
            chain.push(row);
        }
        let weight = match &self.due {
            None => 1,
            Some(due) => {
                if !due.load(Relaxed) {
                    return;
                }
                due.store(false, Relaxed);
                let now = Instant::now();
                let ns = now.duration_since(self.last).as_nanos();
                self.last = now;
                u64::try_from(ns).unwrap_or(u64::MAX)
            }
        };
        self.sample(depth, weight);
    }

    /// Charges `weight` to the stack of frames `0..=depth`. Each depth's
    /// chain is its current frame's: set when that frame was pushed, and
    /// added to only by tail calls in it.
    fn sample(&mut self, depth: usize, weight: u64) {
        let p = &self.shared;
        let id = p.samples.load(Relaxed) + 1;
        p.samples.store(id, Relaxed);
        let add = |counter: &AtomicU64| counter.store(counter.load(Relaxed) + weight, Relaxed);
        let top = *self.chains[depth].last().expect("the new frame's row");
        add(&p.self_time[top as usize]);
        for chain in &self.chains[..=depth] {
            for &row in chain {
                if self.stamp[row as usize] != id {
                    self.stamp[row as usize] = id;
                    add(&p.total_time[row as usize]);
                }
            }
        }
    }
}

/// The sampling to charge by and the flag that raises it: a timer that
/// can't start falls back to sampling at every entry.
fn sampling_and_timer(
    sampling: Sampling,
    spawn: impl FnOnce(Box<dyn FnOnce() + Send>) -> std::io::Result<std::thread::JoinHandle<()>>,
) -> (Sampling, Option<Arc<AtomicBool>>) {
    match sampling {
        Sampling::EachEntry => (Sampling::EachEntry, None),
        Sampling::Every(every) => match timer(every, spawn) {
            Some(due) => (Sampling::Every(every), Some(due)),
            None => (Sampling::EachEntry, None),
        },
    }
}

/// A flag raised every `every`, by a thread that ends once only it holds
/// the flag; `None` if the thread can't be started.
fn timer(
    every: Duration,
    spawn: impl FnOnce(Box<dyn FnOnce() + Send>) -> std::io::Result<std::thread::JoinHandle<()>>,
) -> Option<Arc<AtomicBool>> {
    let due = Arc::new(AtomicBool::new(false));
    let theirs = due.clone();
    let run: Box<dyn FnOnce() + Send> = Box::new(move || {
        while Arc::strong_count(&theirs) > 1 {
            std::thread::sleep(every);
            theirs.store(true, Relaxed);
        }
    });
    spawn(run).ok().map(|_| due)
}

/// The rows' names and each code's row (see the module's doc).
fn rows(program: &Program, image: &Image) -> (Vec<Box<str>>, Vec<u32>) {
    let codes = image.codes.len();
    // The globals' and the entry's codes: the names lambdas are charged to.
    let mut owner: Vec<Option<Rc<str>>> = vec![None; codes];
    for (g, code) in image.global_code.iter().enumerate() {
        if let Some(code) = code {
            owner[*code as usize] = Some(source_name(&program.globals[g].name).into());
        }
    }
    owner[image.entry_code as usize] = Some("(entry)".into());
    // Which code makes each lambda's closure.
    let mut maker: Vec<Option<u32>> = vec![None; codes];
    for (code, body) in image.codes.iter().enumerate() {
        for instr in &body.instrs {
            if let Instr::Closure { lambda, .. } | Instr::StaticClosure { lambda, .. } = instr {
                let made = image.lambda_code[*lambda as usize] as usize;
                maker[made].get_or_insert(u32::try_from(code).expect("codes fit"));
            }
        }
    }
    let mut code_name = owner.clone();
    for (lambda, &code) in image.lambda_code.iter().enumerate() {
        // Up through the makers (lambdas in lambdas) to a definition.
        let mut at = code;
        let mut hops = 0;
        let made_in = loop {
            match maker[at as usize] {
                Some(up) if hops < codes => {
                    if let Some(name) = &owner[up as usize] {
                        break Some(name.clone());
                    }
                    at = up;
                    hops += 1;
                }
                _ => break None,
            }
        };
        // A lambda is charged to the definition it was written in, which a
        // copy of its maker (an unrolled one, say) may not be; the twin's
        // mark stays.
        let made_in = match (&program.lambdas[lambda].origin, made_in) {
            (Some((_, origin)), made_in) => {
                let mark = crate::direct::handlers::MARK;
                let twin = made_in
                    .as_ref()
                    .is_some_and(|m| crate::direct::handlers::is_twin_name(m));
                let base = source_name(origin);
                let base = base.strip_suffix(mark).unwrap_or(&base);
                Some(Rc::<str>::from(if twin {
                    format!("{base}{mark}")
                } else {
                    base.to_string()
                }))
            }
            (None, made_in) => made_in,
        };
        let name = match made_in {
            Some(owner) => format!("{owner}.λ"),
            None => "(a lambda)".to_string(),
        };
        code_name[code as usize] = Some(name.into());
    }
    let mut index: HashMap<Rc<str>, u32> = HashMap::default();
    let mut names: Vec<Box<str>> = Vec::new();
    let row_of = code_name
        .into_iter()
        .map(|name| {
            let name = name.unwrap_or_else(|| "(unnamed code)".into());
            *index.entry(name.clone()).or_insert_with(|| {
                names.push((*name).into());
                u32::try_from(names.len() - 1).expect("rows fit")
            })
        })
        .collect();
    (names, row_of)
}

/// A global's name as its source has it: without the optimiser's suffix
/// for a copy (`Std.Map.insertWith[2]`, `go[cells]`), and with a `match`
/// the elaborator made a function of (`Std.Map.Tree.get.%match1`) charged
/// to the definition it's in. Also names native code's rows for `run
/// --profile`.
pub fn source_name(name: &str) -> std::borrow::Cow<'_, str> {
    use std::borrow::Cow;
    // A handler twin, or a copy of one (`Std.Parse.many[handled][3]`), keeps
    // its mark, so its rows are apart from the original's
    // (`Std.Parse.many[handled]`); the name before the mark is stripped as
    // any other's.
    let mark = crate::direct::handlers::MARK;
    if let Some(at) = name.find(mark)
        && at > 0
    {
        return Cow::Owned(format!("{}{mark}", source_name(&name[..at])));
    }
    let name = match name.find('[') {
        Some(at) if at > 0 => &name[..at],
        _ => name,
    };
    match name.rfind(".%match") {
        Some(at)
            if at > 0
                && name[at + ".%match".len()..]
                    .chars()
                    .all(|c| c.is_ascii_digit()) =>
        {
            source_name(&name[..at])
        }
        _ => Cow::Borrowed(name),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn copies_are_named_as_what_they_copy() {
        assert_eq!(source_name("Std.Map.insertWith[2]"), "Std.Map.insertWith");
        assert_eq!(source_name("go[cells#1]"), "go");
        assert_eq!(source_name("Day11.step"), "Day11.step");
        assert_eq!(source_name("Std.Map.Tree.get.%match1"), "Std.Map.Tree.get");
        assert_eq!(source_name("f.%match2.%match1[3]"), "f");
        assert_eq!(source_name("Day11.Seat.%decEq"), "Day11.Seat.%decEq");
        // A handler twin keeps its mark; the copy numbers before it go.
        assert_eq!(
            source_name("Std.List.find[12][handled]"),
            "Std.List.find[handled]"
        );
        assert_eq!(
            source_name("Std.List.find[12].λ135[handled]"),
            "Std.List.find[handled]"
        );
        // A copy of a twin is still twin code.
        assert_eq!(
            source_name("Std.Parse.oneOfFrom[_][Nil][handled][7]"),
            "Std.Parse.oneOfFrom[handled]"
        );
        assert_eq!(source_name("pick.λ68[handled][3]"), "pick.λ68[handled]");
    }

    #[test]
    fn the_handler_removal_line_says_what_the_allowance_refused() {
        use crate::direct::handlers::Stats;
        let line = |stats, effect_work| removal_lines(&RemovalSummary { stats, effect_work });
        let made = Stats {
            twins: 29,
            size: 3832,
            allowance: 32768,
            refused: 0,
            folds: 9,
        };
        assert_eq!(
            line(made, None),
            "handler removal: 29 twins (3,832 nodes, allowance 32,768), 9 residual folds in twins\n"
        );
        let refused = Stats { refused: 3, ..made };
        assert!(line(refused, None).contains("; 3 twins refused: the allowance ran out"));
        let work = crate::effect::EffectCounts {
            routes: 1200,
            binds: 2,
            ..Default::default()
        };
        assert!(
            line(made, Some(work))
                .ends_with("  still on the effect runtime: 1,200 operations routed, 2 binds\n")
        );
        // No twin was made: nothing to say.
        assert_eq!(line(Stats::default(), None), "");
    }

    #[test]
    fn numbers_are_grouped_by_thousands() {
        assert_eq!(grouped(0), "0");
        assert_eq!(grouped(999), "999");
        assert_eq!(grouped(1000), "1,000");
        assert_eq!(grouped(21_816_000), "21,816,000");
    }

    #[test]
    fn a_timer_that_cannot_start_samples_at_every_entry() {
        let (sampling, due) = sampling_and_timer(Sampling::Every(Duration::from_secs(1)), |_| {
            Err(std::io::Error::other("no thread"))
        });
        assert!(matches!(sampling, Sampling::EachEntry));
        assert!(due.is_none());
    }

    #[test]
    fn distinct_first_arguments_are_counted_by_value_and_pointer() {
        let profile = Profile::new(vec!["F".into()], Sampling::EachEntry);
        profile.calls[0].store(1, Relaxed);
        for _ in 0..5 {
            profile.record_arg(0, &Value::Nat(1));
        }
        profile.record_arg(0, &Value::Nat(2));
        profile.record_arg(0, &Value::Int(-1));
        let data = Value::data(1, [Value::Nat(1)]);
        profile.record_arg(0, &data);
        profile.record_arg(0, &data.clone());
        profile.record_arg(0, &Value::data(1, [Value::Nat(1)]));
        assert_eq!(profile.rows()[0].distinct_args, 5);

        let saturated = Profile::new(vec!["F".into()], Sampling::EachEntry);
        saturated.calls[0].store(1, Relaxed);
        for n in 0..80 {
            saturated.record_arg(0, &Value::Nat(n));
        }
        assert_eq!(
            saturated.rows()[0].distinct_args,
            ARG_VALUES as u64 + 1,
            "counting stops once the cap is passed"
        );
    }

    #[test]
    fn a_hint_names_rows_called_often_on_few_distinct_first_arguments() {
        let profile = Profile::new(
            vec![
                "Rules.table".into(),
                "Rare.f".into(),
                "Varied.g".into(),
                "NoArgs.h".into(),
                "Std.Map.Tree.buildFuel".into(),
                "Recursive.walk".into(),
            ],
            Sampling::EachEntry,
        );
        profile.calls[0].store(1200, Relaxed);
        profile.external_calls[0].store(1200, Relaxed);
        let arg = Value::data(1, [Value::Nat(7)]);
        for _ in 0..1200 {
            profile.record_arg(0, &arg);
        }
        // Below the call threshold.
        profile.calls[1].store(999, Relaxed);
        profile.external_calls[1].store(999, Relaxed);
        for _ in 0..999 {
            profile.record_arg(1, &Value::Nat(1));
        }
        // Too many distinct first arguments.
        profile.calls[2].store(1200, Relaxed);
        profile.external_calls[2].store(1200, Relaxed);
        for n in 0..1200 {
            profile.record_arg(2, &Value::Nat(n % 9));
        }
        // No runtime argument, so no hint.
        profile.calls[3].store(1200, Relaxed);
        profile.external_calls[3].store(1200, Relaxed);
        // A library function, called often on one value, is left out.
        profile.calls[4].store(1200, Relaxed);
        profile.external_calls[4].store(1200, Relaxed);
        for _ in 0..1200 {
            profile.record_arg(4, &arg);
        }
        // A recursive loop called 1,200 times, but only once from outside.
        profile.calls[5].store(1201, Relaxed);
        profile.external_calls[5].store(1, Relaxed);
        profile.record_arg(5, &arg);

        let report = profile.report(0);
        assert!(
            report.contains(
                "compute once: `Rules.table`: 1,200 calls on 1 value; compute it once (guide: Keeping a derived value)\n"
            ),
            "{report}"
        );
        assert!(!report.contains("compute once: `Rare.f`"), "{report}");
        assert!(!report.contains("compute once: `Varied.g`"), "{report}");
        assert!(!report.contains("compute once: `NoArgs.h`"), "{report}");
        assert!(
            !report.contains("compute once: `Std.Map.Tree.buildFuel`"),
            "{report}"
        );
        assert!(
            !report.contains("compute once: `Recursive.walk`"),
            "{report}"
        );
    }
}
