//! `STITCHWORT_TRACE_UNIFY`, `STITCHWORT_TRACE_ROWS`,
//! `STITCHWORT_TRACE_MATCH`, `STITCHWORT_TRACE_REWRITE`,
//! `STITCHWORT_TRACE_CASES`, `STITCHWORT_TRACE_MISMATCH`,
//! `STITCHWORT_TRACE_NEAR`, `STITCHWORT_TRACE_DECIDE` and
//! `STITCHWORT_TRACE_ERRORS`: a stderr trace of what the unifier compares,
//! what the effect rows decide, what a proof `match` generalises (the
//! scrutinees, the proofs taken out, the motive and whether it is
//! well-formed) and what each case of a `cases` costs, for finding out why
//! an inference went the way it did, or where its steps went
//! (docs/testing.md, "Debugging inference").
//!
//! Each variable is `1` (or any other flag value) to trace every
//! declaration, or a name to trace only while a declaration whose label
//! contains it is checked (`STITCHWORT_TRACE_UNIFY=Fold.compose`). Each is
//! read once; with it unset every hook is a load of a cached flag, and
//! nothing is formatted.
//!
//! What is printed is read back and written out by [`aside`], outside the
//! steps of the check it is printed in, so that a trace doesn't make a proof
//! run out or change which error it ends with (SW-8889). Nor does what it
//! unfolds stay unfolded, which would make the check's own steps fewer or more
//! ([`stitchwort_core::machine::Machine::leaving_no_unfolding`]).
//!
//! The unifier's trace indents by nesting: a pair's parts, and a comparison
//! nested inside another, are one level deeper than the pair that made them.

use std::cell::Cell;
use std::panic::Location;
use std::sync::OnceLock;

use stitchwort_core::collections::HashSet;
use stitchwort_core::value::{Elim, Head, Shared, Spine};
use stitchwort_core::{Ev, Name, Value, pretty};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::origin::Event;

use crate::check::Ctx;

/// The steps one line of a trace may take to write; more, and what it shows
/// is `…`. Two or three seconds, for the goals of a large proof.
const LINE_STEPS: u64 = 100_000_000;

/// Runs `f`, which reads back or writes out something for a trace, outside
/// the budget of the check it is part of. A search has a limit of its own,
/// often of a million steps: with what the trace shows counted in it, a
/// proof accepted without the trace could fail with it (SW-8581). It leaves
/// no value unfolded that wasn't.
#[cold]
#[inline(never)]
pub(crate) fn aside<T>(g: &Ev, f: impl FnOnce() -> T) -> T {
    let limits = stitchwort_core::Limits {
        work: LINE_STEPS,
        ..stitchwort_core::Limits::default()
    };
    (g.machine).leaving_no_unfolding(|| g.machine.budget.unseen(limits, f))
}

/// [`aside`], for what may search for instances as a message does: the
/// solutions a search makes and takes back leave nothing to be worked out
/// again ([`crate::state::MetaStore::leaving_no_solution`]).
pub(crate) fn text_aside<T>(cx: &Ctx, f: impl FnOnce() -> T) -> T {
    (cx.metas()).leaving_no_solution(|| aside(&cx.g(), f))
}

/// One switch: whether it is on, and the declaration filter, if it has one.
struct Switch {
    on: bool,
    filter: Option<String>,
}

impl Switch {
    fn read(var: &str) -> Switch {
        let value = std::env::var(var).unwrap_or_default();
        match value.as_str() {
            "" | "0" | "false" => Switch {
                on: false,
                filter: None,
            },
            "1" | "true" | "yes" | "all" => Switch {
                on: true,
                filter: None,
            },
            name => Switch {
                on: true,
                filter: Some(name.to_string()),
            },
        }
    }

    /// Whether the switch is on and the declaration being checked passes
    /// its filter.
    fn active(&self) -> bool {
        self.on
            && self.filter.as_ref().is_none_or(|f| {
                stitchwort_core::budget::with_current_declaration(|d| {
                    d.is_some_and(|d| d.contains(f.as_str()))
                })
            })
    }
}

static UNIFY: OnceLock<Switch> = OnceLock::new();
static ROWS: OnceLock<Switch> = OnceLock::new();

fn unify_switch() -> &'static Switch {
    UNIFY.get_or_init(|| Switch::read("STITCHWORT_TRACE_UNIFY"))
}

fn rows_switch() -> &'static Switch {
    ROWS.get_or_init(|| Switch::read("STITCHWORT_TRACE_ROWS"))
}

static MATCH: OnceLock<Switch> = OnceLock::new();

fn match_switch() -> &'static Switch {
    MATCH.get_or_init(|| Switch::read("STITCHWORT_TRACE_MATCH"))
}

static REWRITE: OnceLock<Switch> = OnceLock::new();

fn rewrite_switch() -> &'static Switch {
    REWRITE.get_or_init(|| Switch::read("STITCHWORT_TRACE_REWRITE"))
}

static CASES: OnceLock<Switch> = OnceLock::new();

fn cases_switch() -> &'static Switch {
    CASES.get_or_init(|| Switch::read("STITCHWORT_TRACE_CASES"))
}

static MISMATCH: OnceLock<Switch> = OnceLock::new();

fn mismatch_switch() -> &'static Switch {
    MISMATCH.get_or_init(|| Switch::read("STITCHWORT_TRACE_MISMATCH"))
}

static ERRORS: OnceLock<Switch> = OnceLock::new();

fn errors_switch() -> &'static Switch {
    ERRORS.get_or_init(|| Switch::read("STITCHWORT_TRACE_ERRORS"))
}

#[inline]
fn errors_on() -> bool {
    let s = errors_switch();
    s.on && s.active()
}

/// Has each diagnostic traced from now on as it is made and changed, if
/// `STITCHWORT_TRACE_ERRORS` is set.
pub(crate) fn watch_errors() {
    if errors_switch().on {
        stitchwort_syntax::origin::watch(error_event);
    }
}

#[cold]
fn error_event(d: &Diagnostic, event: Event<'_>, at: &'static Location<'static>) {
    if !errors_on() {
        return;
    }
    let code = d.code;
    match event {
        Event::Made => {
            eprintln!(
                "[errors] {code} made at {}: {}",
                source(at),
                first_line(&d.message)
            );
            eprintln!("[errors]   by {}", callers().join(" < "));
        }
        Event::Label(label) => eprintln!(
            "[errors]   {code} is at {}: {} ({})",
            crate::retries::place(Some(label.span)),
            first_line(&label.message),
            source(at)
        ),
        Event::Note(note) => {
            eprintln!(
                "[errors]   {code} note: {} ({})",
                first_line(note),
                source(at)
            );
        }
        Event::Untold => eprintln!("[errors] not told: {} ({})", described(d), source(at)),
    }
}

/// `e` is dropped by the caller, which goes on, for the reason `why`.
#[inline]
#[track_caller]
pub(crate) fn error_dropped(e: &Diagnostic, why: &str) {
    error_dropped_at(e, why, Location::caller());
}

/// [`error_dropped`], by the code at `at`.
#[inline]
pub(crate) fn error_dropped_at(e: &Diagnostic, why: &str, at: &'static Location<'static>) {
    if errors_on() {
        eprintln!("[errors] dropped, {why}: {} ({})", described(e), source(at));
    }
}

/// `list.retain(kept)`: those that go are told in the trace, with where.
#[track_caller]
pub(crate) fn retain(list: &mut Vec<Diagnostic>, mut kept: impl FnMut(&Diagnostic) -> bool) {
    let at = Location::caller();
    list.retain(|d| {
        let kept = kept(d);
        if !kept {
            error_dropped_at(d, "left out", at);
        }
        kept
    });
}

/// `list.truncate(len)`, for what an attempt noted that is undone, as
/// [`retain`].
#[track_caller]
pub(crate) fn truncate(list: &mut Vec<Diagnostic>, len: usize) {
    for d in list.get(len..).unwrap_or_default() {
        error_dropped(d, "with the attempt that found it");
    }
    list.truncate(len);
}

/// The caller gives back `given` where `instead_of` was found too, or first.
#[inline]
#[track_caller]
pub(crate) fn error_replaced(given: &Diagnostic, instead_of: &Diagnostic) {
    if errors_on() {
        let at = source(Location::caller());
        eprintln!("[errors] given on: {} ({at})", described(given));
        eprintln!("[errors]   instead of: {}", described(instead_of));
    }
}

/// `at` in the compiler's own source.
fn source(at: &Location<'_>) -> String {
    format!("{}:{}", at.file(), at.line())
}

/// The first line of `text`, or as much of it as a line of a trace has room for.
fn first_line(text: &str) -> String {
    let line = text.lines().next().unwrap_or("");
    match line.char_indices().nth(160) {
        Some((end, _)) => format!("{}…", &line[..end]),
        None => line.to_string(),
    }
}

/// `e` in a line: its code, its place in the program and its message. If it
/// isn't to be told itself, where the errors are that are told in its place.
#[cold]
pub(crate) fn described(e: &Diagnostic) -> String {
    let place = crate::retries::place(e.primary_span());
    let told = match e.is_untold() {
        false => String::new(),
        true => {
            let places = (e.beside().iter().filter(|other| !other.is_untold()))
                .map(|other| crate::retries::place(other.primary_span()));
            format!(" (told: {})", places.collect::<Vec<_>>().join(", "))
        }
    };
    format!("{} at {place}{told}: {}", e.code, first_line(&e.message))
}

/// The innermost functions of the compiler that are running, but for those that
/// make diagnostics and traces. One the build put into its caller is missing.
fn callers() -> Vec<String> {
    static MOST: OnceLock<usize> = OnceLock::new();
    let most = *MOST.get_or_init(|| {
        let asked = std::env::var("STITCHWORT_TRACE_CALLERS").ok();
        (asked.and_then(|n| n.trim().parse().ok())).unwrap_or(CALLERS)
    });
    let trace = std::backtrace::Backtrace::force_capture();
    let mut out: Vec<String> = Vec::new();
    for function in stitchwort_syntax::stack::functions(&trace) {
        let own = function.contains("stitchwort_");
        let makes = ["::diagnostic::", "::origin::", "::trace::"];
        if !own || makes.iter().any(|part| function.contains(part)) {
            continue;
        }
        // `<stitchwort_elab::matching::near::Search>::fit::{closure#0}`
        let name = function.replace("stitchwort_elab::", "");
        let name = name.split("::{").next().unwrap_or_default();
        let name = name.split("::<").next().unwrap_or_default().to_string();
        if out.last() != Some(&name) {
            if out.len() == most {
                break;
            }
            out.push(name);
        }
    }
    out
}

/// How many functions [`callers`] names, unless `STITCHWORT_TRACE_CALLERS` is
/// another number.
const CALLERS: usize = 6;

static NEAR: OnceLock<Switch> = OnceLock::new();

fn near_switch() -> &'static Switch {
    NEAR.get_or_init(|| Switch::read("STITCHWORT_TRACE_NEAR"))
}

/// Whether the trace of the search for what a goal has in place of a
/// `match`'s scrutinee (`matching/near.rs`) is on, for the declaration being
/// checked.
#[inline]
pub(crate) fn near_on() -> bool {
    let s = near_switch();
    s.on && s.active()
}

/// A line of that trace, worked out outside the steps of the check
/// ([`text_aside`]).
#[inline]
pub(crate) fn near(cx: &Ctx, line: impl FnOnce() -> String) {
    if near_on() {
        eprintln!("[near] {}", text_aside(cx, line));
    }
}

static DECIDE: OnceLock<Switch> = OnceLock::new();

fn decide_switch() -> &'static Switch {
    DECIDE.get_or_init(|| Switch::read("STITCHWORT_TRACE_DECIDE"))
}

/// Whether the trace of the search for a decision procedure
/// ([`crate::auto::decide`]) is on, for the declaration being checked.
#[inline]
fn decide_on() -> bool {
    let s = decide_switch();
    s.on && s.active()
}

/// The steps from which a procedure that found nothing has a line of its own;
/// the others are counted together ([`Others`]).
const DECIDE_LINE: u64 = 1_000;

/// The same, in milliseconds: numbers are worked out in time, not in steps.
const DECIDE_LINE_MS: u128 = 10;

thread_local! {
    /// How many searches and ways the one traced is inside.
    static DECIDING: Cell<usize> = const { Cell::new(0) };
}

/// The procedures of one search that found nothing at little cost.
#[derive(Default)]
pub(crate) struct Others {
    count: usize,
    steps: u64,
}

/// How a way of deciding ended, for the trace.
pub(crate) trait Ended {
    /// What it ended with, and whether it found something.
    fn ended(&self) -> (String, bool);
}

impl Ended for crate::check::Result<stitchwort_core::Term> {
    fn ended(&self) -> (String, bool) {
        match self {
            Ok(_) => ("found a decision".to_string(), true),
            Err(e) => (described(e), false),
        }
    }
}

impl<T> Ended for crate::check::Result<Option<T>> {
    fn ended(&self) -> (String, bool) {
        match self {
            Ok(Some(_)) => ("found a decision".to_string(), true),
            Ok(None) => ("no".to_string(), false),
            Err(e) => (described(e), false),
        }
    }
}

fn decide_line(line: &str) {
    let indent = "  ".repeat(DECIDING.get());
    eprintln!("[decide] {indent}{line}");
}

/// Runs `f`, one level further in: what it came to, its steps and its time.
fn deciding<'e, T>(cx: &mut Ctx<'e>, f: impl FnOnce(&mut Ctx<'e>) -> T) -> (T, u64, u128) {
    let began = (steps(&cx.g()), std::time::Instant::now());
    DECIDING.set(DECIDING.get() + 1);
    let result = f(cx);
    DECIDING.set(DECIDING.get() - 1);
    let took = steps(&cx.g()).saturating_sub(began.0);
    (result, took, began.1.elapsed().as_millis())
}

fn figures(steps: u64, ms: u128) -> String {
    let steps = stitchwort_core::budget::with_commas(steps);
    format!("({steps} steps, {ms} ms)")
}

/// Runs `f`, which looks for a decision of what `what` shows, or one way of
/// doing that: a line before, those of what it tries, and one with how it
/// ended.
#[inline(always)]
pub(crate) fn decide_way<'e, T: Ended>(
    cx: &mut Ctx<'e>,
    what: impl FnOnce(&Ctx<'e>) -> String,
    f: impl FnOnce(&mut Ctx<'e>) -> T,
) -> T {
    match decide_on() {
        true => decide_way_traced(cx, what, f),
        false => f(cx),
    }
}

#[cold]
#[inline(never)]
fn decide_way_traced<'e, T: Ended>(
    cx: &mut Ctx<'e>,
    what: impl FnOnce(&Ctx<'e>) -> String,
    f: impl FnOnce(&mut Ctx<'e>) -> T,
) -> T {
    decide_line(&text_aside(cx, || what(cx)));
    let (result, steps, ms) = deciding(cx, f);
    decide_line(&format!("=> {} {}", result.ended().0, figures(steps, ms)));
    result
}

/// Runs `f`, which tries the decision procedure `id`: a line with how that
/// ended, or a count in `others`.
#[inline(always)]
pub(crate) fn decide_procedure<'e, T>(
    cx: &mut Ctx<'e>,
    id: stitchwort_core::DefId,
    others: &mut Others,
    f: impl FnOnce(&mut Ctx<'e>) -> crate::check::Result<Option<T>>,
) -> crate::check::Result<Option<T>> {
    match decide_on() {
        true => decide_procedure_traced(cx, id, others, f),
        false => f(cx),
    }
}

#[cold]
#[inline(never)]
fn decide_procedure_traced<'e, T>(
    cx: &mut Ctx<'e>,
    id: stitchwort_core::DefId,
    others: &mut Others,
    f: impl FnOnce(&mut Ctx<'e>) -> crate::check::Result<Option<T>>,
) -> crate::check::Result<Option<T>> {
    let (result, steps, ms) = deciding(cx, f);
    let (ended, found) = result.ended();
    if found || result.is_err() || steps >= DECIDE_LINE || ms >= DECIDE_LINE_MS {
        let g = cx.g();
        let name = g.def(id).name();
        decide_line(&format!("by `{name}`: {ended} {}", figures(steps, ms)));
    } else {
        others.count += 1;
        others.steps += steps;
    }
    result
}

/// Tells how many procedures the search tried that have no line.
#[inline]
pub(crate) fn decide_others(others: &Others) {
    if others.count > 0 {
        let steps = stitchwort_core::budget::with_commas(others.steps);
        decide_line(&format!("{} others: no ({steps} steps)", others.count));
    }
}

/// Runs `f`, which runs a decision found: a line with what it says.
#[inline(always)]
pub(crate) fn decide_verdict<'e>(
    cx: &mut Ctx<'e>,
    f: impl FnOnce(&mut Ctx<'e>) -> crate::check::Result<Option<bool>>,
) -> crate::check::Result<Option<bool>> {
    match decide_on() {
        true => decide_verdict_traced(cx, f),
        false => f(cx),
    }
}

#[cold]
#[inline(never)]
fn decide_verdict_traced<'e>(
    cx: &mut Ctx<'e>,
    f: impl FnOnce(&mut Ctx<'e>) -> crate::check::Result<Option<bool>>,
) -> crate::check::Result<Option<bool>> {
    decide_line("runs the decision");
    let (result, steps, ms) = deciding(cx, f);
    let says = match &result {
        Ok(Some(true)) => "true".to_string(),
        Ok(Some(false)) => "false".to_string(),
        Ok(None) => "stuck".to_string(),
        Err(e) => described(e),
    };
    decide_line(&format!("=> {says} {}", figures(steps, ms)));
    result
}

/// Prints both types of a mismatch as the kernel has them, as
/// `stitchwort dev term --core --full` would: folded, and computed where that
/// is another text.
#[inline]
pub(crate) fn mismatch(cx: &Ctx, expected: &Value, found: &Value) {
    let s = mismatch_switch();
    if s.on && s.active() {
        mismatch_lines(cx, expected, found);
    }
}

#[cold]
#[inline(never)]
#[allow(
    clippy::disallowed_methods,
    reason = "a type past the read-back limit is printed as `…`"
)]
fn mismatch_lines(cx: &Ctx, expected: &Value, found: &Value) {
    use stitchwort_core::value::{quote, quote_folded};
    let g = cx.g();
    let names = cx.shown_names(false);
    for (side, value) in [("expected", expected), ("found", found)] {
        let printed = |term: stitchwort_core::budget::Result<stitchwort_core::Term>| match term {
            Ok(term) => pretty::term_core(&g, &names, &term, true),
            Err(_) => "…".to_string(),
        };
        let folded = text_aside(cx, || printed(quote_folded(&g, cx.level(), value)));
        let computed = text_aside(cx, || printed(quote(&g, cx.level(), value)));
        eprintln!("[mismatch] {side}: {folded}");
        if computed != folded {
            eprintln!("[mismatch]   computed: {computed}");
        }
    }
}

/// Whether any trace is on for some declaration: the elaborator then
/// keeps the name of the declaration it is checking, for the filters.
pub fn wanted() -> bool {
    unify_switch().on
        || rows_switch().on
        || match_switch().on
        || rewrite_switch().on
        || cases_switch().on
        || mismatch_switch().on
        || near_switch().on
        || decide_switch().on
        || errors_switch().on
        || crate::rest_count::counting()
}

/// Whether the `rewrite` trace is on, for the declaration being checked.
#[inline]
pub(crate) fn rewrite_on() -> bool {
    let s = rewrite_switch();
    s.on && s.active()
}

/// A line of the `rewrite` trace.
pub(crate) fn rewrite_line(text: &str) {
    eprintln!("[rewrite] {text}");
}

/// Whether the `cases` trace is on, for the declaration being checked.
#[inline]
pub(crate) fn cases_on() -> bool {
    let s = cases_switch();
    s.on && s.active()
}

/// The `cases` trace's current case: what it was reached by, and the
/// evaluation steps taken since, by phase. A step belongs to the innermost
/// phase running, so the phases add up to the case's steps.
struct Case {
    /// Which case this is, counted over the attempt, 0 before the first.
    number: usize,
    path: String,
    /// The steps the attempt began at, and the case.
    attempt: u64,
    began: u64,
    phase: &'static str,
    /// The phase entered last, whether or not it is still running.
    last: &'static str,
    /// The steps up to which `phases` is counted.
    counted: u64,
    /// Each phase met, with its steps and how often it was entered.
    phases: Vec<(&'static str, u64, u32)>,
    outcome: Option<String>,
    size: Option<(u64, u64)>,
}

/// The phase of a step in none of the named ones.
const NO_PHASE: &str = "elsewhere";

/// The outcome of a case that nothing closed.
const NOT_CLOSED: &str = "not closed";

thread_local! {
    static CASE: std::cell::RefCell<Case> = const {
        std::cell::RefCell::new(Case {
            number: 0,
            path: String::new(),
            attempt: 0,
            began: 0,
            phase: NO_PHASE,
            last: NO_PHASE,
            counted: 0,
            phases: Vec::new(),
            outcome: None,
            size: None,
        })
    };
}

/// The evaluation steps so far. The steps of an attempt with limits of its own
/// (`arithmetic`, a known value's) are here, but not in `cases`' limit.
fn steps(g: &Ev) -> u64 {
    g.machine.budget.steps_so_far()
}

impl Case {
    /// Counts the steps up to `now` for the phase running.
    fn count(&mut self, now: u64) {
        let steps = now.saturating_sub(self.counted);
        self.counted = now;
        if steps == 0 {
            return;
        }
        let i = self.row(self.phase);
        self.phases[i].1 += steps;
    }

    fn row(&mut self, phase: &'static str) -> usize {
        match self.phases.iter().position(|(p, ..)| *p == phase) {
            Some(i) => i,
            None => {
                self.phases.push((phase, 0, 0));
                self.phases.len() - 1
            }
        }
    }

    /// Prints the case, if there is one, and forgets what was counted.
    fn print(&mut self, now: u64) {
        use stitchwort_core::budget::with_commas;
        self.count(now);
        let mut phases = std::mem::take(&mut self.phases);
        let mut outcome = self.outcome.take();
        if outcome.is_none() && self.phase != NO_PHASE {
            outcome = Some(format!("went on as the next case ({})", self.phase));
        }
        let size = self.size.take();
        if self.number == 0 {
            return;
        }
        eprintln!(
            "[cases] case {} ({}): {} steps from {}; {}",
            self.number,
            self.path,
            with_commas(now - self.began),
            with_commas(self.began - self.attempt),
            outcome.as_deref().unwrap_or(NOT_CLOSED),
        );
        if let Some((goal, all)) = size {
            eprintln!(
                "[cases]   goal {} nodes, with the hypotheses {}",
                with_commas(goal),
                with_commas(all)
            );
        }
        phases.sort_by_key(|&(_, steps, _)| std::cmp::Reverse(steps));
        for (phase, steps, times) in phases {
            if steps > 0 {
                eprintln!("[cases]   {:>12}  {phase} ({times})", with_commas(steps));
            }
        }
    }
}

/// Runs `f`, one attempt of a `cases` (`name`), whose cases are traced.
#[inline(always)]
pub(crate) fn cases_attempt<T>(g: &Ev, name: &str, f: impl FnOnce() -> T) -> T {
    if !cases_on() {
        return f();
    }
    cases_attempt_edge(g, Some(name));
    let result = f();
    cases_attempt_edge(g, None);
    result
}

/// How the attempt `name` ended (`outcome`), with the steps it `took` of those
/// it was `allowed`, and why those were fewer than such an attempt has.
#[inline]
pub(crate) fn cases_took(name: &str, (took, allowed): (u64, u64), full: u64, outcome: &str) {
    if cases_on() {
        print_took(name, (took, allowed), full, outcome);
    }
}

#[cold]
#[inline(never)]
fn print_took(name: &str, (took, allowed): (u64, u64), full: u64, outcome: &str) {
    use stitchwort_core::budget::with_commas;
    let fewer = match allowed < full {
        true => format!(
            " (of {}: the declaration's earlier ones took the rest)",
            with_commas(full)
        ),
        false => String::new(),
    };
    eprintln!(
        "[cases] attempt ({name}) {outcome}: {} steps of the {} it had{fewer}",
        with_commas(took),
        with_commas(allowed),
    );
}

/// The attempt `name` failed with `error`; `known` where that was known from
/// before, and it wasn't made again.
#[cold]
#[inline(never)]
pub(crate) fn cases_failed(name: &str, error: &Diagnostic, known: bool) {
    if cases_on() {
        let known = if known { " again, not made again" } else { "" };
        eprintln!(
            "[cases] attempt ({name}) failed{known}: {}",
            described(error)
        );
    }
}

/// The error a `cases` gives, all its attempts having failed, or having run out.
#[cold]
#[inline(never)]
pub(crate) fn cases_gives(error: &Diagnostic) {
    if cases_on() {
        eprintln!("[cases] gives: {}", described(error));
    }
}

/// The start of the attempt `name`, or the end of the last one started.
#[cold]
fn cases_attempt_edge(g: &Ev, name: Option<&str>) {
    let now = steps(g);
    CASE.with_borrow_mut(|case| {
        case.print(now);
        case.number = 0;
        case.phase = NO_PHASE;
        if let Some(name) = name {
            case.attempt = now;
            eprintln!("[cases] attempt ({name})");
        }
    });
}

/// A case begins, reached by the splits `path` (computed only with the trace
/// on, [`text_aside`]). The one before it ends here:
/// an arm's goal is worked out as part of the case that was split.
#[inline]
pub(crate) fn case_begins(cx: &Ctx, path: impl FnOnce() -> Vec<String>) {
    if cases_on() {
        begin_case(cx, path);
    }
}

#[cold]
fn begin_case(cx: &Ctx, path: impl FnOnce() -> Vec<String>) {
    let now = steps(&cx.g());
    CASE.with_borrow_mut(|case| {
        case.print(now);
        case.number += 1;
        case.began = now;
        case.phase = NO_PHASE;
    });
    let path = text_aside(cx, path);
    CASE.with_borrow_mut(|case| {
        case.path = match path.is_empty() {
            true => "before any split".to_string(),
            false => path.join(", "),
        };
    });
}

/// The current case is split on `what`; `inside`: which was found inside a
/// value that a running program tests.
pub(crate) fn case_splits(what: &str, inside: bool) {
    if cases_on() {
        let inside = if inside {
            ", inside what the program tests"
        } else {
            ""
        };
        CASE.with_borrow_mut(|case| case.outcome = Some(format!("split on {what}{inside}")));
    }
}

/// The current case goes on past `call`, which is sealed there.
pub(crate) fn case_goes_past(cx: &Ctx, call: impl FnOnce() -> String) {
    if cases_on() {
        let outcome = format!("went past the sealed {}", text_aside(cx, call));
        CASE.with_borrow_mut(|case| case.outcome = Some(outcome));
    }
}

/// The rewrite past the sealed `call` failed with `error`, which `cases`
/// drops: it goes on without the rewrite (SW-8567).
pub(crate) fn case_stays_before(cx: &Ctx, call: impl FnOnce() -> String, error: &Diagnostic) {
    if cases_on() {
        let call = text_aside(cx, call);
        eprintln!(
            "[cases]   the rewrite past the sealed {call} failed: {}: {}",
            error.code, error.message
        );
        for label in &error.labels {
            eprintln!("[cases]     {}", label.message);
        }
        for note in &error.notes {
            eprintln!("[cases]     {note}");
        }
        CASE.with_borrow_mut(|case| case.outcome = None);
    }
}

/// A case ends, `closed` or not: the current one, by the phase entered last,
/// unless it says already what became of it. One that was split, or went on in
/// a case below it, ends once the last of those has, which said so itself.
#[inline]
pub(crate) fn case_ends(closed: bool) {
    if cases_on() {
        CASE.with_borrow_mut(|case| {
            let by = case.last;
            case.outcome.get_or_insert_with(|| match closed {
                true => format!("closed ({by})"),
                false => NOT_CLOSED.to_string(),
            });
        });
    }
}

/// The nodes of the current case's goal and, with it, its hypotheses.
pub(crate) fn case_size(goal: u64, all: u64) {
    if cases_on() {
        CASE.with_borrow_mut(|case| case.size = Some((goal, all)));
    }
}

/// Runs `f`, whose steps the `cases` trace counts as `phase`, but for those
/// of a phase inside it.
#[inline(always)]
pub(crate) fn case_phase<T>(g: &Ev, phase: &'static str, f: impl FnOnce() -> T) -> T {
    if !cases_on() {
        return f();
    }
    let outer = change_phase(g, phase, true);
    let result = f();
    change_phase(g, outer, false);
    result
}

/// Goes on to `phase`, counted as `entered` or gone back to, and says which
/// one was running.
#[cold]
fn change_phase(g: &Ev, phase: &'static str, entered: bool) -> &'static str {
    let now = steps(g);
    CASE.with_borrow_mut(|case| {
        case.count(now);
        if entered {
            let i = case.row(phase);
            case.phases[i].2 += 1;
            case.last = phase;
        }
        std::mem::replace(&mut case.phase, phase)
    })
}

/// Whether the proof `match` trace is on, for the declaration being
/// checked.
#[inline]
pub(crate) fn match_on() -> bool {
    let s = match_switch();
    s.on && s.active()
}

thread_local! {
    /// Which attempt at binding a `match`'s scrutinees is running, for the
    /// header the next [`match_attempt`] prints.
    static PASS: Cell<&'static str> = const { Cell::new("") };
}

/// Names the attempt about to bind a `match`'s scrutinees (`first`, `hidden
/// equation`, `proofs taken by place`, …). A store, so it is set without
/// checking the switch.
#[inline]
pub(crate) fn match_pass(pass: &'static str) {
    PASS.with(|p| p.set(pass));
}

/// `names` (the variables in scope, outermost first) followed by `under`,
/// the binders a term sits below, for printing it.
fn scope(names: &[Name], under: &[Name]) -> Vec<Name> {
    names.iter().chain(under).cloned().collect()
}

/// `term`, in the context `names` plus `under`.
pub(crate) fn match_term(
    g: &Ev,
    names: &[Name],
    under: &[Name],
    term: &stitchwort_core::Term,
) -> String {
    aside(g, || pretty::term(g, &scope(names, under), term))
}

/// `value`, in the context `names`, as the unifier's trace shows values.
pub(crate) fn match_value(g: &Ev, names: &[Name], value: &Value) -> String {
    match with_outside(names.to_vec(), value) {
        Some(names) => aside(g, || pretty::value(g, &names, value)),
        None => "…".into(),
    }
}

/// A line of the proof `match` trace. Indented under its attempt's header.
pub(crate) fn match_line(text: &str) {
    eprintln!("[match]   {text}");
}

/// The header of an attempt: which pass it is, and what it matches on.
pub(crate) fn match_attempt(scrutinees: &[String]) {
    let pass = PASS.with(Cell::get);
    eprintln!("[match] attempt ({pass}) on {}", scrutinees.join(", "));
}

/// Whether the unifier's trace is on for some declaration: nested
/// comparisons then keep their depth ([`Nested`]).
#[inline]
pub(crate) fn unify_wanted() -> bool {
    unify_switch().on
}

/// Whether the unifier's trace is on, for the declaration being checked.
#[inline]
pub(crate) fn unify_on() -> bool {
    let s = unify_switch();
    s.on && s.active()
}

/// Whether the row trace is on, for the declaration being checked.
#[inline]
pub(crate) fn rows_on() -> bool {
    let s = rows_switch();
    s.on && s.active()
}

thread_local! {
    /// How deeply comparisons are nested, outside the current run's own
    /// work list.
    static NESTING: Cell<usize> = const { Cell::new(0) };
    /// The depth of the pair being compared, for the lines that report
    /// what it solved.
    static HERE: Cell<usize> = const { Cell::new(0) };
}

/// A comparison nested inside another, for as long as this lives: its
/// pairs start one level below the pair that began it.
pub(crate) struct Nested(Option<(usize, usize)>);

impl Nested {
    #[inline]
    pub(crate) fn enter() -> Nested {
        if !unify_switch().on {
            return Nested(None);
        }
        let here = HERE.with(Cell::get);
        let before = NESTING.with(|n| n.replace(here + 1));
        Nested(Some((before, here)))
    }
}

impl Drop for Nested {
    fn drop(&mut self) {
        if let Some((nesting, here)) = self.0 {
            NESTING.with(|n| n.set(nesting));
            HERE.with(|h| h.set(here));
        }
    }
}

/// The depth a run's first pair is at.
pub(crate) fn base_depth() -> usize {
    NESTING.with(Cell::get)
}

/// Sets the depth `solved` lines are printed at.
pub(crate) fn set_here(depth: usize) {
    HERE.with(|h| h.set(depth));
}

fn names(level: usize) -> Vec<Name> {
    (0..level).map(|i| format!("x{i}").into()).collect()
}

/// The most variables outside a comparison's scope that are given names.
/// Some passes take variables a million levels up, to be apart from any.
const MOST_OUTSIDE: usize = 1_000;

/// `names`, the variables in scope, with a name for each variable outside
/// them that `value` holds, which [`pretty::value`] needs: `x7!`, by its
/// level, marked so that it can't be read as one in scope. `None` where they
/// can't be named.
fn with_outside(mut names: Vec<Name>, value: &Value) -> Option<Vec<Name>> {
    let reach = reach(names.len(), value)?;
    if reach > names.len() + MOST_OUTSIDE {
        return None;
    }
    names.extend((names.len()..reach).map(|i| Name::from(format!("x{i}!"))));
    Some(names)
}

/// How many variables have to be in scope to read `value` back: `level`, or
/// more if it holds one outside them. A value can
/// come from a deeper context than the comparison it's printed in: a
/// metavariable's recorded type does, for instance. The printer walks
/// closures' environments, spines and shared parts, so this does too,
/// without forcing or applying anything. `None` if that can't be told.
fn reach(level: usize, value: &Value) -> Option<usize> {
    fn push_spine(spine: &Spine, work: &mut Vec<Value>) {
        for elim in spine.iter() {
            match elim {
                Elim::App(v, _) => work.push(v.clone()),
                Elim::Proj(..) => {}
                Elim::J {
                    motive, base, ends, ..
                } => {
                    work.push((**motive).clone());
                    work.push((**base).clone());
                    if let Some(ends) = ends {
                        work.extend([ends.ty.clone(), ends.x.clone(), ends.y.clone()]);
                    }
                }
            }
        }
    }

    fn push_shared(shared: &Shared, work: &mut Vec<Value>, seen: &mut HashSet<usize>) {
        if seen.insert(std::rc::Rc::as_ptr(shared.rc()) as usize) {
            work.push((**shared.rc()).clone());
        }
    }

    let mut reach = level;
    let mut seen: HashSet<usize> = HashSet::default();
    let mut work = vec![value.clone()];
    while let Some(value) = work.pop() {
        match &value {
            Value::Sort(_) | Value::Nat(_) | Value::Chars(_) | Value::Refl => {}
            Value::Pi(_, _, dom, cod, _) => {
                push_shared(dom, &mut work, &mut seen);
                if seen.insert(cod.env.address()) {
                    work.extend(cod.env.iter().cloned());
                }
            }
            Value::Lam(_, _, body, _) => {
                if seen.insert(body.env.address()) {
                    work.extend(body.env.iter().cloned());
                }
            }
            Value::Data(_, args) => work.extend(args.iter().cloned()),
            Value::Ctor(_, _, fields) => {
                if seen.insert(fields.as_ptr() as usize) {
                    work.extend(fields.iter().cloned());
                }
            }
            Value::NatAdd(_, base) => push_shared(base, &mut work, &mut seen),
            Value::Eq(ty, a, b) => {
                for part in [ty, a, b] {
                    push_shared(part, &mut work, &mut seen);
                }
            }
            Value::Neutral(head, spine) => {
                if let Head::Var(l, _, _) = head
                    && *l >= reach
                    && !stitchwort_core::erase::is_erased(&value)
                {
                    reach = l + 1;
                }
                if let Some(addr) = spine.shared_key()
                    && !seen.insert(addr as usize)
                {
                    continue;
                }
                push_spine(spine, &mut work);
            }
            Value::Call(_, spine, _) => {
                if let Some(addr) = spine.shared_key()
                    && !seen.insert(addr as usize)
                {
                    continue;
                }
                push_spine(spine, &mut work);
            }
            // A resumption's captured values aren't reachable here, and it
            // never reaches the unifier anyway.
            Value::Resumption(_) => return None,
        }
    }
    Some(reach)
}

fn show(g: &Ev, level: usize, v: &Value) -> String {
    // An unsolved unknown shows as itself, `?7`, not as the type the
    // elaborator would search an instance of: a dictionary printed as its
    // type reads as a pair of equal sides and hides that the comparison
    // was about a metavariable (SW-6338).
    if let Value::Neutral(Head::Meta(m), _) = v
        && g.meta_solution(*m).is_none()
    {
        return format!("?{m}");
    }
    match with_outside(names(level), v) {
        Some(names) => aside(g, || pretty::value(g, &names, v)),
        None => "…".into(),
    }
}

fn line(depth: usize, text: &str) {
    eprintln!(
        "[unify] {:indent$}{text}",
        "",
        indent = depth.saturating_sub(1) * 2
    );
}

/// A pair about to be compared, with `level` variables in scope (named
/// `x0`, `x1`, … in order).
pub(crate) fn compare(g: &Ev, depth: usize, level: usize, a: &Value, b: &Value) {
    line(
        depth,
        &format!("{} ≟ {}", show(g, level, a), show(g, level, b)),
    );
}

/// How the pair most recently printed was resolved.
pub(crate) fn resolved(depth: usize, how: &str) {
    line(depth, &format!("=> {how}"));
}

/// A pair put aside, to compare again if something is solved meanwhile.
pub(crate) fn put_aside(g: &Ev, depth: usize, level: usize, a: &Value, b: &Value) {
    line(
        depth,
        &format!(
            "   postponed (stuck on an unknown): {} ≟ {}",
            show(g, level, a),
            show(g, level, b)
        ),
    );
}

/// Metavariable `m` solved with `value`, `level` variables in scope.
pub(crate) fn solved(g: &Ev, level: usize, m: usize, value: &Value) {
    line(
        HERE.with(Cell::get),
        &format!("   solved ?{m} := {}", show(g, level, value)),
    );
}

/// A row decision, with no nesting.
pub(crate) fn row(text: &str) {
    eprintln!("[rows] {text}");
}

/// [`row`] for a decision about two values: prints them with `what`.
pub(crate) fn row_values(g: &Ev, level: usize, what: &str, a: &Value, b: &Value) {
    row(&format!(
        "{what}: {} ≟ {}",
        show(g, level, a),
        show(g, level, b)
    ));
}

/// [`row`] for a decision about one value.
pub(crate) fn row_value(g: &Ev, level: usize, what: &str, v: &Value) {
    row(&format!("{what}: {}", show(g, level, v)));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Elaborator;
    use crate::check::Ctx;
    use stitchwort_core::{Sort, Term};
    use stitchwort_syntax::{SourceMap, Span};

    fn span() -> Span {
        let mut sources = SourceMap::new();
        Span::point(sources.add("test", ""), 0)
    }

    /// An unsolved unknown of interface type prints as the unknown it is,
    /// not as the type instance search would look for (SW-6338).
    #[test]
    fn an_unsolved_dictionary_prints_as_an_unknown() {
        let e = Elaborator::new();
        let cx = Ctx::from_parts(&e, Vec::new(), Vec::new(), Vec::new(), span());
        let meta = cx.fresh_meta();
        let Term::Meta(m) = *meta.spine().0 else {
            panic!("an unknown")
        };
        let made = crate::state::InstanceType {
            ty: Value::Sort(Sort::Type(0)),
            level: 0,
            scope: Vec::new().into(),
        };
        cx.metas().set_meta_instance(m, made);
        let value = cx.eval(&meta).expect("evaluates");
        assert_eq!(show(&e.ev(), 0, &value), format!("?{m}"));
    }

    /// A variable outside the comparison's scope is marked, not all of the
    /// side it is in left out (SW-8077).
    #[test]
    fn a_variable_outside_the_scope_is_marked() {
        let e = Elaborator::new();
        let side = |levels: [usize; 2]| {
            let of = |l| Value::var_unmarked(l).into();
            Value::Eq(of(levels[0]), of(levels[0]), of(levels[1]))
        };
        assert_eq!(show(&e.ev(), 2, &side([0, 1])), "x0 = x1");
        assert_eq!(show(&e.ev(), 2, &side([0, 3])), "x0 = x3!");
        assert_eq!(show(&e.ev(), 2, &side([0, 1_000_000])), "…");
    }
}
