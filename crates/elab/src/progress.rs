//! "Still checking": what a declaration that checks for a long time is
//! computing, said while it runs (SW-2009, SW-1537).
//!
//! A host that wants the notes installs a sink once ([`report_to`]);
//! `stitchwort check` prints them to standard error. Then each declaration
//! (a component of mutually recursive ones) is checked with a
//! [`stitchwort_core::budget::ProgressSink`] installed in the budget, which
//! calls back after 250 million evaluation steps and each time the steps
//! double ([`stitchwort_core::budget::PROGRESS_FIRST`]): about 7 seconds,
//! then 14, 28, and so on, until the check finishes or runs out. The count is
//! of all the steps taken for the declaration. Its limit of 10 billion is for
//! one way of checking it: some of the ways tried after one failed share what
//! is left of it, others have a limit of their own, and what is tried on the
//! side isn't counted in either, so that a proof accepted without a try isn't
//! refused with it. So the total has no limit of
//! its own, and the note says so (SW-8800). Counting steps rather than time,
//! the notes are the same on every run and need no thread or timer. Without a
//! sink nothing is installed, and checking is as it was.
//!
//! The note names the definition the evaluator last entered. Its name is
//! looked up in a copy of the environment's names taken when the
//! declaration's check began, since the sink can't reach the environment
//! while the kernel holds it; a definition made during the check (an inner
//! `match`'s function) isn't in it and isn't named.
//!
//! A declaration that met an error may be elaborated again in other ways
//! for minutes, because one of them might get past it. A host that also
//! asks for the errors ([`show_held_errors`]) is given such an error whole
//! while that goes on (SW-8376): once it has been known for [`HELD_AFTER`]
//! steps, or with the first note that names it, whichever is sooner. It is
//! the diagnostic the elaborator made when it met the error: nothing is
//! evaluated to show it.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::ThreadId;
use std::time::Duration;

use stitchwort_core::budget::{Budget, Due, Instant, PROGRESS_FIRST, Progress, with_commas};
use stitchwort_core::globals::Def;
use stitchwort_core::term::Name;
use stitchwort_syntax::{Diagnostic, Kind, Limit, RecordedSources, Severity, Span};

use crate::Elaborator;
use crate::module::{FAILED_DEPENDENCY, USES_FAILED};

static SINK: OnceLock<fn(&str)> = OnceLock::new();

/// See [`show_held_errors`].
static SHOW: OnceLock<fn(Held<'_>)> = OnceLock::new();

/// How many evaluation steps an error has been known for, while other ways
/// of elaborating its declaration are tried, when it is shown: a second
/// of evaluation alone, and four or five in a proof, where most of the time
/// goes into elaborating (8 million steps a second in SW-8370's). Short of
/// that the declaration has most often ended, and its report says it: a proof
/// of the guide is accepted after 32 million steps, having met an error early
/// on (`finishedByKeeps` in `workshop-leaving.sw`).
pub const HELD_AFTER: u64 = 40_000_000;

/// What [`show_held_errors`] is told about `declaration` (a component's
/// full names).
pub enum Held<'a> {
    /// It met `error`, and is being tried in other ways.
    Found {
        declaration: &'a str,
        sources: &'a RecordedSources,
        error: &'a Diagnostic,
        /// How long the declaration has been checked for.
        elapsed: Duration,
    },
    /// It was accepted, though these were shown.
    Accepted {
        declaration: &'a str,
        errors: &'a [(RecordedSources, Diagnostic)],
    },
}

/// Gives `show` each error of the program's own that is held back while
/// its declaration is tried in other ways, once for each declaration that
/// meets it, and says so if the declaration is accepted in the end. Needs a
/// sink ([`report_to`]). The first one installed stays. `show` may run while
/// the kernel holds the environment, so it can only print what it is given.
pub fn show_held_errors(show: fn(Held<'_>)) {
    let _ = SHOW.set(show);
}

/// The declaration each thread is checking (a component's full names), for
/// a host that has to say where a check was when it stopped: a signal
/// handler (`stitchwort check`, SW-4032). By thread, so that when several
/// threads check at once (`check --jobs N`) one finishing a declaration
/// doesn't erase another's. A thread has no entry between declarations.
static CURRENT: Mutex<Vec<Current>> = Mutex::new(Vec::new());

struct Current {
    thread: ThreadId,
    label: String,
    /// The first error the declaration met, while what failed with it is
    /// elaborated again another way, with the files of the thread.
    retrying: Option<(RecordedSources, Diagnostic)>,
}

/// A declaration being checked, as [`begin`] set it: when several threads
/// check at once, the one begun longest ago. `None` if none is
/// (or the checks have just finished one, or haven't started one).
pub fn current() -> Option<String> {
    current_map().first().map(|c| c.label.clone())
}

/// [`current`], with the error its check met and is trying to get past, by
/// elaborating what failed again in another way. It is the declaration's
/// error only if none of those ways succeeds, so a host that shows it says
/// so. Only one the program's author
/// can act on: `None` in the library, whose proofs meet such errors and get
/// past them.
pub fn current_error() -> Option<(String, RecordedSources, Diagnostic)> {
    current_map().first().and_then(|c| {
        let (sources, error) = c.retrying.clone()?;
        Some((c.label.clone(), sources, error))
    })
}

/// Whether two errors are one, met twice.
pub fn same_error(a: &Diagnostic, b: &Diagnostic) -> bool {
    met(a) == met(b)
}

fn current_map() -> std::sync::MutexGuard<'static, Vec<Current>> {
    CURRENT
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// What a check has found so far and the host hasn't reported yet, for a
/// host that has to report it because the check is being stopped (SW-8137,
/// SW-8059). A check reports what it found when it ends, and the workers of
/// a parallel one don't report theirs at all (`parallel.rs`).
#[derive(Clone, Default)]
pub struct Found {
    /// The errors of each declaration checked, in the order found, with the
    /// files its thread had then. The same error may be there twice: a
    /// parallel check's worker finds it, and the check after the workers
    /// finds it again.
    pub errors: Vec<(RecordedSources, Vec<Diagnostic>)>,
    /// Those of `errors` that the report at the end has too, whatever else
    /// the check finds: not one that only says something else failed, which
    /// is left out beside that failure.
    /// Each with the namespaces that must have passed first
    /// ([`InReport::OncePassed`]).
    lasting: Vec<(RecordedSources, Diagnostic, Arc<[String]>)>,
    /// The namespaces that passed ([`note_passed`]).
    passed: BTreeSet<String>,
    /// The namespaces checked to their end, by name, with what each has to
    /// report besides errors: warnings, lints and open goals.
    pub finished: Vec<(String, RecordedSources, Vec<Diagnostic>)>,
    /// The syntax errors of the project's namespaces, by name
    /// ([`note_syntax_errors`]).
    pub syntax: Vec<(String, RecordedSources, Vec<Diagnostic>)>,
    /// How many diagnostics of a namespace that uses one of `syntax` are left
    /// out, by its name ([`InReport::Hidden`]).
    pub hidden: BTreeMap<String, usize>,
}

static FOUND: Mutex<Found> = Mutex::new(Found {
    errors: Vec::new(),
    lasting: Vec::new(),
    passed: BTreeSet::new(),
    finished: Vec::new(),
    syntax: Vec::new(),
    hidden: BTreeMap::new(),
});

fn found() -> std::sync::MutexGuard<'static, Found> {
    FOUND.lock().unwrap_or_else(|e| e.into_inner())
}

/// Notes the syntax errors of a project's namespaces, given by name, before
/// any is checked, if the host wants notes ([`report_to`]). They are in the
/// report whatever the check finds. A parallel check notes them twice.
pub fn note_syntax_errors<'n>(
    namespaces: impl IntoIterator<Item = (&'n String, &'n [Diagnostic])>,
) {
    if SINK.get().is_some() {
        let sources = stitchwort_syntax::recorded_sources();
        found().syntax = (namespaces.into_iter())
            .map(|(name, errors)| (name.clone(), sources.clone(), errors.to_vec()))
            .collect();
    }
}

/// Notes that `count` diagnostics of the namespace called `name` are left out
/// ([`InReport::Hidden`]), in place of those counted while it was checked.
pub fn note_hidden(name: &str, count: usize) {
    if SINK.get().is_some() {
        found().hidden.insert(name.to_string(), count);
    }
}

/// Notes the errors among `diagnostics`, found in a declaration or a file
/// that has been checked, if the host wants notes ([`report_to`]). The
/// declaration must be done with: every other way of elaborating it has
/// been tried. `lasts` is whether an error is in the report whatever else
/// the check finds ([`each_lasting_error`]).
pub fn note_errors<'d>(
    diagnostics: impl IntoIterator<Item = &'d Diagnostic>,
    lasts: impl Fn(&Diagnostic) -> bool,
) {
    if SINK.get().is_none() {
        return;
    }
    // A cancelled check says nothing about the program.
    let mut errors: Vec<Diagnostic> = diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error && d.kind != Kind::Resource(Limit::Cancelled))
        .cloned()
        .collect();
    if let InReport::Hidden(name) = IN_REPORT.with_borrow(Clone::clone) {
        errors.retain(|d| d.code != FAILED_DEPENDENCY);
        let own = errors.len();
        errors.retain(|d| d.code == USES_FAILED);
        *(found().hidden.entry(name.to_string())).or_default() += own - errors.len();
    }
    if !errors.is_empty() {
        let sources = stitchwort_syntax::recorded_sources();
        let mut found = found();
        // Running out may depend on what the session did before, so only the
        // check that reports says it.
        let (after, resources) = match IN_REPORT.with_borrow(Clone::clone) {
            InReport::Yes => (Some(Arc::default()), true),
            InReport::OncePassed(after) => (Some(after), false),
            InReport::No | InReport::Hidden(_) => (None, false),
        };
        if let Some(after) = after {
            let lasting =
                (errors.iter()).filter(|d| lasts(d) && (resources || d.ran_out().is_none()));
            (found.lasting).extend(lasting.map(|d| (sources.clone(), d.clone(), after.clone())));
        }
        found.errors.push((sources, errors));
    }
}

/// Whether the report has the errors that the check of a namespace finds
/// ([`each_lasting_error`]).
#[derive(Clone, Default)]
pub enum InReport {
    /// This check is the one that reports, after all the namespace uses.
    #[default]
    Yes,
    No,
    /// The namespace of this name uses one with a syntax error, so what it
    /// finds is mostly a consequence and is counted rather than shown, but
    /// for `E-USES-FAILED`, which leads back to the syntax error.
    Hidden(Arc<str>),
    /// Another check reports, and finds the same if these namespaces, all
    /// that it uses, pass. If one fails, what an error here rests on may
    /// have failed, and the report then says that instead.
    OncePassed(Arc<[String]>),
}

thread_local! {
    /// Of what this thread checks.
    static IN_REPORT: RefCell<InReport> = const { RefCell::new(InReport::Yes) };
}

/// Whether what this thread's check finds is left out ([`InReport::Hidden`]).
fn is_hidden() -> bool {
    IN_REPORT.with_borrow(|report| matches!(report, InReport::Hidden(_)))
}

/// Runs `check`, the check of a namespace.
pub fn reported<T>(in_report: InReport, check: impl FnOnce() -> T) -> T {
    struct Restore(InReport);
    impl Drop for Restore {
        fn drop(&mut self) {
            IN_REPORT.set(std::mem::take(&mut self.0));
        }
    }
    let _restore = Restore(IN_REPORT.replace(in_report));
    check()
}

/// Notes that the namespaces `names` have each been checked whole and have
/// nothing to fix ([`InReport::OncePassed`]).
pub fn note_passed<'n>(names: impl IntoIterator<Item = &'n String>) {
    if SINK.get().is_some() {
        found().passed.extend(names.into_iter().cloned());
    }
}

/// Calls `see` with each error noted and not reported yet that the report
/// at the end will have, for a host that says so while the check goes on.
/// [`found_reported`] waits until it returns, so what it prints is never in
/// the middle of the report. One error may come twice ([`Found::errors`]),
/// and comes again at every call.
pub fn each_lasting_error(mut see: impl FnMut(&RecordedSources, &Diagnostic)) {
    let found = found();
    for (_, sources, errors) in &found.syntax {
        for error in errors {
            see(sources, error);
        }
    }
    for (sources, error, after) in &found.lasting {
        if after.iter().all(|name| found.passed.contains(name)) {
            see(sources, error);
        }
    }
}

/// Notes that the namespace called `name` has been checked to its end, and
/// what it has to report besides its errors ([`note_errors`]), if the host
/// wants notes ([`report_to`]). Once for each name: a parallel check's
/// worker finishes it, and then the check after the workers.
pub fn note_finished(name: &str, diagnostics: &[Diagnostic]) {
    if SINK.get().is_none() || found().finished.iter().any(|(n, ..)| n == name) {
        return;
    }
    let rest = (diagnostics.iter())
        .filter(|d| d.severity != Severity::Error && !is_hidden())
        .cloned()
        .collect();
    let sources = stitchwort_syntax::recorded_sources();
    found().finished.push((name.to_string(), sources, rest));
}

/// What has been noted and not reported.
pub fn found_so_far() -> Found {
    found().clone()
}

/// The host is about to report what it has: nothing is waiting any more.
pub fn found_reported() {
    *found() = Found::default();
}

/// Sets what this thread is checking, and gives what it was.
fn set_current(new: Option<Current>) -> Option<Current> {
    let thread = std::thread::current().id();
    let mut current = current_map();
    let old = (current.iter().position(|c| c.thread == thread)).map(|i| current.remove(i));
    current.extend(new);
    old
}

/// Sends "still checking" notes to `sink`, for the whole program. The first
/// sink installed stays.
pub fn report_to(sink: fn(&str)) {
    let _ = SINK.set(sink);
    // So that a note can say where the error being retried was.
    stitchwort_syntax::record_sources();
}

/// An error, as told from another: its span, code and message.
type Met = (Option<Span>, &'static str, String);

fn met(error: &Diagnostic) -> Met {
    let span = error.labels.first().map(|l| l.span);
    (span, error.code, error.message.clone())
}

thread_local! {
    /// The errors whose retries are running on this thread, outermost first.
    static RETRIES: RefCell<Vec<Met>> = const { RefCell::new(Vec::new()) };

    /// Of the declaration this thread is checking ([`begin`]).
    static SHOWING: RefCell<Showing> = const {
        RefCell::new(Showing { after: HELD_AFTER, began: None, known: None, shown: Vec::new() })
    };
}

/// What [`show_held_errors`] has been told of a declaration, and will be.
struct Showing {
    /// [`HELD_AFTER`], or fewer in a test.
    after: u64,
    /// When the declaration's check began.
    began: Option<Instant>,
    /// The error last retried, if it is one to show, and
    /// [`Budget::steps_so_far`] when it was met. An error met in a `match`
    /// inside others is retried at each of them in turn, so it stays when a
    /// retry ends.
    known: Option<(Met, u64)>,
    shown: Vec<(RecordedSources, Diagnostic)>,
}

/// Shows the error being retried ([`show_held_errors`]), if it is one to
/// show and hasn't been shown.
fn show_retried(declaration: &str) {
    let Some(show) = SHOW.get() else { return };
    let thread = std::thread::current().id();
    let retried = (current_map().iter().find(|c| c.thread == thread))
        .and_then(|current| current.retrying.clone());
    let Some((sources, error)) = retried else {
        return;
    };
    let new = SHOWING.with_borrow_mut(|showing| {
        let this = met(&error);
        let new = showing
            .known
            .as_ref()
            .is_some_and(|(known, _)| *known == this)
            && !showing.shown.iter().any(|(_, shown)| met(shown) == this);
        if new {
            showing.shown.push((sources.clone(), error.clone()));
        }
        new
    });
    if new {
        let began = SHOWING.with_borrow(|showing| showing.began);
        show(Held::Found {
            declaration,
            sources: &sources,
            error: &error,
            elapsed: began.map_or(Duration::ZERO, |began| began.elapsed()),
        });
    }
}

/// Held while `first`'s failure is being re-elaborated (a retry without the
/// partial unfold, or the run-mode pass after a plain one failed), so that a
/// note says the time is going to re-checking after that error rather than
/// to what the retry unfolds (SW-6256: a type error was re-elaborated at
/// every enclosing `match`, and the notes named an unrelated definition).
/// Records the error only if notes are wanted; the position is looked up
/// when a note is printed.
pub(crate) struct Retrying(bool);

impl Drop for Retrying {
    fn drop(&mut self) {
        if self.0 {
            let left = RETRIES.with(|r| {
                r.borrow_mut().pop();
                r.borrow().len()
            });
            if left == 0 {
                set_retrying(None);
            }
        }
    }
}

pub(crate) fn retrying(e: &Elaborator, first: &Diagnostic) -> Retrying {
    if SINK.get().is_none() {
        return Retrying(false);
    }
    let outermost = RETRIES.with(|r| {
        r.borrow_mut().push(met(first));
        r.borrow().len() == 1
    });
    if outermost {
        let to_show = !is_hidden() && e.is_shown_while_held(first);
        set_retrying(to_show.then(|| (stitchwort_syntax::recorded_sources(), first.clone())));
        if SHOW.get().is_some() {
            let budget = &e.kernel.machine.budget;
            budget.progress_at(show_at(budget, first, to_show));
        }
    }
    Retrying(true)
}

/// When `error`, whose retry is starting, is to be shown, in
/// [`Budget::steps_so_far`]; `None` if it isn't one `to_show`, or has been.
fn show_at(budget: &Budget, error: &Diagnostic, to_show: bool) -> Option<u64> {
    SHOWING.with_borrow_mut(|showing| {
        let this = met(error);
        if !to_show {
            showing.known = None;
            return None;
        }
        let since = match &showing.known {
            Some((known, since)) if *known == this => *since,
            _ => budget.steps_so_far(),
        };
        let shown = showing.shown.iter().any(|(_, shown)| met(shown) == this);
        showing.known = Some((this, since));
        (!shown).then(|| since.saturating_add(showing.after))
    })
}

/// Sets the error the declaration this thread is checking is being retried
/// after.
fn set_retrying(error: Option<(RecordedSources, Diagnostic)>) {
    let thread = std::thread::current().id();
    if let Some(current) = current_map().iter_mut().find(|c| c.thread == thread) {
        current.retrying = error;
    }
}

/// "trying other ways after one failed at FILE:LINE:COL" for the outermost
/// retry running, with how many retries are nested inside it. Not the error
/// itself: the declaration may yet be accepted (SW-8582).
fn retry_note() -> Option<String> {
    RETRIES.with(|r| {
        let r = r.borrow();
        let (span, ..) = r.first()?;
        let place = span.and_then(stitchwort_syntax::describe_span).map_or(
            "an unplaced position".to_string(),
            |s| {
                s.split_once("  ")
                    .map_or(s.clone(), |(at, _)| at.to_string())
            },
        );
        let more = match r.len() {
            0 | 1 => String::new(),
            2 => ", 1 more retry inside it".to_string(),
            n => format!(", {} more retries inside it", n - 1),
        };
        Some(format!(
            "trying other ways after one failed at {place}{more}"
        ))
    })
}

thread_local! {
    /// Every definition's name, by index, as of the last [`begin`] on this
    /// thread.
    static NAMES: Rc<RefCell<Vec<Name>>> = Rc::default();
}

/// Brings `names` up to date with `defs`. Definitions are only added, or
/// taken off the end when a failed check is undone, so only the end can
/// differ; a different environment (another session on this thread) shows
/// at the end too, and is copied afresh.
fn refresh(names: &mut Vec<Name>, defs: &[Def]) {
    names.truncate(defs.len());
    if let Some(last) = names.last()
        && **last != **defs[names.len() - 1].name()
    {
        names.clear();
    }
    names.extend(defs[names.len()..].iter().map(|d| d.name().clone()));
}

/// The note for `label`, which has taken more than `steps`, each way of
/// checking it being allowed `limit`, last unfolding definition `name`.
pub fn message(
    label: &str,
    steps: u64,
    limit: u64,
    name: Option<&str>,
    retry: Option<&str>,
) -> String {
    let retry = retry.map_or(String::new(), |r| format!(", {r}"));
    let unfolding = name
        .and_then(crate::module::unfolding)
        .map_or(String::new(), |u| format!(", {u}"));
    format!(
        "still checking `{label}`: over {} evaluation steps so far{retry}{unfolding} \
         (each way of checking it stops at {}, so the total may be more)",
        with_commas(steps),
        with_commas(limit),
    )
}

/// Starts reporting on the check of `label` (one declaration, or a group
/// checked together), each way of which may take `limit` steps, first after
/// `after` steps if given (and then an error held back is shown after no more
/// than that). `theorem` is where it is written, if it is a theorem: a note on its
/// proof also says what is unfolded a step at a time from a large number
/// ([`crate::unrolled_literal`]). Returns what [`end`] needs to put back:
/// `None` if no sink is installed.
pub(crate) fn begin(
    budget: &Budget,
    defs: &[Def],
    label: impl FnOnce() -> String,
    limit: u64,
    after: Option<u64>,
    theorem: Option<Span>,
) -> Option<Before> {
    let countdown = budget.countdown();
    countdown.clear();
    let sink = *SINK.get()?;
    let names = NAMES.with(Rc::clone);
    refresh(&mut names.borrow_mut(), defs);
    let label = label();
    let current = set_current(Some(Current {
        thread: std::thread::current().id(),
        label: label.clone(),
        retrying: None,
    }));
    let showing = SHOWING.replace(Showing {
        after: after.map_or(HELD_AFTER, |after| after.min(HELD_AFTER)),
        began: Some(Instant::now()),
        known: None,
        shown: Vec::new(),
    });
    let declaration = label.clone();
    let note = move |due: Due, entered: Option<usize>| {
        show_retried(&label);
        let Due::Steps(steps) = due else { return };
        let names = names.borrow();
        let name = entered.and_then(|i| names.get(i)).map(|n| &**n);
        let mut text = message(&label, steps, limit, name, retry_note().as_deref());
        let unrolled = theorem.and_then(|at| {
            crate::unrolled_literal::note(&countdown, at, |i| {
                names.get(i).map(|name| name.to_string())
            })
        });
        if let Some(unrolled) = unrolled {
            text.push_str(". ");
            text.push_str(&unrolled);
        }
        sink(&text);
    };
    let progress = budget.set_progress(Some(Rc::new(note)), after.unwrap_or(PROGRESS_FIRST));
    Some(Before {
        declaration,
        progress,
        current,
        showing,
    })
}

/// The report on the check another is part of, while [`begin`]'s is made,
/// and what that one is of.
pub(crate) struct Before {
    declaration: String,
    progress: Option<Progress>,
    current: Option<Current>,
    showing: Showing,
}

/// Stops reporting on the check [`begin`] started, putting back the report
/// on the check it was part of, if any. Gives what was shown of it.
pub(crate) fn end(budget: &Budget, before: Option<Before>) -> Shown {
    let Some(before) = before else {
        return Shown::default();
    };
    set_current(before.current);
    budget.restore_progress(before.progress);
    Shown {
        declaration: before.declaration,
        errors: SHOWING.replace(before.showing).shown,
    }
}

/// The errors shown while a declaration was tried in other ways.
#[derive(Default)]
pub(crate) struct Shown {
    declaration: String,
    errors: Vec<(RecordedSources, Diagnostic)>,
}

impl Shown {
    /// The declaration is done with, and has no error.
    pub(crate) fn accepted(self) {
        if let Some(show) = SHOW.get()
            && !self.errors.is_empty()
        {
            show(Held::Accepted {
                declaration: &self.declaration,
                errors: &self.errors,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_progress_note_names_the_declaration_and_what_it_unfolds() {
        assert_eq!(
            message(
                "Main.t",
                250_000_000,
                10_000_000_000,
                Some("countdown"),
                None
            ),
            "still checking `Main.t`: over 250,000,000 evaluation steps so far, unfolding \
             `countdown` (each way of checking it stops at 10,000,000,000, so the total may \
             be more)"
        );
        assert_eq!(
            message(
                "Main.t",
                250_000_000,
                10_000_000_000,
                None,
                Some("trying other ways after one failed at a.sw:3:5")
            ),
            "still checking `Main.t`: over 250,000,000 evaluation steps so far, trying \
             other ways after one failed at a.sw:3:5 (each way of checking it stops at \
             10,000,000,000, so the total may be more)"
        );
        assert_eq!(
            message("Main.t", 500_000_000, 10_000_000_000, None, None),
            "still checking `Main.t`: over 500,000,000 evaluation steps so far (each way \
             of checking it stops at 10,000,000,000, so the total may be more)"
        );
    }
}
