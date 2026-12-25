//! "Still checking": what a declaration that checks for a long time is
//! computing, said while it runs (SW-2009, SW-1537).
//!
//! A host that wants the notes installs a sink once ([`report_to`]);
//! `stitchwort check` prints them to standard error. Then each declaration
//! (a component of mutually recursive ones) is checked with a
//! [`stitchwort_core::budget::ProgressSink`] installed in the budget, which
//! calls back after 250 million evaluation steps and each time the steps
//! double ([`stitchwort_core::budget::PROGRESS_FIRST`]): about 7 seconds,
//! then 14, 28, and so on, until the check finishes or runs out at its limit
//! of 10 billion. Counting steps rather than time, the notes are the same on
//! every run and need no thread or timer. Without a sink nothing is
//! installed, and checking is as it was.
//!
//! The note names the definition the evaluator last entered. Its name is
//! looked up in a copy of the environment's names taken when the
//! declaration's check began, since the sink can't reach the environment
//! while the kernel holds it; a definition made during the check (an inner
//! `match`'s function) isn't in it and isn't named.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::ThreadId;

use stitchwort_core::budget::{Budget, PROGRESS_FIRST, Progress, with_commas};
use stitchwort_core::globals::Def;
use stitchwort_core::term::Name;
use stitchwort_syntax::{Diagnostic, Kind, Limit, RecordedSources, Severity, Span};

static SINK: OnceLock<fn(&str)> = OnceLock::new();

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

/// The error the check of [`current`] met and is trying to get past, by
/// elaborating what failed again in another way. It is the declaration's
/// error unless one of those ways succeeds.
pub fn current_error() -> Option<(RecordedSources, Diagnostic)> {
    current_map().first().and_then(|c| c.retrying.clone())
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
}

static FOUND: Mutex<Found> = Mutex::new(Found {
    errors: Vec::new(),
    lasting: Vec::new(),
    passed: BTreeSet::new(),
    finished: Vec::new(),
});

fn found() -> std::sync::MutexGuard<'static, Found> {
    FOUND.lock().unwrap_or_else(|e| e.into_inner())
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
    let errors: Vec<Diagnostic> = diagnostics
        .into_iter()
        .filter(|d| d.severity == Severity::Error && d.kind != Kind::Resource(Limit::Cancelled))
        .cloned()
        .collect();
    if !errors.is_empty() {
        let sources = stitchwort_syntax::recorded_sources();
        let mut found = found();
        // Running out may depend on what the session did before, so only the
        // check that reports says it.
        let (after, resources) = match IN_REPORT.with_borrow(Clone::clone) {
            InReport::Yes => (Some(Arc::default()), true),
            InReport::OncePassed(after) => (Some(after), false),
            InReport::No => (None, false),
        };
        if let Some(after) = after {
            let lasting = (errors.iter())
                .filter(|d| lasts(d) && (resources || !matches!(d.kind, Kind::Resource(_))));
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
    /// Another check reports, and finds the same if these namespaces, all
    /// that it uses, pass. If one fails, what an error here rests on may
    /// have failed, and the report then says that instead.
    OncePassed(Arc<[String]>),
}

thread_local! {
    /// Of what this thread checks.
    static IN_REPORT: RefCell<InReport> = const { RefCell::new(InReport::Yes) };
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
        .filter(|d| d.severity != Severity::Error)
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

fn set_current(label: Option<String>) {
    let thread = std::thread::current().id();
    let mut current = current_map();
    current.retain(|c| c.thread != thread);
    if let Some(label) = label {
        current.push(Current {
            thread,
            label,
            retrying: None,
        });
    }
}

/// Sends "still checking" notes to `sink`, for the whole program. The first
/// sink installed stays.
pub fn report_to(sink: fn(&str)) {
    let _ = SINK.set(sink);
    // So that a note can say where the error being retried was.
    stitchwort_syntax::record_sources();
}

thread_local! {
    /// The errors whose retries are running on this thread, outermost first:
    /// each one's span, code and message.
    static RETRIES: RefCell<Vec<(Option<Span>, &'static str, String)>> = const { RefCell::new(Vec::new()) };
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

pub(crate) fn retrying(first: &Diagnostic) -> Retrying {
    if SINK.get().is_none() {
        return Retrying(false);
    }
    let span = first.labels.first().map(|l| l.span);
    let outermost = RETRIES.with(|r| {
        r.borrow_mut()
            .push((span, first.code, first.message.clone()));
        r.borrow().len() == 1
    });
    if outermost {
        set_retrying(Some((stitchwort_syntax::recorded_sources(), first.clone())));
    }
    Retrying(true)
}

/// Sets the error the declaration this thread is checking is being retried
/// after.
fn set_retrying(error: Option<(RecordedSources, Diagnostic)>) {
    let thread = std::thread::current().id();
    if let Some(current) = current_map().iter_mut().find(|c| c.thread == thread) {
        current.retrying = error;
    }
}

/// "re-checking after an error at FILE:LINE:COL (CODE: message)" for the
/// outermost retry running, the error that started the re-elaboration, with
/// how many retries are nested inside it.
fn retry_note() -> Option<String> {
    RETRIES.with(|r| {
        let r = r.borrow();
        let (span, code, message) = r.first()?;
        let place = span.and_then(stitchwort_syntax::describe_span).map_or(
            "an unplaced position".to_string(),
            |s| {
                s.split_once("  ")
                    .map_or(s.clone(), |(at, _)| at.to_string())
            },
        );
        let first_line = message.lines().next().unwrap_or("");
        let shown: String = first_line.chars().take(80).collect();
        let more = match r.len() {
            0 | 1 => String::new(),
            2 => ", 1 more retry inside it".to_string(),
            n => format!(", {} more retries inside it", n - 1),
        };
        Some(format!(
            "re-checking after an error at {place} ({code}: {shown}){more}"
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

/// The note for `label`, which has taken more than `steps` of the `limit` it
/// may, last unfolding definition `name`.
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
        "still checking `{label}`: over {} evaluation steps so far{retry}{unfolding} (it stops at {})",
        with_commas(steps),
        with_commas(limit),
    )
}

/// Starts reporting on the check of `label` (one declaration, or a group
/// checked together), whose budget is `limit` steps, first after `after`
/// steps if given. Returns what [`end`] needs to put back: `None` if no
/// sink is installed.
pub(crate) fn begin(
    budget: &Budget,
    defs: &[Def],
    label: impl FnOnce() -> String,
    limit: u64,
    after: Option<u64>,
) -> Option<Option<Progress>> {
    let sink = *SINK.get()?;
    let names = NAMES.with(Rc::clone);
    refresh(&mut names.borrow_mut(), defs);
    let label = label();
    set_current(Some(label.clone()));
    let note = move |steps: u64, entered: Option<usize>| {
        let names = names.borrow();
        let name = entered.and_then(|i| names.get(i)).map(|n| &**n);
        sink(&message(
            &label,
            steps,
            limit,
            name,
            retry_note().as_deref(),
        ));
    };
    Some(budget.set_progress(Some(Rc::new(note)), after.unwrap_or(PROGRESS_FIRST)))
}

/// Stops reporting on the check [`begin`] started, putting back the report
/// on the check it was part of, if any.
pub(crate) fn end(budget: &Budget, previous: Option<Option<Progress>>) {
    set_current(None);
    if let Some(previous) = previous {
        budget.restore_progress(previous);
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
             `countdown` (it stops at 10,000,000,000)"
        );
        assert_eq!(
            message(
                "Main.t",
                250_000_000,
                10_000_000_000,
                None,
                Some("re-checking after an error at a.sw:3:5 (E-MISMATCH: no)")
            ),
            "still checking `Main.t`: over 250,000,000 evaluation steps so far, re-checking \
             after an error at a.sw:3:5 (E-MISMATCH: no) (it stops at 10,000,000,000)"
        );
        assert_eq!(
            message("Main.t", 500_000_000, 10_000_000_000, None, None),
            "still checking `Main.t`: over 500,000,000 evaluation steps so far (it stops \
             at 10,000,000,000)"
        );
    }
}
