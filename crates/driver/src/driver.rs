//! Runs source files through the compiler pipeline.

use std::cell::RefCell;
use std::path::PathBuf;
use std::sync::Arc;

use stitchwort_core::collections::HashMap;
use stitchwort_core::hash::ContentHash;
use stitchwort_core::value::{eval, force};
use stitchwort_core::{Ev, Limits, ResourceError, Term, Value};
use stitchwort_elab::project::{FileModeContext, SourceUnit};
use stitchwort_elab::shown::{
    SHOWN_SIDE, SHOWN_SIDE_NODES, ShownParts, cut_to, first_difference_shown, text_lines,
};
use stitchwort_elab::{Elaborator, LibraryIndex, prelude};
use stitchwort_syntax::ast::{Expr, Module};
use stitchwort_syntax::{
    Diagnostic, FileId, Severity, SourceMap, parse_expression_within, parse_module_recovering,
    parse_module_within, parse_result_type_within,
};

/// The parts of `text` that start with `import` at the left margin, each to
/// the next line there that starts something else.
fn import_lines(text: &str) -> String {
    let mut inside = false;
    (text.split_inclusive('\n'))
        .filter(|line| {
            if !line.starts_with([' ', '\t', '\r', '\n', ')']) {
                inside = line.starts_with("import");
            }
            inside
        })
        .collect()
}

/// The code of `W-DOC-LINK`, a warning the library treats specially.
const DOC_LINK: &str = "W-DOC-LINK";

/// Which library files a session knows.
#[derive(Clone, Copy)]
enum Library<'a> {
    /// The standard library, `std/`.
    Standard,
    /// None: the core alone.
    None,
    /// These instead, for tests.
    Files(&'a [(&'a str, &'a str)]),
    /// The standard library, from this index of it rather than the
    /// process's: for tests that an index read from its cache works as the
    /// one built.
    Index(&'a Arc<LibraryIndex>),
}

/// Why [`Session::start_cached`] gave no session.
enum StartError {
    /// What failed to load.
    Report(StartFault),
    /// The core's entry was refused after its replay had begun.
    CoreRefused(String),
}

/// A session that could not start: the standard library's own source has a
/// fault (a name declared twice, a core or library file that doesn't check
/// or parse, files that need each other). Not a program's error, so it is
/// not a panic: the diagnostics are the library author's, with the library
/// files' spans in `sources` (the files are named `std/…`), and the first
/// carries the code (`E-STD-BROKEN`, `E-DUPLICATE`, or `E-INTERNAL` for a
/// malformed library). `Display` renders them as the CLI prints
/// diagnostics.
#[derive(Debug)]
pub struct StartFault {
    pub sources: SourceMap,
    pub diagnostics: Vec<Diagnostic>,
}

impl StartFault {
    /// A fault in the library's `what`, followed by the diagnostics that say
    /// where.
    fn broken(sources: SourceMap, what: &str, diagnostics: Vec<Diagnostic>) -> Self {
        let head = format!("{what}: fix it in the standard library's source");
        let mut all = vec![with_std_source(Diagnostic::error("E-STD-BROKEN", head))];
        all.extend(diagnostics);
        StartFault {
            sources,
            diagnostics: all,
        }
    }

    /// A library that lacks what the compiler needs of it, `missing`: the
    /// binary and the library it read are from different versions, or the
    /// library has been edited.
    fn mismatch(missing: &str) -> Self {
        Self::single(with_std_source(Diagnostic::error(
            "E-STD-BROKEN",
            format!("the standard library doesn't match this `stitchwort`: {missing}"),
        )))
    }

    /// [`StartFault::mismatch`] for declarations that no file of the library
    /// makes, with a `note` of its own. A file that doesn't parse may have
    /// one in the part that was skipped, so its syntax errors are the fault
    /// then: `sources` has the library's files, numbered as `index`'s.
    fn lacking(
        sources: &mut SourceMap,
        index: &LibraryIndex,
        missing: &str,
        note: Option<String>,
    ) -> Self {
        let unparsed: Vec<Diagnostic> = (index.files.iter())
            .flat_map(|file| file.parse_errors.iter().cloned())
            .collect();
        if !unparsed.is_empty() {
            let what = "the standard library doesn't parse";
            return Self::broken(std::mem::take(sources), what, unparsed);
        }
        let mut fault = Self::mismatch(missing);
        fault.diagnostics[0].notes.extend(note);
        fault
    }

    /// A fault with one diagnostic and no source to point at.
    fn single(diagnostic: Diagnostic) -> Self {
        StartFault {
            sources: SourceMap::new(),
            diagnostics: vec![diagnostic],
        }
    }

    /// The fault for the library index's error.
    fn from_index(error: stitchwort_elab::IndexError) -> Self {
        Self::single(error.into_diagnostic())
    }
}

/// `d`, saying where the library was read from.
fn with_std_source(d: Diagnostic) -> Diagnostic {
    match stitchwort_elab::std_mismatch_note() {
        Some(note) => d.with_note(note),
        None => d,
    }
}

impl std::fmt::Display for StartFault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for d in &self.diagnostics {
            f.write_str(&crate::render::render(&self.sources, d, false))?;
        }
        Ok(())
    }
}

impl std::error::Error for StartFault {}

impl StartError {
    /// The fault, from a start that replayed nothing.
    fn report(self) -> StartFault {
        match self {
            StartError::Report(report) => report,
            StartError::CoreRefused(why) => {
                unreachable!("no replay of the core, so none refused: {why}")
            }
        }
    }
}

/// What a session does as it starts, besides loading its prelude.
#[derive(Clone, Copy, Default)]
struct SessionOptions {
    /// Load every library file now instead of on demand.
    eager: bool,
    /// Check the library files' `test`s too.
    library_tests: bool,
    /// Record what code navigation needs, from the core on.
    navigation: bool,
    /// Probe the goal at this byte of the core's joined text while the core
    /// is checked (`goal --at` in a core file).
    probe_core: Option<u32>,
    /// Keep the lints of the core and the library files (`lint --std`,
    /// `Options::library_lints`), from the core on.
    library_lints: bool,
}

/// A fresh elaborator on the heap, tuned by `tune`. Out of line, so that
/// the several KiB it is built from are on the stack only here, not in the
/// frame of each session start that calls it (SW-6781).
#[inline(never)]
fn new_elaborator(tune: impl FnOnce(&mut Elaborator)) -> Box<Elaborator> {
    let mut elab = Box::new(Elaborator::new());
    tune(&mut elab);
    elab
}

/// A compiler session: the prelude plus whatever has been loaded since.
pub struct Session {
    pub sources: SourceMap,
    /// Boxed: an `Elaborator` is several KiB, and a `Session` is made,
    /// returned and moved through the frames that every check of the
    /// playground's WebAssembly runs on top of (SW-6781).
    pub elab: Box<Elaborator>,
    /// Warnings from files loaded without errors. (A file with errors
    /// returns its warnings with them.)
    pub warnings: Vec<Diagnostic>,
    /// The probes of a project's file load the library files that it uses,
    /// not all of them ([`Session::probe_on_demand`]).
    pub probes_on_demand: bool,
}

impl stitchwort_core::budget::HasBudget for Session {
    fn budget(&self) -> &stitchwort_core::budget::Budget {
        &self.elab.kernel.machine.budget
    }

    fn operation_limits(&self) -> Limits {
        self.elab.options.limits
    }
}

impl Default for Session {
    fn default() -> Self {
        Self::new()
    }
}

/// Runs `f` on a new thread with `stack` bytes of stack, for a session whose
/// limits are [`Limits::for_stack`] of the same size.
pub fn with_stack<T: Send>(stack: usize, f: impl FnOnce() -> T + Send) -> T {
    stitchwort_host::with_stack(stack, f)
}

/// Runs `f` on a new thread with `stack` bytes of stack, with a session made
/// there by `make` for that same stack (`Session::for_stack`,
/// `Session::navigable_for_stack` or `Session::eager_for_stack`): the
/// thread and the session's limits come from one number, so they can't
/// disagree. A session told it has more stack than its thread does can't
/// stop with E-RESOURCE before the thread overflows, which aborts the
/// process (docs/testing.md, "Stack").
pub fn with_session<T: Send>(
    stack: usize,
    make: fn(usize) -> Session,
    f: impl FnOnce(&mut Session) -> T + Send,
) -> T {
    with_stack(stack, || {
        let mut session = make(stack);
        // Tests call passes directly, which need an operation for their guards.
        let _operation = session
            .elab
            .kernel
            .machine
            .budget
            .start(session.elab.options.limits);
        f(&mut session)
    })
}

/// How many worker threads the tests' per-file loops use: the machine's
/// parallelism capped at 8 (each session holds tens of MB), or
/// `STITCHWORT_TEST_THREADS` if set.
#[doc(hidden)]
pub fn test_threads() -> usize {
    std::env::var("STITCHWORT_TEST_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|n| *n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get().min(8)))
}

/// Maps `f` over `items` on up to [`test_threads`] threads, each with `stack`
/// bytes of stack, and returns the results in the order of `items`. A panic
/// in `f` is held until every item has run, then the one for the earliest
/// item is re-raised, so failures are reported deterministically.
#[doc(hidden)]
pub fn par_map<T: Sync, R: Send>(stack: usize, items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    par_map_with(stack, items, || (), |(), item| f(item))
}

/// [`par_map`], with a label for each item: an item whose work panics is
/// re-raised with a message starting "`<label> panicked: `" and the panic's
/// own message, so a sweep over hundreds of files says which one led there.
#[doc(hidden)]
pub fn par_map_labelled<T: Sync, R: Send>(
    stack: usize,
    items: &[T],
    label: impl Fn(&T) -> String + Sync,
    f: impl Fn(&T) -> R + Sync,
) -> Vec<R> {
    raise_first(par_map_labelled_caught(stack, items, label, f))
}

/// [`par_map_labelled`], but an item that panics gives `Err` with the
/// message "`<label> panicked: <message>`" instead of ending the sweep, so a
/// test can report every failure at once ([`raise_all`]).
#[doc(hidden)]
pub fn par_map_labelled_caught<T: Sync, R: Send>(
    stack: usize,
    items: &[T],
    label: impl Fn(&T) -> String + Sync,
    f: impl Fn(&T) -> R + Sync,
) -> Vec<Result<R, String>> {
    par_map_with(
        stack,
        items,
        || (),
        |(), item| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(item))).map_err(|payload| {
                format!("{} panicked: {}", label(item), panic_message(&*payload))
            })
        },
    )
}

/// [`par_map_labelled`], each item checked in a session made by `make`
/// for `stack` as if new, but made once per worker thread and rewound to
/// just after it was made before each item ([`Session::rewind_fresh`]):
/// the core is elaborated once a thread, not once an item. A session whose
/// item panicked is dropped ([`par_map_with`]), and the next item gets a
/// new one.
#[doc(hidden)]
pub fn par_map_sessions<T: Sync, R: Send>(
    stack: usize,
    items: &[T],
    label: impl Fn(&T) -> String + Sync,
    make: impl Fn(usize) -> Session + Sync,
    f: impl Fn(&mut Session, &T) -> R + Sync,
) -> Vec<R> {
    raise_first(par_map_sessions_caught(stack, items, label, make, f))
}

/// [`par_map_sessions`], but an item that panics gives `Err` with the
/// message "`<label> panicked: <message>`" instead of ending the sweep
/// ([`par_map_labelled_caught`]). The panicked item's session is dropped.
#[doc(hidden)]
pub fn par_map_sessions_caught<T: Sync, R: Send>(
    stack: usize,
    items: &[T],
    label: impl Fn(&T) -> String + Sync,
    make: impl Fn(usize) -> Session + Sync,
    f: impl Fn(&mut Session, &T) -> R + Sync,
) -> Vec<Result<R, String>> {
    par_map_with(
        stack,
        items,
        || None,
        |kept: &mut Option<(Session, crate::rewind::FreshMark)>, item| {
            let (session, mark) = kept.get_or_insert_with(|| {
                let mut session = make(stack);
                let mark = session.mark_fresh();
                (session, mark)
            });
            session.rewind_fresh(mark);
            let result =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(session, item)));
            result.map_err(|payload| {
                // A panic may leave the session half-updated.
                *kept = None;
                format!("{} panicked: {}", label(item), panic_message(&*payload))
            })
        },
    )
}

/// The values of a `*_caught` sweep, or a panic with the first (earliest
/// item's) message.
fn raise_first<R>(results: Vec<Result<R, String>>) -> Vec<R> {
    results
        .into_iter()
        .map(|r| r.unwrap_or_else(|message| panic!("{message}")))
        .collect()
}

/// Ends a test with every message of a `*_caught` sweep that failed, in item
/// order, so one known failure doesn't hide the ones after it (SW-6102);
/// `what` heads the list.
#[doc(hidden)]
pub fn raise_all<R>(what: &str, results: Vec<Result<R, String>>) -> Vec<R> {
    let (values, failures): (Vec<R>, Vec<String>) =
        results
            .into_iter()
            .fold((vec![], vec![]), |(mut ok, mut bad), r| {
                match r {
                    Ok(v) => ok.push(v),
                    Err(message) => bad.push(message),
                }
                (ok, bad)
            });
    assert!(
        failures.is_empty(),
        "{what}: {} failed:\n\n{}",
        failures.len(),
        failures.join("\n\n---\n\n")
    );
    values
}

/// The text of a panic's payload.
fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_else(|| "(a panic with no message)".to_string())
}

/// [`par_map`], where each worker thread first makes its own state with
/// `init` (once, however many items it takes), and `f` gets it with each
/// item: for a sweep that would otherwise build the same expensive thing,
/// such as an eager session, for every item.
#[doc(hidden)]
pub fn par_map_with<S, T: Sync, R: Send>(
    stack: usize,
    items: &[T],
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, &T) -> R + Sync,
) -> Vec<R> {
    par_map_with_at_most(stack, usize::MAX, items, init, f)
}

/// [`par_map_with`] on at most `max_workers` threads: for a sweep whose
/// `init` costs far more than an item (an eager session loads for seconds,
/// a hash snapshot takes milliseconds), where each extra worker repeats the
/// load and the quick tier's other tests already keep every core busy.
#[doc(hidden)]
pub fn par_map_with_at_most<S, T: Sync, R: Send>(
    stack: usize,
    max_workers: usize,
    items: &[T],
    init: impl Fn() -> S + Sync,
    f: impl Fn(&mut S, &T) -> R + Sync,
) -> Vec<R> {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};
    let next = AtomicUsize::new(0);
    let progress = Progress::new(items.len());
    let results: Mutex<Vec<Option<std::thread::Result<R>>>> =
        Mutex::new((0..items.len()).map(|_| None).collect());
    let workers = test_threads().min(max_workers).min(items.len()).max(1);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            std::thread::Builder::new()
                .stack_size(stack)
                .spawn_scoped(scope, || {
                    let mut state = None;
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some(item) = items.get(i) else { break };
                        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            f(state.get_or_insert_with(&init), item)
                        }));
                        if r.is_err() {
                            // A panic may leave the state half-updated.
                            state = None;
                        }
                        results.lock().unwrap_or_else(|e| e.into_inner())[i] = Some(r);
                        progress.item_done();
                    }
                })
                .expect("can't start a thread");
        }
    });
    results
        .into_inner()
        .unwrap_or_else(|e| e.into_inner())
        .into_iter()
        .map(|r| match r.expect("every item ran") {
            Ok(v) => v,
            Err(panic) => std::panic::resume_unwind(panic),
        })
        .collect()
}

/// A heartbeat for a long sweep, so a watcher can tell a slow test from a hung
/// one: when `STITCHWORT_PROGRESS_DIR` is set (the all tiers' tasks set it),
/// [`item_done`](Progress::item_done) says how many of the items are done at
/// most every 30 s, and once at the end. The line goes to stderr and is
/// appended to a log in that folder named for the test's process
/// (`<test binary>-<pid>.log`), because nextest shows a passing test's stderr
/// only with `--success-output`, and `--no-capture` runs one test at a time.
/// With the variable unset it costs one atomic increment an item.
/// [`par_map_with_at_most`] reports every sweep this way; a test with a loop of
/// its own makes one and calls `item_done` after each item.
#[doc(hidden)]
pub struct Progress {
    total: usize,
    done: std::sync::atomic::AtomicUsize,
    /// Milliseconds since `start` of the last line, or `None` with reporting off.
    last: Option<std::sync::atomic::AtomicU64>,
    start: stitchwort_core::budget::Instant,
}

impl Progress {
    /// Reports every 30 s.
    const EVERY_MS: u64 = 30_000;

    #[doc(hidden)]
    pub fn new(total: usize) -> Progress {
        let on = std::env::var_os("STITCHWORT_PROGRESS_DIR").is_some();
        Progress {
            total,
            done: std::sync::atomic::AtomicUsize::new(0),
            last: on.then(|| std::sync::atomic::AtomicU64::new(0)),
            start: stitchwort_core::budget::Instant::now(),
        }
    }

    /// Counts one finished item, and says so if 30 s have passed since the
    /// last line or it was the last item. Callable from any thread.
    #[doc(hidden)]
    pub fn item_done(&self) {
        use std::sync::atomic::Ordering;
        let done = self.done.fetch_add(1, Ordering::Relaxed) + 1;
        let Some(last) = &self.last else { return };
        let now = self.start.elapsed().as_millis() as u64;
        let before = last.load(Ordering::Relaxed);
        let due = done == self.total
            || (now >= before + Self::EVERY_MS
                && last
                    .compare_exchange(before, now, Ordering::Relaxed, Ordering::Relaxed)
                    .is_ok());
        if due {
            self.say(done, now / 1000);
        }
    }

    fn say(&self, done: usize, seconds: u64) {
        use std::io::Write;
        let exe = std::env::current_exe()
            .ok()
            .and_then(|p| p.file_stem().map(|s| s.to_string_lossy().into_owned()))
            .unwrap_or_default();
        let pid = std::process::id();
        let test = std::env::var("NEXTEST_TEST_NAME").unwrap_or_default();
        let line = format!(
            "progress {exe}-{pid} {test}: {done}/{} items after {seconds} s",
            self.total
        );
        eprintln!("{line}");
        if let Some(dir) = std::env::var_os("STITCHWORT_PROGRESS_DIR") {
            let dir = std::path::Path::new(&dir);
            let _ = std::fs::create_dir_all(dir);
            if let Ok(mut file) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(dir.join(format!("{exe}-{pid}.log")))
            {
                let _ = writeln!(file, "{line}");
            }
        }
    }
}

/// The test tier being run (docs/testing.md, "Tiers"): `STITCHWORT_TIER`
/// is `lane`, `quick`, `broad` or `all`; when it is unset, the nextest
/// profile of the same name (`.config/nextest.toml`) says which tier, and
/// no profile at all means `broad` ([`tier`]). The tier decides how much of
/// a corpus a sweep covers ([`tier_sample`]) and whether an all-only part of
/// a test runs ([`all_tier`]).
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tier {
    Lane,
    Quick,
    Broad,
    All,
}

/// The tier from `STITCHWORT_TIER`; when that is unset, from the nextest
/// profile, which nextest puts in each test's `NEXTEST_PROFILE` and
/// `.config/nextest.toml` names after the tier (`all`, `quick`, `broad`, and
/// `lane-AREA` for a lane): so `cargo nextest run --profile all` runs the
/// all-only tests without the variable having to be set. `default` (and no
/// profile at all) means `broad`. When both are set they must agree: a
/// mismatch panics naming both, so `STITCHWORT_TIER=quick` under the all
/// profile can't quietly run the quick sample. The `default` profile makes no
/// claim, so `task test:one` can still choose its sample with the variable.
/// Panics on an unknown name, so a typo doesn't quietly run the wrong amount.
#[doc(hidden)]
pub fn tier() -> Tier {
    let named = std::env::var("STITCHWORT_TIER").ok();
    let profile = std::env::var("NEXTEST_PROFILE").ok();
    tier_from(named.as_deref(), profile.as_deref())
}

/// [`tier`] from the two names it reads, so that its fallback is testable
/// without changing the process environment that other tests see.
fn tier_from(named: Option<&str>, profile: Option<&str>) -> Tier {
    let named_tier = named.map(|name| match name {
        "" | "broad" => Tier::Broad,
        "lane" => Tier::Lane,
        "quick" => Tier::Quick,
        "all" => Tier::All,
        other => panic!("STITCHWORT_TIER={other}: expected lane, quick, broad or all"),
    });
    // `default` is nextest's own profile: `task test:one` runs under it and
    // lets `STITCHWORT_TIER` choose the sample, so it makes no claim to check
    // the variable against.
    let profile_tier = match profile {
        None | Some("") | Some("default") => None,
        Some("broad") => Some(Tier::Broad),
        Some("quick") => Some(Tier::Quick),
        // `all-heavy` is the all tier's whole-corpus tests, run apart
        // (`.config/nextest.toml`).
        Some("all" | "all-heavy") => Some(Tier::All),
        Some(name) if name == "lane" || name.starts_with("lane-") => Some(Tier::Lane),
        Some(other) => {
            panic!(
                "NEXTEST_PROFILE={other}: expected default, lane-AREA, quick, broad, all or all-heavy"
            )
        }
    };
    if let (Some(named_tier), Some(profile_tier)) = (named_tier, profile_tier)
        && named_tier != profile_tier
    {
        panic!(
            "STITCHWORT_TIER={} says {} but NEXTEST_PROFILE={} says {}: set the tier to match the profile or leave STITCHWORT_TIER unset",
            named.unwrap_or(""),
            tier_name(named_tier),
            profile.unwrap_or(""),
            tier_name(profile_tier)
        );
    }
    named_tier.or(profile_tier).unwrap_or(Tier::Broad)
}

/// `tier`'s name, for a message about a mismatch.
fn tier_name(tier: Tier) -> &'static str {
    match tier {
        Tier::Lane => "lane",
        Tier::Quick => "quick",
        Tier::Broad => "broad",
        Tier::All => "all",
    }
}

/// Whether the all tier is on, for a test or part of one that runs only
/// there; when it is off, says what was skipped.
#[doc(hidden)]
pub fn all_tier(test: &str) -> bool {
    let on = tier() == Tier::All;
    if !on {
        eprintln!("skipped {test}: all tier only (`task test:all`)");
    }
    on
}

/// A corpus sweep's share of `items` in this tier, chosen by each item's
/// name: every item in the all tier, about one in `broad_stride` in `broad`,
/// and about one in `4 * broad_stride` in `quick` and `lane`. A stride of 1
/// means the whole corpus in `broad`.
///
/// An item is chosen when `(stable_hash(key(item)) + seed) % stride == 0`
/// (the seed is 0 here, so the sample is fixed), so adding, removing or
/// renaming another item never changes whether this one is chosen. Over
/// `stride` consecutive seeds every item is chosen exactly once by its hash.
/// A non-empty list always gives a non-empty sample: if no item is chosen,
/// the one whose `(stable_hash(key(item)) + seed) % stride` is smallest
/// (ties by key) is taken instead.
#[doc(hidden)]
pub fn tier_sample_by<T>(items: Vec<T>, broad_stride: usize, key: impl Fn(&T) -> &str) -> Vec<T> {
    tier_sample_by_at(items, broad_stride, 0, tier(), key)
}

/// FNV-1a, 64-bit, written out so that a sample is the same across runs,
/// platforms and Rust versions (`std`'s `DefaultHasher` promises none of
/// that).
fn stable_hash(key: &str) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in key.bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

/// [`tier_sample_by`]'s stride in `tier`.
fn tier_stride(broad_stride: usize, tier: Tier) -> usize {
    match tier {
        Tier::All => 1,
        Tier::Broad => broad_stride.max(1),
        Tier::Quick | Tier::Lane => 4 * broad_stride.max(1),
    }
}

/// [`tier_sample_by`] with the seed and tier given, rather than read from
/// the environment: for its test. Each item is chosen when
/// `(stable_hash(key(item)) + seed) % stride == 0`; over `stride` consecutive
/// seeds every item is chosen exactly once. When no item is chosen, the one
/// with the smallest residue (ties by key) stands in, so a non-empty list's
/// sample is non-empty.
fn tier_sample_by_at<T>(
    items: Vec<T>,
    broad_stride: usize,
    seed: u64,
    tier: Tier,
    key: impl Fn(&T) -> &str,
) -> Vec<T> {
    let stride = tier_stride(broad_stride, tier);
    let len = items.len();
    if stride <= 1 {
        return items;
    }
    let stride = stride as u64;
    let mut take = vec![false; len];
    let mut chosen = false;
    // The item with the smallest residue, for the fallback: its index and
    // its key, kept as the item is still owned.
    let mut fallback: Option<(u64, usize)> = None;
    for (index, item) in items.iter().enumerate() {
        let residue = stable_hash(key(item)).wrapping_add(seed) % stride;
        if residue == 0 {
            take[index] = true;
            chosen = true;
        }
        let before = match fallback {
            None => true,
            Some((best_residue, best_index)) => {
                residue < best_residue
                    || (residue == best_residue && key(item) < key(&items[best_index]))
            }
        };
        if before {
            fallback = Some((residue, index));
        }
    }
    if !chosen && len > 0 {
        take[fallback.expect("a non-empty list has a fallback").1] = true;
    }
    items
        .into_iter()
        .zip(take)
        .filter_map(|(item, take)| take.then_some(item))
        .collect()
}

/// [`tier_sample_by`] of `items` starting at today's seed: the seed is the
/// environment variable `seed_var` if set, otherwise the day (days since
/// 1970, UTC). The seed moves by one each day, so every item is covered
/// exactly once in `stride` consecutive days' runs, although each run takes
/// only a share. A list shorter than the stride still takes one item a day
/// ([`tier_sample_by_at`]'s fallback), so every day's sample is non-empty
/// (nothing when there are no items). Every run on one day takes the same
/// sample, so the rolling check's runs agree. Prints the seed (set the
/// variable to repeat a sample). The all tier takes every item.
#[doc(hidden)]
pub fn daily_tier_sample_by<T>(
    items: Vec<T>,
    broad_stride: usize,
    seed_var: &str,
    key: impl Fn(&T) -> &str,
) -> Vec<T> {
    let seed = daily_seed(seed_var);
    daily_tier_sample_by_at(items, broad_stride, seed, tier(), key)
}

/// A number that moves by one each day: the environment variable `seed_var`
/// if set, otherwise the day (days since 1970, UTC). Prints it.
#[doc(hidden)]
pub fn daily_seed(seed_var: &str) -> u64 {
    let seed = std::env::var(seed_var)
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or_else(|| {
            let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
            now.map_or(0, |d| d.as_secs() / 86_400)
        });
    eprintln!("{seed_var}={seed} (set it to take the same sample again)");
    seed
}

/// [`daily_tier_sample_by`] with the seed and tier given, rather than read
/// from the environment: for its test. Each item is chosen when
/// `(stable_hash(key(item)) + seed) % stride == 0`, and a non-empty list's
/// sample is never empty ([`tier_sample_by_at`]'s fallback).
#[doc(hidden)]
pub fn daily_tier_sample_by_at<T>(
    items: Vec<T>,
    broad_stride: usize,
    seed: u64,
    tier: Tier,
    key: impl Fn(&T) -> &str,
) -> Vec<T> {
    tier_sample_by_at(items, broad_stride, seed, tier, key)
}

/// A corpus sweep's share of `items` in this tier, a fixed sample (every
/// n-th item, from the first, in the order given): every item in the all
/// tier, every `broad_stride`-th in `broad`, and every
/// `4 * broad_stride`-th in `quick` and `lane`. A stride of 1 means the
/// whole corpus in `broad`. This takes an item with no stable name; a list
/// of files or names should use [`tier_sample_by`].
#[doc(hidden)]
pub fn tier_sample<T>(items: Vec<T>, broad_stride: usize) -> Vec<T> {
    tier_sample_at(items, broad_stride, tier())
}

/// [`tier_sample`] with `tier` given, rather than read from the environment.
fn tier_sample_at<T>(items: Vec<T>, broad_stride: usize, tier: Tier) -> Vec<T> {
    items
        .into_iter()
        .step_by(tier_stride(broad_stride, tier))
        .collect()
}

/// Where an eager session gets the standard library's files.
#[derive(Clone, Copy)]
enum StdCache {
    /// Checked from source.
    Source,
    /// Replayed from the test cache under `target/` where it has them, and
    /// checked (and cached) where not.
    Test,
}

/// How long the test std cache keeps entries of other builds: a few
/// minutes, because every edit-and-test cycle is a new build, and an entry
/// is a few hundred KB.
const TEST_STD_CACHE_GRACE: std::time::Duration = std::time::Duration::from_secs(10 * 60);

/// The test std cache's folder for sessions with the stack limit `stack`:
/// `test-std-cache/{stack}` in the cargo target folder the running test
/// binary is in (`target/release/deps/x` gives `target/`), or in the
/// temporary folder if that is not found. The stack is part of the cache's
/// key, and a unit's entries for other keys are evicted when it is
/// written, so each stack has a folder of its own. The library is checked
/// for one of them, and the others get its entries under their own keys
/// ([`Session::fill_test_std_cache_ahead`]).
#[doc(hidden)]
pub fn test_std_cache_dir(stack: usize) -> std::path::PathBuf {
    let target = std::env::current_exe().ok().and_then(|exe| {
        exe.ancestors()
            .find(|a| a.file_name().is_some_and(|n| n == "target"))
            .map(std::path::Path::to_path_buf)
    });
    target
        .unwrap_or_else(std::env::temp_dir)
        .join("test-std-cache")
        .join(stack.to_string())
}

/// What a filled test std cache's marker holds: the build's fingerprint (the
/// Rust sources) and the library's text. A change to a library file alone
/// leaves the fingerprint as it was but makes the entries of every file
/// after it miss, so a marker of the fingerprint alone called the cache full
/// and let every process check those files from source at once (about
/// 1.3 GB each, SW-3000).
fn cache_stamp() -> &'static str {
    static STAMP: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    STAMP.get_or_init(|| {
        let mut hasher = blake3::Hasher::new();
        hasher.update(stitchwort_elab::prelude().as_bytes());
        for (path, text) in stitchwort_elab::library_files() {
            hasher.update(path.as_bytes());
            hasher.update(text.as_bytes());
        }
        format!("{FINGERPRINT}-{}", &hasher.finalize().to_hex()[..16])
    })
}

/// Lets one process at a time load the library into an empty test std cache.
///
/// After a compiler change every test process finds the cache empty and would
/// check the whole library itself, all at once (a sweep's eight workers
/// included): ten times the work, on the cores that the other tests need.
/// The first process takes an advisory lock beside the cache directory and
/// fills it, with several workers ([`Session::fill_test_std_cache_ahead`]);
/// the others wait for it, then replay what it wrote. A marker beside
/// the cache, holding the build's fingerprint, tells later processes (and
/// the holder's own next sessions) that the cache is full, so replays don't
/// queue for the lock.
#[doc(hidden)]
pub struct TestCacheTurn {
    file: Option<std::fs::File>,
    marker: std::path::PathBuf,
}

impl TestCacheTurn {
    /// Whether the cache is marked as full, which waits for nobody.
    pub(crate) fn is_full(cache_dir: &std::path::Path) -> bool {
        Self::marks_full(&cache_dir.with_extension("done"))
    }

    fn marks_full(marker: &std::path::Path) -> bool {
        std::fs::read_to_string(marker).is_ok_and(|text| text == cache_stamp())
    }

    pub fn take(cache_dir: &std::path::Path) -> Self {
        let marker = cache_dir.with_extension("done");
        let none = |marker| TestCacheTurn { file: None, marker };
        let full = Self::marks_full;
        if full(&marker) {
            return none(marker);
        }
        let lock = cache_dir.with_extension("lock");
        let file = lock
            .parent()
            .and_then(|parent| std::fs::create_dir_all(parent).ok())
            .and_then(|()| {
                std::fs::OpenOptions::new()
                    .create(true)
                    .write(true)
                    .truncate(false)
                    .open(&lock)
                    .ok()
            });
        let Some(file) = file else {
            return none(marker);
        };
        if file.lock().is_err() {
            return none(marker);
        }
        if full(&marker) {
            let _ = file.unlock();
            return none(marker);
        }
        TestCacheTurn {
            file: Some(file),
            marker,
        }
    }

    /// Whether this process is the one to fill the cache (the others waited
    /// for it, or found it full).
    pub fn is_filling(&self) -> bool {
        self.file.is_some()
    }

    /// The library loaded through the cache: it is full.
    pub fn finish(&self) {
        if self.file.is_some() {
            let _ = std::fs::write(&self.marker, cache_stamp());
        }
    }
}

impl Drop for TestCacheTurn {
    fn drop(&mut self) {
        if let Some(file) = &self.file {
            let _ = file.unlock();
        }
    }
}

/// How a session of [`fill_library_cache`] reads the library, which its
/// entries are keyed by.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub enum LibraryReader {
    /// As the language server does ([`Session::editor_for_stack`]), with the
    /// put-off equations that a search reads. `stitchwort goal` reads these
    /// entries too.
    Editor,
    /// As `stitchwort search` and `doc` do, with the equations and the index
    /// of types that a search reads.
    Search,
}

/// Fills the check cache folder `cache` with the whole library for the tests
/// that share it, unless it is full: one process at a time, the others
/// waiting ([`TestCacheTurn`]), and file by file, so one that is stopped
/// leaves the next only the rest. Whether this call filled it. The lock and
/// the marker are in the folder: deleting it deletes the marker that says it
/// is full.
///
/// The marker only saves work. An entry is found by a key of the build, the
/// library's text and the session's options, so a cache that isn't full, or
/// is another build's, makes a test slow and nothing else.
#[doc(hidden)]
pub fn fill_library_cache(
    cache: &std::path::Path,
    stack: usize,
    reader: LibraryReader,
) -> std::result::Result<bool, String> {
    let turn = TestCacheTurn::take(&cache.join("library"));
    if !turn.is_filling() {
        return Ok(false);
    }
    if let LibraryReader::Search = reader {
        // The same keys as the driver's tests read by.
        fill_test_std_cache(stack, false)?;
        share_test_std_cache(stack, cache)?;
    }
    if let LibraryReader::Editor = reader {
        // The session below then only replays them.
        let store = cache.to_path_buf();
        check_library_ahead(
            stack,
            Arc::new(move || Session::editor_for_stack(stack)),
            Arc::new(move || std::rc::Rc::new(crate::check_cache::CheckCache::at(&store))),
        );
    }
    let broken = || "the standard library doesn't check".to_string();
    with_stack(stack, || {
        let mut session = match reader {
            LibraryReader::Editor => Session::editor_for_stack(stack),
            LibraryReader::Search => Session::for_stack(stack),
        };
        match reader {
            LibraryReader::Editor => {
                session.use_library_check_cache(cache);
                if !session.load_libraries_for_probes() {
                    return Err(broken());
                }
                (session.elab.generate_deferred_equations())
                    .map_err(|d| format!("the library's equations: {d:?}"))?;
            }
            LibraryReader::Search => {
                session.use_check_cache(cache);
                session.elab.load_all_libraries().map_err(|_| broken())?;
                let scope = crate::search::Scope::Project(Vec::new());
                (session.search("Nat.add _ _ = _", &Default::default(), &scope))
                    .map_err(|d| format!("a search of the library: {d:?}"))?;
            }
        }
        Ok(())
    })?;
    turn.finish();
    Ok(true)
}

/// Fills the test std cache for sessions with `stack` bytes of stack with the
/// whole library, unless it is full: with what code navigation needs
/// ([`Session::navigable_for_stack`]) or without. Whether this call filled
/// it. The two kinds of entry are of different units, so they are side by
/// side in the one folder.
///
/// Without `navigation` this is the fill that the first
/// [`Session::eager_for_stack`] would do.
#[doc(hidden)]
pub fn fill_test_std_cache(stack: usize, navigation: bool) -> std::result::Result<bool, String> {
    let turn = TestCacheTurn::take(&test_std_cache_part(stack, navigation));
    if !turn.is_filling() {
        return Ok(false);
    }
    with_stack(stack, || {
        let mut session = if navigation {
            Session::navigable_for_stack(stack)
        } else {
            Session::for_stack(stack)
        };
        session.keep_in_test_std_cache();
        session.fill_test_std_cache_ahead(navigation);
        (session.elab.load_all_libraries())
            .map_err(|_| "the standard library doesn't check".to_string())
    })?;
    turn.finish();
    Ok(true)
}

/// The stack of the sessions that check the library for the test std cache,
/// whatever stack the session that asks for it has: the command line's, whose
/// folder `search-cache` has links to.
const TEST_FILL_STACK: usize = 64 << 20;

/// Checks the whole library into the test std cache's folder for
/// [`TEST_FILL_STACK`] ([`check_library_ahead`]).
fn check_library_for_tests(navigation: bool) {
    let cache = test_std_cache_dir(Limits::for_stack(TEST_FILL_STACK).stack);
    // One at a time: with navigation and without are filled by turns of their
    // own, and together they would hold twice the memory.
    let alone = std::fs::OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(false)
        .open(cache.with_file_name("filling.lock"));
    let _alone = alone.ok().filter(|file| file.lock().is_ok());
    check_library_ahead(
        TEST_FILL_STACK,
        Arc::new(move || {
            if navigation {
                Session::navigable_for_stack(TEST_FILL_STACK)
            } else {
                Session::for_stack(TEST_FILL_STACK)
            }
        }),
        Arc::new(move || {
            let store = crate::check_cache::CheckCache::with_grace(&cache, TEST_STD_CACHE_GRACE);
            std::rc::Rc::new(store)
        }),
    );
}

/// Checks the whole library into a cache that tests share, for a session that
/// then loads it: with as many workers as `check` takes but at most
/// four (`library_fill`), each of which comes to hold about 1.3 GB; and no
/// more than [`test_threads`], so that a run told to be light on the machine
/// is. `STITCHWORT_JOBS` isn't asked: `.cargo/config.toml` sets it for every
/// test, where it is for the many commands that tests run side by side, and
/// here the other tests wait.
fn check_library_ahead(
    stack: usize,
    make_session: Arc<dyn Fn() -> Session + Send + Sync>,
    make_store: Arc<dyn Fn() -> std::rc::Rc<dyn stitchwort_elab::cache::Store> + Send + Sync>,
) {
    // An unreadable library is the caller's to report.
    let Ok(index) = LibraryIndex::standard(stack) else {
        return;
    };
    let help = crate::library_fill::Help {
        workers: crate::parallel::auto_jobs().min(test_threads()),
        stack,
        make_session,
        make_store,
    };
    let files = (1..index.files.len()).collect();
    crate::library_fill::fill_and_wait(&index, &files, &help);
}

/// What [`TestCacheTurn`] names the lock and the marker of a part of the test
/// std cache after.
fn test_std_cache_part(stack: usize, navigation: bool) -> std::path::PathBuf {
    part_of(
        test_std_cache_dir(Limits::for_stack(stack).stack),
        navigation,
    )
}

/// [`test_std_cache_part`] of the cache folder `dir` of one stack.
fn part_of(dir: std::path::PathBuf, navigation: bool) -> std::path::PathBuf {
    if navigation {
        dir.join("navigation")
    } else {
        dir
    }
}

/// Puts the test std cache's library entries, for sessions with `stack` bytes
/// of stack, in the cache folder `cache` too
/// ([`crate::check_cache::share_library_entries`]): those that there are, so
/// fill it first ([`fill_test_std_cache`]).
#[doc(hidden)]
pub fn share_test_std_cache(
    stack: usize,
    cache: &std::path::Path,
) -> std::result::Result<(), String> {
    let from = test_std_cache_dir(Limits::for_stack(stack).stack);
    crate::check_cache::share_library_entries(&from, cache)
        .map_err(|e| format!("{}: {e}", cache.display()))
}

impl Session {
    /// A session for a thread with `stack` bytes of stack.
    ///
    /// Panics, with the fault rendered, if the standard library's source is
    /// broken; programs that take the library from the user (the CLI, the
    /// language server) use [`Session::try_for_stack`].
    pub fn for_stack(stack: usize) -> Self {
        Self::try_for_stack(stack).unwrap_or_else(|fault| panic!("{fault}"))
    }

    /// [`Session::for_stack`], giving a fault in the standard library's
    /// source (`--std-dir` may name a broken one) as a [`StartFault`].
    pub fn try_for_stack(stack: usize) -> Result<Self, StartFault> {
        let mut session = Self::start(
            prelude(),
            Library::Standard,
            SessionOptions::default(),
            Limits::default(),
            StdCache::Source,
        )?;
        session.elab.options.limits = Limits::for_stack(stack);
        Ok(session)
    }

    /// A session that keeps the lints of the core and of the library files
    /// it loads (`stitchwort lint --std`), for a thread with `stack` bytes
    /// of stack. The core is checked with them on, so they have to be asked
    /// for here, not after the session is made.
    pub fn linting_library_for_stack(stack: usize) -> Self {
        Self::try_linting_library_for_stack(stack).unwrap_or_else(|fault| panic!("{fault}"))
    }

    /// [`Session::linting_library_for_stack`], giving a fault in the
    /// standard library's source as a [`StartFault`].
    pub fn try_linting_library_for_stack(stack: usize) -> Result<Self, StartFault> {
        Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                library_lints: true,
                ..Default::default()
            },
            Limits::for_stack(stack),
            StdCache::Source,
        )
    }

    /// [`Session::navigable`], for a thread with `stack` bytes of stack.
    pub fn navigable_for_stack(stack: usize) -> Self {
        Self::try_navigable_for_stack(stack).unwrap_or_else(|fault| panic!("{fault}"))
    }

    /// [`Session::navigable_for_stack`], giving a fault in the standard
    /// library's source as a [`StartFault`].
    pub fn try_navigable_for_stack(stack: usize) -> Result<Self, StartFault> {
        let mut session = Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                navigation: true,
                ..Default::default()
            },
            Limits::default(),
            StdCache::Source,
        )?;
        session.elab.options.limits = Limits::for_stack(stack);
        Ok(session)
    }

    /// The session of the language server's checker and searches
    /// ([`Session::navigable_for_stack`] with expression types): the one
    /// recipe, so that a library bundle made with it has the keys they look
    /// up (SW-4960).
    pub fn editor_for_stack(stack: usize) -> Self {
        Self::try_editor_for_stack(stack).unwrap_or_else(|fault| panic!("{fault}"))
    }

    /// [`Session::editor_for_stack`], giving a fault in the standard
    /// library's source as a [`StartFault`].
    pub fn try_editor_for_stack(stack: usize) -> Result<Self, StartFault> {
        let mut session = Self::try_navigable_for_stack(stack)?;
        session.elab.enable_expression_types();
        Ok(session)
    }

    /// [`Session::eager`], for a thread with `stack` bytes of stack.
    #[doc(hidden)]
    pub fn eager_for_stack(stack: usize) -> Self {
        // The library loads now, so under these limits, not the defaults.
        Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                eager: true,
                ..Default::default()
            },
            Limits::for_stack(stack),
            StdCache::Test,
        )
        .unwrap_or_else(|report| panic!("{report}"))
    }

    /// A session with the whole library loaded from source (the library
    /// this process reads, `--std-dir` included), under limits for a thread
    /// with `stack` bytes; the report of what failed to load if it doesn't.
    pub fn try_eager_library_for_stack(stack: usize) -> Result<Self, StartFault> {
        Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                eager: true,
                ..Default::default()
            },
            Limits::for_stack(stack),
            StdCache::Source,
        )
    }

    /// [`Self::try_eager_library_for_stack`] with abilities that sort in a row
    /// by other names than theirs (`Options::row_names`).
    pub fn try_eager_library_with_rows(
        stack: usize,
        row_names: std::collections::BTreeMap<String, String>,
    ) -> Result<Self, StartFault> {
        Self::start_in(
            new_elaborator(|elab| elab.options.row_names = row_names),
            prelude(),
            Library::Standard,
            SessionOptions {
                eager: true,
                ..Default::default()
            },
            Limits::for_stack(stack),
            StdCache::Source,
        )
    }

    /// [`Session::eager_for_stack`], checking the whole library from source
    /// (the test cache is not used): for the tests whose point is that
    /// check (docs/testing.md, "The test std cache").
    #[doc(hidden)]
    pub fn eager_from_source_for_stack(stack: usize) -> Self {
        Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                eager: true,
                ..Default::default()
            },
            Limits::for_stack(stack),
            StdCache::Source,
        )
        .unwrap_or_else(|report| panic!("{report}"))
    }

    pub fn new() -> Self {
        Session::with_prelude(prelude())
    }

    /// [`Session::new`] for a test of what a program does: the library files
    /// it uses load through the test std cache ([`Session::use_test_library`]).
    /// [`Session::eager`] loads the whole
    /// library, so while its cache is empty one test checks it all, for
    /// minutes, and the others wait: it is for a test that reads the whole
    /// library, or counts the steps of a load.
    #[doc(hidden)]
    pub fn with_test_library() -> Self {
        let mut session = Self::new();
        session.use_test_library();
        session
    }

    /// A session recording what code navigation needs (the index of
    /// `nav::index_json`), from the core on: recording turned on after the
    /// session was made would miss the names in the core (`std/core/`).
    pub fn navigable() -> Self {
        Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                navigation: true,
                ..Default::default()
            },
            Limits::default(),
            StdCache::Source,
        )
        .unwrap_or_else(|report| panic!("{report}"))
    }

    /// [`Session::navigable_for_stack`] whose core is checked with a probe
    /// at byte `offset` of its joined text ([`context_at_std`]).
    pub fn probing_core_for_stack(stack: usize, offset: u32) -> Self {
        Self::try_probing_core_for_stack(stack, offset).unwrap_or_else(|fault| panic!("{fault}"))
    }

    /// [`Session::probing_core_for_stack`], giving a fault in the standard
    /// library's source as a [`StartFault`].
    pub fn try_probing_core_for_stack(stack: usize, offset: u32) -> Result<Self, StartFault> {
        Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                navigation: true,
                probe_core: Some(offset),
                ..Default::default()
            },
            Limits::for_stack(stack),
            StdCache::Source,
        )
    }

    /// A session whose prelude is the given text: for tests that change a
    /// prelude definition.
    #[doc(hidden)]
    pub fn with_prelude(prelude: &str) -> Self {
        Self::try_with_prelude(prelude).unwrap_or_else(|report| panic!("{report}"))
    }

    /// Like [`Session::with_prelude`], but a prelude that doesn't check gives
    /// its diagnostics rendered with file, line and labels (what an author of
    /// the prelude needs), not a panic.
    #[doc(hidden)]
    pub fn try_with_prelude(prelude: &str) -> Result<Self, String> {
        Self::start(
            prelude,
            Library::Standard,
            SessionOptions::default(),
            Limits::default(),
            StdCache::Source,
        )
        .map_err(|fault| fault.to_string())
    }

    /// A session with every library file loaded up front, in canonical
    /// order, instead of on demand: for tests that compare it with the lazy
    /// one (docs/proposals/std-library.md §4.0).
    #[doc(hidden)]
    pub fn eager() -> Self {
        Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                eager: true,
                ..Default::default()
            },
            Limits::default(),
            StdCache::Test,
        )
        .unwrap_or_else(|report| panic!("{report}"))
    }

    /// [`Session::eager`], checking the whole library from source.
    #[doc(hidden)]
    pub fn eager_from_source() -> Self {
        Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                eager: true,
                ..Default::default()
            },
            Limits::default(),
            StdCache::Source,
        )
        .unwrap_or_else(|report| panic!("{report}"))
    }

    /// A session with nothing loaded, not even the core, under limits for a
    /// thread with `stack` bytes: for reading a project's files without
    /// checking any (`project::analyse`), which needs only the elaborator's
    /// tables. Making one takes microseconds, not the core's check.
    pub fn reading_for_stack(stack: usize) -> Self {
        let mut session = Session {
            sources: SourceMap::new(),
            elab: new_elaborator(|_| {}),
            warnings: Vec::new(),
            probes_on_demand: false,
        };
        session.elab.options.limits = Limits::for_stack(stack);
        session
    }

    /// A session with the core only: the library's names aren't known, and
    /// nothing loads. For a test that the core stands on its own.
    #[doc(hidden)]
    pub fn core_alone() -> Self {
        Self::start(
            prelude(),
            Library::None,
            SessionOptions::default(),
            Limits::default(),
            StdCache::Source,
        )
        .unwrap_or_else(|report| panic!("{report}"))
    }

    /// A session whose library is the given files `(path, text)`, after the
    /// real core: for tests of the loader. The files load on demand, or all
    /// of them now with `eager`; with `library_tests` their `test`s are
    /// checked too.
    #[doc(hidden)]
    pub fn with_library_files(
        files: &[(&str, &str)],
        eager: bool,
        library_tests: bool,
    ) -> Result<Self, String> {
        Self::start(
            prelude(),
            Library::Files(files),
            SessionOptions {
                eager,
                library_tests,
                navigation: false,
                probe_core: None,
                library_lints: false,
            },
            Limits::default(),
            StdCache::Source,
        )
        .map_err(|fault| fault.to_string())
    }

    /// A session whose library is the standard one, with `index` as its
    /// name index instead of the process's: for tests of the index cache.
    #[doc(hidden)]
    pub fn with_library_index(index: &Arc<LibraryIndex>) -> Result<Self, String> {
        Self::start(
            prelude(),
            Library::Index(index),
            SessionOptions::default(),
            Limits::default(),
            StdCache::Source,
        )
        .map_err(|fault| fault.to_string())
    }

    /// A session with every library file loaded, and the `test`s of the core
    /// and the library files checked: what [`Session::run_library_tests`]
    /// runs.
    #[doc(hidden)]
    pub fn with_library_tests() -> Self {
        Self::try_with_library_tests().unwrap_or_else(|fault| panic!("{fault}"))
    }

    /// [`Session::with_library_tests`], giving a fault in the standard
    /// library's source as a [`StartFault`].
    pub fn try_with_library_tests() -> Result<Self, StartFault> {
        Self::start(
            prelude(),
            Library::Standard,
            SessionOptions {
                eager: true,
                library_tests: true,
                navigation: false,
                probe_core: None,
                library_lints: false,
            },
            Limits::default(),
            StdCache::Source,
        )
    }

    /// For the tests of the core's entry (SW-4814): a session whose core,
    /// `prelude`, comes from and goes to the check cache in `dir` (through
    /// this kernel's checking calls with `recheck`), as the CLI's do after
    /// `check_cache::use_core_cache`, with navigation recorded if
    /// `navigation`. With `refuse_after`, a replay of the core is refused
    /// right after the declaration with that path is admitted
    /// (`Elaborator::refuse_replays_after`), and the session starts again
    /// from source.
    #[doc(hidden)]
    pub fn with_core_cache(
        prelude: &str,
        dir: &std::path::Path,
        recheck: bool,
        navigation: bool,
        refuse_after: Option<&str>,
    ) -> Result<Self, String> {
        Self::with_core_cache_tuned(
            prelude,
            dir,
            recheck,
            navigation,
            refuse_after,
            Limits::default(),
            |_| {},
        )
    }

    /// [`Session::with_core_cache`] under `limits` and with `tune` run on
    /// the new elaborator (SW-4841): for the tests that change an option
    /// the core's entry is keyed on, or one a test uses to write a bad
    /// entry.
    #[doc(hidden)]
    pub fn with_core_cache_tuned(
        prelude: &str,
        dir: &std::path::Path,
        recheck: bool,
        navigation: bool,
        refuse_after: Option<&str>,
        limits: Limits,
        tune: fn(&mut Elaborator),
    ) -> Result<Self, String> {
        Self::start_with_core(
            prelude,
            Library::Standard,
            SessionOptions {
                navigation,
                ..Default::default()
            },
            limits,
            StdCache::Source,
            Some(crate::check_cache::CoreCache {
                dir: dir.to_path_buf(),
                recheck,
                refuse_after: refuse_after.map(str::to_string),
            }),
            tune,
        )
        .map_err(|fault| fault.to_string())
    }

    /// [`Session::with_prelude`], except that a pinned declaration the
    /// prelude changed (`stitchwort_core::pins`) runs as written, without
    /// its native, instead of refusing the prelude: for the tests that
    /// check what a changed declaration falls back to.
    #[doc(hidden)]
    #[cfg(feature = "test-bypass")]
    pub fn with_prelude_falling_back(prelude: &str) -> Self {
        Self::try_with_prelude_falling_back(prelude).unwrap_or_else(|report| panic!("{report}"))
    }

    /// [`Session::with_prelude_falling_back`], giving a prelude that
    /// doesn't check as its rendered diagnostics.
    #[doc(hidden)]
    #[cfg(feature = "test-bypass")]
    pub fn try_with_prelude_falling_back(prelude: &str) -> Result<Self, String> {
        let elab = new_elaborator(|elab| elab.options.stale_pins_fall_back = true);
        Self::start_in(
            elab,
            prelude,
            Library::Standard,
            SessionOptions::default(),
            Limits::default(),
            StdCache::Source,
        )
        .map_err(|fault| fault.to_string())
    }

    /// Loads the core (the prelude text given), then makes the library's
    /// names known, and loads its files too if `options.eager`.
    fn start(
        prelude: &str,
        library: Library,
        options: SessionOptions,
        limits: Limits,
        std_cache: StdCache,
    ) -> Result<Self, StartFault> {
        // The core from the check cache, where the process keeps one
        // (`check_cache::use_core_cache`) and the entry can stand for what
        // this session would elaborate: the standard library's names (the
        // core's doc links are checked against them) and no library tests
        // (which are part of the result). Its text, the options and the
        // switches are in its key.
        let core = crate::check_cache::core_cache()
            .filter(|_| matches!(library, Library::Standard) && !options.library_tests);
        Self::start_with_core(prelude, library, options, limits, std_cache, core, |_| {})
    }

    /// [`Session::start`] with the core from and to `core`'s cache, if
    /// given.
    fn start_with_core(
        prelude: &str,
        library: Library,
        options: SessionOptions,
        limits: Limits,
        std_cache: StdCache,
        core: Option<crate::check_cache::CoreCache>,
        tune: fn(&mut Elaborator),
    ) -> Result<Self, StartFault> {
        let elaborator = || new_elaborator(tune);
        if let Some(core) = core {
            match Self::start_cached(
                elaborator(),
                prelude,
                library,
                options,
                limits,
                std_cache,
                Some(&core),
                true,
            ) {
                Ok(started) => return Ok(started),
                Err(StartError::Report(report)) => return Err(report),
                // What the replay added isn't undone in place: a fresh
                // elaborator checks the core from source, and writes its
                // entry again.
                Err(StartError::CoreRefused(_)) => {
                    let mut session = Self::start_cached(
                        elaborator(),
                        prelude,
                        library,
                        options,
                        limits,
                        std_cache,
                        Some(&core),
                        false,
                    )
                    .map_err(StartError::report)?;
                    session.elab.note_core_refused(core.recheck);
                    return Ok(session);
                }
            }
        }
        Self::start_in(elaborator(), prelude, library, options, limits, std_cache)
    }

    /// [`Session::start`] with the elaborator given, before anything loads.
    fn start_in(
        elab: Box<Elaborator>,
        prelude: &str,
        library: Library,
        options: SessionOptions,
        limits: Limits,
        std_cache: StdCache,
    ) -> Result<Self, StartFault> {
        Self::start_cached(
            elab, prelude, library, options, limits, std_cache, None, false,
        )
        .map_err(StartError::report)
    }

    /// [`Session::start_in`], with the core from and to the check cache
    /// `core` if given: replayed from its entry if `replay` and there is
    /// one that fits, else elaborated and its entry written. The outer
    /// error is a replay refused after it changed the elaborator, which
    /// is then dropped: the caller starts again from source.
    #[allow(clippy::too_many_arguments)]
    fn start_cached(
        elab: Box<Elaborator>,
        prelude: &str,
        library: Library,
        options: SessionOptions,
        limits: Limits,
        std_cache: StdCache,
        core: Option<&crate::check_cache::CoreCache>,
        replay: bool,
    ) -> Result<Self, StartError> {
        let SessionOptions {
            eager,
            library_tests,
            navigation,
            probe_core,
            library_lints,
        } = options;
        let mut session = Session {
            sources: SourceMap::new(),
            elab,
            warnings: Vec::new(),
            probes_on_demand: false,
        };
        session.elab.options.limits = limits;
        if navigation {
            session.elab.enable_navigation();
        }
        // Counterexample searches run on the fast runtime (D1154).
        session.elab.options.counterexample_runner = Some(crate::counterexample::run_fast);
        let stack = session.elab.options.limits.stack;
        let index = match library {
            Library::Standard | Library::None => LibraryIndex::standard(stack),
            Library::Index(index) => Ok(index.clone()),
            Library::Files(files) => {
                LibraryIndex::build(stitchwort_elab::prelude(), files, stack).map(Arc::new)
            }
        }
        .map_err(|e| StartError::Report(StartFault::from_index(e)))?;
        // A fault in the library's own source is an ordinary error for the
        // library's author, naming the file and line in its diagnostics.
        let report = |sources: &mut SourceMap, what: &str, diagnostics: Vec<Diagnostic>| {
            StartError::Report(StartFault::broken(
                std::mem::take(sources),
                what,
                diagnostics,
            ))
        };
        session.elab.set_loading_prelude(true);
        session.elab.options.library_tests = library_tests;
        session.elab.options.library_lints = library_lints;
        let file = session.sources.add("<prelude>", prelude);
        if let Some(offset) = probe_core {
            session.elab.probe_context(file, offset);
        }
        // The library's files follow the core in the source map, in the
        // index's order, so the spans the index parsed are this session's.
        for lib in index.files.iter().skip(1) {
            let id = session.sources.add(format!("std/{}", lib.path), &lib.text);
            assert_eq!(
                id, lib.id,
                "the library's files are numbered as the index's"
            );
        }
        // From the check cache's entry for exactly this core, options and
        // library (`stitchwort_elab::cache::core_entry`), if there is one.
        let core = core.map(|core| {
            let store = crate::check_cache::CheckCache::at(&core.dir);
            let key = session.elab.core_cache_key(prelude, &index);
            (core, store, key)
        });
        if let (Some((core, store, key)), true) = (&core, replay) {
            use stitchwort_elab::cache::CoreReplay;
            if let Some(path) = &core.refuse_after {
                session.elab.refuse_replays_after(path);
            }
            let fuller = session.elab.fuller_core_cache_keys(prelude, &index);
            match (session.elab).replay_core(store, key, &fuller, file, core.recheck) {
                CoreReplay::Hit(kept) => {
                    session.elab.library_warnings.extend(kept);
                    return session
                        .finish_start(prelude, &library, index, eager, std_cache)
                        .map_err(StartError::Report);
                }
                CoreReplay::Miss(_) => {}
                CoreReplay::Failed(why) => return Err(StartError::CoreRefused(why)),
            }
        }
        // The index has parsed the core, unless a test changed its text.
        let parsed;
        let module = if prelude == index.files[0].text {
            index.files[0].module()
        } else {
            parsed = parse_module_within(file, prelude, stack).map_err(|ds| {
                report(
                    &mut session.sources,
                    "the standard library's core (std/core) doesn't parse",
                    ds,
                )
            })?;
            &parsed
        };
        let capture = core.as_ref().map(|_| session.elab.core_capture());
        session.elab.set_core_link_names(Some(index.clone()));
        let mut diagnostics = session.elab.elaborate_module(module);
        session.statement_style(&mut diagnostics, &[(file, module)]);
        session.elab.set_core_link_names(None);
        // The core's own proofs aren't a program's to be told to restyle
        // (SW-3589: nested `trans` is the core's style until it is touched).
        // They are kept as the library's warnings (`library_warnings`).
        // Under `lint --std` every lint of the core is kept the same way.
        let lints_too = session.elab.options.library_lints;
        let (chains, rest): (Vec<_>, Vec<_>) = diagnostics.into_iter().partition(|d| {
            matches!(
                d.code,
                stitchwort_elab::lint::PROOF_CHAIN
                    | stitchwort_elab::lint::REWRITE_THEN_COMPUTING
                    | stitchwort_elab::lint::REWRITE_JOIN
            ) || (lints_too && stitchwort_elab::lint::by_code(d.code).is_some())
        });
        // Its entry, if it checked with no other diagnostic: then the
        // kept warnings are all a replay has to give back.
        if let (Some(capture), Some((_, store, key))) = (capture, &core) {
            if rest.is_empty() {
                let _ = session
                    .elab
                    .write_core_entry(capture, store, key, file, &chains);
            } else {
                session.elab.abandon_core_capture(capture);
            }
        }
        session.elab.library_warnings.extend(chains);
        let diagnostics = rest;
        // A broken doc link in the core is a warning for the library's
        // author, kept with the library's others (`check --std` shows it),
        // not a fault that fails every program's load. A test's own
        // library files don't have the names the core's docs link to, so
        // its links aren't checked.
        let (links, diagnostics): (Vec<_>, Vec<_>) =
            diagnostics.into_iter().partition(|d| d.code == DOC_LINK);
        if !matches!(library, Library::Files(_)) {
            session.elab.library_warnings.extend(links);
        }
        if let Err(diagnostics) = session.finish_load(0, diagnostics) {
            return Err(report(
                &mut session.sources,
                "the standard library's core (std/core) doesn't check",
                diagnostics,
            ));
        }
        session
            .finish_start(prelude, &library, index, eager, std_cache)
            .map_err(StartError::Report)
    }

    /// The rest of [`Session::start_cached`] once the core is loaded, from
    /// source or from its entry: what ends the core (the built-ins all
    /// bound, its digest), the registry's checks against the library, and
    /// the library.
    fn finish_start(
        mut self,
        prelude: &str,
        library: &Library,
        index: Arc<LibraryIndex>,
        eager: bool,
        std_cache: StdCache,
    ) -> Result<Self, StartFault> {
        let session = &mut self;
        if let Err(missing) = session.elab.finish_core(prelude) {
            return Err(StartFault::mismatch(&missing.message));
        }
        if matches!(library, Library::Standard | Library::Index(_)) {
            stitchwort_core::registry::check_library_declares_all(|n| {
                index.owner(&format!("Std.{n}"))
            })
            .map_err(|d| StartFault::lacking(&mut session.sources, &index, &d.message, None))?;
            let missing = index.missing_for_proofs();
            if !missing.is_empty() {
                session.elab.install_library(index.clone());
                let mut own = session.elab.faults_from_missing(&missing);
                if !own.is_empty() {
                    own[0] = with_std_source(own[0].clone());
                    return Err(StartFault {
                        sources: std::mem::take(&mut session.sources),
                        diagnostics: own,
                    });
                }
                return Err(StartFault::lacking(
                    &mut session.sources,
                    &index,
                    &index.missing_message(&missing),
                    index.still_written(&missing),
                ));
            }
        }
        if !matches!(library, Library::None) {
            session.elab.install_library(index);
        }
        if eager && let StdCache::Test = std_cache {
            let dir = test_std_cache_dir(session.elab.options.limits.stack);
            session.elab.set_check_cache(std::rc::Rc::new(
                crate::check_cache::CheckCache::with_grace(&dir, TEST_STD_CACHE_GRACE),
            ));
        }
        // One process checks the library into an empty test cache at a time
        // (see `TestCacheTurn`); with the cache empty after a compiler change,
        // every test in every process would otherwise check it at once.
        let _turn = (eager && matches!(std_cache, StdCache::Test))
            .then(|| TestCacheTurn::take(&test_std_cache_dir(session.elab.options.limits.stack)));
        if _turn.as_ref().is_some_and(TestCacheTurn::is_filling) {
            session.fill_test_std_cache_ahead(false);
        }
        if eager && let Err(diagnostics) = session.elab.load_all_libraries() {
            return Err(StartFault::broken(
                std::mem::take(&mut session.sources),
                "the standard library doesn't check",
                diagnostics,
            ));
        }
        if let Some(turn) = &_turn {
            turn.finish();
        }
        Ok(self)
    }

    /// For a test of what a program does, not of how the library checks:
    /// in every tier but the all one, library files load through the test
    /// std cache (the one [`Session::eager_for_stack`] fills), where they
    /// would each be checked from source in every session, which was most
    /// of the CPU of the tests that make many. The all tier still checks
    /// from source, as a second guard beside `hash_stability`'s `prelude`. `Session::eager_from_source_for_stack` is
    /// for the tests of that check.
    #[doc(hidden)]
    pub fn use_test_std_cache(&mut self) {
        if tier() != Tier::All {
            self.use_test_std_cache_in_every_tier();
        }
    }

    /// Puts the whole library's entries in this session's folder of the test
    /// std cache, for whoever has the turn to fill it ([`TestCacheTurn`]),
    /// before the session loads the library: so it replays the library in a
    /// cold cache as in a full one.
    ///
    /// The library is checked once, by sessions with [`TEST_FILL_STACK`], and
    /// their entries are written again under the keys of a session with
    /// another stack. The stack is in the key, but the entries are the same
    /// but for that: running out of it fails a check, and a failed file has
    /// no entry; and what else is decided by it, whether a list literal is
    /// built in chunks, is decided the same for every literal of the library
    /// from a stack of 2 MiB up (`check_cache::tests::
    /// no_list_literal_of_the_library_depends_on_the_stack`). With less than
    /// that the session checks the library itself.
    ///
    /// What isn't there afterwards (a file that doesn't check) is the
    /// session's to check and report.
    fn fill_test_std_cache_ahead(&mut self, navigation: bool) {
        use crate::check_cache::{CheckCache, copy_under_keys};
        use stitchwort_elab::cache::Store;
        let own = self.elab.options.limits.stack;
        if own < Limits::default().stack {
            return;
        }
        let shared = Limits::for_stack(TEST_FILL_STACK).stack;
        let from = CheckCache::with_grace(&test_std_cache_dir(shared), TEST_STD_CACHE_GRACE);
        let entries = self.elab.library_entries_at_stack(shared);
        // This session's folder is the caller's turn already.
        let turn = (own != shared)
            .then(|| TestCacheTurn::take(&test_std_cache_part(TEST_FILL_STACK, navigation)));
        if turn.as_ref().is_none_or(TestCacheTurn::is_filling) {
            let full = || (entries.iter()).all(|(unit, key)| from.peek(unit, key).is_some());
            if !full() {
                check_library_for_tests(navigation);
            }
            if let Some(turn) = turn
                && full()
            {
                turn.finish();
            }
        }
        if own != shared {
            let to = CheckCache::with_grace(&test_std_cache_dir(own), TEST_STD_CACHE_GRACE);
            let own = self.elab.library_entries_at_stack(own);
            let both = (entries.into_iter().zip(own))
                .map(|((unit, shared_key), (_, own_key))| (unit, shared_key, own_key));
            copy_under_keys(&from, &to, both);
        }
    }

    /// For a session that loads only the library files it uses, whose check
    /// cache is set: if the library is all checked for [`TEST_FILL_STACK`],
    /// its entries are put in the folder of this session's own stack too, as
    /// [`Self::fill_test_std_cache_ahead`] does for a session that loads
    /// everything. Without that, a run with no such session of this stack
    /// before it checks those files from source beside a full cache.
    ///
    /// `folder` is the folder for a stack ([`test_std_cache_dir`]). Where the
    /// library isn't all checked this does nothing: what the session uses is
    /// checked sooner than the rest.
    pub(crate) fn take_library_from_full_test_cache(
        &mut self,
        folder: &dyn Fn(usize) -> std::path::PathBuf,
    ) {
        use crate::check_cache::{CheckCache, copy_under_keys};
        use stitchwort_elab::cache::Store;
        let own = self.elab.options.limits.stack;
        let shared = Limits::for_stack(TEST_FILL_STACK).stack;
        let navigation = self.elab.navigation_enabled();
        if own == shared
            || own < Limits::default().stack
            || !TestCacheTurn::is_full(&part_of(folder(shared), navigation))
        {
            return;
        }
        let turn = TestCacheTurn::take(&part_of(folder(own), navigation));
        if !turn.is_filling() {
            return;
        }
        let open = |stack| CheckCache::with_grace(&folder(stack), TEST_STD_CACHE_GRACE);
        let (from, to) = (open(shared), open(own));
        let entries = self.elab.library_entries_at_stack(shared);
        let own = self.elab.library_entries_at_stack(own);
        let both = (entries.into_iter().zip(&own))
            .map(|((unit, shared_key), (_, own_key))| (unit, shared_key, *own_key));
        copy_under_keys(&from, &to, both);
        // Not where an option of this session's is in the keys, or an entry
        // was evicted: the marker is for the sessions that load everything.
        if (own.iter()).all(|(unit, key)| to.peek(unit, key).is_some()) {
            turn.finish();
        }
    }

    /// [`Session::use_test_std_cache`] for the library's files only: what
    /// the test itself loads is checked every time, a project's namespaces
    /// too, which would be replayed in the second run of a build. For a test
    /// that counts the steps of its own program or reads what checking it
    /// leaves. The options that are part of an entry's key are set after the
    /// library has loaded: an entry of another key would take the place of
    /// the one that the other tests read.
    #[doc(hidden)]
    pub fn use_test_library(&mut self) {
        if tier() != Tier::All {
            let dir = test_std_cache_dir(self.elab.options.limits.stack);
            self.elab
                .set_check_cache(std::rc::Rc::new(crate::check_cache::LibraryOnly(
                    crate::check_cache::CheckCache::with_grace(&dir, TEST_STD_CACHE_GRACE),
                )));
            self.take_library_from_full_test_cache(&test_std_cache_dir);
        }
    }

    /// [`Session::use_test_std_cache`] in the all tier too. Only for the
    /// lowering sweep over the examples (`stitchwort-rt`'s
    /// `lower::every_example_lowers_part_*`), which checks what a program
    /// lowers to and keeps one part of its own on the library's source
    /// (docs/testing.md, "The test std cache").
    #[doc(hidden)]
    pub fn use_test_std_cache_in_every_tier(&mut self) {
        self.keep_in_test_std_cache();
        self.take_library_from_full_test_cache(&test_std_cache_dir);
    }

    /// Reads library files and project namespaces from the test std cache's
    /// folder for this session's stack, as it is, and keeps them there.
    fn keep_in_test_std_cache(&mut self) {
        let dir = test_std_cache_dir(self.elab.options.limits.stack);
        self.elab.set_check_cache(std::rc::Rc::new(
            crate::check_cache::CheckCache::with_grace(&dir, TEST_STD_CACHE_GRACE),
        ));
    }

    /// Loads library files and project namespaces from, and keeps them in,
    /// the check cache in the cache directory `dir`
    /// (docs/proposals/check-cache.md). Off unless
    /// this is called: tests, snapshots and the benchmark never use it.
    pub fn use_check_cache(&mut self, dir: &std::path::Path) {
        self.elab
            .set_check_cache(std::rc::Rc::new(crate::check_cache::CheckCache::at(dir)));
    }

    /// [`Session::use_check_cache`] for the library files only: project
    /// namespaces are checked afresh, and their entries neither read nor
    /// written (unit names `std.…` are the library's).
    pub fn use_library_check_cache(&mut self, dir: &std::path::Path) {
        self.elab
            .set_check_cache(std::rc::Rc::new(crate::check_cache::LibraryOnly(
                crate::check_cache::CheckCache::at(dir),
            )));
    }

    /// For tests: [`Session::use_check_cache`] as another build would,
    /// one whose fingerprint is `build` and whose kernel side's is `kernel`
    /// ([`crate::check_cache::CheckCache::as_build`]).
    #[doc(hidden)]
    pub fn use_check_cache_as_build(&mut self, dir: &std::path::Path, build: &str, kernel: &str) {
        self.elab
            .set_check_cache(std::rc::Rc::new(crate::check_cache::CheckCache::as_build(
                dir, build, kernel,
            )));
    }

    /// Lets `include` read the files of a project: from `files`, where the
    /// project's files are found by their path in it.
    pub fn include_from(&mut self, files: std::rc::Rc<dyn stitchwort_elab::project::IncludeFiles>) {
        self.elab.set_include_files(files);
    }

    /// For the next [`Session::load_file`] of a file on its own: `include`
    /// reads from `files`, the file's own folder, and the file is called
    /// `name` in it.
    pub fn include_in_folder(
        &mut self,
        files: std::rc::Rc<dyn stitchwort_elab::project::IncludeFiles>,
        name: &str,
    ) {
        self.elab.set_include_files(files);
        self.elab.set_next_include_location(name.to_string());
    }

    /// Parses, elaborates and checks a file, and checks that its exports can
    /// cross the JS boundary.
    pub fn load(&mut self, name: &str, text: &str) -> Result<FileId, Vec<Diagnostic>> {
        self.load_file(name, text, None)
    }

    /// [`Session::load`] for a file named on its own that lives inside a
    /// project: with `context`, a use of one of the project's namespaces is
    /// `E-FILE-MODE`, which says what to do instead.
    pub fn load_file(
        &mut self,
        name: &str,
        text: &str,
        context: Option<FileModeContext>,
    ) -> Result<FileId, Vec<Diagnostic>> {
        // The logs describe the latest load: a host that loads several
        // files into one session mustn't see an earlier file's broken
        // tests among this one's results.
        self.elab.clear_broken_tests();
        let file = self.sources.add(name, text);
        if let Some(location) = self.elab.take_next_include_location() {
            self.elab.set_include_location(file, location, text);
        }
        // A syntax error doesn't stop the declarations that parsed from
        // being checked, so one run reports every error; the file never
        // loads as a success, though.
        let (module, parse_errors) =
            parse_module_recovering(file, text, self.elab.options.limits.stack);
        stitchwort_elab::progress::note_errors(&parse_errors, |_| true);
        let mut lost = std::collections::BTreeMap::new();
        if !parse_errors.is_empty() {
            let namespace = module.namespace.as_ref().map(|line| line.path.text.clone());
            let names = stitchwort_elab::lost_names(&module, file, text);
            lost.insert(namespace.unwrap_or_default(), names);
        }
        self.elab.set_lost_names(lost);
        let first_new_def = self.elab.kernel.env.defs().len();
        self.elab.set_file_mode(context);
        let mut diagnostics =
            if module.namespace.is_none() && module.decls.is_empty() && !parse_errors.is_empty() {
                Vec::new()
            } else {
                self.elab.elaborate_module(&module)
            };
        self.elab.set_file_mode(None);
        if parse_errors.is_empty() {
            self.statement_style(&mut diagnostics, &[(file, &module)]);
            self.finish_load(first_new_def, diagnostics)?;
            Ok(file)
        } else {
            // A file that doesn't parse has no statement style yet: the
            // recovered module can suggest `L-FORALL-ARROW` at a header
            // parameter, which isn't written as an arrow. Keep the written
            // arrows only, as for a file that parses.
            stitchwort_elab::keep_written_arrows(&mut diagnostics, |id| {
                Some(self.sources.get(id).text.as_str())
            });
            Err(merge_recovered(parse_errors, diagnostics))
        }
    }

    /// The library files that `files`, loaded without errors, import from by
    /// name and that this check hasn't looked at, since the files use nothing
    /// they declare, nor an earlier one that found no errors
    /// ([`stitchwort_elab::Elaborator::unchecked_imports`]): each with the
    /// first of `files` that imports from it.
    pub fn unchecked_imports(&self, files: &[FileId]) -> Vec<(String, FileId)> {
        let stack = self.elab.options.limits.stack;
        let imports =
            |file: FileId, text: &str| parse_module_recovering(file, text, stack).0.imports;
        // A project has hundreds of files, nearly always with nothing to
        // find, so only their import lines are parsed, and each library file
        // is looked up once.
        let all: Vec<_> = (files.iter())
            .flat_map(|&file| imports(file, &import_lines(&self.sources.get(file).text)))
            .collect();
        let mut left = self.elab.unchecked_imports(&all);
        let mut found = Vec::new();
        for &file in files {
            if left.is_empty() {
                break;
            }
            // The whole text: a line of a comment or a string may look like
            // an import.
            let own = (self.elab).unchecked_imports(&imports(file, &self.sources.get(file).text));
            let (its, others) = left.into_iter().partition(|path| own.contains(path));
            left = others;
            found.extend((its as Vec<String>).into_iter().map(|path| (path, file)));
        }
        found
    }

    /// Loads several files of one namespace as one module: for tests, until
    /// projects load (`docs/proposals/multi-file.md` §4.4). Each file is
    /// `(name, text)`, and all must start with the same namespace line.
    #[doc(hidden)]
    pub fn load_namespace(&mut self, files: &[(&str, &str)]) -> Result<(), Vec<Diagnostic>> {
        let mut sorted: Vec<(&str, &str)> = files.to_vec();
        sorted.sort_by_key(|(name, _)| *name);
        let ids: Vec<FileId> = sorted
            .iter()
            .map(|&(name, text)| self.sources.add(name, text))
            .collect();
        let mut modules = Vec::new();
        let mut errors = Vec::new();
        for (id, (_, text)) in ids.iter().zip(&sorted) {
            match parse_module_within(*id, text, self.elab.options.limits.stack) {
                Ok(module) => modules.push(module),
                Err(parse_errors) => errors.extend(parse_errors),
            }
        }
        if !errors.is_empty() {
            return Err(errors);
        }
        let internal = |message: &str| vec![Diagnostic::error("E-INTERNAL", message)];
        let Some(first) = modules.first().and_then(|m| m.namespace.as_ref()) else {
            return Err(internal("every file of a namespace needs a namespace line"));
        };
        let namespace = first.path.text.clone();
        if modules
            .iter()
            .any(|m| m.namespace.as_ref().map(|n| &n.path.text) != Some(&namespace))
        {
            return Err(internal("the files must all be in the same namespace"));
        }
        if let Err(d) = self.elab.check_namespace_name(first) {
            return Err(vec![d]);
        }
        let units: Vec<SourceUnit> = sorted
            .iter()
            .zip(&ids)
            .zip(&modules)
            .map(|(((name, _), id), module)| SourceUnit {
                file: Some(*id),
                name,
                module,
            })
            .collect();
        self.elab.clear_broken_tests();
        let first_new_def = self.elab.kernel.env.defs().len();
        let mut diagnostics = self
            .elab
            .elaborate_namespace(Some(&namespace), &units, None);
        let styled: Vec<(FileId, &Module)> = ids.iter().copied().zip(&modules).collect();
        self.statement_style(&mut diagnostics, &styled);
        self.finish_load(first_new_def, diagnostics)
    }

    /// Every warning the core and the library files loaded so far give
    /// (programs never see them: `check --std --warnings`, the library's
    /// warning pin), each with the library file it is in. A file that loaded
    /// from the check cache has none here, so the session must have no cache.
    /// `styled` says which library files (by source name, `std/Nat.sw`) the
    /// statement-style warnings, which are read from a file's text, are
    /// added for.
    pub fn library_warning_report(&self, styled: &dyn Fn(&str) -> bool) -> Vec<Diagnostic> {
        let mut all: Vec<Diagnostic> = self.elab.library_warnings().to_vec();
        all.extend(self.warnings.iter().cloned());
        for (id, file) in self.sources.iter() {
            if styled(&file.name) {
                // A file loaded through `statement_style` (the core) already
                // has these in `self.warnings`.
                for warning in crate::binder_sweep::warnings_of_text(id, &file.text) {
                    if !all.contains(&warning) {
                        all.push(warning);
                    }
                }
            }
        }
        all
    }

    /// The warnings about how statements are written, which need the
    /// files' text: drops the elaborator's `L-FORALL-ARROW` candidates that
    /// weren't written with `->`, and adds `L-THEOREM-BINDERS` for each file
    /// of `files`.
    pub(crate) fn statement_style(
        &self,
        diagnostics: &mut Vec<Diagnostic>,
        files: &[(FileId, &Module)],
    ) {
        stitchwort_elab::keep_written_arrows(diagnostics, |id| {
            Some(self.sources.get(id).text.as_str())
        });
        crate::hint_quote::quote_hints(diagnostics, |id| Some(self.sources.get(id).text.as_str()));
        crate::underline::close_termination_labels(diagnostics, |id| {
            Some(self.sources.get(id).text.as_str())
        });
        for &(id, module) in files {
            diagnostics.extend(crate::binder_sweep::warnings(
                id,
                &self.sources.get(id).text,
                module,
            ));
        }
    }

    /// What `load` does once the elaborator is done: checks that the new
    /// definitions' exports can cross the JS boundary, keeps the warnings,
    /// and returns the errors if there are any.
    fn finish_load(
        &mut self,
        first_new_def: usize,
        mut diagnostics: Vec<Diagnostic>,
    ) -> Result<(), Vec<Diagnostic>> {
        self.check_exports(first_new_def, false, &mut diagnostics);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            Err(diagnostics)
        } else {
            self.warnings.extend(diagnostics);
            Ok(())
        }
    }

    /// If `diagnostics` has no errors, checks that the exports of the
    /// definitions from `first_new_def` on can cross the JS boundary, and
    /// can be named together: with every export of the session (a file), or
    /// with only these (`among`: one namespace of a project).
    pub(crate) fn check_exports(
        &self,
        first_new_def: usize,
        among: bool,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let errors = |ds: &[Diagnostic]| ds.iter().any(|d| d.severity == Severity::Error);
        if errors(diagnostics) {
            return;
        }
        let view = self.elab.backend();
        let g = &view;
        let _op = g
            .machine
            .budget
            .operation(Limits::stack_only(self.elab.options.limits.stack));
        for id in first_new_def..g.env.defs().len() {
            let id = stitchwort_core::DefId(id);
            if g.def(id).export()
                && let Err(d) = stitchwort_js::exportable(g, id)
            {
                diagnostics.push(d);
            }
        }
        if errors(diagnostics) {
            return;
        }
        let fit = if among {
            stitchwort_js::exports_fit_together_among(
                g,
                (first_new_def..g.env.defs().len()).map(stitchwort_core::DefId),
            )
        } else {
            stitchwort_js::exports_fit_together(g)
        };
        if let Err(d) = fit {
            diagnostics.push(d);
        }
    }

    /// Parses an expression typed in (for `eval` or the REPL), within this
    /// session's stack limit.
    pub fn parse_expression(&mut self, name: &str, text: &str) -> Result<Expr, Diagnostic> {
        let file = self.sources.add(name, text);
        let expr = parse_expression_within(file, text, self.elab.options.limits.stack)?;
        self.prepared(expr)
    }

    /// [`Self::parse_expression`] for a search pattern, read as a result
    /// type: a leading `{…}` may be an ability row (`{Parse _ | _} Nat`).
    pub fn parse_pattern(&mut self, name: &str, text: &str) -> Result<Expr, Diagnostic> {
        let file = self.sources.add(name, text);
        let expr = parse_result_type_within(file, text, self.elab.options.limits.stack)?;
        self.prepared(expr)
    }

    fn prepared(&mut self, expr: Expr) -> Result<Expr, Diagnostic> {
        // The library files it uses load now: checking it needs them.
        self.elab.prepare_expr(&expr)?;
        Ok(expr)
    }

    /// Adds `import` lines typed in (the REPL, the playground's Evaluate
    /// tab) to the imports that expressions see; they accumulate. Returns
    /// the errors and warnings, as a file's imports give.
    pub fn add_imports(&mut self, name: &str, text: &str) -> Vec<Diagnostic> {
        let file = self.sources.add(name, text);
        let module = match parse_module_within(file, text, self.elab.options.limits.stack) {
            Ok(module) => module,
            Err(diagnostics) => return diagnostics,
        };
        if !module.decls.is_empty() || module.namespace.is_some() {
            return vec![Diagnostic::error(
                "E-PARSE",
                "only `import` lines and expressions can be entered here, not declarations",
            )];
        }
        self.elab.add_session_imports(&module.imports)
    }

    /// Declares what the REPL was given: `def`s, `theorem`s, `data` and the
    /// like, as the top of a file without a namespace line. A name declared
    /// before is replaced: the new declaration takes the name, and
    /// definitions already made keep the old one they used. Returns the
    /// names declared (each once), then the warnings and open goals, as
    /// loading a file keeps them; on errors, nothing is declared, and the earlier names stay as they were.
    pub fn add_declarations(
        &mut self,
        name: &str,
        text: &str,
    ) -> Result<(Vec<String>, Vec<Diagnostic>), Vec<Diagnostic>> {
        let file = self.sources.add(name, text);
        let (module, errors) = parse_module_recovering(file, text, self.elab.options.limits.stack);
        if !errors.is_empty() {
            return Err(errors);
        }
        let mut declared: Vec<String> = Vec::new();
        for decl in &module.decls {
            use stitchwort_syntax::ast::Decl;
            let (Decl::Data { name, .. }
            | Decl::Signature { name, .. }
            | Decl::Ability { name, .. }) = decl
            else {
                continue;
            };
            if !declared.contains(&name.text) {
                declared.push(name.text.clone());
            }
        }
        let mark = self.elab.mark();
        self.elab.retire_names(&declared);
        let first_new_def = self.elab.kernel.env.defs().len();
        self.elab.set_file_mode(None);
        let mut diagnostics = self.elab.elaborate_typed(&module);
        self.statement_style(&mut diagnostics, &[(file, &module)]);
        match self.finish_load(first_new_def, diagnostics) {
            Ok(()) => {
                self.elab.release(mark);
                Ok((declared, std::mem::take(&mut self.warnings)))
            }
            Err(diagnostics) => {
                self.elab.rewind(&mark);
                self.elab.release(mark);
                Err(diagnostics)
            }
        }
    }

    /// Parses an expression the driver wrote itself.
    pub(crate) fn parse_internal(&mut self, name: &str, text: &str) -> Result<Expr, Diagnostic> {
        self.parse_expression(name, text)
    }

    /// Generates JavaScript for the exports loaded so far.
    pub fn extract(&self) -> Result<stitchwort_js::Output, Diagnostic> {
        let g = &self.elab.ev();
        self.refuse_unfinished((0..g.env.defs().len()).map(stitchwort_core::DefId))?;
        let _stops = self.register_goal_messages(&self.export_roots());
        stitchwort_js::generate(&self.elab.backend(), self.elab.options.limits)
    }

    /// [`stitchwort_js::audit_tailrec`] on what is loaded: the paths of the
    /// `@[tailrec]` definitions that each became a loop.
    pub fn audit_tailrec(&self) -> Result<Vec<String>, Diagnostic> {
        let _stops = self.register_goal_messages(&self.export_roots());
        stitchwort_js::audit_tailrec(&self.elab.backend(), self.elab.options.limits)
    }

    /// An error if any of the exports among `ids` is unfinished (it, or
    /// something it uses, has an open goal, `?`): it has no body to
    /// generate, and only checked code is built (D636).
    fn refuse_unfinished(
        &self,
        ids: impl Iterator<Item = stitchwort_core::DefId>,
    ) -> Result<(), Diagnostic> {
        let g = &self.elab.ev();
        for id in ids {
            let def = g.def(id);
            if def.export() && self.elab.is_unfinished(id) && !self.elab.runs_with_holes(id) {
                return Err(Diagnostic::error(
                    "E-UNFINISHED",
                    format!(
                        "`{}` can't be built: it, or something it uses, has an open goal (`?`)",
                        def.name()
                    ),
                )
                .with_label(def.span(), "fill in every goal it needs first"));
            }
        }
        Ok(())
    }

    /// Generates JavaScript for the exports of namespace `namespace` of the
    /// project loaded, and no others'.
    pub fn extract_namespace(&self, namespace: &str) -> Result<stitchwort_js::Output, Diagnostic> {
        let g = &self.elab.ev();
        let ids: Vec<stitchwort_core::DefId> = self
            .elab
            .namespace_def_range(namespace)
            .map(stitchwort_core::DefId)
            .filter(|id| g.def(*id).export())
            .collect();
        self.refuse_unfinished(ids.iter().copied())?;
        let _stops = self.register_goal_messages(&ids);
        stitchwort_js::generate_exports(
            &self.elab.backend(),
            self.elab.options.limits,
            stitchwort_js::Options::default(),
            &ids,
        )
    }

    /// Generates the JavaScript program that runs `main` under Node
    /// (`stitchwort run --js`).
    pub fn extract_program(
        &self,
        main: &crate::run::Main,
    ) -> Result<stitchwort_js::run::Program, Diagnostic> {
        let _stops = self.register_goal_messages(&Self::main_roots(main));
        stitchwort_js::run::generate_program(
            &self.elab.backend(),
            self.elab.options.limits,
            main.term(),
        )
    }
}

/// What a load that had syntax errors reports
/// ([`stitchwort_elab::with_syntax_errors`]).
pub(crate) fn merge_recovered(
    parse_errors: Vec<Diagnostic>,
    checked: Vec<Diagnostic>,
) -> Vec<Diagnostic> {
    stitchwort_elab::with_syntax_errors(parse_errors, checked)
}

/// Whether a test's expression evaluated to `True`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Passed,
    Failed,
    /// It ran out of resources before finishing: neither passed nor failed.
    /// Never cached.
    OutOfResources(ResourceError),
}

pub struct TestResult {
    pub name: String,
    /// The namespace its module is in; empty if it has none.
    pub namespace: String,
    pub outcome: Outcome,
    /// Whether the outcome came from the cache, rather than running the test.
    pub cached: bool,
    /// `None` if hashing the test ran out of resources.
    pub hash: Option<ContentHash>,
    /// For a failed test, what can be said about why (D601).
    pub detail: Option<Failure>,
    /// For a test that wasn't run, why: its code reaches an open goal
    /// (`?`), naming the `?` and where it is, or it uses a declaration with
    /// an error, or has one of its own ([`Session::with_broken_tests`]). The test fails
    /// (`outcome` is [`Outcome::Failed`]). Never cached.
    pub unfinished: Option<String>,
    /// For a passing test, the gaps it relies on: open goals or
    /// declarations with an error that are proofs or types it passes
    /// around, which are erased when it runs, so it still runs (SW-2939,
    /// D3525). Empty for a test that relies on none, and for a test that
    /// didn't pass: a failure keeps its own reason.
    pub assuming: Vec<crate::reliance::GoalPlace>,
    /// Set by [`Session::list_tests_fast`] for a test it didn't run for want
    /// of a cached result; `outcome` means nothing then.
    pub not_run: bool,
    /// For a test that ran and stopped at an open goal standing for data,
    /// which it can't compute with (D3777): "reached `?` at a.sw:3:10
    /// (`half` isn't written yet)", never cached; or that failed with `Fail`
    /// or `Abort` (D4044): "failed: line 3: expected a digit", cached with
    /// its outcome. The test fails (`outcome` is [`Outcome::Failed`]).
    pub stopped: Option<String>,
    /// For a test that ran and relies on a gap ([`TestResult::assuming`]), the
    /// evaluation steps it took on the reference evaluator, where it would
    /// otherwise have run on the machine or natively; 0 for any other.
    pub relying_steps: u64,
}

/// Why a test failed, as far as it can be told: the part of the test that is
/// false, and for a comparison, the values of its two sides. Found by running
/// parts of the test again when it fails, also for a cached failure: the
/// cache keeps only the outcome, so a passing test never pays for this. It's
/// only a presentation: the test failed because the kernel found `False`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure {
    /// Which part of the test is false, when it isn't the whole expression
    /// (the last of some `let`s, or the first false operand of `&&`).
    pub part: Option<Part>,
    /// If that part is a comparison, its two sides.
    pub comparison: Option<Comparison>,
    /// Which declarations hid an import from what the test uses (SW-6387).
    pub notes: Vec<String>,
}

/// `range` in `text`, widened over the round brackets the parser leaves out
/// of an expression's span (it has no node for a bracketed expression): an
/// unmatched closer in the range pulls the start back to its opener, and an
/// unmatched opener pushes the end on to its closer. Unchanged if the
/// brackets don't pair up.
fn balanced_range(text: &str, range: std::ops::Range<usize>) -> std::ops::Range<usize> {
    let Some(inside) = text.get(range.clone()) else {
        return range;
    };
    let (mut closers, mut openers) = (0usize, 0usize);
    for c in inside.chars() {
        match c {
            '(' => openers += 1,
            ')' if openers > 0 => openers -= 1,
            ')' => closers += 1,
            _ => {}
        }
    }
    let mut start = range.start;
    let mut need = closers;
    for (i, c) in text[..range.start].char_indices().rev() {
        if need == 0 {
            break;
        }
        match c {
            ')' => need += 1,
            '(' => {
                need -= 1;
                start = i;
            }
            _ => {}
        }
    }
    let mut end = range.end;
    let mut want = openers;
    for (i, c) in text[range.end..].char_indices() {
        if want == 0 {
            break;
        }
        match c {
            '(' => want += 1,
            ')' => {
                want -= 1;
                end = range.end + i + 1;
            }
            _ => {}
        }
    }
    if need > 0 || want > 0 {
        return range;
    }
    start..end
}

/// A part of a test's expression: its text (on one line, cut off with `…` if
/// long) and where it starts (`line` and `column` count from 1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part {
    pub text: String,
    pub file: String,
    pub line: usize,
    pub column: usize,
}

/// The two sides of a failed comparison, printed (up to `SHOWN_SIDE` characters
/// each, then cut off with `…`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comparison {
    /// The operator as written: `==`, `!=`, `=`, `<`, `<=`, `>` or `>=`.
    pub op: &'static str,
    pub left: String,
    pub right: String,
    /// A side that is a text of several lines, shown as its lines (see
    /// [`text_lines`]), for showing in place of the quoted text.
    pub left_lines: Option<String>,
    pub right_lines: Option<String>,
    /// For two lists or two texts that aren't equal, where they first differ.
    pub difference: Option<String>,
}

/// Test results, stored by the test's content hash (DESIGN.md §11). A test's
/// hash covers everything it depends on, so a cached result stays valid until
/// something the test uses changes. The local cache is trusted. Results live
/// in a directory, or in memory for hosts without a file system.
///
/// The key also has the compiler that ran it: its version, a fingerprint of
/// the Rust that evaluates tests ([`EVAL_FINGERPRINT`]), and the modes that change how programs are
/// evaluated ([`modes`]). So a result is never reused by a different build,
/// or by a run with natives or compact text switched off.
///
/// In a directory, each result is a file named by its key and the test it
/// is for ([`Cache::unit`]). Writing a result deletes that test's other
/// results from the same build and modes, and the first write of a run
/// deletes results of other builds more than a day old (D283, as for the
/// check cache). A run of variants of a program, which would delete the
/// real results, uses [`Cache::overlay`].
pub struct Cache {
    dir: Option<PathBuf>,
    memory: Option<RefCell<Memory>>,
    /// Whether this run has written yet (the first write sweeps).
    written: std::cell::Cell<bool>,
    /// Set by [`Cache::verifying`]: what has been checked so far.
    verify: Option<RefCell<Verification>>,
}

/// What a verifying cache ([`Cache::verifying`]) has found.
#[derive(Default, Debug)]
pub struct Verification {
    /// Tests run fresh whose cached result was compared with it.
    pub compared: usize,
    /// Tests run fresh that the cache had no result for.
    pub missing: usize,
    /// Tests whose cached result differs from the fresh one.
    pub disagreements: Vec<Disagreement>,
}

/// A test whose cached result differs from a fresh run's: the cache's key
/// missed something that decides a result, or the test isn't deterministic.
#[derive(Debug)]
pub struct Disagreement {
    pub namespace: String,
    pub name: String,
    pub hash: ContentHash,
    pub cached: Outcome,
    pub fresh: Outcome,
}

/// A cache's results when it has no directory to keep them in: the ones it
/// started with, and the ones added since (which the host can save).
struct Memory {
    known: HashMap<String, Outcome>,
    added: Vec<(String, Outcome)>,
    /// The message of each failure with one, a test that failed with
    /// `Fail` (D4044), by key.
    messages: HashMap<String, String>,
}

/// Part of every cache key, so results from another version of the compiler
/// aren't reused.
const COMPILER: &str = concat!("stitchwort-", env!("CARGO_PKG_VERSION"));

/// A hash of the source of this crate and every workspace crate it's built
/// with ([`FINGERPRINT_CRATES`]: the elaborator, the
/// runtime that runs the tests, …), made by `build.rs`: part of every cache
/// key, so results from another build of the compiler aren't reused, even
/// with the same version number.
pub const FINGERPRINT: &str = env!("STITCHWORT_FINGERPRINT");

/// The crates whose sources [`FINGERPRINT`] covers, as directories relative
/// to the workspace root, comma-separated
/// ([`crate::fingerprint::source_crates`]).
pub const FINGERPRINT_CRATES: &str = env!("STITCHWORT_FINGERPRINT_CRATES");

/// The fingerprint of what evaluates tests, made by `build.rs`
/// ([`crate::fingerprint::evaluation_fingerprint`]): the test cache's key has
/// this and not [`FINGERPRINT`], because a test's hash already covers
/// the program and the standard library it uses. Only a change to the Rust
/// that evaluates a term, or to the toolchain, starts a fresh cache.
pub const EVAL_FINGERPRINT: &str = env!("STITCHWORT_EVAL_FINGERPRINT");

/// The kernel side of the compiler: a fingerprint of what decides whether
/// core terms are accepted (all of `crates/core`, with what it is built
/// with, the toolchain and the target), made by `build.rs`. The check cache
/// carries an entry over from another build only when this matches
/// (docs/proposals/check-cache-across-updates.md), so it must never be
/// narrower than `crates/core`; it is [`EVAL_FINGERPRINT`] for now.
pub const KERNEL_FINGERPRINT: &str = env!("STITCHWORT_KERNEL_FINGERPRINT");

/// The crates whose sources [`EVAL_FINGERPRINT`] covers (and the driver's
/// `test_run.rs` besides), as directories relative to the workspace root,
/// comma-separated.
pub const EVAL_FINGERPRINT_CRATES: &str = env!("STITCHWORT_EVAL_FINGERPRINT_CRATES");

/// [`FINGERPRINT`] without the toolchain and target: the same in a native
/// and a WebAssembly build of the same sources, so a test can tell whether
/// the playground's bundle is up to date (`stitchwort_web::source_fingerprint`).
/// It covers web's crate graph ([`SOURCE_FINGERPRINT_CRATES`]), so editing the
/// web crate itself marks `web/pkg` stale.
pub const SOURCE_FINGERPRINT: &str = env!("STITCHWORT_SOURCE_FINGERPRINT");

/// The crates whose sources [`SOURCE_FINGERPRINT`] covers, as directories
/// relative to the workspace root, comma-separated: web and every workspace
/// crate it's built with (which includes the driver's graph and the
/// formatter).
pub const SOURCE_FINGERPRINT_CRATES: &str = env!("STITCHWORT_SOURCE_FINGERPRINT_CRATES");

impl Cache {
    pub fn at(dir: impl Into<PathBuf>) -> Self {
        Cache {
            dir: Some(dir.into()),
            memory: None,
            written: std::cell::Cell::new(false),
            verify: None,
        }
    }

    /// A cache kept in memory, for hosts without a file system: it starts
    /// with `known`, and [`Cache::added`] gives the results added since.
    pub fn memory(known: impl IntoIterator<Item = (String, Outcome)>) -> Self {
        Cache {
            dir: None,
            memory: Some(RefCell::new(Memory {
                known: known.into_iter().collect(),
                added: Vec::new(),
                messages: HashMap::default(),
            })),
            written: std::cell::Cell::new(false),
            verify: None,
        }
    }

    /// For runs of variants of a program (mutants, a minimised copy, a
    /// branch swapped in for a moment): reads the results in `dir`, but
    /// keeps new ones in memory ([`Cache::added`]). Writing them to `dir`
    /// would delete the real results of the same tests ([`Cache`]).
    pub fn overlay(dir: impl Into<PathBuf>) -> Self {
        Cache {
            dir: Some(dir.into()),
            memory: Some(RefCell::new(Memory {
                known: HashMap::default(),
                added: Vec::new(),
                messages: HashMap::default(),
            })),
            written: std::cell::Cell::new(false),
            verify: None,
        }
    }

    pub fn disabled() -> Self {
        Cache {
            dir: None,
            memory: None,
            written: std::cell::Cell::new(false),
            verify: None,
        }
    }

    /// This cache, used to check itself: tests are all run fresh, each
    /// result is compared with what the cache holds for it
    /// ([`Cache::verification`]), and nothing is written.
    pub fn verifying(mut self) -> Self {
        self.verify = Some(RefCell::new(Verification::default()));
        self
    }

    /// What a [`Cache::verifying`] cache has found so far; `None` for any
    /// other.
    pub fn verification(&self) -> Option<std::cell::Ref<'_, Verification>> {
        self.verify.as_ref().map(RefCell::borrow)
    }

    /// The test named `name` in namespace `namespace`, as a directory
    /// cache's file names have it: a short hash.
    pub fn unit(namespace: &str, name: &str) -> String {
        let mut h = blake3::Hasher::new();
        h.update(namespace.as_bytes());
        h.update(&[0]);
        h.update(name.as_bytes());
        h.finalize().as_bytes()[..8]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect()
    }

    /// The key of the result of the test with `hash`, when run with `modes`:
    /// the file name in a directory cache.
    pub fn key(hash: &ContentHash, modes: &str) -> String {
        format!("{COMPILER}-{EVAL_FINGERPRINT}-{modes}-{}", hash.hex())
    }

    /// Where the result of test `unit` ([`Cache::unit`]) with `hash` is
    /// kept, when run with `modes`.
    pub fn path(&self, unit: &str, hash: &ContentHash, modes: &str) -> Option<PathBuf> {
        Some(self.dir.as_ref()?.join("tests").join(format!(
            "{}-{unit}-{}",
            Self::build(modes),
            hash.hex()
        )))
    }

    /// The start of the file names of this build's results with `modes`.
    fn build(modes: &str) -> String {
        format!("{COMPILER}-{EVAL_FINGERPRINT}-{modes}")
    }

    /// After writing `keep`, the result of test `unit`: deletes the test's
    /// other results for this build and modes, and on the first write of a
    /// run, other builds' results older than a day.
    fn evict(&self, unit: &str, modes: &str, keep: &std::path::Path) {
        let first = !self.written.replace(true);
        let Some(dir) = keep.parent() else {
            return;
        };
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        let own = format!("{}-{unit}-", Self::build(modes));
        let this_build = format!("{COMPILER}-{EVAL_FINGERPRINT}-");
        let now = std::time::SystemTime::now();
        for entry in entries.flatten() {
            let path = entry.path();
            let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if path == keep {
                continue;
            }
            let stale = name.starts_with(&own)
                || (first
                    && !name.starts_with(&this_build)
                    && entry
                        .metadata()
                        .and_then(|m| m.modified())
                        .ok()
                        .and_then(|t| now.duration_since(t).ok())
                        .is_some_and(|age| age > crate::check_cache::GRACE));
            if stale {
                let _ = std::fs::remove_file(&path);
            }
        }
    }

    /// A [`Cache::memory`] cache that also knows the messages of the failures
    /// in `messages`, by key: tests that failed with `Fail` (D4044).
    pub fn with_messages(self, messages: impl IntoIterator<Item = (String, String)>) -> Self {
        if let Some(memory) = &self.memory {
            memory.borrow_mut().messages.extend(messages);
        }
        self
    }

    /// The messages of the failures among [`Cache::added`], by key.
    pub fn added_messages(&self) -> Vec<(String, String)> {
        let Some(memory) = &self.memory else {
            return Vec::new();
        };
        let memory = memory.borrow();
        (memory.added.iter())
            .filter_map(|(key, _)| Some((key.clone(), memory.messages.get(key)?.clone())))
            .collect()
    }

    /// The results added by [`Cache::put`] during this run: only `Passed` and
    /// `Failed`, like the ones on disk. Empty for a cache without memory.
    pub fn added(&self) -> Vec<(String, Outcome)> {
        self.memory
            .as_ref()
            .map_or_else(Vec::new, |memory| memory.borrow().added.clone())
    }

    /// The cached result, unless verifying: then every test runs.
    pub(crate) fn get(&self, unit: &str, hash: &ContentHash, modes: &str) -> Option<Outcome> {
        if self.verify.is_some() {
            return None;
        }
        self.stored(unit, hash, modes)
    }

    /// The message a cached failure was stored with: why a test that
    /// performs `Fail` failed (D4044), so a cached failure still says it.
    pub(crate) fn message(&self, unit: &str, hash: &ContentHash, modes: &str) -> Option<String> {
        if let Some(memory) = &self.memory {
            let known = memory
                .borrow()
                .messages
                .get(&Self::key(hash, modes))
                .cloned();
            if known.is_some() || self.dir.is_none() {
                return known;
            }
        }
        let text = std::fs::read_to_string(self.path(unit, hash, modes)?).ok()?;
        let (first, message) = text.split_once('\n')?;
        (first == "failed").then(|| message.to_string())
    }

    /// In a [`Cache::verifying`] cache, compares the fresh `outcome` of the
    /// test with the one held; otherwise nothing. Out-of-resources isn't a
    /// result, so isn't compared.
    pub(crate) fn verify_result(
        &self,
        test: &stitchwort_elab::TestDecl,
        hash: &ContentHash,
        modes: &str,
        outcome: Outcome,
    ) {
        let Some(verify) = &self.verify else {
            return;
        };
        if matches!(outcome, Outcome::OutOfResources(_)) {
            return;
        }
        let unit = Self::unit(&test.namespace, &test.name);
        let mut verify = verify.borrow_mut();
        match self.stored(&unit, hash, modes) {
            None => verify.missing += 1,
            Some(cached) => {
                verify.compared += 1;
                if cached != outcome {
                    verify.disagreements.push(Disagreement {
                        namespace: test.namespace.clone(),
                        name: test.name.clone(),
                        hash: *hash,
                        cached,
                        fresh: outcome,
                    });
                }
            }
        }
    }

    /// What the cache holds for the test, whether or not this run reads it.
    fn stored(&self, unit: &str, hash: &ContentHash, modes: &str) -> Option<Outcome> {
        if let Some(memory) = &self.memory {
            let known = memory.borrow().known.get(&Self::key(hash, modes)).copied();
            if known.is_some() || self.dir.is_none() {
                return known;
            }
        }
        // The first line; a failure's message may follow it.
        match std::fs::read_to_string(self.path(unit, hash, modes)?)
            .ok()?
            .lines()
            .next()?
            .trim()
        {
            "passed" => Some(Outcome::Passed),
            "failed" => Some(Outcome::Failed),
            _ => None,
        }
    }

    /// Best effort: a cache that can't be written just means re-running later.
    /// A failure's `message` (D4044) is kept after its first line.
    pub(crate) fn put(
        &self,
        unit: &str,
        hash: &ContentHash,
        modes: &str,
        outcome: Outcome,
        message: Option<&str>,
    ) {
        if self.verify.is_some() {
            return;
        }
        // Not a result: running it again with other limits may finish.
        if matches!(outcome, Outcome::OutOfResources(_)) {
            return;
        }
        if let Some(memory) = &self.memory {
            let key = Self::key(hash, modes);
            let mut memory = memory.borrow_mut();
            memory.known.insert(key.clone(), outcome);
            if let Some(message) = message {
                memory.messages.insert(key.clone(), message.to_string());
            }
            memory.added.push((key, outcome));
            return;
        }
        let Some(path) = self.path(unit, hash, modes) else {
            return;
        };
        let text = match (outcome, message) {
            (Outcome::Passed, _) => "passed".to_string(),
            (Outcome::Failed, None) => "failed".to_string(),
            (Outcome::Failed, Some(message)) => format!("failed\n{message}"),
            (Outcome::OutOfResources(_), _) => unreachable!(),
        };
        if let Some(parent) = path.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        if std::fs::write(&path, text).is_ok() {
            self.evict(unit, modes, &path);
        }
    }
}

pub use crate::test_run::modes;

/// The most characters of a part of a test shown to say where it failed.
const SHOWN_PART: usize = 100;

/// The most ticks a part of a partial test is stepped for when explaining its
/// failure. The run that failed finished every part the explanation asks for,
/// so this only bounds how long explaining can take.
const PROBE_TICKS: usize = 1_000_000;

/// The most evaluation steps spent following why a test is false
/// ([`Session::false_part`]): a few seconds.
const EXPLAIN_WORK: u64 = 100_000_000;

/// The most characters of an item of a list shown in a note.
const SHOWN_ITEM: usize = 300;

/// The comparison `op` of `left` and `right`, as elaborated, as its source
/// `text` writes it: `a > b` is elaborated as `b < a`, `n < 3` on `Nat` as
/// `n <= 2`, `10 <= n` as `9 < n`, and a decided `a = b` as `a == b`. `numeral` says which of the
/// two is a numeral in the elaborated comparison. Unchanged where `text`
/// isn't a comparison that fits.
fn as_written(
    text: &str,
    op: &'static str,
    (left, right): (Term, Term),
    numeral: (bool, bool),
    stack: usize,
) -> (&'static str, Term, Term) {
    use stitchwort_syntax::ast::BinOp;
    // Text cut short doesn't parse, or says something else.
    let parsed = match text.ends_with('…') {
        true => None,
        false => parse_expression_within(FileId::SCRATCH, text, stack).ok(),
    };
    let Some(Expr::Binary(operator, x, y, _)) = &parsed else {
        return (op, left, right);
    };
    let flipped = x.span().start > y.span().start;
    let written = match (operator, flipped) {
        (BinOp::Eq, _) => "=",
        (BinOp::Lt, false) => "<",
        (BinOp::Lt, true) => ">",
        (BinOp::Le, false) => "<=",
        (BinOp::Le, true) => ">=",
        _ => return (op, left, right),
    };
    let moved = |t: &Term, by: i8| match t.strip_loc() {
        Term::Nat(n) if by > 0 => Some(Term::Nat(std::rc::Rc::new(&**n + 1u8))),
        Term::Nat(n) if n.bits() > 0 => Some(Term::Nat(std::rc::Rc::new(&**n - 1u8))),
        _ => None,
    };
    // The sides of `a <= b` as those of the `a < b` it was written as.
    let strict = match numeral {
        (false, true) => moved(&right, 1).map(|right| (left.clone(), right)),
        (true, false) => moved(&left, -1).map(|left| (left, right.clone())),
        _ => None,
    };
    match (written, op, strict) {
        ("=", "==", _) => ("=", left, right),
        (">", "<", _) => (">", right, left),
        (">=", "<=", _) => (">=", right, left),
        ("<=", "<", _) if let Some(left) = moved(&left, 1) => ("<=", left, right),
        (">=", "<", _) if let Some(left) = moved(&left, 1) => (">=", right, left),
        ("<", "<=", Some((left, right))) => ("<", left, right),
        (">", "<=", Some((left, right))) => (">", right, left),
        _ => (op, left, right),
    }
}

/// What a test's probe terms compute.
#[derive(Clone, Copy, Default)]
struct Parts {
    /// A partial computation of the value, to be stepped.
    partial: bool,
    /// A `Result` of the value, rather than the value.
    outcomes: bool,
}

impl Session {
    /// Why `test` failed, if it did and that can be told (D601): walks down
    /// its probe to the first false operand of each `&&`, then shows the sides
    /// of the comparison it ends at. Every step runs a closed term of its own,
    /// so what's wrong with one never changes the outcome.
    pub(crate) fn failure(
        &self,
        test: &stitchwort_elab::TestDecl,
        outcome: Outcome,
    ) -> Option<Failure> {
        use stitchwort_elab::ProbeKind;
        if outcome != Outcome::Failed {
            return None;
        }
        // A test that may fail has each part as a `Result` of it (D4044), and
        // one that runs partial code (D1183) as a partial computation of
        // such a `Result`.
        let partial = self.elab.is_partial(test.def).ok()?;
        let outcomes = partial || self.elab.test_may_fail(test.def).unwrap_or(false);
        let parts = Parts { partial, outcomes };
        let whole = test.probe.as_ref()?;
        let mut probe = whole;
        while let ProbeKind::And(a, b) = &probe.kind {
            // `a && b` is false when `a` is, and otherwise when `b` is.
            match self.holds(a, parts) {
                Some(true) => probe = b,
                Some(false) => probe = a,
                None => break,
            }
        }
        if let ProbeKind::Arms { term, marker, arms } = &probe.kind
            && let Some((op, at, left, right)) = self.arm(term, *marker, arms)
        {
            return Some(Failure {
                part: self.part(at),
                comparison: Some(self.compare(op, &left, &right, Parts::default())),
                notes: test.hidden_imports.clone(),
            });
        }
        let part = if probe.whole {
            None
        } else {
            self.part(probe.span)
        };
        let comparison = match &probe.kind {
            ProbeKind::Compare { op, left, right } => Some(self.compare(op, left, right, parts)),
            _ => None,
        };
        // Not a comparison: the test is followed through what it calls. The
        // whole of a test that may fail has no term of its own but the
        // test's.
        let mut notes = Vec::new();
        let body = || {
            let whole = std::ptr::eq(probe, whole);
            (whole.then(|| self.elab.ev().def(test.def).computing_body().cloned())).flatten()
        };
        let truth = (probe.truth.clone()).or_else(|| Some((*body()?).clone()));
        let (part, comparison) = match &truth {
            Some(truth) if comparison.is_none() => {
                let (inner, comparison, found) = self.false_part(truth, &test.namespace);
                notes = found;
                (inner.or(part), comparison)
            }
            _ => (part, comparison),
        };
        if part.is_none() && comparison.is_none() && notes.is_empty() {
            return None;
        }
        notes.extend(test.hidden_imports.iter().cloned());
        Some(Failure {
            part,
            comparison,
            notes,
        })
    }

    /// What `truth`, a part of a test that is false and isn't written as a
    /// comparison, comes down to: the comparison it ends at, if it does, with
    /// where that is written, and notes naming the items and the parts on the
    /// way there. The test is one of `namespace`.
    fn false_part(
        &self,
        truth: &Term,
        namespace: &str,
    ) -> (Option<Part>, Option<Comparison>, Vec<String>) {
        use stitchwort_elab::false_part::Step;
        let g = &self.elab.ev();
        // The test is computed again on the reference evaluator, which is
        // slower than the runner that found it false.
        let limits = Limits {
            work: self.elab.options.limits.work.min(EXPLAIN_WORK),
            ..self.elab.options.limits
        };
        let _op = g.machine.budget.operation(limits);
        let _erasing = g.machine.erasure.running();
        let Some(why) = self.elab.false_part(truth) else {
            return (None, None, Vec::new());
        };
        let shown = |v: &Value| cut_to(&self.show_value(g, v).0, SHOWN_ITEM);
        // A part as the source has it, where that is one of the files run,
        // and the definition it is in as its own namespace calls it.
        let text = |part: &stitchwort_elab::false_part::Part| {
            let written = part.at.and_then(|at| self.part(at)).map(|p| p.text);
            written.unwrap_or_else(|| part.shown.clone())
        };
        let within = |inside: &Option<String>| {
            let own = match namespace {
                "" => "Main",
                namespace => namespace,
            };
            let inside = inside.as_ref().map(|name| {
                let bare = name.strip_prefix(own).and_then(|n| n.strip_prefix('.'));
                format!(", in `{}`", bare.unwrap_or(name))
            });
            inside.unwrap_or_default()
        };
        // The same between two parts of a sentence.
        let aside = |inside: &Option<String>| match &within(inside)[..] {
            "" => String::new(),
            within => format!("{within},"),
        };
        let part_note = |part: &stitchwort_elab::false_part::Part| {
            format!(
                "the part of it that is false is `{}`{}",
                text(part),
                within(&part.inside)
            )
        };
        // An operand, with the values of its sides if it is a comparison.
        let operand = |operand: &stitchwort_elab::false_part::Operand| {
            let computed = (operand.comparison.as_ref()).filter(|c| c.numerals() != (true, true));
            let sides = computed.and_then(|c| c.sides(g));
            let sides =
                sides.map(|(left, right)| format!(" (`{}` and `{}`)", shown(&left), shown(&right)));
            format!("`{}`{}", text(&operand.part), sides.unwrap_or_default())
        };
        let mut steps = why.steps;
        let compared = why.comparison.and_then(|compared| {
            let (left, right) = compared.sides(g)?;
            // Too large to read back: no side, and the caller goes without.
            #[allow(clippy::disallowed_methods)]
            let side = |v: &Value| stitchwort_core::value::quote(g, 0, v).ok();
            let (left, right) = (side(&left)?, side(&right)?);
            let written = compared.part.at.and_then(|at| self.part(at));
            let (op, left, right) = match &written {
                Some(written) => as_written(
                    &written.text,
                    compared.op,
                    (left, right),
                    compared.numerals(),
                    limits.stack,
                ),
                None => (compared.op, left, right),
            };
            let comparison = self.compare(op, &left, &right, Parts::default());
            Some((compared.part, written, comparison))
        });
        // The comparison is itself the last part found, or inside it.
        if compared.is_some() && matches!(steps.last(), Some(Step::Part(_))) {
            steps.pop();
        }
        let mut notes: Vec<String> = steps
            .iter()
            .map(|step| match step {
                Step::Part(part) => part_note(part),
                Step::Item { item, index } => format!(
                    "the first item it is false for is `{}`{}",
                    shown(item),
                    index.map(|i| format!(", at [{i}]")).unwrap_or_default()
                ),
                Step::NoItem { count: 0, .. } => {
                    "there are no items for it to be true for".to_string()
                }
                Step::NoItem { list, count: 1 } => {
                    format!("it is false for the only item of `{}`", shown(list))
                }
                Step::NoItem { list, count } => format!(
                    "it is false for each of the {count} items of `{}`",
                    shown(list)
                ),
                Step::Member {
                    item,
                    within: collection,
                    is_there,
                    inside,
                } => format!(
                    "`{}` is {}in `{}`{}",
                    shown(item),
                    if *is_there { "" } else { "not " },
                    shown(collection),
                    within(inside)
                ),
                Step::Threw(thrown) => format!("the check stops with {}", shown(thrown)),
                Step::Neither(operands) => format!(
                    "no side of the `||`{} is true: {}",
                    aside(&operands.first().and_then(|o| o.part.inside.clone())),
                    operands.iter().map(operand).collect::<Vec<_>>().join(", ")
                ),
                Step::Denied(denied) => format!(
                    "what is under the `!`{} is true: {}",
                    aside(&denied.part.inside),
                    operand(denied)
                ),
                Step::If { cond, holds } => format!(
                    "the `if` on `{}`{} takes its `{}`, which is `False`",
                    text(cond),
                    aside(&cond.inside),
                    if *holds { "then" } else { "else" }
                ),
                Step::Match { values, inside } => format!(
                    "the `match` on {}{} takes an arm that is `False`",
                    (values.iter())
                        .map(|value| format!("`{}`", shown(value)))
                        .collect::<Vec<_>>()
                        .join(", "),
                    aside(inside)
                ),
            })
            .collect();
        match compared {
            Some((_, Some(written), comparison)) => (Some(written), Some(comparison), notes),
            Some((part, None, comparison)) => {
                notes.push(part_note(&part));
                (None, Some(comparison), notes)
            }
            None => (None, None, notes),
        }
    }

    /// The comparison of the arm of a `match` that ran (SW-3736): `term` is
    /// the `match` with each arm that is a comparison answering with its two
    /// sides, as a `marker` constructor numbering the arm in `arms`.
    fn arm(
        &self,
        term: &Term,
        marker: stitchwort_core::DataId,
        arms: &[(&'static str, stitchwort_syntax::Span)],
    ) -> Option<(&'static str, stitchwort_syntax::Span, Term, Term)> {
        let g = &self.elab.ev();
        let _op = g.machine.budget.operation(self.elab.options.limits);
        let _erasing = g.machine.erasure.running();
        let fields = |v: Value| match force(g, v).ok()? {
            Value::Ctor(d, 1, fields) if d == marker && fields.len() == 2 => Some(fields),
            _ => None,
        };
        let answer = fields(eval(g, &[], term).ok()?)?;
        let Value::Nat(k) = force(g, answer[0].clone()).ok()? else {
            return None;
        };
        let &(op, at) = arms.get(usize::try_from(&*k).ok()?)?;
        let sides = fields(answer[1].clone())?;
        // Too large to read back: no side, and the caller goes without.
        #[allow(clippy::disallowed_methods)]
        let side = |v: &Value| stitchwort_core::value::quote(g, 0, v).ok();
        Some((op, at, side(&sides[0])?, side(&sides[1])?))
    }

    /// The value of a probe's `term`, stepped if it is a partial
    /// computation, for at most [`PROBE_TICKS`] ticks: `None` past that, or
    /// out of resources. A total term is computed in the caller's operation.
    fn probe_value(&self, term: &Term, parts: Parts) -> Option<Value> {
        let g = &self.elab.ev();
        if parts.partial {
            self.run_partial_within(term, PROBE_TICKS).ok()?
        } else {
            eval(g, &[], term).ok()
        }
    }

    /// Whether the operand `probe` is `True`, if it can be told; in a test
    /// whose parts are `Result`s, its truth is a `Result Bool Text`, which
    /// holds if it is `Ok True`.
    fn holds(&self, probe: &stitchwort_elab::Probe, parts: Parts) -> Option<bool> {
        let g = &self.elab.ev();
        let term = probe.truth.as_ref()?;
        let _op = g.machine.budget.operation(self.elab.options.limits);
        let _erasing = g.machine.erasure.running();
        let mut value = force(g, self.probe_value(term, parts)?).ok()?;
        if parts.outcomes {
            // `Result` is `Ok | Err`.
            value = match value {
                Value::Ctor(_, 0, fields) => force(g, fields[0].clone()).ok()?,
                _ => return Some(false),
            };
        }
        match value {
            Value::Ctor(_, c, _) => Some(c == 1),
            _ => None,
        }
    }

    /// The text and place of the expression at `span`.
    /// Where the test `name` of `namespace` starts (its `test` keyword, or
    /// the attributes before it): `text` is empty, `line` and `column`
    /// count from 1.
    pub fn test_location(&self, namespace: &str, name: &str) -> Option<Part> {
        let span = self.test_span(namespace, name)?;
        let mut at = self.part(span)?;
        at.text.clear();
        Some(at)
    }

    /// Where the test `name` of `namespace` is declared, whether it could be
    /// checked or not.
    fn test_span(&self, namespace: &str, name: &str) -> Option<stitchwort_syntax::Span> {
        let same = |n: &str, ns: &str| n == name && ns == namespace;
        (self.elab.tests().iter())
            .find(|t| same(&t.name, &t.namespace))
            .map(|t| t.span)
            .or_else(|| {
                (self.elab.broken_tests().iter())
                    .find(|t| same(&t.name, &t.namespace))
                    .map(|t| t.span)
            })
    }

    /// The source file's name and the line (from 1) where the test `name` of
    /// `namespace` is declared, for a client that jumps to it.
    pub fn test_place(&self, namespace: &str, name: &str) -> Option<(String, usize)> {
        let span = self.test_span(namespace, name)?;
        let file = self.sources.get(span.file);
        let before = file
            .text
            .get(..(span.start as usize).min(file.text.len()))?;
        Some((file.name.clone(), before.matches('\n').count() + 1))
    }

    /// `results` with the tests that couldn't be checked because they use a
    /// declaration with an error (`Elaborator::broken_tests`, D3523), those
    /// whose name `keep` keeps, each failed saying so: in `results` among
    /// the tests of its namespace, in source order.
    pub fn with_broken_tests(
        &self,
        results: Vec<TestResult>,
        keep: impl Fn(&str) -> bool,
    ) -> Vec<TestResult> {
        self.with_broken_tests_where(results, |test| keep(&test.name))
    }

    /// [`Session::with_broken_tests`], keeping the tests `keep` keeps, for a
    /// caller that tells them apart by more than their name.
    pub fn with_broken_tests_where(
        &self,
        mut results: Vec<TestResult>,
        keep: impl Fn(&stitchwort_elab::BrokenTest) -> bool,
    ) -> Vec<TestResult> {
        let order = |s: stitchwort_syntax::Span| (s.file.index(), s.start);
        for test in self.elab.broken_tests().iter().filter(|t| keep(t)) {
            let place = |span: stitchwort_syntax::Span| {
                let file = self.sources.get(span.file);
                let end = (span.start as usize).min(file.text.len());
                let before = file.text.get(..end)?;
                let line = before.matches('\n').count() + 1;
                let column = before.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1;
                Some(format!("{}:{line}:{column}", file.name))
            };
            let at = (test
                .error_at
                .filter(|s| s.file.index() < self.sources.len()))
            .and_then(place)
            .map_or_else(String::new, |p| format!(" ({p})"));
            let how = if test.uses == test.broken {
                String::new()
            } else {
                format!(", which depends on `{}`", test.broken)
            };
            let why = if test.own {
                format!("it has an error{at}")
            } else {
                format!("it uses `{}`{how}, which has an error{at}", test.uses)
            };
            let result = TestResult {
                name: test.name.clone(),
                namespace: test.namespace.clone(),
                outcome: Outcome::Failed,
                cached: false,
                hash: None,
                detail: None,
                unfinished: Some(why),
                assuming: Vec::new(),
                not_run: false,
                relying_steps: 0,
                stopped: None,
            };
            let span_of = |r: &TestResult| self.test_span(&r.namespace, &r.name).map(order);
            let same_namespace = |r: &TestResult| r.namespace == test.namespace;
            let index = (results.iter())
                .position(|r| same_namespace(r) && span_of(r).is_some_and(|o| o > order(test.span)))
                .or_else(|| {
                    (results.iter())
                        .rposition(same_namespace)
                        .map(|last| last + 1)
                })
                .unwrap_or(results.len());
            results.insert(index, result);
        }
        results
    }

    fn part(&self, span: stitchwort_syntax::Span) -> Option<Part> {
        if span.file.index() >= self.sources.len() {
            return None;
        }
        let file = self.sources.get(span.file);
        let range = balanced_range(&file.text, span.range());
        let text = file.text.get(range.clone())?;
        let before = file.text.get(..range.start)?;
        let line = before.matches('\n').count() + 1;
        let column = before.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1;
        let one_line = text.split_whitespace().collect::<Vec<_>>().join(" ");
        let shown: String = if one_line.chars().count() > SHOWN_PART {
            let mut cut: String = one_line.chars().take(SHOWN_PART).collect();
            cut.push('…');
            cut
        } else {
            one_line
        };
        Some(Part {
            text: shown,
            file: file.name.clone(),
            line,
            column,
        })
    }

    /// `v` as a failure shows it, and the term it was read back as (boxed, so
    /// that the parts shown by their own `Show`, which are found by where
    /// they are in it, stay put), unless it is too large to read back.
    fn show_value(&self, g: &Ev, v: &Value) -> (String, Option<(Box<Term>, ShownParts)>) {
        // Too large to read back: shown as `…`, below.
        #[allow(clippy::disallowed_methods)]
        let read = stitchwort_core::value::quote(g, 0, v);
        match read {
            Ok(t) => {
                let t = Box::new(t);
                let parts = self.elab.shown_parts(g, &t);
                let shown =
                    stitchwort_core::pretty::term_shown(g, &[], &t, &|part| parts.get(part));
                (cut_to(&shown, SHOWN_SIDE), Some((t, parts)))
            }
            Err(_) => ("… (too large to show)".to_string(), None),
        }
    }

    /// The comparison's sides, shown. Where `parts` says each is a `Result`
    /// of the side (D4044), an `Ok` is shown as its value, an `Err` as
    /// `failed: ` and its message.
    fn compare(&self, op: &'static str, left: &Term, right: &Term, parts: Parts) -> Comparison {
        let g = &self.elab.ev();
        // Each side is shown in an operation of its own, with a small limit
        // on the size of the value: a value too big to show is a marker, and
        // never a crash (quoting a very long list nests as deep as it is
        // long, which overflows the WebAssembly stack).
        let limits = Limits {
            size: SHOWN_SIDE_NODES,
            ..self.elab.options.limits
        };
        let show = |term: &Term| -> (String, Option<(Box<Term>, ShownParts)>) {
            // A partial side is stepped under the usual limits, before the
            // smaller one for showing it.
            let stepped = parts.partial.then(|| self.probe_value(term, parts));
            let _op = g.machine.budget.operation(limits);
            let _erasing = g.machine.erasure.running();
            let Some(mut v) = stepped.unwrap_or_else(|| self.probe_value(term, parts)) else {
                return ("…".to_string(), None);
            };
            if parts.outcomes {
                // `Result` is `Ok | Err`.
                match force(g, v) {
                    Ok(Value::Ctor(_, 0, fields)) => v = fields[0].clone(),
                    Ok(Value::Ctor(_, 1, fields)) => {
                        return match crate::run::text_to_string(g, &fields[0]) {
                            Ok(message) => (format!("failed: {message}"), None),
                            Err(_) => ("…".to_string(), None),
                        };
                    }
                    _ => return ("…".to_string(), None),
                }
            }
            self.show_value(g, &v)
        };
        let (left, left_term) = show(left);
        let (right, right_term) = show(right);
        let lines = |term: &Option<(Box<Term>, ShownParts)>| {
            (term.as_ref()).and_then(|(t, _)| text_lines(g, t, SHOWN_SIDE))
        };
        let (left_lines, right_lines) = (lines(&left_term), lines(&right_term));
        let difference = match (op, left_term, right_term) {
            ("==" | "=", Some((l, left_parts)), Some((r, right_parts))) => {
                first_difference_shown(g, &left_parts.and(right_parts), &l, &r)
            }
            _ => None,
        };
        Comparison {
            op,
            left,
            right,
            left_lines,
            right_lines,
            difference,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_nextest_profile_names_the_tier_when_the_variable_does_not() {
        assert_eq!(tier_from(None, Some("all")), Tier::All);
        assert_eq!(tier_from(None, Some("quick")), Tier::Quick);
        assert_eq!(tier_from(None, Some("lane-syntax")), Tier::Lane);
        assert_eq!(tier_from(None, Some("lane-search")), Tier::Lane);
        assert_eq!(tier_from(None, Some("broad")), Tier::Broad);
        assert_eq!(tier_from(None, Some("default")), Tier::Broad);
        assert_eq!(tier_from(None, None), Tier::Broad);
    }

    #[test]
    fn a_set_variable_matching_the_nextest_profile_is_fine() {
        assert_eq!(tier_from(Some("all"), Some("all")), Tier::All);
        assert_eq!(tier_from(Some("quick"), Some("quick")), Tier::Quick);
        assert_eq!(tier_from(Some("broad"), Some("broad")), Tier::Broad);
        assert_eq!(tier_from(Some(""), Some("broad")), Tier::Broad);
        assert_eq!(tier_from(Some("lane"), Some("lane-search")), Tier::Lane);
    }

    #[test]
    fn the_default_profile_lets_the_variable_choose_the_tier() {
        assert_eq!(tier_from(Some("quick"), Some("default")), Tier::Quick);
        assert_eq!(tier_from(Some("all"), Some("default")), Tier::All);
        assert_eq!(tier_from(Some("lane"), Some("default")), Tier::Lane);
        assert_eq!(tier_from(Some("lane"), None), Tier::Lane);
        assert_eq!(tier_from(Some("broad"), None), Tier::Broad);
    }

    #[test]
    #[should_panic(expected = "STITCHWORT_TIER=quick says quick but NEXTEST_PROFILE=all says all")]
    fn a_tier_that_disagrees_with_the_nextest_profile_panics() {
        tier_from(Some("quick"), Some("all"));
    }

    #[test]
    fn the_heavy_profile_is_the_all_tier() {
        assert_eq!(tier_from(None, Some("all-heavy")), Tier::All);
        assert_eq!(tier_from(Some("all"), Some("all-heavy")), Tier::All);
    }

    #[test]
    #[should_panic(expected = "NEXTEST_PROFILE=ful")]
    fn an_unknown_nextest_profile_panics() {
        tier_from(None, Some("ful"));
    }

    // The names below hash to the residues the tests need: `example-0` to
    // `example-3` cover every residue mod 4, and `example-0` to `example-7`
    // every residue mod 8.
    const EXAMPLES: [&str; 8] = [
        "example-0",
        "example-1",
        "example-2",
        "example-3",
        "example-4",
        "example-5",
        "example-6",
        "example-7",
    ];

    #[test]
    fn adding_an_item_does_not_change_another_items_tier_sample() {
        let before = EXAMPLES[..5].to_vec();
        let mut after = before.clone();
        after.insert(0, "added-at-the-start");
        after.push("added-at-the-end");
        for seed in 0..8 {
            let was = tier_sample_by_at(before.clone(), 1, seed, Tier::Quick, |name| *name);
            let now = tier_sample_by_at(after.clone(), 1, seed, Tier::Quick, |name| *name);
            for name in &before {
                assert_eq!(
                    was.contains(name),
                    now.contains(name),
                    "{name} at seed {seed}: before {was:?}, after {now:?}"
                );
            }
        }
    }

    #[test]
    fn a_tier_sample_chooses_every_item_once_over_a_stride_of_seeds() {
        for start in 0..16 {
            let mut seen = [0usize; EXAMPLES.len()];
            for seed in start..start + EXAMPLES.len() as u64 {
                for name in tier_sample_by_at(EXAMPLES.to_vec(), 2, seed, Tier::Quick, |name| *name)
                {
                    let index = EXAMPLES.iter().position(|e| e == &name).unwrap();
                    seen[index] += 1;
                }
            }
            assert_eq!(seen, [1; EXAMPLES.len()], "from seed {start}: {seen:?}");
        }
    }

    #[test]
    fn a_non_empty_list_has_a_non_empty_tier_sample() {
        for len in 1..=EXAMPLES.len() {
            let items = EXAMPLES[..len].to_vec();
            for seed in 0..16 {
                let sample = tier_sample_by_at(items.clone(), 1, seed, Tier::Quick, |name| *name);
                assert!(!sample.is_empty(), "{len} items at seed {seed}");
            }
        }
    }

    #[test]
    fn the_all_tier_takes_every_item_in_its_tier_sample() {
        let sample = tier_sample_by_at(EXAMPLES.to_vec(), 8, 3, Tier::All, |name| *name);
        assert_eq!(sample, EXAMPLES);
    }

    #[test]
    fn a_part_keeps_the_brackets_the_parser_left_out_of_its_span() {
        let text = "a && (f x).y == 2 && g (z) == 1";
        // `f x).y == 2` is the span the parser gives; `g (z` likewise.
        let first = text.find("f x").unwrap();
        let range = first..text.find(" &&").map(|_| 17).unwrap();
        assert_eq!(&text[balanced_range(text, range)], "(f x).y == 2");
        let second = text.find("g (z").unwrap();
        assert_eq!(&text[balanced_range(text, second..second + 4)], "g (z)");
        assert_eq!(&text[balanced_range(text, 0..4)], "a &&");
    }

    #[test]
    fn a_panicking_items_label_is_in_the_re_raised_message() {
        let items = ["one", "two", "three"];
        let panic = std::panic::catch_unwind(|| {
            par_map_labelled(
                1024 * 1024,
                &items,
                |item| item.to_string(),
                |item| {
                    assert_ne!(*item, "two", "the original message");
                },
            )
        })
        .expect_err("the item panics");
        let message = panic_message(&*panic);
        assert!(message.starts_with("two panicked: "), "{message}");
        assert!(message.contains("the original message"), "{message}");
    }

    fn session() -> Session {
        let mut session = Session::new();
        session
            .load(
                "cache-test.sw",
                "test \"passes\" := True\ntest \"fails\" := False\n",
            )
            .expect("the tests check");
        session
    }

    #[test]
    fn a_memory_cache_starts_empty_and_records_what_it_adds() {
        let session = session();
        let cache = Cache::memory([]);
        let results = session.run_tests(&cache);
        assert_eq!(results.len(), 2);
        assert!(!results.iter().any(|r| r.cached));
        let added = cache.added();
        assert_eq!(added.len(), 2);
        let modes = modes(&session.elab.ev());
        for (result, (key, outcome)) in results.iter().zip(&added) {
            assert_eq!(key, &Cache::key(&result.hash.expect("a hash"), &modes));
            assert_eq!(*outcome, result.outcome);
        }
        assert_eq!(added[0].1, Outcome::Passed);
        assert_eq!(added[1].1, Outcome::Failed);
    }

    #[test]
    fn a_memory_cache_reuses_known_results() {
        let session = session();
        let first = Cache::memory([]);
        let ran = session.run_tests(&first);
        let second = Cache::memory(first.added());
        let cached = session.run_tests(&second);
        assert!(cached.iter().all(|r| r.cached));
        assert_eq!(cached[0].outcome, ran[0].outcome);
        assert_eq!(cached[1].outcome, ran[1].outcome);
        assert!(second.added().is_empty());
    }

    #[test]
    fn a_key_for_another_modes_string_is_not_used() {
        let session = session();
        let results = session.run_tests(&Cache::disabled());
        let other: Vec<_> = results
            .iter()
            .map(|r| {
                (
                    Cache::key(&r.hash.expect("a hash"), "n0c0-other"),
                    r.outcome,
                )
            })
            .collect();
        let cache = Cache::memory(other);
        let results = session.run_tests(&cache);
        assert!(!results.iter().any(|r| r.cached));
        assert_eq!(cache.added().len(), 2);
    }
}
