//! The language server (docs/proposals/language-server.md, stage 1):
//! `stitchwort lsp`, speaking LSP on standard input and output, and the
//! playground's editor, which runs the same server in a browser worker.
//!
//! Natively, two threads. The **main thread** reads messages in order,
//! keeps each open document's text, and answers navigation requests
//! (definition, hover, references, outline, workspace symbols) at once from
//! the last published answers. The **checker thread** owns the sessions
//! (one per project, one per file on its own; they can't move between
//! threads), and after each edit re-checks the edited namespace first and
//! publishes its diagnostics, then re-checks the namespaces that use it, in
//! the background (`stitchwort_driver::live`). An edit sets the
//! cancellation flag, which stops the check running within milliseconds.
//! Proof searches (code actions on a goal) run on threads of their own.
//!
//! Without threads ([`Inline`], for the browser), the host hands the server
//! each message and lets it do its background work one piece at a time
//! between messages (a namespace's check, or a proof search).
//!
//! Files and threads live here; the engine (`live`) has neither (D498).

#[cfg(test)]
use stitchwort_test_alloc as _;

#[cfg(test)]
#[path = "../../driver/tests/support/temp_folder.rs"]
mod temp_folder;

use std::borrow::Cow;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::time::Duration;

use crossbeam_channel::{Receiver, RecvTimeoutError, Sender, TryRecvError};
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, Response};
use lsp_types::notification::Notification as _;
use lsp_types::request::Request as _;
use lsp_types::{
    CodeActionTriggerKind, DiagnosticRelatedInformation, DiagnosticSeverity, DocumentLink,
    DocumentSymbol, DocumentSymbolResponse, FoldingRange, FoldingRangeKind, GotoDefinitionResponse,
    Hover, HoverContents, Location, MarkupContent, MarkupKind, NumberOrString, Position,
    PublishDiagnosticsParams, SymbolInformation, SymbolKind, Url, WorkspaceSymbolResponse,
    notification, request,
};
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_driver::at as pos;
use stitchwort_driver::check_cache::{
    BundleRecorder, BundleStore, CheckCache, EntrySink, LAYER_CAP_BYTES, LayerBudget, LayeredStore,
    LibraryBundle, LibraryOnly,
};
use stitchwort_driver::driver::{Session, StartFault};
use stitchwort_driver::fixes::{self, FixKind};
use stitchwort_driver::library_fill::{BackgroundFill, Help};
use stitchwort_driver::live::{
    Answers, FileAnswers, LiveFile, LiveProject, LiveRef, Loc, OutlineItem, Place, Progress,
    outline_of_text,
};
use stitchwort_driver::marks as pos_marks;
use stitchwort_elab::cache::{Key, Store};
use stitchwort_syntax::{MissingCases, Severity, SourceMap};

use stitchwort_core::budget::Instant;
#[cfg(target_family = "wasm")]
use wasm::FileUrl as _;

mod arms;
pub mod complete;
mod costly;
mod held;
mod interrupt;
mod lens;
mod library_text;
mod lint_fix;
mod rename;
mod source;
mod split;
mod type_search;
use costly::Costly;
use interrupt::Interrupt;
use source::sources_hold;
pub use source::{Disk, Memory, MemoryProject, ProjectFiles, Source};

/// The URI scheme of the embedded library's files, which the client shows
/// read-only (`stitchwort-std:List/Toolkit.sw`; its text is what
/// `stitchwort std-source List/Toolkit.sw` prints).
pub const STD_SCHEME: &str = "stitchwort-std";

/// The parser's error code: a file with one keeps the last answers that parsed.
const PARSE_ERROR: &str = "E-PARSE";

/// How the server runs.
#[derive(Clone, Debug)]
pub struct Options {
    /// How long typing must pause before a check starts. The client can
    /// set it: `initializationOptions: {"debounceMs": 50}`.
    pub debounce: Duration,
    /// How long after the last edit the rest of a project (what is not
    /// being looked at, nor needed by it) waits before it is checked. The
    /// rest is checked under the edited namespace and what uses it (the
    /// cone, `LiveProject`), so a sweep typing interrupts is kept; but what
    /// uses the edited namespace is checked again at each key, and taking
    /// the cone off the stack to sweep under it means checking it again
    /// after: waiting until typing pauses leaves the worker idle between
    /// keys. The edited file's own diagnostics are not held back. Zero
    /// checks at once.
    /// The client can set it: `initializationOptions: {"sweepQuietMs": 300}`.
    pub sweep_quiet: Duration,
    /// Check only the open files of a project, what uses them and what
    /// they need, until the client sends `stitchwort/checkProject`: the
    /// playground's, where the rest of a large project costs the visitor's
    /// CPU and download for errors in files they haven't opened (SW-5433).
    /// The client can set it: `initializationOptions: {"openScope": true}`.
    pub open_scope: bool,
    /// The checker thread's stack, for the sessions' limits.
    pub stack: usize,
    /// How many checks have been stopped because an edit made them stale,
    /// of those still answering an edit (its diagnostics not yet published):
    /// not the checks of the rest of a project that follow an answer, which
    /// the next edit stops or not depending on timing. The server only adds
    /// to it; a test holds a clone to see that a stale check was cancelled,
    /// rather than timing the answer.
    pub cancellations: Arc<std::sync::atomic::AtomicUsize>,
    /// How many namespaces (or lone files) the checker has checked, for a
    /// test to see that a burst of edits is not checked once per edit.
    pub checks: Arc<std::sync::atomic::AtomicUsize>,
    /// The journal's statistics (`JournalStats`) of the project checked last,
    /// written after each check, for the measurements (`dev/measure-state`).
    pub journal: Arc<std::sync::Mutex<stitchwort_elab::JournalStats>>,
    /// How many proof searches (code actions) run at once; the rest queue,
    /// and a newer request for a document supersedes its older ones.
    pub search_workers: usize,
    /// A pause at the start of each proof search, in which a cancelled one
    /// stops: for a test to edit the document or send a request while a
    /// search is running, rather than racing it. Zero in use.
    pub search_delay: Duration,
    /// The most proof searches seen running at once, for a test.
    pub search_peak: Arc<std::sync::atomic::AtomicUsize>,
    /// How many closing proofs a search looks for before it stops trying
    /// candidates: a code action shows no more. A test sets one, so that a
    /// search ends at its first, whatever the load.
    pub search_wanted: usize,
    /// How long a code action's search may run before it gives up with what
    /// it has found. A test sets a long one, so that a loaded machine can't
    /// make it find nothing.
    pub search_time: Duration,
    /// The standard library checked ahead of time, for sessions with no
    /// check cache of their own (the playground's, `web/build.sh`): its
    /// entries are replayed instead of checking the library files again.
    /// Read when a project or file is loaded, so a host may set it after
    /// starting the server (the playground fetches it meanwhile).
    ///
    /// It may arrive in parts (`LibraryBundle::from_index`, then
    /// `add_records`): until it is whole, a project loaded starts with the
    /// library files [`Options::library_lists`] gives for it and only
    /// replays (`LiveProject::new_partial`); what would have to be
    /// elaborated waits, edits included, and goes on once the bundle is
    /// whole, at the checker's next turn.
    pub library: Arc<std::sync::OnceLock<Arc<LibraryBundle>>>,
    /// The library files (paths under `std/`) each project, by folder,
    /// starts with while [`Options::library`] isn't whole yet: the closure
    /// of what the namespaces wanted first load
    /// ([`project_library_files`]; the playground's build records one for
    /// each AoC day). Read when the project is loaded. A project with
    /// none starts with no library file, and checks only what needs none
    /// until the library is whole.
    pub library_lists: Arc<Mutex<BTreeMap<PathBuf, Vec<String>>>>,
    /// Namespaces the host's own stack ran out on (the browser's engine,
    /// SW-4862): projects loaded later leave them unchecked, reporting
    /// `E-RESOURCE`, until their text changes.
    pub exhausted: Arc<stitchwort_driver::live::Exhausted>,
    /// Told each namespace entry a project's in-memory check cache writes,
    /// with the project's folder: the playground's page keeps them, and
    /// hands them to the next worker as [`Options::restored`], so that a
    /// restart doesn't check the project again (SW-4871).
    pub entry_sink: Option<EntrySink>,
    /// Entries for the projects' in-memory check caches, by project folder
    /// (unit, key, entry), put in a project's cache when it is first loaded, or
    /// at the next tick if it is loaded already.
    pub restored: Arc<Mutex<RestoredEntries>>,
    /// For tests: every namespace entry a project's in-memory check cache
    /// (the one used with `library`) is asked for, and whether it had it.
    #[doc(hidden)]
    pub namespace_log: Option<stitchwort_driver::check_cache::StoreLog>,
    /// The editor features the user can switch off, and the search time
    /// limit; shared by every thread of the server, and changed by
    /// `workspace/didChangeConfiguration`.
    pub settings: Arc<Settings>,
    /// The client asked to be told when semantic tokens are out of date
    /// (`workspace/semanticTokens/refresh`) after a check. Set by
    /// `initialize`.
    pub refresh_tokens: bool,
    /// The client shows server-started progress
    /// (`window/workDoneProgress/create`): the proof search reports it.
    pub work_done_progress: bool,
    /// Where a search tells of the library being checked for it
    /// ([`LibraryProgress`]); `None` if the client shows no progress, or
    /// before `initialize`.
    progress_to: Option<Sender<Message>>,
    /// The same for inlay hints (`workspace/inlayHint/refresh`).
    pub refresh_hints: bool,
    /// The client can show a message with buttons
    /// (`window/showMessageRequest`): a refused rename offers "Rename
    /// anyway" that way, and recovery notices offer "Restart Server". Set by
    /// `initialize`.
    pub offer_buttons: bool,
    /// The client applies edits the server asks it to
    /// (`workspace/applyEdit`): a lint's fix with a trial is applied that
    /// way once the trial passes. Set by `initialize`.
    pub apply_edit: bool,
    /// The client can put the cursor in a document (`window/showDocument`).
    /// Set by `initialize`.
    pub show_document: bool,
    /// The members found after the last `.` completed, with the text they
    /// were found from ([`members_at`]), so that the request after the
    /// first letter typed, which asks again, doesn't check the file again.
    pub members: Arc<Mutex<Option<FoundMembers>>>,
    /// Panics to cause on purpose, for the tests of how the server recovers
    /// (nothing set in use).
    #[doc(hidden)]
    pub faults: Arc<Faults>,
    /// The projects' start-up fills ([`Settings::startup_workers`]).
    pub fills: Arc<Fills>,
    /// The projects whose library is still being checked, and whether their
    /// first answers have been published ([`Growing`]).
    growing: Arc<Mutex<BTreeMap<PathBuf, bool>>>,
    /// How many documents the checker has been told of and has yet to open,
    /// by the project they are in ([`Opening`]).
    opening: Arc<Mutex<BTreeMap<PathBuf, usize>>>,
    /// The texts of the library files open in the editor, by path under
    /// `std/`. The checker isn't told of them as edits, since it checks the
    /// library as the server read it, but a note it publishes that points
    /// into one is placed by them ([`library_text::noted`]).
    open_library: Arc<library_text::OpenTexts>,
    /// Set when the server stops for good: a library load in progress ends.
    stop: Arc<AtomicBool>,
}

/// The most threads that check the rest of the library for a project
/// ([`Growing::share`]): each comes to hold all of it.
const LIBRARY_WORKERS: usize = 3;

/// While it lives, the project at this folder is in [`Options::opening`]. It
/// goes to the checker in the [`Edit::Open`] of a document, and so ends with
/// that, whatever becomes of it: opened, in no project after all, given up in
/// a panic, or never read since the checker has stopped.
struct Opening {
    projects: Arc<Mutex<BTreeMap<PathBuf, usize>>>,
    root: PathBuf,
}

impl Opening {
    fn new(projects: &Arc<Mutex<BTreeMap<PathBuf, usize>>>, root: PathBuf) -> Self {
        *lock(projects).entry(root.clone()).or_default() += 1;
        Opening {
            projects: projects.clone(),
            root,
        }
    }
}

impl Drop for Opening {
    fn drop(&mut self) {
        let mut projects = lock(&self.projects);
        if let Some(documents) = projects.get_mut(&self.root) {
            *documents -= 1;
            if *documents == 0 {
                projects.remove(&self.root);
            }
        }
    }
}

/// While it lives, the project at this folder is in [`Options::growing`].
struct Growing {
    projects: Arc<Mutex<BTreeMap<PathBuf, bool>>>,
    root: PathBuf,
    /// The threads checking the library's files, once started.
    fill: Option<BackgroundFill>,
    /// They have been, and the rest is the checker's own to check.
    filled: bool,
}

impl Growing {
    fn new(options: &Options, root: &Path) -> Self {
        lock(&options.growing).insert(root.to_path_buf(), false);
        Growing {
            projects: options.growing.clone(),
            root: root.to_path_buf(),
            fill: None,
            filled: false,
        }
    }

    /// The project's first answers have been published: what the open file
    /// uses of the library is in the check cache.
    fn answered(&self) {
        if let Some(answered) = lock(&self.projects).get_mut(&self.root) {
            *answered = true;
        }
    }

    /// Has the library's `files` files checked on threads of their own into
    /// the check cache at `cache`, once, so that the checker, which goes on
    /// answering edits, only has to replay them: how many are ready while
    /// that goes on, `None` when it is over or not to be done.
    fn share(&mut self, options: &Options, cache: Option<PathBuf>, files: usize) -> Option<usize> {
        if self.fill.is_none() && !self.filled {
            let workers = options.settings.startup_workers().min(LIBRARY_WORKERS);
            // Another fill has the threads for now.
            if workers < 2 || options.fills.running(&self.root).is_some() {
                return None;
            }
            let cache = cache?;
            let server = options.clone();
            let help = Help {
                workers,
                stack: options.stack,
                make_session: Arc::new(move || library_session(&server)),
                make_store: Arc::new(move || Rc::new(CheckCache::at(&cache))),
            };
            self.fill = Some(BackgroundFill::start(files, &help));
        }
        let ready = (self.fill.as_ref())
            .filter(|fill| !fill.over())
            .map(BackgroundFill::ready);
        if ready.is_none() {
            self.fill = None;
            self.filled = true;
        }
        ready
    }
}

impl Drop for Growing {
    fn drop(&mut self) {
        lock(&self.projects).remove(&self.root);
    }
}

/// The start-up fills (SW-4760, docs/proposals/parallel-checking.md 9.9):
/// when a project with a check cache on disk is first loaded and the
/// `startupWorkers` setting asks for two or more, a thread fills its cache
/// with that many workers (`stitchwort_driver::parallel::fill`), reading
/// the files from disk, while the checker carries on. A checker step that
/// would check a namespace the fill may still write waits for it instead
/// (while every file is as saved), then replays its entry. Nothing is
/// published from a fill, so only the speed changes. Each project is
/// filled once in the server's life; shutting down stops the fills.
#[derive(Default)]
pub struct Fills {
    /// Set when the server stops: every fill's cancellation flag.
    cancel: Arc<AtomicBool>,
    /// The watch of each project's fill, by folder: begun, running or
    /// over.
    watches: Mutex<BTreeMap<PathBuf, Arc<stitchwort_driver::parallel::Watch>>>,
    threads: Mutex<Vec<std::thread::JoinHandle<()>>>,
    /// What each fill did, as it ended, for the tests and the log.
    pub done: Mutex<Vec<(PathBuf, stitchwort_driver::parallel::Fill)>>,
}

impl std::fmt::Debug for Fills {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Fills")
            .field("cancel", &self.cancel)
            .field("projects", &lock(&self.watches).keys().collect::<Vec<_>>())
            .finish()
    }
}

impl Fills {
    /// The watch of the fill of the project at `root`, while it may still
    /// write entries.
    fn running(&self, root: &Path) -> Option<Arc<stitchwort_driver::parallel::Watch>> {
        lock(&self.watches).get(root).filter(|w| !w.over()).cloned()
    }

    /// Stops the fills and waits for their threads: a namespace being
    /// checked is cancelled part-way and never written.
    pub fn stop(&self) {
        self.cancel.store(true, Ordering::Relaxed);
        let threads = std::mem::take(&mut *lock(&self.threads));
        for thread in threads {
            let _ = thread.join();
        }
    }

    /// Starts filling the check cache at `cache` of the project at `root`
    /// with `workers` workers, unless it was filled before or the server
    /// is stopping.
    fn start(
        &self,
        options: &Options,
        root: &Path,
        name: &str,
        files: Box<dyn stitchwort_driver::project::Files + Send + Sync>,
        cache: PathBuf,
        workers: usize,
    ) {
        if self.cancel.load(Ordering::Relaxed) {
            return;
        }
        let watch = {
            let mut watches = lock(&self.watches);
            if watches.contains_key(root) {
                return;
            }
            let watch = Arc::new(stitchwort_driver::parallel::Watch::default());
            watches.insert(root.to_path_buf(), watch.clone());
            watch
        };
        let (root, name, stack) = (root.to_path_buf(), name.to_string(), options.stack);
        let (cancel, options) = (self.cancel.clone(), options.clone());
        let thread = std::thread::Builder::new()
            .name("stitchwort-fill".into())
            .stack_size(stack)
            .spawn(move || {
                let began = std::time::Instant::now();
                let make_session = |_: usize| session_for(&options);
                let make_store = || -> Rc<dyn Store> { Rc::new(CheckCache::at(&cache)) };
                let jobs = stitchwort_driver::parallel::Jobs {
                    count: workers,
                    stack,
                    make_session: &make_session,
                    make_store: &make_store,
                    seed: None,
                    statements_first: true,
                    cancel: Some(cancel),
                    free_sessions: true,
                    watch: Some(&watch),
                };
                // A panic ends the fill (its watch too), not the server:
                // the checker checks what it didn't write.
                let fill = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    stitchwort_driver::parallel::fill(
                        &*files,
                        &name,
                        &stitchwort_driver::project::Target::Everything,
                        &jobs,
                    )
                }));
                match fill {
                    Ok(fill) => {
                        eprintln!(
                            "stitchwort lsp: {}: start-up fill, {} workers: {} namespaces \
                             had entries, {} filled, {} left, in {:.1} s",
                            root.display(),
                            fill.workers,
                            fill.found,
                            fill.filled,
                            fill.left,
                            began.elapsed().as_secs_f64()
                        );
                        lock(&options.fills.done).push((root, fill));
                    }
                    Err(_) => eprintln!(
                        "stitchwort lsp: {}: the start-up fill stopped after an internal \
                         error; the checker checks the rest",
                        root.display()
                    ),
                }
            });
        if let Ok(thread) = thread {
            lock(&self.threads).push(thread);
        }
    }
}

/// The user's settings (D3468), as the client sends them in
/// `initializationOptions` and `workspace/didChangeConfiguration`:
///
/// ```json
/// {"inlayHints": {"letTypes": true}, "codeLens": {"run": true},
///  "proofSearch": {"enabled": true, "timeLimitMs": 5000},
///  "semanticColours": true, "startupWorkers": "auto"}
/// ```
///
/// Every feature is on until switched off, `startupWorkers` too
/// (SW-4760, SW-4783): how many workers fill a project's check cache when
/// the project is opened, `"off"`, `"auto"` (the default,
/// [`stitchwort_driver::parallel::auto_jobs`]) or a number; read when a
/// project is loaded. A key left out keeps its value.
/// A feature the server advertised stays advertised and answers with
/// nothing when it is off, so no dynamic registration is needed.
pub struct Settings {
    inlay_hints: AtomicBool,
    code_lens: AtomicBool,
    proof_search: AtomicBool,
    semantic_colours: AtomicBool,
    /// The time limit of a code action's search; zero for
    /// [`Options::search_time`].
    search_time_ms: AtomicU64,
    /// The client can be asked to refresh what it draws from the server.
    refresh_lenses: AtomicBool,
    /// The workers of a project's start-up fill; fewer than two is none.
    startup_workers: std::sync::atomic::AtomicUsize,
}

impl Default for Settings {
    fn default() -> Self {
        Settings {
            inlay_hints: AtomicBool::new(true),
            code_lens: AtomicBool::new(true),
            proof_search: AtomicBool::new(true),
            semantic_colours: AtomicBool::new(true),
            search_time_ms: AtomicU64::new(0),
            refresh_lenses: AtomicBool::new(false),
            startup_workers: std::sync::atomic::AtomicUsize::new(
                startup_workers(&serde_json::Value::from("auto")).unwrap_or(0),
            ),
        }
    }
}

impl Settings {
    fn on(flag: &AtomicBool) -> bool {
        flag.load(Ordering::Relaxed)
    }

    /// Takes the settings in `value` (the section above, or a client's
    /// `{"stitchwort": section}` around it); returns whether any changed.
    pub fn apply(&self, value: &serde_json::Value) -> bool {
        let value = value.get("stitchwort").unwrap_or(value);
        let mut changed = false;
        let mut flag = |target: &AtomicBool, pointer: &str| {
            if let Some(v) = value.pointer(pointer).and_then(serde_json::Value::as_bool) {
                changed |= target.swap(v, Ordering::Relaxed) != v;
            }
        };
        flag(&self.inlay_hints, "/inlayHints/letTypes");
        flag(&self.code_lens, "/codeLens/run");
        flag(&self.proof_search, "/proofSearch/enabled");
        flag(&self.semantic_colours, "/semanticColours");
        if let Some(ms) = value
            .pointer("/proofSearch/timeLimitMs")
            .and_then(serde_json::Value::as_u64)
        {
            changed |= self.search_time_ms.swap(ms, Ordering::Relaxed) != ms;
        }
        if let Some(workers) = value.get("startupWorkers").and_then(startup_workers) {
            changed |= self.startup_workers.swap(workers, Ordering::Relaxed) != workers;
        }
        changed
    }

    /// How many workers fill a project's check cache when it is loaded:
    /// none if fewer than two.
    pub fn startup_workers(&self) -> usize {
        self.startup_workers.load(Ordering::Relaxed)
    }

    /// The time limit set, if any.
    fn search_time(&self) -> Option<u64> {
        Some(self.search_time_ms.load(Ordering::Relaxed)).filter(|&ms| ms > 0)
    }
}

impl std::fmt::Debug for Settings {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Settings")
            .field("inlay_hints", &Self::on(&self.inlay_hints))
            .field("code_lens", &Self::on(&self.code_lens))
            .field("proof_search", &Self::on(&self.proof_search))
            .field("semantic_colours", &Self::on(&self.semantic_colours))
            .field("search_time_ms", &self.search_time())
            .field("startup_workers", &self.startup_workers())
            .finish()
    }
}

/// The `startupWorkers` setting's value as a number of workers: `"off"`,
/// `false` or 0 for none, `"auto"` for [`auto_jobs`](stitchwort_driver::parallel::auto_jobs),
/// or a number (as a string too, as `STITCHWORT_STARTUP_WORKERS` gives
/// it). `None` for anything else, which keeps the setting as it was.
pub fn startup_workers(value: &serde_json::Value) -> Option<usize> {
    match value {
        serde_json::Value::Bool(false) => Some(0),
        serde_json::Value::Number(n) => n.as_u64().map(|n| n as usize),
        serde_json::Value::String(s) => match s.trim() {
            "off" => Some(0),
            "auto" => Some(stitchwort_driver::parallel::auto_jobs()),
            n => n.parse().ok(),
        },
        _ => None,
    }
}

/// Panics a test asks the server to cause ([`Options::faults`]). A relaxed
/// load per search or request when nothing is set.
#[doc(hidden)]
#[derive(Debug, Default)]
pub struct Faults {
    /// How many of the next proof searches panic before they start.
    pub search_panics: std::sync::atomic::AtomicUsize,
    /// A request method answered on the main thread that panics, once.
    pub request_panic: Mutex<Option<String>>,
    /// The checker's next steps of the workspace holding this file panic,
    /// this many times (`usize::MAX`: always).
    pub checker_panic: Mutex<Option<(PathBuf, usize)>>,
    /// Loading the project in this folder panics, every time.
    pub load_panic: Mutex<Option<PathBuf>>,
    /// Indexing the library for the project in this folder panics, this many
    /// times.
    pub library_panic: Mutex<Option<(PathBuf, usize)>>,
    /// Reading the configuration of the project in this folder (to place a
    /// file) panics, this many times.
    pub sources_panic: Mutex<Option<(PathBuf, usize)>>,
    /// Applying the next edits to this file panics, this many times.
    pub apply_panic: Mutex<Option<(PathBuf, usize)>>,
    /// The project in this folder can't be read, every time, though its
    /// configuration can: as when a source folder it lists is missing.
    pub project_unreadable: Mutex<Option<PathBuf>>,
    /// Telling the projects which files the client asked for
    /// (`stitchwort/focus`) panics while it asked for this file, this many
    /// times: a panic no workspace can be blamed for.
    pub focus_panic: Mutex<Option<(PathBuf, usize)>>,
    /// How many of the next search worker threads fail to start, as when
    /// the system has no threads left.
    pub worker_spawn_failures: std::sync::atomic::AtomicUsize,
}

impl Faults {
    fn worker_spawn_fails_now(&self) -> bool {
        self.worker_spawn_failures
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1))
            .is_ok()
    }

    fn search_panics_now(&self) -> bool {
        self.search_panics
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1))
            .is_ok()
    }

    fn checker_panics_now(&self, workspace: &Path) -> bool {
        let mut armed = lock(&self.checker_panic);
        let Some((file, left)) = armed.as_mut() else {
            return false;
        };
        if !file.starts_with(workspace) || *left == 0 {
            return false;
        }
        if *left != usize::MAX {
            *left -= 1;
        }
        true
    }

    fn library_panics_now(&self, dir: &Path) -> bool {
        Self::counted(&self.library_panic, dir)
    }

    fn sources_panics_now(&self, dir: &Path) -> bool {
        Self::counted(&self.sources_panic, dir)
    }

    fn apply_panics_now(&self, file: &Path) -> bool {
        Self::counted(&self.apply_panic, file)
    }

    /// Whether `path` is the one `armed` names and has panics left, using
    /// one.
    fn counted(armed: &Mutex<Option<(PathBuf, usize)>>, path: &Path) -> bool {
        let mut armed = lock(armed);
        match armed.as_mut() {
            Some((armed, left)) if armed == path && *left > 0 => {
                if *left != usize::MAX {
                    *left -= 1;
                }
                true
            }
            _ => false,
        }
    }

    fn load_panics_now(&self, dir: &Path) -> bool {
        lock(&self.load_panic).as_deref() == Some(dir)
    }

    fn project_unreadable(&self, dir: &Path) -> bool {
        lock(&self.project_unreadable).as_deref() == Some(dir)
    }

    fn focus_panics_now(&self, also: &[PathBuf]) -> bool {
        also.iter()
            .any(|path| Self::counted(&self.focus_panic, path))
    }

    fn request_panics_now(&self, method: &str) -> bool {
        let mut armed = lock(&self.request_panic);
        if armed.as_deref() == Some(method) {
            *armed = None;
            return true;
        }
        false
    }
}

/// The members found for a document text (see [`Options::members`]).
pub type FoundMembers = (String, Vec<stitchwort_driver::live::ScopeName>);

/// [`Options::restored`]'s entries: (unit, key, entry), by project folder.
pub type RestoredEntries = BTreeMap<PathBuf, Vec<(String, Key, Vec<u8>)>>;

impl Options {
    /// Whether the project at `root` has published its first answers, while
    /// its library is still being checked; `None` when it isn't.
    fn growing(&self, root: &Path) -> Option<bool> {
        lock(&self.growing).get(root).copied()
    }

    pub fn new(stack: usize) -> Self {
        Options {
            debounce: Duration::from_millis(100),
            sweep_quiet: Duration::ZERO,
            open_scope: false,
            stack,
            cancellations: Arc::default(),
            checks: Arc::default(),
            journal: Arc::default(),
            search_workers: 1,
            search_delay: Duration::ZERO,
            search_peak: Arc::default(),
            search_wanted: 3,
            search_time: Duration::from_secs(5),
            library: Arc::default(),
            library_lists: Arc::default(),
            exhausted: Arc::default(),
            entry_sink: None,
            restored: Arc::default(),
            namespace_log: None,
            settings: Arc::default(),
            refresh_tokens: false,
            work_done_progress: false,
            progress_to: None,
            refresh_hints: false,
            offer_buttons: false,
            apply_edit: false,
            show_document: false,
            members: Arc::default(),
            faults: Arc::default(),
            fills: Arc::default(),
            growing: Arc::default(),
            opening: Arc::default(),
            open_library: Arc::default(),
            stop: Arc::default(),
        }
    }
}

/// Serves LSP on standard input and output until the client says exit.
pub fn run_stdio(options: Options) -> Result<(), String> {
    let (connection, io_threads) = Connection::stdio();
    serve(connection, options)?;
    io_threads.join().map_err(|e| e.to_string())
}

/// What the server advertises in its reply to `initialize`.
pub fn capabilities() -> serde_json::Value {
    serde_json::json!({
        "textDocumentSync": {
            "openClose": true,
            "change": 1,
            "save": { "includeText": true }
        },
        "definitionProvider": true,
        "documentLinkProvider": true,
        "hoverProvider": true,
        "completionProvider": { "triggerCharacters": ["(", "[", "."] },
        "signatureHelpProvider": { "triggerCharacters": ["(", "[", " "] },
        "inlayHintProvider": true,
        "semanticTokensProvider": {
            "legend": {
                "tokenTypes": pos_marks::TOKEN_TYPES,
                "tokenModifiers": pos_marks::TOKEN_MODIFIERS,
            },
            "full": true,
        },
        "selectionRangeProvider": true,
        "experimental": { "hoverRange": true },
        "referencesProvider": true,
        "documentSymbolProvider": true,
        "foldingRangeProvider": true,
        "codeLensProvider": { "resolveProvider": false },
        "workspaceSymbolProvider": true,
        "documentFormattingProvider": true,
        "documentRangeFormattingProvider": true,
        "codeActionProvider": { "codeActionKinds": ["quickfix", "refactor.rewrite", FIX_ALL_KIND] },
        "renameProvider": { "prepareProvider": true },
        "executeCommandProvider": { "commands": [rename::RENAME_ANYWAY, lint_fix::LINT_FIX, SEARCH_PROOF, SELECT_RANGE, costly::WORK_OUT] }
    })
}

/// The reply to `initialize`, and whether the client applies versioned
/// `documentChanges` edits; the client's options go into `options`.
fn initialize(params: &serde_json::Value, options: &mut Options) -> (serde_json::Value, bool) {
    if let Some(ms) = params
        .pointer("/initializationOptions/debounceMs")
        .and_then(serde_json::Value::as_u64)
    {
        options.debounce = Duration::from_millis(ms);
    }
    if let Some(ms) = params
        .pointer("/initializationOptions/sweepQuietMs")
        .and_then(serde_json::Value::as_u64)
    {
        options.sweep_quiet = Duration::from_millis(ms);
    }
    if let Some(on) = params
        .pointer("/initializationOptions/openScope")
        .and_then(serde_json::Value::as_bool)
    {
        options.open_scope = on;
    }
    if let Some(settings) = params.get("initializationOptions") {
        options.settings.apply(settings);
    }
    let supports = |pointer: &str| {
        params
            .pointer(pointer)
            .and_then(serde_json::Value::as_bool)
            .unwrap_or(false)
    };
    options.refresh_tokens = supports("/capabilities/workspace/semanticTokens/refreshSupport");
    options.work_done_progress = supports("/capabilities/window/workDoneProgress");
    options.refresh_hints = supports("/capabilities/workspace/inlayHint/refreshSupport");
    options.settings.refresh_lenses.store(
        supports("/capabilities/workspace/codeLens/refreshSupport"),
        Ordering::Relaxed,
    );
    options.offer_buttons = params.pointer("/capabilities/window/showMessage").is_some();
    options.apply_edit = supports("/capabilities/workspace/applyEdit");
    options.show_document = supports("/capabilities/window/showDocument/support");
    let document_changes = params
        .pointer("/capabilities/workspace/workspaceEdit/documentChanges")
        .and_then(serde_json::Value::as_bool)
        .unwrap_or(false);
    let reply = serde_json::json!({
        "capabilities": capabilities(),
        "serverInfo": { "name": "stitchwort", "version": env!("CARGO_PKG_VERSION") }
    });
    (reply, document_changes)
}

/// Serves LSP on `connection`, from `initialize` to `exit`, reading files
/// from the disk.
pub fn serve(connection: Connection, options: Options) -> Result<(), String> {
    serve_from(connection, options, Arc::new(Disk::default()))
}

/// How often the checker, waiting for a start-up fill to write the
/// namespace it would check next, looks again.
const FILL_POLL: Duration = Duration::from_millis(20);

/// The parser's stack budget for an outline made on the request thread,
/// which is not the checker's big-stack thread; deeper text is cut short.
const OUTLINE_STACK: usize = 512 * 1024;

/// The folder the client opened: its first workspace folder, or its root.
fn workspace_folder(params: &serde_json::Value) -> Option<PathBuf> {
    let uri = params
        .pointer("/workspaceFolders/0/uri")
        .or_else(|| params.get("rootUri"))?
        .as_str()?;
    Url::parse(uri).ok()?.to_file_path().ok()
}

/// [`serve`], reading files from `source`.
pub fn serve_from(
    connection: Connection,
    mut options: Options,
    source: Arc<dyn Source>,
) -> Result<(), String> {
    let (id, params) = connection.initialize_start().map_err(|e| e.to_string())?;
    let (reply, document_changes) = initialize(&params, &mut options);
    connection
        .initialize_finish(id, reply)
        .map_err(|e| e.to_string())?;
    options.progress_to = (options.work_done_progress).then(|| connection.sender.clone());

    // The standard library is setup: find it now, and if it isn't there,
    // tell the editor why and stop, rather than panicking when a check asks
    // for it.
    if let Err(e) = stitchwort_elab::load_std_text() {
        let n = Notification::new(
            "window/showMessage".to_string(),
            serde_json::json!({ "type": lsp_types::MessageType::ERROR, "message": e }),
        );
        let _ = connection.sender.send(n.into());
        return Err(e);
    }

    held::install();

    // The library's name index comes from the user's library cache, or
    // failing that the first workspace folder's cache, when it has one, before
    // any session asks for it. The index is
    // keyed by the library's text and made once per process, and the
    // library is read once at start (above), so nothing it names can go
    // stale while the server runs. The core comes from the same cache, on
    // an exact match only (SW-4814).
    let shared = stitchwort_driver::library_cache::shared_folder();
    let workspace = || workspace_folder(&params).and_then(|dir| source.file_cache(&dir));
    if let Some(cache) = shared.or_else(workspace) {
        stitchwort_driver::check_cache::use_std_index_cache(&cache);
        stitchwort_driver::check_cache::use_core_cache(&cache, false);
    }

    let nav = Arc::new(RwLock::new(Nav::default()));
    let cancel = Arc::new(Interrupt::default());
    let (to_checker, edits) = crossbeam_channel::unbounded();
    let notices = Arc::new(Notices::new(
        connection.sender.clone(),
        options.offer_buttons,
    ));
    let checker = {
        let nav = nav.clone();
        let cancel = cancel.clone();
        let sender = connection.sender.clone();
        let options = options.clone();
        let source = source.clone();
        let notices = notices.clone();
        std::thread::Builder::new()
            .name("stitchwort-checker-supervisor".into())
            .spawn(move || keep_checker(options, source, sender, nav, cancel, edits, notices))
            .map_err(|e| e.to_string())?
    };
    let searches = Arc::new(Searches::default());
    let (to_searches, jobs) = crossbeam_channel::unbounded::<SearchJob>();
    let worker_count = options.search_workers.max(1);
    searches.supervisors.store(worker_count, Ordering::SeqCst);
    let workers = (0..worker_count)
        .map(|n| {
            let jobs = jobs.clone();
            let sender = connection.sender.clone();
            let searches = searches.clone();
            let options = options.clone();
            let source = source.clone();
            let notices = notices.clone();
            std::thread::Builder::new()
                .name(format!("stitchwort-search-supervisor-{n}"))
                .spawn(move || {
                    keep_search_worker(n, jobs, sender, searches, options, source, notices)
                })
                .map_err(|e| e.to_string())
        })
        .collect::<Result<Vec<_>, _>>()?;
    drop(jobs);
    let main = Main {
        connection,
        source,
        nav,
        cancel,
        to_checker,
        texts: Default::default(),
        open_library: options.open_library.clone(),
        library_outline: Default::default(),
        formatter_bugs: Default::default(),
        searches,
        to_searches,
        opening: options.opening.clone(),
        document_changes,
        apply_edit: options.apply_edit,
        show_document: options.show_document,
        faults: options.faults.clone(),
        notices,
        settings: options.settings.clone(),
        refreshes: AtomicU64::new(0),
        refresh_tokens: AtomicBool::new(options.refresh_tokens),
        work_done_progress: options.work_done_progress,
        refresh_hints: AtomicBool::new(options.refresh_hints),
    };
    let result = main.run();
    // Stops the check in progress; the checker then sees the channel closed.
    main.cancel.for_good();
    options.stop.store(true, Ordering::Relaxed);
    // Searches running or queued stop, so the workers joined below aren't
    // waited for until a search's time limit, or a cold library load, ends.
    for pending in lock(&main.searches.pending).values() {
        pending.cancel.store(true, Ordering::Relaxed);
    }
    options.fills.stop();
    drop(main);
    for worker in workers {
        let _ = worker.join();
    }
    checker
        .join()
        .map_err(|_| "the checker thread panicked".to_string())?;
    result
}

// ---- what the checker publishes -----------------------------------------

/// The answers published, by workspace (a project's folder, or a file on
/// its own).
#[derive(Default)]
struct Nav {
    workspaces: BTreeMap<PathBuf, WorkspaceNav>,
    /// The open goals last published for each file (kept ones included):
    /// what `stitchwort/goalAt` answers from.
    goals: HashMap<Url, Vec<pos::Goal>>,
}

/// What a request is answered from ([`Main::nav_for`]).
enum NavFor<'a> {
    /// What the checker published.
    Checked(std::sync::RwLockReadGuard<'a, Nav>),
    /// What holds for the open text of a library file that isn't this
    /// server's.
    OpenText(Box<Nav>),
}

impl std::ops::Deref for NavFor<'_> {
    type Target = Nav;

    fn deref(&self) -> &Nav {
        match self {
            NavFor::Checked(nav) => nav,
            NavFor::OpenText(nav) => nav,
        }
    }
}

#[derive(Default)]
struct WorkspaceNav {
    /// Whether the key is a project's folder (else a file's path).
    project: bool,
    files: BTreeMap<Place, FileAnswers>,
    /// For a file whose text doesn't parse now: the answers of the last
    /// check in which it did, for completing in the declaration being
    /// typed, which the check now has nothing for.
    parsed: BTreeMap<Place, FileAnswers>,
    /// Each source file's outline from its syntax alone, by path: covers
    /// the namespaces not checked yet (a file checked is in `files`).
    outlines: BTreeMap<String, Vec<OutlineItem>>,
    /// The project's own answers are in `files`, and the library files'
    /// aren't yet: indexing the whole library takes seconds, so the
    /// project's diagnostics are published first. A request that reads the
    /// library files' answers ([`wants_library`]) has the checker store them
    /// before it is answered.
    library_due: bool,
    /// The library files' answers are in `files`. They never change, so
    /// they are stored once, whatever is checked or loaded again.
    library_stored: bool,
}

impl WorkspaceNav {
    /// Stores the answers for `place`, keeping the last ones that parsed
    /// while it doesn't.
    fn store(&mut self, place: Place, file: FileAnswers) {
        let broken = |f: &FileAnswers| f.diagnostics.iter().any(|d| d.code == PARSE_ERROR);
        if !broken(&file) {
            self.parsed.remove(&place);
        } else if let Some(old) = self.files.remove(&place)
            && !broken(&old)
        {
            self.parsed.insert(place.clone(), old);
        }
        self.files.insert(place, file);
    }

    fn uri(&self, root: &Path, place: &Place) -> Option<Url> {
        match place {
            Place::Library(std) => library_uri(std),
            Place::Program(path) if self.project => {
                let mut full = root.to_path_buf();
                full.extend(path.split('/'));
                Url::from_file_path(full).ok()
            }
            Place::Program(path) => Url::from_file_path(path).ok(),
        }
    }

    fn location(&self, root: &Path, loc: &Loc) -> Option<Location> {
        Some(Location::new(self.uri(root, &loc.place)?, range(loc.range)))
    }
}

fn range([l1, c1, l2, c2]: [u32; 4]) -> lsp_types::Range {
    lsp_types::Range::new(Position::new(l1, c1), Position::new(l2, c2))
}

/// The library file a `stitchwort-std:` URI names (`List/Toolkit.sw`), or a
/// `file:` URI inside the directory the library was read from.
fn std_path(uri: &Url) -> Option<String> {
    if uri.scheme() == STD_SCHEME {
        return Some(uri.path().trim_start_matches('/').to_string());
    }
    let dir = stitchwort_elab::std_text().dir.as_deref()?;
    let relative = uri.to_file_path().ok()?.strip_prefix(dir).ok()?.to_owned();
    let parts: Vec<&str> = relative.iter().filter_map(|c| c.to_str()).collect();
    let path = parts.join("/");
    // Only files the library has: the core's and the library's.
    let stitchwort = stitchwort_elab::core_layout()
        .iter()
        .map(|(p, _)| *p)
        .chain(stitchwort_elab::library_files().iter().map(|(p, _)| *p))
        .any(|p| p == path);
    stitchwort.then_some(path)
}

/// Where a library file is opened: its real file when the library was read
/// from a directory, else a `stitchwort-std:` document the server serves.
fn library_uri(std: &str) -> Option<Url> {
    if let Some(dir) = stitchwort_elab::std_text().dir.as_deref() {
        let mut full = dir.to_path_buf();
        full.extend(std.split('/'));
        if let Ok(uri) = Url::from_file_path(full) {
            return Some(uri);
        }
    }
    Url::parse(&format!("{STD_SCHEME}:{std}")).ok()
}

// ---- the main thread -----------------------------------------------------

/// What the main thread tells the checker.
enum Edit {
    /// A document is open with this text. `opening` holds its project's
    /// searches back until this is applied.
    Open {
        path: PathBuf,
        text: String,
        version: i32,
        opening: Option<Opening>,
    },
    Change {
        path: PathBuf,
        text: String,
        version: i32,
    },
    Close {
        path: PathBuf,
    },
    /// Saved: the file on disk now has this text.
    Saved {
        path: PathBuf,
        text: Option<String>,
    },
    /// Changed on disk (created, changed or deleted).
    Disk {
        path: PathBuf,
    },
    /// Files whose diagnostics the client wants next (`stitchwort/focus`).
    Focus {
        paths: Vec<PathBuf>,
    },
    /// Check all of every project from now on (`stitchwort/checkProject`).
    Whole,
    /// A request about renaming, answered by the checker.
    Rename(rename::RenameJob),
    /// Store the library files' answers of every workspace that waits for
    /// them ([`WorkspaceNav::library_due`]), then drop the sender: the
    /// main thread waits for that before it answers a request that reads
    /// them.
    Library(Sender<()>),
    /// The library file with this path under `std/` has another text, open or
    /// on disk, or was closed: the notes that point into it may have moved.
    LibraryText(String),
}

impl Edit {
    /// Whether the main thread stops the checker's work for it
    /// ([`Main::edit`]).
    fn interrupts(&self) -> bool {
        !matches!(
            self,
            Edit::Saved { .. } | Edit::Rename(_) | Edit::Library(_) | Edit::LibraryText(_)
        )
    }

    /// The file the edit is about.
    fn path(&self) -> Option<&Path> {
        match self {
            Edit::Open { path, .. }
            | Edit::Change { path, .. }
            | Edit::Close { path }
            | Edit::Saved { path, .. }
            | Edit::Disk { path } => Some(path),
            Edit::Rename(job) => job.path(),
            Edit::Focus { .. } | Edit::Whole | Edit::Library(_) | Edit::LibraryText(_) => None,
        }
    }
}

/// A proof search for a code action, queued for a worker.
struct SearchJob {
    id: lsp_server::RequestId,
    pending: Arc<PendingSearch>,
    /// The document version the search is computed from.
    version: i32,
    /// The generation of the server's other search inputs when the job was
    /// queued: a panic is remembered for those inputs only.
    generation: u64,
    search: Search,
}

/// A proof search, as data: what a worker needs to run it, natively a
/// thread of the pool, in the browser a second worker (as JSON,
/// [`Inline::take_searches`], [`Searcher`]).
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Search {
    uri: Url,
    target: SearchTarget,
    kind: SearchKind,
    /// The user's time limit for a code action's search, in milliseconds,
    /// when set ([`Settings`]): carried here because a browser's search
    /// worker has no settings of its own.
    #[serde(default)]
    time_ms: Option<u64>,
}

#[derive(serde::Serialize, serde::Deserialize)]
enum SearchKind {
    /// What closes the goal at `range` ([`SEARCH_PROOF`]), as
    /// `{version, range, proofs: [{title, newText}], timeLimitMs}`, for the
    /// document at `version`, the search having had `timeLimitMs`.
    Proofs {
        range: lsp_types::Range,
        version: i32,
    },
    /// The context at a position ([`Main::context_at`]).
    ContextAt { line: u32, character: u32 },
    /// The code action `action` with its edit, if it comes to one, after the
    /// quick fixes `fixes` already found: for a client that can't have it
    /// worked out once it is picked.
    WorkedOut {
        action: Costly,
        versioned: Option<i32>,
        fixes: serde_json::Value,
    },
    /// The code action picked ([`costly::WORK_OUT`]): the action with its
    /// edit, or `{why}`, what the user is told instead.
    Picked {
        action: Costly,
        versioned: Option<i32>,
    },
    /// Splitting a variable at the `?` at `hole`: just `only` when set,
    /// else every variable ([`hole_splits`]), after the quick fixes
    /// `fixes` already found and before `last`, the "Search for a proof"
    /// action, which closes the list.
    SplitHole {
        hole: Position,
        only: Option<String>,
        versioned: Option<i32>,
        fixes: serde_json::Value,
        last: Option<serde_json::Value>,
    },
    /// What can follow the `.` at byte `dot`, after `wanted` bytes of a
    /// name typed ([`Main::member_completion`]).
    Members { dot: usize, wanted: usize },
    /// A search by type from the document (`stitchwort/search`): `query` in
    /// `stitchwort search`'s syntax, at most `limit` results.
    Types {
        query: String,
        limit: usize,
        rewrite: bool,
    },
}

impl Search {
    /// What was asked, as text, to tell one search of a document from
    /// another.
    fn key(&self) -> String {
        serde_json::to_string(&self.kind).unwrap_or_default()
    }

    /// Whether it has to wait while the library of its project is still
    /// being checked: until all of it is, for a search among the library's
    /// declarations, which this thread would otherwise check from source
    /// too, at the same time, in a second session. What is asked of a place
    /// in the file needs only what the file uses, and that is ready once the
    /// project's first answers are. Any of them waits for the checker to
    /// open the project, which is when it is known whether the library is
    /// there.
    fn waits(&self, options: &Options) -> bool {
        let Some((root, ..)) = &self.target.project else {
            return false;
        };
        if lock(&options.opening).contains_key(root) {
            return true;
        }
        let growing = options.growing(root);
        match self.kind {
            SearchKind::ContextAt { .. }
            | SearchKind::Members { .. }
            | SearchKind::WorkedOut { .. }
            | SearchKind::Picked { .. }
            | SearchKind::SplitHole { .. } => growing == Some(false),
            SearchKind::Proofs { .. } | SearchKind::Types { .. } => growing.is_some(),
        }
    }

    /// The answer: the code actions, or the context, or null, with the
    /// stack and the check cache of `server`, and as many closing proofs as
    /// it wants.
    fn run(
        self,
        server: &Options,
        source: &dyn Source,
        cancel: Arc<AtomicBool>,
    ) -> serde_json::Value {
        let Search {
            uri,
            target,
            kind,
            time_ms,
        } = self;
        match kind {
            SearchKind::Proofs { range, version } => {
                let mut options = pos::action_options(server.search_wanted);
                options.time = time_ms.map_or(server.search_time, Duration::from_millis);
                let found = match target.project.clone() {
                    Some((root, relative, open)) => project_closing_actions(
                        server, source, &root, &relative, open, range, cancel, &options,
                    ),
                    None => closing_actions(
                        server,
                        source,
                        &target.path,
                        &target.text,
                        range,
                        cancel,
                        &options,
                    ),
                };
                let proofs: Vec<_> = (found.unwrap_or_default().iter())
                    .map(|a| serde_json::json!({"title": a.title, "newText": a.new_text}))
                    .collect();
                serde_json::json!({
                    "version": version,
                    "range": range,
                    "proofs": proofs,
                    "timeLimitMs": options.time.as_millis() as u64,
                })
            }
            SearchKind::SplitHole {
                hole,
                only,
                versioned,
                fixes,
                last,
            } => {
                let text = target.text.clone();
                let mut actions = fixes.as_array().cloned().unwrap_or_default();
                actions.extend(hole_splits(
                    server,
                    source,
                    target,
                    &text,
                    hole,
                    only.as_deref(),
                    &uri,
                    versioned,
                    cancel,
                ));
                actions.extend(last);
                if actions.is_empty() {
                    serde_json::Value::Null
                } else {
                    serde_json::Value::Array(actions)
                }
            }
            SearchKind::ContextAt { line, character } => {
                context_at(server, source, target, line, character, cancel)
            }
            SearchKind::Picked { action, versioned } => action
                .work_out(server, source, target, &uri, versioned, cancel)
                .unwrap_or_else(|why| serde_json::json!({ "why": why })),
            SearchKind::WorkedOut {
                action,
                versioned,
                fixes,
            } => {
                let mut actions = fixes.as_array().cloned().unwrap_or_default();
                actions.extend(action.work_out(server, source, target, &uri, versioned, cancel));
                if actions.is_empty() {
                    serde_json::Value::Null
                } else {
                    serde_json::Value::Array(actions)
                }
            }
            SearchKind::Members { dot, wanted } => {
                members_at(server, source, target, dot, wanted, cancel)
            }
            SearchKind::Types {
                query,
                limit,
                rewrite,
            } => {
                let options = stitchwort_driver::search::Options {
                    limit,
                    rewrite,
                    ..Default::default()
                };
                type_search::answer(server, source, target, &uri, &query, &options, cancel)
            }
        }
    }
}

/// The offset of the `rewrite` keyword of the `rewrite repeatedly [rules]`
/// call the cursor is on, if it is on one (its keywords or its bracketed
/// rules, a set's name among them): what the "Expand" action is offered on.
/// Read from the tokens, so the words in a comment or a string aren't a
/// call.
fn expand_target(text: &str, cursor: Position) -> Option<usize> {
    use stitchwort_syntax::{SourceMap, Tok, lex_recovering};
    let at = offset_at(text, cursor);
    let file = SourceMap::new().add("input.sw", text);
    let tokens = lex_recovering(file, text).tokens;
    let mut found: Option<usize> = None;
    for (i, token) in tokens.iter().enumerate() {
        let calls = matches!(token.tok, Tok::KwRewrite)
            && matches!(tokens.get(i + 1).map(|t| &t.tok), Some(Tok::Lower(w)) if w == "repeatedly")
            && matches!(tokens.get(i + 2).map(|t| &t.tok), Some(Tok::LBracket));
        if !calls {
            continue;
        }
        let mut depth = 0i32;
        let close = tokens[i + 2..].iter().find(|t| {
            match t.tok {
                Tok::LBracket => depth += 1,
                Tok::RBracket => depth -= 1,
                _ => {}
            }
            depth == 0
        });
        let end = close.map_or(text.len(), |t| t.span.end as usize);
        let start = token.span.start as usize;
        if start <= at && at <= end {
            // The innermost: a later call starting inside this one.
            found = Some(start);
        }
    }
    found
}

/// The edit of "Expand rewrite repeatedly" for the call at byte `at`: its
/// file is checked afresh with the steps recorded, and the call replaced by
/// the `rewrite` steps it made (SW-3642). An error says why the steps can't
/// be one chain; `None` when the call isn't reached.
fn expand_edit(
    server: &Options,
    source: &dyn Source,
    target: SearchTarget,
    at: usize,
    cancel: Arc<AtomicBool>,
) -> Option<Result<lsp_types::TextEdit, String>> {
    let text = target.text.clone();
    let found = match target.project {
        Some((root, relative, open)) => {
            let base = source.files(&root);
            let files = stitchwort_driver::search_at::Overlay {
                base: &*base,
                texts: open,
            };
            let name = root
                .file_name()
                .map_or("project".to_string(), |n| n.to_string_lossy().into_owned());
            let cache = source.project_cache(&root);
            with_probe_session(server, &root, cache.as_deref(), cancel, |session| {
                session.expansion_at_project(&name, &files, &relative, cache.as_deref(), at)
            })
            .and_then(|(found, _)| found)
        }
        None => {
            let mut session = lone_file_session(server, source, &target.path, cancel);
            let name = (target.path.file_name())
                .and_then(|n| n.to_str())
                .unwrap_or("file.sw");
            let found = session.expansion_at_text(name, &text, at);
            note_lone_file_search(&session);
            found
        }
    };
    Some(found?.map(|(range, new_text)| {
        lsp_types::TextEdit::new(
            lsp_types::Range::new(
                position_at(&text, range.start),
                position_at(&text, range.end),
            ),
            new_text,
        )
    }))
}

/// Runs proof searches handed out by [`Inline::take_searches`]: the
/// playground's second worker, so that the checker's isn't blocked.
pub struct Searcher {
    options: Options,
    source: Arc<dyn Source>,
}

impl Searcher {
    /// A searcher reading files from `source`; the standard library must be
    /// loaded already.
    pub fn new(options: Options, source: Arc<dyn Source>) -> Self {
        Searcher { options, source }
    }

    /// The result of the search `job` (its JSON), as JSON, for
    /// [`Inline::searched`]. Nothing stops it part-way: a stale search's
    /// host stops the worker.
    pub fn run(&self, job: &str) -> String {
        let Ok(search) = serde_json::from_str::<Search>(job) else {
            return "null".to_string();
        };
        let cancel = Arc::new(AtomicBool::new(false));
        search.run(&self.options, &*self.source, cancel).to_string()
    }

    /// Loads the library into the session [`Self::run`] keeps for a project's
    /// searches, so that the first search doesn't wait for the load. A host
    /// calls this when the search worker starts, while its page goes on
    /// checking. No check cache: the browser's worker replays the library from
    /// `Options::library`, which is where this load would look anyway.
    pub fn warm(&self) {
        let cancel = Arc::new(AtomicBool::new(false));
        let _ = with_project_session(&self.options, None, false, cancel, |_| ());
    }
}

/// A code action request not answered yet. Whoever swaps `answered` first
/// (a worker with the result, or the main thread on a cancellation, an
/// edit or a newer request) sends the one response.
struct PendingSearch {
    uri: Url,
    /// What it was asked for (`codeAction`, `contextAt`).
    kind: &'static str,
    /// Skips a search still queued, and stops one in its pause
    /// ([`Options::search_delay`]) or running: each search's sessions watch
    /// it (`watch_cancel`), so a proof search, a context or a split stops
    /// within a few thousand steps, and a search by type between candidates
    /// (`Session::search_in_text` and `search_in_project`). `searched`
    /// answers null for what it stopped.
    cancel: Arc<AtomicBool>,
    answered: AtomicBool,
    /// The progress token the client was shown for this search; ended with
    /// the answer, whoever sends it.
    progress: Option<String>,
}

impl PendingSearch {
    fn answer(&self, sender: &Sender<Message>, response: Response) {
        self.answer_after(sender, Vec::new, response);
    }

    /// [`PendingSearch::answer`], with the messages of `first` sent before
    /// it, and not at all if it was answered already.
    fn answer_after(
        &self,
        sender: &Sender<Message>,
        first: impl FnOnce() -> Vec<Message>,
        response: Response,
    ) {
        if !self.answered.swap(true, Ordering::SeqCst) {
            for message in first() {
                let _ = sender.send(message);
            }
            let _ = sender.send(response.into());
            if let Some(token) = &self.progress {
                let _ = sender.send(progress_message(token, serde_json::json!({"kind": "end"})));
            }
        }
    }
}

/// A `$/progress` notification for `token`.
fn progress_message(token: &str, value: serde_json::Value) -> Message {
    Notification::new(
        "$/progress".to_string(),
        serde_json::json!({"token": token, "value": value}),
    )
    .into()
}

/// What the main thread and the search workers share: the requests not
/// answered, and the state of the open documents and panicked searches.
#[derive(Default)]
struct Searches {
    pending: Mutex<HashMap<lsp_server::RequestId, Arc<PendingSearch>>>,
    /// The searches a worker took that have to wait ([`Search::waits`]),
    /// oldest first, so that those behind them don't.
    aside: Mutex<VecDeque<SearchJob>>,
    /// The edits of picked actions sent to the client and not answered yet
    /// ([`costly::send`]): `{uri, range}` of the `?` the cursor then goes to,
    /// or null.
    edits_sent: Mutex<HashMap<lsp_server::RequestId, serde_json::Value>>,
    state: Mutex<SearchState>,
    running: std::sync::atomic::AtomicUsize,
    /// The restarts the search workers share ([`Budget`]).
    budget: Mutex<Budget>,
    /// The pop-up saying searches have stopped has been sent: once for the
    /// pool, whichever worker's supervisor finds the budget spent first.
    told_stopped: AtomicBool,
    /// Searches are off, because the budget is spent or no worker can be
    /// started: a request is answered with null at once, and one a worker
    /// still takes likewise.
    stopped: AtomicBool,
    /// The search supervisors still running. A supervisor that gives up
    /// leaves the queue; the last one to go switches searches off.
    supervisors: std::sync::atomic::AtomicUsize,
}

/// The open documents' versions and the searches that panicked. One lock
/// keeps them consistent: a search finishing a panic records it only if
/// neither its document's version nor the server's other inputs changed
/// meanwhile (SW-2119 R7).
#[derive(Default)]
struct SearchState {
    /// The version of each open document now.
    versions: HashMap<Url, i32>,
    /// Bumped when anything a search reads besides its document may have
    /// changed: any document is opened, edited or closed, or the client
    /// reports changed files (the project's configuration, its files on
    /// disk, the cache).
    generation: u64,
    /// The searches that panicked, by document, version, generation and
    /// what was asked ([`Search::key`]). Asking again at the same text and
    /// generation would panic again and spend the budget (VS Code asks
    /// whenever the cursor moves), so it is answered with null; an edit,
    /// close or reload forgets them.
    panicked: HashSet<(Url, i32, u64, String)>,
}

impl SearchState {
    fn version(&self, uri: &Url) -> Option<i32> {
        self.versions.get(uri).copied()
    }
}

impl Searches {
    fn version(&self, uri: &Url) -> Option<i32> {
        lock(&self.state).version(uri)
    }

    /// A document's text changed (to `version`) or closed (`None`): remembers
    /// its new version and forgets every panicked search, since a search
    /// reads the project's other open files too.
    fn document_moved(&self, uri: &Url, version: Option<i32>) {
        let mut state = lock(&self.state);
        match version {
            Some(v) => state.versions.insert(uri.clone(), v),
            None => state.versions.remove(uri),
        };
        state.generation += 1;
        state.panicked.clear();
    }

    /// Forgets every panicked search: the project's configuration, its files
    /// on disk or its cache may have changed. Holds the state lock so a
    /// search finishing a panic can't record an entry just after the clear.
    fn forget_panics(&self) {
        let mut state = lock(&self.state);
        state.generation += 1;
        state.panicked.clear();
    }
}

fn lock<T>(m: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

/// Keeps worker `n` of the proof-search pool running: when its thread ends
/// because a search panicked, starts another, once the old thread is gone
/// and with it everything it kept (the kept session, `WARM`). The server
/// doesn't trust anything a panicking search could have touched.
fn keep_search_worker(
    n: usize,
    jobs: Receiver<SearchJob>,
    sender: Sender<Message>,
    searches: Arc<Searches>,
    options: Options,
    source: Arc<dyn Source>,
    notices: Arc<Notices>,
) {
    loop {
        let worker = {
            let (jobs, sender, searches) = (jobs.clone(), sender.clone(), searches.clone());
            let (options, source) = (options.clone(), source.clone());
            if options.faults.worker_spawn_fails_now() {
                Err(std::io::Error::other("injected spawn failure"))
            } else {
                std::thread::Builder::new()
                    .name(format!("stitchwort-search-{n}"))
                    .stack_size(options.stack)
                    .spawn(move || search_worker(jobs, sender, searches, options, source))
            }
        };
        let worker = match worker {
            Ok(worker) => worker,
            Err(e) => {
                eprintln!("stitchwort lsp: could not start a search worker: {e}");
                // This supervisor leaves the queue to the others; the last
                // one switches searches off and answers what is queued.
                if searches.supervisors.fetch_sub(1, Ordering::SeqCst) == 1 {
                    stop_searches(&jobs, &sender, &searches, &notices);
                }
                return;
            }
        };
        match worker.join() {
            Ok(false) => return,
            Ok(true) => notices.recovered(&format!("search worker {n} restarted after a panic")),
            Err(_) => notices.recovered(&format!("search worker {n} died; restarting it")),
        }
        if !lock(&searches.budget).spend() {
            stop_searches(&jobs, &sender, &searches, &notices);
            return;
        }
    }
}

/// Switches proof searches off for the whole pool, tells the user once,
/// and answers with null every search queued, until the server ends. New
/// requests don't queue ([`Searches::stopped`]); a request that raced the
/// flag is answered here.
fn stop_searches(
    jobs: &Receiver<SearchJob>,
    sender: &Sender<Message>,
    searches: &Searches,
    notices: &Notices,
) {
    searches.stopped.store(true, Ordering::SeqCst);
    if !searches.told_stopped.swap(true, Ordering::SeqCst) {
        notices.recovery(
            lsp_types::MessageType::ERROR,
            "Stitchwort stopped running proof searches after repeated internal errors. \
             Restart the server to get them back.",
        );
    }
    let aside = std::mem::take(&mut *lock(&searches.aside));
    for job in aside.into_iter().chain(jobs) {
        searched(
            &job.id,
            &job.pending,
            job.version,
            serde_json::Value::Null,
            sender,
            searches,
        );
    }
}

/// How often a part of the server may be started again after a panic: 5
/// times in 3 minutes, as VS Code does for the server process. Past that,
/// that part stops and says so, rather than looping.
struct Budget {
    restarts: std::collections::VecDeque<std::time::Instant>,
    limit: usize,
}

impl Default for Budget {
    fn default() -> Self {
        Budget::of(Self::RESTARTS)
    }
}

impl Budget {
    const RESTARTS: usize = 5;
    const WITHIN: Duration = Duration::from_secs(180);

    /// A budget of `limit` restarts in the usual time.
    fn of(limit: usize) -> Self {
        Budget {
            restarts: Default::default(),
            limit,
        }
    }

    /// Counts a restart; false if it is one too many.
    fn spend(&mut self) -> bool {
        let now = std::time::Instant::now();
        self.restarts
            .retain(|t| now.duration_since(*t) < Self::WITHIN);
        if self.restarts.len() >= self.limit {
            return false;
        }
        self.restarts.push_back(now);
        true
    }
}

/// The button recovery notices offer when the client can show buttons: the
/// client's own "Restart Server" command (`editors/vscode/extension.js`).
const RESTART_SERVER: &str = "Restart Server";

/// What the user is told about internal errors (`window/showMessage`, or
/// `window/showMessageRequest` with a "Restart Server" button when the
/// client can show buttons).
struct Notices {
    sender: Sender<Message>,
    /// The first recovered panic of the session has been shown.
    told: AtomicBool,
    /// The client shows messages with buttons (`window/showMessageRequest`):
    /// recovery notices offer "Restart Server" that way.
    buttons: AtomicBool,
    /// Counts the button requests, so that each has its own id (distinct
    /// from the rename and refresh request ids).
    requests: AtomicU64,
}

impl Notices {
    fn new(sender: Sender<Message>, buttons: bool) -> Self {
        Notices {
            sender,
            told: AtomicBool::new(false),
            buttons: AtomicBool::new(buttons),
            requests: AtomicU64::new(0),
        }
    }

    /// Sets whether recovery notices offer the "Restart Server" button.
    fn set_buttons(&self, buttons: bool) {
        self.buttons.store(buttons, Ordering::SeqCst);
    }

    /// A panic the server recovered from: logged, and shown the first time
    /// in the session only.
    fn recovered(&self, what: &str) {
        eprintln!("stitchwort lsp: {what}");
        self.tell_recovered();
    }

    /// The pop-up of [`Notices::recovered`], for a caller that has logged
    /// the panic itself.
    fn tell_recovered(&self) {
        if !self.told.swap(true, Ordering::SeqCst) {
            self.recovery(
                lsp_types::MessageType::WARNING,
                "Stitchwort hit an internal error and recovered. Details are in the \
                 Stitchwort output; please report it.",
            );
        }
    }

    /// A notice about recovering from an internal error: a request with the
    /// "Restart Server" button when the client can show it, else a plain
    /// notification.
    fn recovery(&self, kind: lsp_types::MessageType, message: &str) {
        if self.buttons.load(Ordering::SeqCst) {
            let n = self.requests.fetch_add(1, Ordering::SeqCst) + 1;
            let request = Request::new(
                lsp_server::RequestId::from(format!("stitchwort-notice-{n}")),
                "window/showMessageRequest".to_string(),
                serde_json::json!({
                    "type": kind,
                    "message": message,
                    "actions": [{ "title": RESTART_SERVER }],
                }),
            );
            let _ = self.sender.send(request.into());
        } else {
            self.plain(kind, message);
        }
    }

    /// A plain `window/showMessage` notification, with no button.
    fn plain(&self, kind: lsp_types::MessageType, message: &str) {
        let n = Notification::new(
            "window/showMessage".to_string(),
            serde_json::json!({ "type": kind, "message": message }),
        );
        let _ = self.sender.send(n.into());
    }
}

/// A worker of the proof-search pool: separate from the checker, so a
/// search never delays diagnostics and the number running is bounded. A
/// result is sent only if its request wasn't cancelled and its document is
/// still at the version it was computed from. Returns whether it ended
/// because a search panicked (the request answered with null).
fn search_worker(
    jobs: Receiver<SearchJob>,
    sender: Sender<Message>,
    searches: Arc<Searches>,
    options: Options,
    source: Arc<dyn Source>,
) -> bool {
    while let Some(job) = next_search(&jobs, &searches, &options) {
        if !run_search(job, &sender, &searches, &options, &*source) {
            return true;
        }
    }
    // Dropped here rather than while the thread's other thread-locals are
    // being destroyed.
    #[cfg(not(target_family = "wasm"))]
    drop(WARM.with(|w| w.borrow_mut().take()));
    false
}

/// The oldest search set aside that needn't wait any more
/// ([`Search::waits`]); one that was cancelled needn't either.
fn no_longer_waiting(searches: &Searches, options: &Options) -> Option<SearchJob> {
    let mut aside = lock(&searches.aside);
    let ready = aside.iter().position(|job| {
        job.pending.cancel.load(Ordering::Relaxed)
            || options.stop.load(Ordering::Relaxed)
            || !job.search.waits(options)
    })?;
    aside.remove(ready)
}

/// The next search to run, once there is one: those that have to wait are
/// set aside, so that they don't hold up the others. `None` when no more
/// will come.
fn next_search(
    jobs: &Receiver<SearchJob>,
    searches: &Searches,
    options: &Options,
) -> Option<SearchJob> {
    loop {
        if let Some(job) = no_longer_waiting(searches, options) {
            return Some(job);
        }
        let job = if lock(&searches.aside).is_empty() {
            jobs.recv().ok()?
        } else {
            match jobs.recv_timeout(FILL_POLL) {
                Ok(job) => job,
                Err(RecvTimeoutError::Timeout) => continue,
                Err(RecvTimeoutError::Disconnected) => {
                    // The wait of those set aside ends, or they are
                    // cancelled.
                    std::thread::sleep(FILL_POLL);
                    continue;
                }
            }
        };
        lock(&searches.aside).push_back(job);
    }
}

/// The text of a panic's payload.
fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    (payload.downcast_ref::<&str>().map(|s| s.to_string()))
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "unknown panic".to_string())
}

/// [`panic_message`] for a panic while checking: with the declaration the
/// thread was checking, as the command line's report names it (SW-6996).
fn checking_panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    let message = panic_message(payload);
    match stitchwort_elab::declaration_being_checked() {
        Some(decl) => format!("while checking `{decl}`: {message}"),
        None => message,
    }
}

/// Runs one queued search and answers its request: with null if the search
/// panicked, when it returns false and the caller must drop everything the
/// thread owned.
fn run_search(
    job: SearchJob,
    sender: &Sender<Message>,
    searches: &Searches,
    options: &Options,
    source: &dyn Source,
) -> bool {
    if job.pending.cancel.load(Ordering::Relaxed) {
        lock(&searches.pending).remove(&job.id);
        return true;
    }
    if searches.stopped.load(Ordering::SeqCst) {
        searched(
            &job.id,
            &job.pending,
            job.version,
            serde_json::Value::Null,
            sender,
            searches,
        );
        return true;
    }
    let now = searches.running.fetch_add(1, Ordering::SeqCst) + 1;
    options.search_peak.fetch_max(now, Ordering::SeqCst);
    // Only natively: in the browser nothing can cancel the search during
    // the pause (and the thread can't sleep).
    #[cfg(not(target_family = "wasm"))]
    {
        let deadline = Instant::now() + options.search_delay;
        while Instant::now() < deadline && !job.pending.cancel.load(Ordering::Relaxed) {
            std::thread::sleep(Duration::from_millis(5));
        }
    }
    let mut survived = true;
    let result = if job.pending.cancel.load(Ordering::Relaxed) {
        serde_json::Value::Null
    } else {
        let cancel = job.pending.cancel.clone();
        let search = job.search;
        let key = (
            search.uri.clone(),
            job.version,
            job.generation,
            search.key(),
        );
        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            if options.faults.search_panics_now() {
                panic!("injected search fault");
            }
            search.run(options, source, cancel)
        }));
        ran.unwrap_or_else(|payload| {
            eprintln!(
                "stitchwort lsp: a {} search panicked, answered with no result: {}",
                job.pending.kind,
                panic_message(&*payload)
            );
            survived = false;
            let mut state = lock(&searches.state);
            if state.version(&key.0) == Some(key.1) && state.generation == key.2 {
                state.panicked.insert(key);
            }
            serde_json::Value::Null
        })
    };
    searches.running.fetch_sub(1, Ordering::SeqCst);
    searched(&job.id, &job.pending, job.version, result, sender, searches);
    survived
}

/// Answers the search for request `id` with `result`, if it wasn't
/// cancelled and its document is still at `version` (else with null).
fn searched(
    id: &lsp_server::RequestId,
    pending: &PendingSearch,
    version: i32,
    result: serde_json::Value,
    sender: &Sender<Message>,
    searches: &Searches,
) {
    let current = lock(&searches.state).version(&pending.uri);
    let result = if current == Some(version) && !pending.cancel.load(Ordering::Relaxed) {
        result
    } else {
        serde_json::Value::Null
    };
    if pending.kind == costly::PICKED {
        let done = Response::new_ok(id.clone(), serde_json::Value::Null);
        pending.answer_after(sender, || costly::send(id, &result, searches), done);
    } else {
        pending.answer(sender, Response::new_ok(id.clone(), result));
    }
    lock(&searches.pending).remove(id);
}

/// The document a search is about ([`Main::search_target`]).
#[derive(Clone, serde::Serialize, serde::Deserialize)]
struct SearchTarget {
    text: String,
    path: PathBuf,
    project: Option<(PathBuf, String, BTreeMap<String, String>)>,
}

struct Main {
    connection: Connection,
    source: Arc<dyn Source>,
    nav: Arc<RwLock<Nav>>,
    /// Stops the checker's work for each edit sent.
    cancel: Arc<Interrupt>,
    to_checker: Sender<Edit>,
    /// The text of each open document, to trim a selection against.
    texts: std::cell::RefCell<HashMap<Url, String>>,
    /// [`Options::open_library`].
    open_library: Arc<library_text::OpenTexts>,
    /// The text of the library file whose outline was asked for last, and
    /// the outline: the editor asks for its symbols, folds and colours
    /// together ([`Main::library_outline`]).
    library_outline: std::cell::RefCell<Option<(String, Rc<[OutlineItem]>)>>,
    /// The versions the formatter-bug warning was shown for.
    formatter_bugs: std::cell::RefCell<FormatterBugsShown>,
    searches: Arc<Searches>,
    to_searches: Sender<SearchJob>,
    /// [`Options::opening`].
    opening: Arc<Mutex<BTreeMap<PathBuf, usize>>>,
    /// Whether the client applies versioned `documentChanges` edits.
    document_changes: bool,
    /// [`Options::apply_edit`].
    apply_edit: bool,
    /// [`Options::show_document`].
    show_document: bool,
    faults: Arc<Faults>,
    notices: Arc<Notices>,
    settings: Arc<Settings>,
    /// Counts the requests Main makes of the client (refreshes).
    refreshes: AtomicU64,
    /// The client asked for refreshes of tokens and hints after a check
    /// ([`Options::refresh_tokens`], [`Options::refresh_hints`]).
    refresh_tokens: AtomicBool,
    /// The client shows server-started progress ([`Options::work_done_progress`]).
    work_done_progress: bool,
    refresh_hints: AtomicBool,
}

impl Main {
    fn run(&self) -> Result<(), String> {
        for message in &self.connection.receiver {
            match message {
                Message::Request(request) => {
                    if self
                        .connection
                        .handle_shutdown(&request)
                        .map_err(|e| e.to_string())?
                    {
                        return Ok(());
                    }
                    self.await_library(&request);
                    self.request(request);
                }
                Message::Notification(n) => self.notified(n),
                Message::Response(response) => self.replied(response),
            }
        }
        Ok(())
    }

    /// Whether `request` reads library files' answers that the checker has
    /// yet to store.
    fn library_due(&self, request: &Request) -> bool {
        wants_library(request) && {
            let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
            nav.workspaces.values().any(|ws| ws.library_due)
        }
    }

    /// Before a request that reads the library files' answers: waits for
    /// the checker thread to store those it hasn't yet, so that the request
    /// is answered from all of them, not from the project's files alone.
    /// The check running isn't stopped for it. If the checker has gone, the
    /// channel closes and the request is answered with what there is.
    fn await_library(&self, request: &Request) {
        if self.library_due(request) {
            let (done, wait) = crossbeam_channel::bounded(0);
            if self.to_checker.send(Edit::Library(done)).is_ok() {
                let _ = wait.recv();
            }
        }
    }

    /// Answers a request other than `shutdown`, now or from a search. A
    /// panic in answering it is caught and answered with an error: the
    /// handlers read the server's state without changing it, so the main
    /// thread is still sound. (Notifications are not caught: they change it.)
    fn request(&self, request: Request) {
        let id = request.id.clone();
        let method = request.method.clone();
        let ran = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            self.request_uncaught(request)
        }));
        let Err(payload) = ran else { return };
        let message = panic_message(&*payload);
        self.notices
            .recovered(&format!("{method} panicked: {message}"));
        // A search already queued is answered by its worker.
        if !lock(&self.searches.pending).contains_key(&id) {
            let response = Response::new_err(
                id,
                ErrorCode::InternalError as i32,
                format!("internal error in {method}: {message}"),
            );
            let _ = self.connection.sender.send(response.into());
        }
    }

    /// `textDocument/prepareRename`, `textDocument/rename` and the command
    /// that renames anyway: jobs for the checker, which has the project and
    /// answers. They don't stop the check running (they change no text).
    fn rename_request(&self, request: Request) {
        let id = request.id.clone();
        let refuse = |message: &str| {
            let response = Response::new_err(
                id.clone(),
                ErrorCode::RequestFailed as i32,
                message.to_string(),
            );
            let _ = self.connection.sender.send(response.into());
        };
        let document_changes = self.document_changes;
        // The client's own progress token, if it sent one with the request.
        let token = request.params.get("workDoneToken").cloned();
        let file = |uri: &Url| -> Result<PathBuf, &'static str> {
            if std_path(uri).is_some() {
                return Err("the standard library can't be renamed here");
            }
            if uri.scheme() != "file" {
                return Err("only files of a project can be renamed in");
            }
            uri.to_file_path()
                .map_err(|()| "only files of a project can be renamed in")
        };
        let job = match request.method.as_str() {
            request::PrepareRenameRequest::METHOD => {
                let Ok(p) = parse::<lsp_types::TextDocumentPositionParams>(&request) else {
                    return refuse("unreadable prepareRename request");
                };
                match file(&p.text_document.uri) {
                    Ok(path) => rename::RenameJob::Prepare {
                        id,
                        path,
                        position: p.position,
                    },
                    Err(why) => return refuse(why),
                }
            }
            request::Rename::METHOD => {
                let Ok(p) = parse::<lsp_types::RenameParams>(&request) else {
                    return refuse("unreadable rename request");
                };
                let at = p.text_document_position;
                match file(&at.text_document.uri) {
                    Ok(path) => rename::RenameJob::Rename {
                        id,
                        path,
                        position: at.position,
                        new_name: p.new_name,
                        document_changes,
                        token,
                    },
                    Err(why) => return refuse(why),
                }
            }
            _ => rename::RenameJob::Anyway {
                id,
                document_changes,
                token,
            },
        };
        let _ = self.to_checker.send(Edit::Rename(job));
    }

    fn request_uncaught(&self, request: Request) {
        if matches!(
            request.method.as_str(),
            request::PrepareRenameRequest::METHOD | request::Rename::METHOD
        ) {
            self.rename_request(request);
            return;
        }
        if request.method == request::ExecuteCommand::METHOD {
            let command = request.params.get("command").and_then(|c| c.as_str());
            if command == Some(rename::RENAME_ANYWAY) {
                self.rename_request(request);
            } else if command == Some(lint_fix::LINT_FIX) {
                self.lint_fix_request(request);
            } else if command == Some(SEARCH_PROOF) {
                self.search_proof(request);
            } else if command == Some(costly::WORK_OUT) {
                self.work_out_request(request);
            } else if command == Some(SELECT_RANGE) {
                // The client moves the cursor itself; there is nothing to do here.
                let _ = (self.connection.sender)
                    .send(Response::new_ok(request.id, serde_json::Value::Null).into());
            } else {
                let response = Response::new_err(
                    request.id,
                    ErrorCode::InvalidParams as i32,
                    format!("unknown command {}", command.unwrap_or("")),
                );
                let _ = self.connection.sender.send(response.into());
            }
            return;
        }
        let request = if request.method == request::CodeActionRequest::METHOD {
            self.code_action(request);
            return;
        } else if request.method == CONTEXT_AT {
            self.context_at(request);
            return;
        } else if request.method == type_search::METHOD {
            self.type_search(request);
            return;
        } else if request.method == request::Completion::METHOD {
            match self.member_completion(request) {
                Some(request) => request,
                None => return,
            }
        } else {
            request
        };
        let response = self.answer(request);
        let _ = self.connection.sender.send(response.into());
    }

    /// `textDocument/codeAction` on an open goal `?` (SW-915 stage 2):
    /// replacing it with what closes it, the top three kernel-checked
    /// suggestions of `search --at` (and a tactic that closes it alone). In
    /// a project's file (D2100) the project is read with the editor's text
    /// of its open files, and loaded through its check cache. The search
    /// takes a second or two, so it runs on a thread of its own, with
    /// sessions of its own, and answers from there; anywhere else the
    /// answer is empty at once.
    fn code_action(&self, request: Request) {
        let id = request.id.clone();
        let Ok(p) = serde_json::from_value::<lsp_types::CodeActionParams>(request.params) else {
            self.answer_null(id);
            return;
        };
        let uri = p.text_document.uri;
        let goal = {
            let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
            let key = |p: Position| (p.line, p.character);
            nav.goals.get(&uri).and_then(|goals| {
                goals
                    .iter()
                    .find(|g| {
                        let r = range(g.range);
                        key(r.start) <= key(p.range.end) && key(p.range.start) <= key(r.end)
                    })
                    .cloned()
            })
        };
        // The goals are from the last check; the text may have moved on
        // since (the edit would land in the wrong place), so offer a goal
        // only where a `?` still sits in the current text.
        let goal = goal.filter(|g| {
            let r = range(g.range);
            let texts = self.texts.borrow();
            texts.get(&uri).is_some_and(|t| {
                let start = offset_at(t, r.start);
                t.get(start..).is_some_and(|rest| rest.starts_with('?'))
                    && position_at(t, start + 1) == r.end
            })
        });
        let searching = Settings::on(&self.settings.proof_search);
        let mut fixes = self.import_fixes(&uri, &p.context.diagnostics);
        let fix_all = self.fix_all(&uri, &p.context.diagnostics);
        let only = p.context.only.as_ref();
        // `only` names kinds by prefix: "source" and "source.fixAll" ask for
        // this action too, and a client asking for nothing else (a save
        // with `editor.codeActionsOnSave`) gets just it.
        let asks_fix_all = only.is_none_or(|kinds| {
            kinds.iter().any(|k| {
                let k = k.as_str();
                k == FIX_ALL_KIND || FIX_ALL_KIND.starts_with(&format!("{k}."))
            })
        });
        if only.is_some() && asks_fix_all {
            let answer = fix_all.map_or(serde_json::Value::Null, |a| serde_json::json!([a]));
            let _ = self
                .connection
                .sender
                .send(Response::new_ok(id, answer).into());
            return;
        }
        if let Some(fix_all) = fix_all.filter(|_| asks_fix_all) {
            let mut all = fixes.as_array().cloned().unwrap_or_default();
            all.push(fix_all);
            fixes = serde_json::Value::Array(all);
        }
        let (Some(goal), Some(_)) = (
            goal.filter(|_| searching),
            self.search_target(&uri).filter(|_| searching),
        ) else {
            // What is below takes a check of the file or several, or is there
            // for nearly every variable. A client asks by itself wherever the
            // cursor rests, to show that there are actions: that gets what
            // was found already, and the user's asking, or a client that
            // doesn't say, gets the rest.
            let asked = p.context.trigger_kind != Some(CodeActionTriggerKind::AUTOMATIC);
            let at = p.range.start;
            let (header, costly) = {
                let texts = self.texts.borrow();
                let text = texts.get(&uri).filter(|_| searching && asked);
                let header = text.and_then(|t| arms::header_hole(t, at.line, at.character));
                let costly = (text.filter(|_| header.is_none())).and_then(|t| Costly::at(t, at));
                (header, costly)
            };
            let with_fixes = |more: Vec<serde_json::Value>| {
                let mut all = fixes.as_array().cloned().unwrap_or_default();
                all.extend(more);
                match all.is_empty() {
                    true => serde_json::Value::Null,
                    false => serde_json::Value::Array(all),
                }
            };
            let answer = |answer: serde_json::Value| {
                let _ = (self.connection.sender).send(Response::new_ok(id.clone(), answer).into());
            };
            // The `?` of the header's declaration, if the last check
            // published it where it is now.
            let published = header.as_ref().and_then(|(hole, name)| {
                let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
                let goal = (nav.goals.get(&uri)?.iter()).find(|g| {
                    range(g.range).start == *hole && range(g.range).end.line == hole.line
                })?;
                Some((goal.clone(), name.clone()))
            });
            if let Some((goal, name)) = published {
                answer(with_fixes(self.goal_splits(&uri, &goal, Some(&name))));
                return;
            }
            let target = self.search_target(&uri);
            let document_changes = self.document_changes;
            if let (Some((hole, name)), Some(target)) = (header, target.clone()) {
                self.queue_search(id, &uri.clone(), "codeAction", move |version| Search {
                    uri,
                    target,
                    time_ms: None,
                    kind: SearchKind::SplitHole {
                        hole,
                        only: Some(name),
                        versioned: document_changes.then_some(version),
                        fixes,
                        last: None,
                    },
                });
                return;
            }
            if let (Some(action), Some(target)) = (costly, target) {
                if self.apply_edit {
                    let offered = self.offer(&uri, at, action);
                    answer(with_fixes(offered.into_iter().collect()));
                    return;
                }
                self.queue_search(id, &uri.clone(), "codeAction", move |version| Search {
                    uri,
                    target,
                    time_ms: None,
                    kind: SearchKind::WorkedOut {
                        action,
                        versioned: document_changes.then_some(version),
                        fixes,
                    },
                });
                return;
            }
            answer(fixes.clone());
            return;
        };
        let range = range(goal.range);
        // Only a `?` whose expected type is a proposition is a proof goal:
        // a hole in a program's data (`Nat`, `List a`) has no proof to
        // search for. When the sort wasn't known, don't offer it.
        let proof = goal.prop == Some(true);
        // The search for a proof is offered, not run: everything else is
        // answered at once (D3519).
        let search = proof.then(|| {
            serde_json::json!({
                "title": SEARCH_TITLE,
                "kind": "quickfix",
                "command": {
                    "title": SEARCH_TITLE,
                    "command": SEARCH_PROOF,
                    "arguments": [{"uri": uri.as_str(), "range": range}],
                },
            })
        });
        // The splits come from the goal the last check published: each
        // variable's constructor patterns are already in its context, so
        // the list needs no search session and answers at once. Only the
        // search for a proof is slow, and it waits to be picked.
        let mut actions = fixes.as_array().cloned().unwrap_or_default();
        actions.extend(self.goal_splits(&uri, &goal, None));
        actions.extend(search);
        let answer = if actions.is_empty() {
            serde_json::Value::Null
        } else {
            serde_json::Value::Array(actions)
        };
        let _ = self
            .connection
            .sender
            .send(Response::new_ok(id, answer).into());
    }

    /// The "Split on `x`" actions for the published `goal` of `uri`: for each
    /// variable in its context, or just `only`. Where a hypothesis may rule
    /// out some of its cases, the split is worked out when it is picked, if
    /// the client applies edits; else every case is written.
    fn goal_splits(
        &self,
        uri: &Url,
        goal: &pos::Goal,
        only: Option<&str>,
    ) -> Vec<serde_json::Value> {
        let version = self.searches.version(uri);
        let versioned = self.document_changes.then_some(version).flatten();
        let hole = range(goal.range).start;
        let texts = self.texts.borrow();
        let Some(text) = texts.get(uri) else {
            return Vec::new();
        };
        (pos::splittable_locals(&goal.context).into_iter())
            .filter(|(name, _)| only.is_none_or(|o| o == name))
            .filter_map(|(name, patterns)| {
                let edits = arms::split_hole(text, hole, &name, &patterns)?;
                if self.apply_edit
                    && patterns.len() > 1
                    && split::is_mentioned(&name, &goal.context, &goal.facts)
                {
                    let at = split::Hole {
                        at: hole,
                        name,
                        patterns,
                    };
                    return self.offer(uri, hole, Costly::SplitHole(at));
                }
                let title = format!("Split on `{name}`");
                let action = split_action(&title, uri, versioned, &edits);
                Some(with_cursor(action, uri, text, &edits))
            })
            .collect()
    }

    /// `workspace/executeCommand` of [`SEARCH_PROOF`], with the document's
    /// URI and the range of its `?`: runs the proof search the code action
    /// offered. The answer is [`SearchKind::Proofs`]' (an empty `proofs`
    /// when nothing closes the goal), or null when the text moved on
    /// meanwhile; an error when the `?` is no longer there to start from,
    /// or when it isn't a proof goal.
    fn search_proof(&self, request: Request) {
        let id = request.id.clone();
        let argument = request.params.get("arguments").and_then(|a| a.get(0));
        let uri = argument
            .and_then(|a| a.get("uri"))
            .and_then(|u| u.as_str())
            .and_then(|u| Url::parse(u).ok());
        let range = argument
            .and_then(|a| a.get("range"))
            .and_then(|r| serde_json::from_value::<lsp_types::Range>(r.clone()).ok());
        let (Some(uri), Some(range)) = (uri, range) else {
            self.fail_request(id, ErrorCode::InvalidParams, "bad arguments".to_string());
            return;
        };
        let still_a_hole = self.texts.borrow().get(&uri).is_some_and(|t| {
            let start = offset_at(t, range.start);
            t.get(start..).is_some_and(|rest| rest.starts_with('?'))
                && position_at(t, start + 1) == range.end
        });
        if !still_a_hole {
            self.fail_request(
                id,
                ErrorCode::RequestFailed,
                "The ? has moved or changed since the search was offered".to_string(),
            );
            return;
        }
        // The `?` must still be the proof goal the action was offered on:
        // a hole in a program has no proof to search for, and when the
        // sort isn't known it isn't offered either.
        let proof = {
            let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
            let at = [
                range.start.line,
                range.start.character,
                range.end.line,
                range.end.character,
            ];
            (nav.goals.get(&uri))
                .and_then(|goals| goals.iter().find(|g| g.range == at))
                .and_then(|g| g.prop)
        };
        if proof != Some(true) {
            self.fail_request(id, ErrorCode::RequestFailed, "not a proof goal".to_string());
            return;
        }
        let target = self
            .search_target(&uri)
            .filter(|_| Settings::on(&self.settings.proof_search));
        let Some(target) = target else {
            self.fail_request(
                id,
                ErrorCode::RequestFailed,
                "Proof search is switched off".to_string(),
            );
            return;
        };
        self.queue_search(id, &uri.clone(), "searchProof", move |version| Search {
            uri,
            target,
            time_ms: None,
            kind: SearchKind::Proofs { range, version },
        });
    }

    fn fail_request(&self, id: lsp_server::RequestId, code: ErrorCode, message: String) {
        let response = Response::new_err(id, code as i32, message);
        let _ = self.connection.sender.send(response.into());
    }

    /// The `source.fixAll.stitchwort` action: every same-term lint fix for
    /// `diagnostics` in one edit (docs/proposals/lint.md §2.2). Only fixes
    /// that keep every hash: a convertible or proved-equal fix goes through
    /// its trial command (§3.2), a proof-changing one is not a pure respelling,
    /// so neither is applied here. A fix whose edits overlap one already taken
    /// is left for the next run. `null` when no fix is left.
    fn fix_all(
        &self,
        uri: &Url,
        diagnostics: &[lsp_types::Diagnostic],
    ) -> Option<serde_json::Value> {
        let texts = self.texts.borrow();
        let text = texts.get(uri)?;
        let version = self.searches.version(uri);
        let key = |p: Position| (p.line, p.character);
        let mut taken: Vec<lsp_types::TextEdit> = Vec::new();
        for d in diagnostics {
            let Some(lsp_types::NumberOrString::String(code)) = &d.code else {
                continue;
            };
            let at = [
                d.range.start.line,
                d.range.start.character,
                d.range.end.line,
                d.range.end.character,
            ];
            let same_term =
                fixes::fix_class(code, text, at) == Some(stitchwort_elab::lint::FixClass::SameTerm);
            // An import is often written before its first use, so fixing
            // on save would take it away again: that fix is asked for.
            if !same_term || code == stitchwort_elab::lint::UNUSED_IMPORT {
                continue;
            }
            let data = d.data.as_ref();
            let replacement = data
                .and_then(|data| data.get("replacement"))
                .and_then(|r| r.as_str());
            let fix = fixes::fixes_for(text, code, at, &[], None, replacement)
                .into_iter()
                .find(|f| f.kind == FixKind::Lint);
            let Some(fix) = fix else { continue };
            let edits: Vec<lsp_types::TextEdit> = fix
                .edits
                .iter()
                .map(|e| lsp_types::TextEdit::new(range(e.range), e.new_text.clone()))
                .collect();
            let clash = edits.iter().any(|e| {
                taken.iter().any(|t| {
                    key(e.range.start) < key(t.range.end) && key(t.range.start) < key(e.range.end)
                }) || taken.iter().any(|t| t.range == e.range)
            });
            if !clash {
                taken.extend(edits);
            }
        }
        if taken.is_empty() {
            return None;
        }
        taken.sort_by_key(|e| key(e.range.start));
        let versioned = version.filter(|_| self.document_changes);
        Some(serde_json::json!({
            "title": "Fix all stitchwort lints",
            "kind": FIX_ALL_KIND,
            "diagnostics": diagnostics,
            "edit": workspace_edit(uri, versioned, &taken),
        }))
    }

    /// The quick fixes for the unknown names among `diagnostics`: each adds
    /// the import the diagnostic's `data` carries (D2244's neighbour, the
    /// roadmap's step 2). `null` if there is none.
    fn import_fixes(&self, uri: &Url, diagnostics: &[lsp_types::Diagnostic]) -> serde_json::Value {
        let texts = self.texts.borrow();
        let Some(text) = texts.get(uri) else {
            return serde_json::Value::Null;
        };
        let version = self.searches.version(uri);
        let mut actions = Vec::new();
        let with_edits =
            |edits: &[lsp_types::TextEdit]| match version.filter(|_| self.document_changes) {
                Some(version) => serde_json::json!({"documentChanges": [{
                    "textDocument": {"uri": uri.as_str(), "version": version},
                    "edits": edits,
                }]}),
                None => serde_json::json!({"changes": {uri.as_str(): edits}}),
            };
        for d in diagnostics {
            let Some(lsp_types::NumberOrString::String(code)) = &d.code else {
                continue;
            };
            let data = d.data.as_ref();
            let arms: Vec<String> = data
                .and_then(|data| data.get("missing"))
                .and_then(|m| m.get("arms"))
                .and_then(|a| a.as_array())
                .into_iter()
                .flatten()
                .filter_map(|a| a.as_str().map(str::to_string))
                .collect();
            let import = data
                .and_then(|data| data.get("import"))
                .and_then(|i| Some((i.get("path")?.as_str()?, i.get("item")?.as_str()?)));
            let at = [
                d.range.start.line,
                d.range.start.character,
                d.range.end.line,
                d.range.end.character,
            ];
            let replacement = data
                .and_then(|data| data.get("replacement"))
                .and_then(|r| r.as_str());
            for fix in fixes::fixes_for(text, code, at, &arms, import, replacement) {
                let edits: Vec<lsp_types::TextEdit> = fix
                    .edits
                    .iter()
                    .map(|e| lsp_types::TextEdit::new(range(e.range), e.new_text.clone()))
                    .collect();
                // A hint's fix is a refactoring, not the fix for a problem
                // (docs/proposals/lint.md §2.2); a warning's keeps the term,
                // so it is the preferred fix.
                let hint = d.severity == Some(DiagnosticSeverity::HINT);
                let class = (fix.kind == FixKind::Lint)
                    .then(|| fixes::fix_class(code, text, at))
                    .flatten();
                // A proved-equal fix is a rewrite to check, not a fix.
                let rewrite = hint || class == Some(stitchwort_elab::lint::FixClass::ProvedEqual);
                let mut action = serde_json::json!({
                    "title": fix.title,
                    "kind": if fix.kind == FixKind::Lint && rewrite { "refactor.rewrite" } else { "quickfix" },
                    "diagnostics": [d],
                    "edit": with_edits(&edits),
                });
                if let Some(class) = class {
                    action["isPreferred"] = (!hint && class.fixed_unasked()).into();
                    // A convertible or proved-equal fix is applied only once
                    // the trial passes (docs/proposals/lint.md §3.2).
                    if !class.needs_no_trial() {
                        if class == stitchwort_elab::lint::FixClass::ProvedEqual {
                            action["title"] = format!("{} (check the result)", fix.title).into();
                        }
                        let edits: Vec<serde_json::Value> = (fix.edits.iter())
                            .map(|e| serde_json::json!({ "range": e.range, "newText": e.new_text }))
                            .collect();
                        let object = action.as_object_mut().expect("an object");
                        object.remove("edit");
                        object.insert(
                            "command".to_string(),
                            serde_json::json!({
                                "title": fix.title,
                                "command": lint_fix::LINT_FIX,
                                "arguments": [{ "uri": uri.as_str(), "code": code, "edits": edits }],
                            }),
                        );
                    }
                } else if !matches!(fix.kind, FixKind::Allow) {
                    action["isPreferred"] = (actions.is_empty()).into();
                }
                if fix.kind == FixKind::AddArms {
                    let cursor = with_cursor(serde_json::json!({}), uri, text, &edits);
                    if let Some(command) = cursor.get("command") {
                        action["command"] = command.clone();
                    }
                }
                actions.push(action);
            }
        }
        if actions.is_empty() {
            serde_json::Value::Null
        } else {
            serde_json::Value::Array(actions)
        }
    }

    /// `stitchwort/contextAt`: the expected type and the names in scope at
    /// the cursor, anywhere in an expression ([`pos::Context`]). It checks
    /// the file again with a probe at the position (a project's file
    /// through its check cache, the file's own namespace unreplayed), so
    /// like the code action it runs on a search thread, and a newer
    /// request for the document, or an edit, supersedes it. The answer is
    /// `{range, type, checked, kind, hasType, locals: [{name, type,
    /// value?}], facts, declaration, step}` (`facts` are the lines of the
    /// facts without a name, `_: p n`; `kind` is `proof` when the type is a
    /// proposition, else `program`; `hasType` the type found when it isn't
    /// `type`; `step`, on a step of a proof, `{form, description, range,
    /// index, of, kind, before, after, adds, rule, target}`), or null.
    fn context_at(&self, request: Request) {
        let id = request.id.clone();
        let Ok(p) = serde_json::from_value::<lsp_types::TextDocumentPositionParams>(request.params)
        else {
            self.answer_null(id);
            return;
        };
        let uri = p.text_document.uri;
        let Some(target) = self.search_target(&uri) else {
            self.answer_null(id);
            return;
        };
        let (line, character) = (p.position.line, p.position.character);
        self.queue_search(id, &uri.clone(), "contextAt", move |_| Search {
            uri,
            target,
            time_ms: None,
            kind: SearchKind::ContextAt { line, character },
        });
    }

    /// `stitchwort/search` (docs/proposals/editor-type-search.md §6): a
    /// search by type from the document, scoped as the document sees names
    /// and with its unsaved text ([`type_search::answer`]). A newer search
    /// for the document, an edit or `$/cancelRequest` supersedes it, and a
    /// running one stops between candidates.
    fn type_search(&self, request: Request) {
        let id = request.id.clone();
        let p = &request.params;
        let uri = (p["textDocument"]["uri"].as_str()).and_then(|u| Url::parse(u).ok());
        let query = p["query"].as_str().map(str::to_string);
        let (Some(uri), Some(query)) = (uri, query) else {
            self.answer_null(id);
            return;
        };
        let limit = (p["limit"].as_u64()).map_or(type_search::LIMIT, |n| n as usize);
        let rewrite = p["rewrite"].as_bool().unwrap_or(false);
        let Some(target) = self.search_target(&uri) else {
            self.answer_null(id);
            return;
        };
        self.queue_search(id, &uri.clone(), "typeSearch", move |_| Search {
            uri,
            target,
            time_ms: None,
            kind: SearchKind::Types {
                query,
                limit,
                rewrite,
            },
        });
    }

    /// Completion after a `.` (`xs.`, `List.`): what the receiver or the
    /// namespace has, found by checking the file again with a dummy name
    /// after the dot ([`pos::DUMMY`]), on a search thread as the context at
    /// a position is: the text doesn't parse as typed, and the receiver's
    /// type may be new. The request back if it isn't after a dot.
    fn member_completion(&self, request: Request) -> Option<Request> {
        let Ok(p) = parse::<lsp_types::CompletionParams>(&request) else {
            return Some(request);
        };
        let at = p.text_document_position;
        let uri = at.text_document.uri;
        let Some(text) = self.texts.borrow().get(&uri).cloned() else {
            return Some(request);
        };
        let complete::Typed::Member { dot, wanted, .. } =
            complete::typed(&text, offset_at(&text, at.position))
        else {
            return Some(request);
        };
        let wanted = wanted.len();
        let Some(target) = self.search_target(&uri) else {
            return Some(request);
        };
        self.queue_search(request.id, &uri.clone(), "completion", move |_| Search {
            uri,
            target,
            time_ms: None,
            kind: SearchKind::Members { dot, wanted },
        });
        None
    }

    fn answer_null(&self, id: lsp_server::RequestId) {
        let _ = self
            .connection
            .sender
            .send(Response::new_ok(id, serde_json::Value::Null).into());
    }

    /// What a search thread needs to work on the document `uri`: its text
    /// as the editor has it, its path, and in a project's file the
    /// project's folder, the file's path in it and the other open files'
    /// text (by path in the project). None for a document that isn't a
    /// file open in the editor.
    fn search_target(&self, uri: &Url) -> Option<SearchTarget> {
        let path = uri.to_file_path().ok()?;
        let project = {
            let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
            // A project's file: its folder and its path in it.
            locate(&nav, uri).and_then(|(root, ws, place)| match place {
                Place::Program(relative) if ws.project => Some((root.to_path_buf(), relative)),
                _ => None,
            })
        }
        // Before the file's first check is published, the answers `locate`
        // reads aren't there yet: find its project as the checker will, so
        // that a search uses the project's other files rather than checking
        // the file on its own (SW-2784).
        .or_else(|| self.source_project(&path));
        let text = self.texts.borrow().get(uri).cloned()?;
        let project = project.map(|(root, path_in)| {
            let open: BTreeMap<String, String> = (self.texts.borrow().iter())
                .filter_map(|(u, t)| {
                    let p = u.to_file_path().ok()?;
                    Some((relative(&root, &p)?, t.clone()))
                })
                .collect();
            (root, path_in, open)
        });
        Some(SearchTarget {
            text,
            path,
            project,
        })
    }

    /// The project holding `path`, found from the source as the checker
    /// finds a file's home ([`Checker::home_of`]): its folder and the
    /// file's path in it, when it is one of the project's sources.
    fn source_project(&self, path: &Path) -> Option<(PathBuf, String)> {
        let root = self.source.find_project(path.parent()?)?;
        let relative = relative(&root, path)?;
        let sources = self.source.sources(&root)?;
        sources_hold(&sources, &relative).then_some((root, relative))
    }

    /// If the checker will open the project of the document `path` because of
    /// it, holds the project's searches back until it has: one that ran before
    /// would check the library itself, beside the checker.
    fn opening(&self, path: &Path) -> Option<Opening> {
        let (root, _) = self.source_project(path)?;
        let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
        (!nav.workspaces.contains_key(&root)).then(|| Opening::new(&self.opening, root))
    }

    /// Queues a search for request `id` about `uri`, to a worker. A newer
    /// request of the same `kind` for the document supersedes the older
    /// ones. `make` gets the document's version and makes the work to do.
    fn queue_search(
        &self,
        id: lsp_server::RequestId,
        uri: &Url,
        kind: &'static str,
        make: impl FnOnce(i32) -> Search,
    ) {
        self.supersede(uri, Some(kind), "A newer request replaced this code action");
        let Some((version, generation)) = ({
            let state = lock(&self.searches.state);
            state.version(uri).map(|v| (v, state.generation))
        }) else {
            self.answer_null(id);
            return;
        };
        if self.searches.stopped.load(Ordering::SeqCst) {
            self.answer_null(id);
            return;
        }
        // The proof search is the slow one (seconds, more the first time in
        // a browser): the client shows it as progress while it runs.
        let doing = match kind {
            "searchProof" => Some("Searching for a proof"),
            costly::PICKED => Some("Working out the edit"),
            _ => None,
        };
        let progress = doing.filter(|_| self.work_done_progress).map(|_| {
            format!(
                "stitchwort-search-{}",
                self.refreshes.fetch_add(1, Ordering::Relaxed) + 1
            )
        });
        if let Some(token) = &progress {
            let create = Request::new(
                lsp_server::RequestId::from(format!("{token}-create")),
                "window/workDoneProgress/create".to_string(),
                serde_json::json!({"token": token}),
            );
            let _ = self.connection.sender.send(create.into());
            let begin = serde_json::json!({
                "kind": "begin",
                "title": doing,
                "cancellable": false,
            });
            let _ = self.connection.sender.send(progress_message(token, begin));
        }
        let pending = Arc::new(PendingSearch {
            uri: uri.clone(),
            kind,
            cancel: Arc::new(AtomicBool::new(false)),
            answered: AtomicBool::new(false),
            progress,
        });
        let mut search = make(version);
        search.time_ms = self.settings.search_time();
        let key = (uri.clone(), version, generation, search.key());
        if lock(&self.searches.state).panicked.contains(&key) {
            self.answer_null(id);
            return;
        }
        lock(&self.searches.pending).insert(id.clone(), pending.clone());
        let job = SearchJob {
            id: id.clone(),
            pending,
            version,
            generation,
            search,
        };
        if self.to_searches.send(job).is_err() {
            lock(&self.searches.pending).remove(&id);
            self.answer_null(id);
        }
    }

    /// A document's text changed (to `version`) or closed (`None`): the
    /// searches computing from the old text are stopped, answered with no
    /// action.
    fn document_moved(&self, uri: &Url, version: Option<i32>) {
        self.searches.document_moved(uri, version);
        self.supersede(uri, None, "The text changed while looking for code actions");
    }

    /// Stops the searches for `uri` not answered yet. A code action is
    /// answered with `ContentModified` (`reason`), not no action: the person
    /// asked at a `?` that has a goal, and "No code action here" would be
    /// false. Others are answered with no answer (`null`).
    fn supersede(&self, uri: &Url, kind: Option<&str>, reason: &str) {
        let old: Vec<_> = lock(&self.searches.pending)
            .iter()
            .filter(|(_, p)| &p.uri == uri && kind.is_none_or(|k| p.kind == k))
            .map(|(id, p)| (id.clone(), p.clone()))
            .collect();
        for (id, p) in old {
            p.cancel.store(true, Ordering::Relaxed);
            let response = if p.kind == "codeAction" {
                Response::new_err(id, ErrorCode::ContentModified as i32, reason.to_string())
            } else {
                Response::new_ok(id, serde_json::Value::Null)
            };
            p.answer(&self.connection.sender, response);
        }
    }

    /// The client's response to a request of the server's: only the one that
    /// offers "rename anyway" and those to a picked action's edit matter.
    fn replied(&self, response: Response) {
        if self.edit_answered(&response.id, response.result.as_ref()) {
            return;
        }
        let job = rename::RenameJob::Reply {
            id: response.id,
            result: response.result,
            document_changes: self.document_changes,
        };
        let _ = self.to_checker.send(Edit::Rename(job));
    }

    /// Asks the client to ask again for what the settings change: hints,
    /// lenses and tokens, if it said it can refresh them.
    fn refresh_client(&self) {
        let lenses = Settings::on(&self.settings.refresh_lenses);
        for (wanted, method) in [
            (
                Settings::on(&self.refresh_tokens),
                "workspace/semanticTokens/refresh",
            ),
            (
                Settings::on(&self.refresh_hints),
                "workspace/inlayHint/refresh",
            ),
            (lenses, "workspace/codeLens/refresh"),
        ] {
            if wanted {
                let n = self.refreshes.fetch_add(1, Ordering::Relaxed) + 1;
                let id = lsp_server::RequestId::from(format!("stitchwort-settings-{n}"));
                let request = Request::new(id, method.to_string(), serde_json::Value::Null);
                let _ = self.connection.sender.send(request.into());
            }
        }
    }

    fn edit(&self, edit: Edit) {
        debug_assert!(edit.interrupts());
        // Stops the check running, if any: it's for older text.
        self.cancel.with_edit(|| {
            let _ = self.to_checker.send(edit);
        });
    }

    /// The document `uri` has this text now, or was closed.
    fn set_text(&self, uri: &Url, text: Option<&str>) {
        fn set<K: std::hash::Hash + Eq>(texts: &mut HashMap<K, String>, k: K, text: Option<&str>) {
            match text {
                Some(text) => texts.insert(k, text.to_string()),
                None => texts.remove(&k),
            };
        }
        set(&mut self.texts.borrow_mut(), uri.clone(), text);
        if let Some(std) = std_path(uri) {
            set(&mut lock(&self.open_library), std.clone(), text);
            // Not as an edit of a program, which stops the check running.
            let _ = self.to_checker.send(Edit::LibraryText(std));
        }
    }

    fn notified(&self, n: Notification) {
        // A file to check: not a library file, which is read-only here even
        // when the editor opens the real file (`library_uri`).
        let path = |uri: &Url| {
            (uri.scheme() == "file" && std_path(uri).is_none())
                .then(|| uri.to_file_path().ok())
                .flatten()
        };
        match n.method.as_str() {
            notification::DidOpenTextDocument::METHOD => {
                let Ok(p) =
                    serde_json::from_value::<lsp_types::DidOpenTextDocumentParams>(n.params)
                else {
                    return;
                };
                // A library file (`stitchwort-std:`, or the real file)
                // is read-only: nothing to check.
                self.set_text(&p.text_document.uri, Some(&p.text_document.text));
                self.document_moved(&p.text_document.uri, Some(p.text_document.version));
                if let Some(path) = path(&p.text_document.uri) {
                    let opening = self.opening(&path);
                    self.edit(Edit::Open {
                        opening,
                        path,
                        text: p.text_document.text,
                        version: p.text_document.version,
                    });
                }
            }
            notification::DidChangeTextDocument::METHOD => {
                let Ok(p) =
                    serde_json::from_value::<lsp_types::DidChangeTextDocumentParams>(n.params)
                else {
                    return;
                };
                // Full text sync: the last change is the whole text.
                if let Some(change) = p.content_changes.last() {
                    self.set_text(&p.text_document.uri, Some(&change.text));
                    self.document_moved(&p.text_document.uri, Some(p.text_document.version));
                }
                if let (Some(path), Some(change)) = (
                    path(&p.text_document.uri),
                    p.content_changes.into_iter().last(),
                ) {
                    self.edit(Edit::Change {
                        path,
                        text: change.text,
                        version: p.text_document.version,
                    });
                }
            }
            "$/cancelRequest" => {
                let Ok(p) = serde_json::from_value::<lsp_types::CancelParams>(n.params) else {
                    return;
                };
                let id = match p.id {
                    NumberOrString::Number(n) => lsp_server::RequestId::from(n),
                    NumberOrString::String(s) => lsp_server::RequestId::from(s),
                };
                let pending = lock(&self.searches.pending).get(&id).cloned();
                if let Some(pending) = pending {
                    pending.cancel.store(true, Ordering::Relaxed);
                    pending.answer(
                        &self.connection.sender,
                        Response::new_err(
                            id,
                            ErrorCode::RequestCanceled as i32,
                            "cancelled".to_string(),
                        ),
                    );
                }
            }
            notification::DidCloseTextDocument::METHOD => {
                let Ok(p) =
                    serde_json::from_value::<lsp_types::DidCloseTextDocumentParams>(n.params)
                else {
                    return;
                };
                self.set_text(&p.text_document.uri, None);
                self.document_moved(&p.text_document.uri, None);
                if let Some(path) = path(&p.text_document.uri) {
                    self.edit(Edit::Close { path });
                }
            }
            notification::DidSaveTextDocument::METHOD => {
                let Ok(p) =
                    serde_json::from_value::<lsp_types::DidSaveTextDocumentParams>(n.params)
                else {
                    return;
                };
                if let Some(path) = path(&p.text_document.uri) {
                    let _ = self.to_checker.send(Edit::Saved { path, text: p.text });
                }
            }
            notification::DidChangeConfiguration::METHOD => {
                let settings = n.params.get("settings").unwrap_or(&n.params);
                if self.settings.apply(settings) {
                    self.searches.forget_panics();
                    self.refresh_client();
                }
            }
            notification::DidChangeWatchedFiles::METHOD => {
                let Ok(p) =
                    serde_json::from_value::<lsp_types::DidChangeWatchedFilesParams>(n.params)
                else {
                    return;
                };
                // A watched file may be the project's configuration, a source
                // on disk or its check cache, which every search reads.
                self.searches.forget_panics();
                for change in p.changes {
                    if let Some(path) = path(&change.uri) {
                        self.edit(Edit::Disk { path });
                    } else if let Some(std) = std_path(&change.uri) {
                        let _ = self.to_checker.send(Edit::LibraryText(std));
                    }
                }
            }
            // Not LSP: files the client wants checked and published first,
            // with the one being edited (the files of the day an editor
            // shows, which it opens one at a time). `{"uris": [...]}`;
            // replaces the list given before.
            "stitchwort/focus" => {
                let Some(uris) = n.params.get("uris").and_then(|u| u.as_array()) else {
                    return;
                };
                let paths = (uris.iter())
                    .filter_map(|u| u.as_str().and_then(|u| Url::parse(u).ok()))
                    .filter_map(|u| path(&u))
                    .collect();
                self.edit(Edit::Focus { paths });
            }
            // Not LSP: check the whole of each project, which an
            // `Options::open_scope` server otherwise keeps to the open files.
            "stitchwort/checkProject" => self.edit(Edit::Whole),
            _ => {}
        }
    }

    /// `textDocument/completion`. After `(` or `[` in a call, the
    /// parameter names to give by name (docs/proposals/named-arguments.md
    /// §6.3): those of the function not given by name yet, found by its name
    /// among the file's last published references, so an edit that doesn't
    /// parse (the call being typed) doesn't hide it. Elsewhere, the names in
    /// scope ([`complete`]), with those parameter names first inside a call.
    fn completions(
        &self,
        nav: &Nav,
        uri: &Url,
        at: Position,
        trigger: Option<&str>,
    ) -> Option<Vec<lsp_types::CompletionItem>> {
        let texts = self.texts.borrow();
        let text = texts.get(uri)?;
        let (_, ws, place) = locate(nav, uri)?;
        let file = ws.files.get(&place)?;
        let offset = offset_at(text, at);
        let mut items: Vec<lsp_types::CompletionItem> = pos::signature_at(file, text, offset)
            .map(|signature| {
                signature
                    .wanted()
                    .map(|p| lsp_types::CompletionItem {
                        insert_text: Some(format!("{} := ", p.name)),
                        detail: Some(match &p.default {
                            Some(default) => format!("{} := {default}", p.name),
                            None => p.ty.clone(),
                        }),
                        kind: Some(lsp_types::CompletionItemKind::VARIABLE),
                        sort_text: Some(format!("! {}", p.name)),
                        label: p.name.clone(),
                        ..Default::default()
                    })
                    .collect()
            })
            .unwrap_or_default();
        if matches!(trigger, Some("(" | "[")) {
            return Some(items);
        }
        let parsed = ws.parsed.get(&place);
        match complete::typed(text, offset) {
            complete::Typed::Nothing => {}
            complete::Typed::Name { wanted } => {
                let answers: Vec<&FileAnswers> = std::iter::once(file).chain(parsed).collect();
                let locals = complete::locals(&answers, &place, (at.line, at.character));
                let names = match (&file.names, parsed) {
                    (names, Some(p)) if names.is_empty() => &p.names,
                    (names, _) => names,
                };
                items.extend(complete::scope_items(locals, names, text, wanted));
            }
            complete::Typed::Member { .. } => {}
        }
        Some(items)
    }

    /// `textDocument/inlayHint`: the type of each `let` variable in the
    /// range whose type isn't written ([`pos_marks::let_hints`]). Nothing
    /// else gets a hint (D2244).
    fn inlay_hints(
        &self,
        nav: &Nav,
        p: &lsp_types::InlayHintParams,
    ) -> Option<Vec<lsp_types::InlayHint>> {
        let uri = &p.text_document.uri;
        if !Settings::on(&self.settings.inlay_hints) {
            return Some(Vec::new());
        }
        let texts = self.texts.borrow();
        let text = texts.get(uri)?;
        let (_, ws, place) = locate(nav, uri)?;
        let file = ws.files.get(&place)?;
        let hints = pos_marks::let_hints(file, &place, text, Some(ranged(p.range)));
        Some(
            hints
                .into_iter()
                .map(|h| lsp_types::InlayHint {
                    position: Position::new(h.line, h.character),
                    label: lsp_types::InlayHintLabel::String(h.label),
                    kind: Some(lsp_types::InlayHintKind::TYPE),
                    text_edits: None,
                    tooltip: None,
                    padding_left: Some(false),
                    padding_right: Some(false),
                    data: None,
                })
                .collect(),
        )
    }

    /// `textDocument/semanticTokens/full`: each name coloured by what it
    /// resolved to ([`pos_marks::semantic_marks`]), from the last check.
    fn semantic_tokens(&self, nav: &Nav, uri: &Url) -> Option<lsp_types::SemanticTokens> {
        if !Settings::on(&self.settings.semantic_colours) {
            return Some(lsp_types::SemanticTokens {
                result_id: None,
                data: Vec::new(),
            });
        }
        let (_, ws, place) = locate(nav, uri)?;
        let file = ws.files.get(&place)?;
        let texts = self.texts.borrow();
        let text = texts.get(uri).map_or("", String::as_str);
        let library = self.library_outline(uri);
        let outline = library.as_deref().unwrap_or(&file.outline);
        let mut data = Vec::new();
        let (mut line, mut start) = (0, 0);
        for m in pos_marks::semantic_marks(file, outline, &place, text) {
            data.push(lsp_types::SemanticToken {
                delta_line: m.line - line,
                delta_start: if m.line == line {
                    m.start - start
                } else {
                    m.start
                },
                length: m.length,
                token_type: m.token_type,
                token_modifiers_bitset: m.modifiers,
            });
            (line, start) = (m.line, m.start);
        }
        Some(lsp_types::SemanticTokens {
            result_id: None,
            data,
        })
    }

    /// `textDocument/signatureHelp`: the signature of the call the cursor
    /// is in, from the types the last check published ([`pos::signature_help_at`]).
    fn signature_help(
        &self,
        nav: &Nav,
        uri: &Url,
        at: Position,
    ) -> Option<lsp_types::SignatureHelp> {
        let texts = self.texts.borrow();
        let text = texts.get(uri)?;
        let (_, ws, place) = locate(nav, uri)?;
        let file = ws.files.get(&place)?;
        let help = pos::signature_help_at(file, text, offset_at(text, at))?;
        let parameters = help
            .parameters
            .iter()
            .map(|&label| lsp_types::ParameterInformation {
                label: lsp_types::ParameterLabel::LabelOffsets(label),
                documentation: None,
            })
            .collect();
        Some(lsp_types::SignatureHelp {
            signatures: vec![lsp_types::SignatureInformation {
                label: help.label,
                documentation: None,
                parameters: Some(parameters),
                active_parameter: None,
            }],
            active_signature: Some(0),
            active_parameter: help.active.and_then(|i| u32::try_from(i).ok()),
        })
    }

    /// The text of a document: the editor's, or the file's on disk.
    fn text(&self, uri: &Url) -> Option<String> {
        if let Some(text) = self.texts.borrow().get(uri).cloned() {
            return Some(text);
        }
        self.source.read(&uri.to_file_path().ok()?)
    }

    /// The outline of the library file `uri`, read from its text, open or on
    /// disk: the checker keeps none. `None` for any other document.
    fn library_outline(&self, uri: &Url) -> Option<Rc<[OutlineItem]>> {
        std_path(uri)?;
        let texts = self.texts.borrow();
        let text = match texts.get(uri) {
            Some(text) => Cow::Borrowed(text.as_str()),
            None => Cow::Owned(self.source.read(&uri.to_file_path().ok()?)?),
        };
        let mut last = self.library_outline.borrow_mut();
        if let Some((of, outline)) = &*last
            && **of == *text
        {
            return Some(outline.clone());
        }
        let outline: Rc<[OutlineItem]> = library_text::outline(&text).into();
        *last = Some((text.into_owned(), outline.clone()));
        Some(outline)
    }

    /// The answers to read for a request about the document `uri`, by
    /// position in it. For a library file open with another text than this
    /// server's ([`library_text::changed`]) they are that file's alone, as
    /// far as they hold for the open text ([`library_text::of_open_text`]).
    fn nav_for(&self, uri: &Url) -> NavFor<'_> {
        let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
        let texts = self.texts.borrow();
        let (Some(std), Some(now)) = (std_path(uri), texts.get(uri)) else {
            return NavFor::Checked(nav);
        };
        if !library_text::changed(&std, now) {
            return NavFor::Checked(nav);
        }
        let mut open = Nav::default();
        if let Some((root, ws, place)) = locate(&nav, uri)
            && let Some(known) = ws.files.get(&place)
        {
            let file = library_text::of_open_text(&std, known, now);
            open.workspaces.insert(
                root.to_path_buf(),
                WorkspaceNav {
                    project: ws.project,
                    files: [(place, file)].into(),
                    ..Default::default()
                },
            );
        }
        NavFor::OpenText(Box::new(open))
    }

    /// `found` as the editor's files are: a place in a library file whose
    /// text, open or on disk, isn't this server's is where that text has it,
    /// and left out if it is in a part that changed. Places in the document
    /// `placed` are its open text's already ([`Main::nav_for`]).
    fn moved(&self, placed: Option<&Url>, found: Vec<Location>) -> Vec<Location> {
        let placed = placed.and_then(std_path);
        let mut files: HashMap<Url, Option<library_text::Moves>> = HashMap::default();
        (found.into_iter())
            .filter_map(|mut location| {
                let std = std_path(&location.uri).filter(|std| placed.as_ref() != Some(std));
                let Some(std) = std else {
                    return Some(location);
                };
                let moves = (files.entry(location.uri.clone()))
                    .or_insert_with(|| library_text::Moves::of(&std, &self.text(&location.uri)?));
                if let Some(moves) = moves {
                    location.range = range(moves.range(ranged(location.range))?);
                }
                Some(location)
            })
            .collect()
    }

    fn answer(&self, request: Request) -> Response {
        if self.faults.request_panics_now(&request.method) {
            panic!("injected request fault");
        }
        let id = request.id.clone();
        let result = match request.method.as_str() {
            request::GotoDefinition::METHOD => parse::<lsp_types::GotoDefinitionParams>(&request)
                .map(|p| {
                    let at = p.text_document_position_params;
                    let uri = &at.text_document.uri;
                    let text = self.text(uri);
                    let nav = self.nav_for(uri);
                    let include = text.and_then(|text| {
                        include_definition(&*self.source, &nav, uri, &text, at.position)
                    });
                    let found = lookup(&nav, uri, at.position);
                    let response = include.map(GotoDefinitionResponse::Scalar).or_else(|| {
                        let (root, ws, r) = found?;
                        let one = |found: Location| self.moved(Some(uri), vec![found]).pop();
                        // A name an or-pattern binds in each alternative has
                        // a definition in each: all of them, the first
                        // alternative's first.
                        let bindings = bindings_of(root, ws, &r);
                        if bindings.len() > 1 {
                            return Some(GotoDefinitionResponse::Array(bindings));
                        }
                        ws.location(root, &r.target)
                            .and_then(one)
                            .map(GotoDefinitionResponse::Scalar)
                    });
                    serde_json::to_value(response)
                }),
            request::DocumentLinkRequest::METHOD => {
                parse::<lsp_types::DocumentLinkParams>(&request).map(|p| {
                    let uri = p.text_document.uri;
                    let text = self.text(&uri);
                    let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
                    serde_json::to_value(document_links(&*self.source, &nav, &uri, text.as_deref()))
                })
            }
            request::HoverRequest::METHOD => parse::<lsp_types::HoverParams>(&request).map(|p| {
                let at = p.text_document_position_params;
                // rust-analyzer's extension: a `range` beside the position,
                // when the position is inside a non-empty selection.
                let selection = request
                    .params
                    .get("range")
                    .and_then(|r| serde_json::from_value::<lsp_types::Range>(r.clone()).ok())
                    .filter(|r| r.start != r.end);
                let uri = &at.text_document.uri;
                let texts = self.texts.borrow();
                let text = texts.get(uri).map(String::as_str);
                let selection = selection
                    .map(|r| [r.start.line, r.start.character, r.end.line, r.end.character]);
                let (line, character) = (at.position.line, at.position.character);
                let found = {
                    let nav = self.nav_for(uri);
                    match std_path(uri) {
                        // Any workspace that has a reference there.
                        Some(std) => {
                            let place = Place::Library(std);
                            nav.workspaces.values().find_map(|ws| {
                                let file = ws.files.get(&place)?;
                                pos::hover_at(file, &place, text, line, character, selection)
                            })
                        }
                        None => locate(&nav, uri).and_then(|(_, ws, place)| {
                            let file = ws.files.get(&place)?;
                            pos::hover_at(file, &place, text, line, character, selection)
                        }),
                    }
                };
                serde_json::to_value(found.map(hover))
            }),
            request::Completion::METHOD => {
                parse::<lsp_types::CompletionParams>(&request).map(|p| {
                    let at = p.text_document_position;
                    let trigger = p
                        .context
                        .as_ref()
                        .and_then(|c| c.trigger_character.as_deref());
                    let items = {
                        let nav = self.nav_for(&at.text_document.uri);
                        self.completions(&nav, &at.text_document.uri, at.position, trigger)
                    };
                    // Incomplete: the names an import would bring are
                    // offered by what is typed, so ask again as it grows.
                    serde_json::to_value(items.map(|items| {
                        lsp_types::CompletionResponse::List(lsp_types::CompletionList {
                            is_incomplete: true,
                            items,
                        })
                    }))
                })
            }
            request::InlayHintRequest::METHOD => {
                parse::<lsp_types::InlayHintParams>(&request).map(|p| {
                    let hints = {
                        let nav = self.nav_for(&p.text_document.uri);
                        self.inlay_hints(&nav, &p)
                    };
                    serde_json::to_value(hints)
                })
            }
            request::SemanticTokensFullRequest::METHOD => {
                parse::<lsp_types::SemanticTokensParams>(&request).map(|p| {
                    let tokens = {
                        let nav = self.nav_for(&p.text_document.uri);
                        self.semantic_tokens(&nav, &p.text_document.uri)
                    };
                    serde_json::to_value(tokens)
                })
            }
            request::SignatureHelpRequest::METHOD => {
                parse::<lsp_types::SignatureHelpParams>(&request).map(|p| {
                    let at = p.text_document_position_params;
                    let help = {
                        let nav = self.nav_for(&at.text_document.uri);
                        self.signature_help(&nav, &at.text_document.uri, at.position)
                    };
                    serde_json::to_value(help)
                })
            }
            request::SelectionRangeRequest::METHOD => {
                parse::<lsp_types::SelectionRangeParams>(&request).map(|p| {
                    let texts = self.texts.borrow();
                    let text = texts.get(&p.text_document.uri).map(String::as_str);
                    let nav = self.nav_for(&p.text_document.uri);
                    let found = locate(&nav, &p.text_document.uri)
                        .and_then(|(_, ws, place)| ws.files.get(&place));
                    let chains: Vec<lsp_types::SelectionRange> = p
                        .positions
                        .iter()
                        .map(|at| selection_range(found, text, *at))
                        .collect();
                    serde_json::to_value(chains)
                })
            }
            request::References::METHOD => parse::<lsp_types::ReferenceParams>(&request).map(|p| {
                let at = p.text_document_position;
                let locations = {
                    let uri = &at.text_document.uri;
                    // Asked and answered in this server's texts, whose
                    // references are in every file.
                    let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
                    let position = match (std_path(uri), self.texts.borrow().get(uri)) {
                        (Some(std), Some(now)) => {
                            library_text::position_before(&std, now, at.position)
                        }
                        _ => Some(at.position),
                    };
                    let found = position.and_then(|position| lookup(&nav, uri, position));
                    found.map(|(root, ws, r)| {
                        self.moved(
                            None,
                            references(root, ws, &r, p.context.include_declaration),
                        )
                    })
                };
                serde_json::to_value(locations)
            }),
            request::DocumentSymbolRequest::METHOD => {
                parse::<lsp_types::DocumentSymbolParams>(&request).map(|p| {
                    let uri = &p.text_document.uri;
                    // Until the file's first check has finished, the outline
                    // comes from its text alone: the client asks once, as
                    // the file opens, and keeps the answer.
                    let located = match self.library_outline(uri) {
                        Some(outline) => Some(document_symbols(&outline)),
                        None => {
                            let nav = self.nav_for(uri);
                            locate(&nav, uri)
                                .and_then(|(_, ws, p)| ws.files.get(&p))
                                .map(|f| document_symbols(&f.outline))
                        }
                    };
                    let outline = match located {
                        Some(symbols) => Some(symbols),
                        None => (uri.scheme() == "file" && std_path(uri).is_none())
                            .then(|| self.text(uri))
                            .flatten()
                            .map(|text| document_symbols(&outline_of_text(&text, OUTLINE_STACK))),
                    };
                    serde_json::to_value(outline.map(DocumentSymbolResponse::Nested))
                })
            }
            request::FoldingRangeRequest::METHOD => {
                parse::<lsp_types::FoldingRangeParams>(&request).map(|p| {
                    let uri = &p.text_document.uri;
                    let text = self.text(uri);
                    let ranges = if let Some(outline) = self.library_outline(uri) {
                        folding_ranges(&outline, text.as_deref())
                    } else {
                        let nav = self.nav_for(uri);
                        match locate(&nav, uri).and_then(|(_, ws, p)| ws.files.get(&p)) {
                            Some(f) => folding_ranges(&f.outline, text.as_deref()),
                            None => text.as_deref().map_or_else(Vec::new, |text| {
                                (uri.scheme() == "file" && std_path(uri).is_none())
                                    .then(|| outline_of_text(text, OUTLINE_STACK))
                                    .map_or_else(Vec::new, |outline| {
                                        folding_ranges(&outline, Some(text))
                                    })
                            }),
                        }
                    };
                    serde_json::to_value(ranges)
                })
            }
            request::WorkspaceSymbolRequest::METHOD => {
                parse::<lsp_types::WorkspaceSymbolParams>(&request).map(|p| {
                    let found = {
                        let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
                        workspace_symbols(&nav, &p.query)
                    };
                    serde_json::to_value(WorkspaceSymbolResponse::Flat(found))
                })
            }
            request::CodeLensRequest::METHOD => {
                parse::<lsp_types::CodeLensParams>(&request).map(|p| {
                    let texts = self.texts.borrow();
                    let uri = &p.text_document.uri;
                    let lenses = match texts.get(uri) {
                        Some(text)
                            if uri.scheme() == "file" && Settings::on(&self.settings.code_lens) =>
                        {
                            lens::code_lenses(uri.as_str(), text)
                        }
                        _ => Vec::new(),
                    };
                    Ok(serde_json::Value::Array(lenses))
                })
            }
            lens::TESTS => parse::<lsp_types::CodeLensParams>(&request).map(|p| {
                // Open documents as the editor has them; other files as
                // they are on disk, so the panel can list a whole project.
                let uri = &p.text_document.uri;
                let text = self.texts.borrow().get(uri).cloned().or_else(|| {
                    let path = uri.to_file_path().ok()?;
                    std::fs::read_to_string(path).ok()
                });
                let tests = match text {
                    Some(text) if uri.scheme() == "file" => lens::test_list(&text),
                    _ => Vec::new(),
                };
                Ok(serde_json::Value::Array(tests))
            }),
            GOAL_AT => parse::<lsp_types::TextDocumentPositionParams>(&request).map(|p| {
                let goal = {
                    let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
                    goal_at(&nav, &p.text_document.uri, p.position)
                };
                serde_json::to_value(goal)
            }),
            RELIANCE => parse::<RelianceParams>(&request).map(|p| {
                let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
                Ok(reliance(&nav, &p))
            }),
            request::Formatting::METHOD => parse::<lsp_types::DocumentFormattingParams>(&request)
                .map(|p| serde_json::to_value(self.formatted(&p.text_document.uri, None))),
            request::RangeFormatting::METHOD => {
                parse::<lsp_types::DocumentRangeFormattingParams>(&request).map(|p| {
                    serde_json::to_value(self.formatted(&p.text_document.uri, Some(p.range)))
                })
            }
            _ => {
                return Response::new_err(
                    id,
                    ErrorCode::MethodNotFound as i32,
                    format!("unknown method {}", request.method),
                );
            }
        };
        match result {
            Ok(Ok(value)) => Response {
                id,
                result: Some(value),
                error: None,
            },
            Ok(Err(e)) => Response::new_err(id, ErrorCode::InternalError as i32, e.to_string()),
            Err(e) => Response::new_err(id, ErrorCode::InvalidParams as i32, e),
        }
    }
}

/// What the user is told when the formatter's own check fails (D3634). A
/// refused file (a syntax error) is not a formatter bug and stays silent:
/// the checker already shows its diagnostics.
const FORMATTER_BUG: &str = "Stitchwort formatter bug: this file was left unchanged. Run \
     `stitchwort fmt <file>` to see the details.";

/// The documents the formatter-bug warning was shown for, with the version
/// each was at, so one version is warned about once however often the
/// editor asks to format it.
#[derive(Default)]
struct FormatterBugsShown(HashMap<Url, i32>);

impl FormatterBugsShown {
    /// Whether to show the warning for `uri` at `version`, noting that it
    /// was shown.
    fn first_time(&mut self, uri: &Url, version: i32) -> bool {
        self.0.insert(uri.clone(), version) != Some(version)
    }
}

impl Main {
    /// The edits for a formatting request on an open document, warning the
    /// user (once per document version) if the formatter failed its own
    /// check.
    fn formatted(&self, uri: &Url, range: Option<lsp_types::Range>) -> Vec<lsp_types::TextEdit> {
        let texts = self.texts.borrow();
        let Some(text) = texts.get(uri) else {
            return Vec::new();
        };
        let (edits, bug) = format_edits(stitchwort_fmt::format(text), text, range);
        if bug {
            let version = self.searches.version(uri).unwrap_or(0);
            if self.formatter_bugs.borrow_mut().first_time(uri, version) {
                self.notices
                    .plain(lsp_types::MessageType::WARNING, FORMATTER_BUG);
            }
        }
        edits
    }
}

/// The edits that format `text`, given what the formatter made of it: one
/// replacing the whole document, or, with a `range`, one per declaration
/// the range overlaps whose text changes. No edits if the file is refused
/// (D1021), the formatter fails, or nothing changes: formatting never
/// answers with an error. The flag says the formatter failed its own check,
/// a bug to tell the user about.
fn format_edits(
    formatted: Result<String, stitchwort_fmt::Error>,
    text: &str,
    range: Option<lsp_types::Range>,
) -> (Vec<lsp_types::TextEdit>, bool) {
    match formatted {
        Ok(output) => (changes(text, output, range), false),
        Err(stitchwort_fmt::Error::Refused(_)) => (Vec::new(), false),
        Err(stitchwort_fmt::Error::Internal(_)) => (Vec::new(), true),
    }
}

/// The edits that turn `text` into `output`, as [`format_edits`] says.
fn changes(
    text: &str,
    output: String,
    range: Option<lsp_types::Range>,
) -> Vec<lsp_types::TextEdit> {
    if output == text {
        return Vec::new();
    }
    let Some(range) = range else {
        return vec![lsp_types::TextEdit::new(
            lsp_types::Range::new(Position::new(0, 0), position_at(text, text.len())),
            output,
        )];
    };
    let (from, to) = (offset_at(text, range.start), offset_at(text, range.end));
    let (Some(before), Some(after)) = (decl_regions(text), decl_regions(&output)) else {
        return Vec::new();
    };
    if before.len() != after.len() {
        return Vec::new();
    }
    before
        .iter()
        .zip(&after)
        .filter(|(old, new)| {
            old.start <= to && from <= old.end && text[(*old).clone()] != output[(*new).clone()]
        })
        .map(|(old, new)| {
            lsp_types::TextEdit::new(
                lsp_types::Range::new(position_at(text, old.start), position_at(text, old.end)),
                output[new.clone()].to_string(),
            )
        })
        .collect()
}

/// The byte range of each declaration of `text`: from its first token to
/// the end of the line of its last (so a trailing comment goes with it).
/// Comments and blank lines between declarations are in none.
fn decl_regions(text: &str) -> Option<Vec<std::ops::Range<usize>>> {
    let file = stitchwort_syntax::SourceMap::new().add("input.sw", text);
    let lexed = stitchwort_syntax::lex_with_trivia(file, text).ok()?;
    let decls = stitchwort_syntax::decl_ranges(&lexed.tokens).ok()?;
    Some(
        decls
            .into_iter()
            .filter(|d| !d.is_empty())
            .map(|d| {
                let start = lexed.tokens[d.start].span.start as usize;
                let last = lexed.tokens[d.end - 1].span.end as usize;
                let end = text[last..].find('\n').map_or(text.len(), |i| last + i);
                let end = if text[..end].ends_with('\r') {
                    end - 1
                } else {
                    end
                };
                start..end
            })
            .collect(),
    )
}

/// The byte offset of an LSP position (UTF-16 columns), clamped to the text.
fn offset_at(text: &str, at: Position) -> usize {
    pos::offset_at(text, at.line, at.character)
}

/// The LSP position of a byte offset.
fn position_at(text: &str, offset: usize) -> Position {
    let (line, character) = pos::position_at(text, offset);
    Position::new(line, character)
}

fn parse<P: serde::de::DeserializeOwned>(request: &Request) -> Result<P, String> {
    serde_json::from_value(request.params.clone()).map_err(|e| e.to_string())
}

/// Whether answering `request` reads the library files' answers: it is
/// about a library document, or it looks through every file of a workspace
/// (the references to a declaration, which the library's files may hold).
/// Everything else is answered from the project's own files: a definition in
/// the library is found from the reference to it.
fn wants_library(request: &Request) -> bool {
    if request.method == request::References::METHOD {
        return true;
    }
    let uri = |v: &serde_json::Value| {
        let uri = v.get("uri")?.as_str()?;
        Some(std_path(&Url::parse(uri).ok()?).is_some())
    };
    let params = &request.params;
    (params.get("textDocument").and_then(uri))
        .or_else(|| uri(params))
        .unwrap_or(false)
}

/// The workspace and file of a document.
fn locate<'n>(nav: &'n Nav, uri: &Url) -> Option<(&'n Path, &'n WorkspaceNav, Place)> {
    if let Some(std) = std_path(uri) {
        let place = Place::Library(std);
        // A library file's references are in the workspaces that loaded
        // it: the first that has some.
        return nav
            .workspaces
            .iter()
            .find(|(_, ws)| ws.files.get(&place).is_some_and(|f| !f.refs.is_empty()))
            .map(|(root, ws)| (root.as_path(), ws, place));
    }
    let (root, ws, place) = program_at(nav, uri)?;
    ws.files.contains_key(&place).then_some((root, ws, place))
}

/// The workspace holding the program file `uri`, checked or not.
fn program_at<'n>(nav: &'n Nav, uri: &Url) -> Option<(&'n Path, &'n WorkspaceNav, Place)> {
    let path = uri.to_file_path().ok()?;
    nav.workspaces.iter().find_map(|(root, ws)| {
        let place = if ws.project {
            let relative = path.strip_prefix(root).ok()?;
            let parts: Vec<&str> = relative.iter().filter_map(|c| c.to_str()).collect();
            Place::Program(parts.join("/"))
        } else if path == *root {
            Place::Program(path.to_string_lossy().into_owned())
        } else {
            return None;
        };
        Some((root.as_path(), ws, place))
    })
}

/// The reference at a position of a document.
fn lookup<'n>(
    nav: &'n Nav,
    uri: &Url,
    at: Position,
) -> Option<(&'n Path, &'n WorkspaceNav, LiveRef)> {
    if let Some(std) = std_path(uri) {
        // Any workspace that has a reference there.
        let place = Place::Library(std);
        return nav.workspaces.iter().find_map(|(root, ws)| {
            let r = ws.files.get(&place)?.ref_at(at.line, at.character)?;
            Some((root.as_path(), ws, r.clone()))
        });
    }
    let (root, ws, place) = locate(nav, uri)?;
    let file = ws.files.get(&place)?;
    let r = pos::reference_at(file, &place, at.line, at.character)?;
    Some((root, ws, r))
}

/// The `include`s in `text`: the path written and the span of its string,
/// quotes included.
fn includes(text: &str) -> Vec<(String, stitchwort_syntax::Span)> {
    let file = SourceMap::new().add("include.sw", text);
    let tokens = stitchwort_syntax::lex_recovering(file, text).tokens;
    tokens
        .windows(2)
        .filter(|pair| pair[0].tok == stitchwort_syntax::Tok::KwInclude)
        .filter_map(|pair| match &pair[1].tok {
            stitchwort_syntax::Tok::Str(path) => Some((path.clone(), pair[1].span)),
            _ => None,
        })
        .collect()
}

/// Where an `include` in the program file `place` of workspace `root`
/// points: the file's URI, if the path stays inside the include root and
/// the file can be read, as the checker requires.
fn include_target(
    source: &dyn Source,
    root: &Path,
    project: bool,
    place: &Place,
    path: &str,
) -> Option<Url> {
    let (from, folder): (&str, &Path) = match place {
        Place::Program(from) if project => (from, root),
        Place::Program(from) => (
            Path::new(from).file_name().and_then(|n| n.to_str())?,
            Path::new(from).parent()?,
        ),
        Place::Library(_) => return None,
    };
    let full = stitchwort_elab::project::resolve_include(from, path)?;
    source.files(folder).include_files()?.read(&full).ok()?;
    Url::from_file_path(folder.join(full)).ok()
}

/// The document links for the `include`s in `text`.
fn document_links(
    source: &dyn Source,
    nav: &Nav,
    uri: &Url,
    text: Option<&str>,
) -> Vec<DocumentLink> {
    let Some(text) = text else {
        return Vec::new();
    };
    let Some((root, ws, place)) = program_at(nav, uri) else {
        return Vec::new();
    };
    includes(text)
        .into_iter()
        .filter_map(|(path, span)| {
            let target = include_target(source, root, ws.project, &place, &path)?;
            Some(DocumentLink {
                range: lsp_types::Range::new(
                    position_at(text, span.start as usize),
                    position_at(text, span.end as usize),
                ),
                target: Some(target),
                tooltip: None,
                data: None,
            })
        })
        .collect()
}

/// The definition of an `include` string at `at`: the included file's start.
fn include_definition(
    source: &dyn Source,
    nav: &Nav,
    uri: &Url,
    text: &str,
    at: Position,
) -> Option<Location> {
    let (root, ws, place) = program_at(nav, uri)?;
    let offset = offset_at(text, at);
    let (path, _) = includes(text)
        .into_iter()
        .find(|(_, span)| span.start as usize <= offset && offset < span.end as usize)?;
    let target = include_target(source, root, ws.project, &place, &path)?;
    Some(Location::new(
        target,
        lsp_types::Range::new(Position::new(0, 0), Position::new(0, 0)),
    ))
}

/// The identifier the position is in or at the end of, as a range.
fn word_at(text: &str, at: Position) -> Option<lsp_types::Range> {
    pos::word_at(text, at.line, at.character).map(range)
}

/// The ranges around `at`, as Expand Selection steps through them: the
/// expressions containing it, innermost first, then the declarations. An
/// empty range at `at` if nothing is known.
fn selection_range(
    file: Option<&FileAnswers>,
    text: Option<&str>,
    at: Position,
) -> lsp_types::SelectionRange {
    let here = [at.line, at.character, at.line, at.character];
    // The first step is the word under the cursor, if there is one.
    let word = text
        .and_then(|t| word_at(t, at))
        .map(|r| [r.start.line, r.start.character, r.end.line, r.end.character]);
    let mut chain: Vec<[u32; 4]> = vec![word.unwrap_or(here)];
    if let Some(file) = file {
        let mut outer = file.expr_chain(here);
        let mut decls: Vec<[u32; 4]> = file
            .outline
            .iter()
            .map(|item| item.full_range)
            .filter(|r| (r[0], r[1]) <= (here[0], here[1]) && (here[2], here[3]) <= (r[2], r[3]))
            .collect();
        decls.sort_by_key(|r| (std::cmp::Reverse((r[0], r[1])), (r[2], r[3])));
        outer.extend(decls);
        for r in outer {
            // Each step must strictly contain the one before it.
            let last = chain[chain.len() - 1];
            let contains = (r[0], r[1]) <= (last[0], last[1]) && (last[2], last[3]) <= (r[2], r[3]);
            if contains && r != last {
                chain.push(r);
            }
        }
    }
    let mut parent: Option<Box<lsp_types::SelectionRange>> = None;
    for r in chain.into_iter().rev() {
        parent = Some(Box::new(lsp_types::SelectionRange {
            range: range(r),
            parent,
        }));
    }
    *parent.expect("the chain has the position")
}

/// The hover for the client.
fn hover(h: pos::Hover) -> Hover {
    Hover {
        contents: HoverContents::Markup(MarkupContent {
            kind: MarkupKind::Markdown,
            value: h.markdown,
        }),
        range: Some(range(h.range)),
    }
}

/// Where the local variable `r` refers to is bound, in order: one place,
/// or several for a name an or-pattern binds in each alternative.
fn bindings_of(root: &Path, ws: &WorkspaceNav, r: &LiveRef) -> Vec<Location> {
    if r.kind != "local" {
        return Vec::new();
    }
    let mut found = vec![r.target.range];
    if let Some(file) = ws.files.get(&r.target.place) {
        found.extend(
            file.refs
                .iter()
                .filter(|o| o.binding && o.target == r.target)
                .map(|o| o.range),
        );
    }
    found.sort();
    found.dedup();
    found
        .into_iter()
        .filter_map(|range| {
            ws.location(
                root,
                &Loc {
                    place: r.target.place.clone(),
                    range,
                },
            )
        })
        .collect()
}

/// Everything in the workspace that refers to what `r` does, in file and
/// position order; with the declaration if `declaration`.
fn references(root: &Path, ws: &WorkspaceNav, r: &LiveRef, declaration: bool) -> Vec<Location> {
    let mut found: Vec<Loc> = Vec::new();
    for (place, file) in &ws.files {
        for other in &file.refs {
            let here = Loc {
                place: place.clone(),
                range: other.range,
            };
            if other.target == r.target && here != r.target {
                found.push(here);
            }
        }
    }
    if declaration {
        found.push(r.target.clone());
    }
    found.sort_by(|a, b| (&a.place, a.range).cmp(&(&b.place, b.range)));
    found.dedup();
    found
        .iter()
        .filter_map(|loc| ws.location(root, loc))
        .collect()
}

fn symbol_kind(kind: &str) -> SymbolKind {
    match kind {
        "def" | "theorem" | "test" => SymbolKind::FUNCTION,
        "instance" => SymbolKind::OBJECT,
        "type" | "record" => SymbolKind::STRUCT,
        "data" => SymbolKind::ENUM,
        "interface" | "ability" => SymbolKind::INTERFACE,
        "ctor" => SymbolKind::ENUM_MEMBER,
        "field" => SymbolKind::FIELD,
        "op" => SymbolKind::METHOD,
        _ => SymbolKind::VARIABLE,
    }
}

fn short(name: &str) -> &str {
    match name.rsplit('.').next() {
        Some(s) if !s.is_empty() => s,
        _ => name,
    }
}

/// A file's outline, nested by container.
fn document_symbols(outline: &[OutlineItem]) -> Vec<DocumentSymbol> {
    fn build(outline: &[OutlineItem], parent: Option<usize>) -> Vec<DocumentSymbol> {
        outline
            .iter()
            .enumerate()
            .filter(|(_, item)| item.parent == parent)
            .map(|(i, item)| {
                #[allow(deprecated)]
                DocumentSymbol {
                    name: short(&item.name).to_string(),
                    detail: Some(item.ty.clone().unwrap_or_else(|| item.kind.to_string())),
                    kind: symbol_kind(item.kind),
                    tags: None,
                    deprecated: None,
                    range: range(item.full_range),
                    selection_range: range(item.range),
                    children: Some(build(outline, Some(i))),
                }
            })
            .collect()
    }
    build(outline, None)
}

/// A file's folds: one per top-level declaration on more than one line, and
/// one per run of three or more consecutive line comments.
fn folding_ranges(outline: &[OutlineItem], text: Option<&str>) -> Vec<FoldingRange> {
    let mut folds: Vec<FoldingRange> = (outline.iter())
        .filter(|item| item.parent.is_none())
        .filter_map(|item| {
            let [start, _, end, _] = item.full_range;
            (start < end).then(|| FoldingRange {
                start_line: start,
                end_line: end,
                ..Default::default()
            })
        })
        .collect();
    if let Some(text) = text {
        folds.extend(comment_folds(text));
    }
    folds.sort_by_key(|f| (f.start_line, f.end_line));
    folds
}

/// The folds of runs of three or more consecutive line comments.
fn comment_folds(text: &str) -> Vec<FoldingRange> {
    let mut sources = SourceMap::new();
    let id = sources.add(String::new(), text.to_string());
    let (lexed, _) = stitchwort_syntax::lex_recovering_with_trivia(id, text);
    let push_run = |folds: &mut Vec<FoldingRange>, (start, end): (u32, u32)| {
        if end - start >= 2 {
            folds.push(FoldingRange {
                start_line: start,
                end_line: end,
                kind: Some(FoldingRangeKind::Comment),
                ..Default::default()
            });
        }
    };
    let mut folds = Vec::new();
    let mut run: Option<(u32, u32)> = None;
    let (mut at, mut line) = (0, 0);
    for trivia in lexed.trivia.iter().chain(std::iter::once(&lexed.eof)) {
        for comment in &trivia.leading {
            let start = comment.span.start as usize;
            line += text[at..start].bytes().filter(|&b| b == b'\n').count() as u32;
            at = start;
            run = Some(match run {
                // Two comments on one line belong to the same run.
                Some((first, last)) if line <= last + 1 => (first, line),
                Some((first, last)) => {
                    push_run(&mut folds, (first, last));
                    (line, line)
                }
                None => (line, line),
            });
        }
    }
    if let Some(run) = run {
        push_run(&mut folds, run);
    }
    folds
}

/// Whether the letters of `query` appear in order in `name`, ignoring case.
fn subsequence(query: &str, name: &str) -> bool {
    let mut chars = name.chars().flat_map(char::to_lowercase);
    query
        .chars()
        .flat_map(char::to_lowercase)
        .all(|q| chars.any(|c| c == q))
}

/// The program's declarations whose name matches `query`, best first (the
/// exact short name, then a part of the full name, then its letters in
/// order), as the VS Code extension ranked them.
fn workspace_symbols(nav: &Nav, query: &str) -> Vec<SymbolInformation> {
    let q = query.to_lowercase();
    let mut scored = Vec::new();
    for (root, ws) in &nav.workspaces {
        // The checked files' outlines, then those of the project's other
        // files, read from their syntax (the checker may not have reached
        // them yet).
        let mut outlines: Vec<(Place, &[OutlineItem])> = ws
            .files
            .iter()
            .filter(|(place, _)| !matches!(place, Place::Library(_)))
            .map(|(place, file)| (place.clone(), file.outline.as_slice()))
            .collect();
        for (path, outline) in &ws.outlines {
            let place = Place::Program(path.clone());
            if !ws.files.contains_key(&place) {
                outlines.push((place, outline.as_slice()));
            }
        }
        for (place, outline) in outlines {
            for item in outline {
                let name = short(&item.name);
                let score = if q.is_empty() {
                    3
                } else if name.to_lowercase() == q {
                    0
                } else if item.name.to_lowercase().contains(&q) {
                    1
                } else if subsequence(&q, &item.name) {
                    2
                } else {
                    continue;
                };
                let loc = Loc {
                    place: place.clone(),
                    range: item.range,
                };
                let Some(location) = ws.location(root, &loc) else {
                    continue;
                };
                let container = item.parent.map(|p| outline[p].name.clone());
                #[allow(deprecated)]
                let symbol = SymbolInformation {
                    name: name.to_string(),
                    kind: symbol_kind(item.kind),
                    tags: None,
                    deprecated: None,
                    location,
                    container_name: container,
                };
                scored.push((score, scored.len(), symbol));
            }
        }
    }
    scored.sort_by_key(|(score, i, _)| (*score, *i));
    scored.into_iter().map(|(_, _, s)| s).collect()
}

// ---- the checker thread ---------------------------------------------------

/// A session for a project or a file on its own, before its cache and
/// cancel flag are set: the one place they're made, so that a
/// [`LibraryBundle`] made with [`library_bundle`] has the keys they look up.
///
/// Panics if the standard library's source is broken: for the paths that
/// run only after [`try_session_for`] has made a session (a fill thread,
/// the library bundle's build).
fn session_for(options: &Options) -> Session {
    Session::editor_for_stack(options.stack)
}

/// [`session_for`], giving a broken standard library (`--std-dir` may name
/// one) as the fault, for the checker to tell the user instead of crashing.
fn try_session_for(options: &Options) -> Result<Session, StartFault> {
    Session::try_editor_for_stack(options.stack)
}

/// [`session_for`] for a host that runs programs and checks in sessions of
/// its own (the playground's tests, runs and evaluations): replaying the
/// library from `options.library` when it holds the check cache, so such a
/// session doesn't check the library again.
pub fn library_session(options: &Options) -> Session {
    let mut session = session_for(options);
    if let Some(bundle) = options.library.get() {
        session
            .elab
            .set_check_cache(Rc::new(BundleStore(bundle.clone())));
    }
    session
}

/// The library files that checking the namespaces `targets` of the project
/// at `root` loads, with what they use: paths under `std/`, in the order
/// they load. It is the list a host records so that it can hand a server
/// those files' entries before the rest of the library
/// (`LibraryBundle::from_index`); the playground's build records one for
/// each AoC day.
///
/// The session is a [`library_session`], which loads a library file only
/// when something needs it, reading the project as the server does, so
/// that `entries` (namespace entries a server's
/// [`entry_sink`](Options::entry_sink) was told, as (unit, key, entry))
/// are replayed where they fit instead of the namespaces being checked
/// again; the files loaded are the same either way. The statistics say
/// how many were (`namespace_hits`, `namespace_misses`). `Err` if the
/// project can't be read or doesn't check.
pub fn project_library_files(
    options: &Options,
    source: &dyn Source,
    root: &Path,
    targets: Vec<String>,
    entries: &[(String, Key, Vec<u8>)],
) -> Result<(Vec<String>, stitchwort_elab::cache::Stats), Vec<stitchwort_syntax::Diagnostic>> {
    let mut session = library_session(options);
    if let Some(bundle) = options.library.get() {
        let store = LayeredStore::new(bundle.clone());
        for (unit, key, entry) in entries {
            store.restore(unit, key, entry);
        }
        session.elab.set_check_cache(Rc::new(store));
    }
    let name = root
        .file_name()
        .map_or("project".to_string(), |n| n.to_string_lossy().into_owned());
    let target = stitchwort_driver::project::Target::Namespaces(targets);
    session.load_project(&*source.files(root), &name, &target)?;
    Ok((
        session.elab.loaded_library_files(),
        session.elab.check_cache_stats(),
    ))
}

/// Checks the standard library as the server's sessions with `options`
/// load it, and returns the entries written as a [`LibraryBundle`]'s bytes,
/// for [`Options::library`] in a host built from the same code (the
/// playground's `std.cache`, made by `web/build.sh`). The library files
/// that don't check under these limits are its `left_out`.
///
/// It then loads the library again from the bundle, as a project's session
/// would, and fails if any file that could be cached was checked again
/// instead: the keys didn't match, and the bundle would save nothing.
/// The `String` says what it holds.
pub fn library_bundle(options: &Options) -> Result<(Vec<u8>, String), String> {
    library_bundle_from(options, None)
}

/// [`library_bundle`], taking what the check cache folder `entries` holds of
/// this build's from there: only the library files it lacks are checked.
#[doc(hidden)]
pub fn library_bundle_from(
    options: &Options,
    entries: Option<&Path>,
) -> Result<(Vec<u8>, String), String> {
    let mut session = session_for(options);
    let recorder = Rc::new(BundleRecorder::default());
    session.elab.set_check_cache(match entries {
        Some(folder) => Rc::new(RecordedFrom {
            recorder: recorder.clone(),
            entries: CheckCache::at(folder),
        }),
        None => recorder.clone(),
    });
    let left_out = session.elab.load_libraries_that_check();
    let made = session.elab.check_cache_stats();
    drop(session);
    let bundle = Arc::new(recorder.finish(left_out));
    let mut again = session_for(options);
    again
        .elab
        .set_check_cache(Rc::new(BundleStore(bundle.clone())));
    let loaded = again.elab.load_libraries_except(&bundle.left_out);
    let replayed = again.elab.check_cache_stats();
    let summary = format!(
        "{} library files' entries; {} not cacheable; left out: {:?}",
        bundle.len(),
        made.uncacheable,
        bundle.left_out,
    );
    if loaded.is_err() || replayed.hits != bundle.len() || replayed.misses != made.uncacheable {
        return Err(format!(
            "the library doesn't load from its bundle: {} hits and {} misses ({summary})",
            replayed.hits, replayed.misses
        ));
    }
    Ok((bundle.encode(), summary))
}

/// A [`BundleRecorder`] that has what a check cache folder holds: an entry
/// read there is sealed as the bundle's are, and recorded.
struct RecordedFrom {
    recorder: Rc<BundleRecorder>,
    entries: CheckCache,
}

impl Store for RecordedFrom {
    fn compiler(&self) -> &str {
        self.recorder.compiler()
    }

    fn salt(&self, unit: &str) -> [u8; 16] {
        self.recorder.salt(unit)
    }

    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        let entry = self.entries.read(unit, key)?;
        let entry =
            stitchwort_elab::cache::reseal(&entry, key, self.entries.salt(unit), self.salt(unit))?;
        self.recorder.write(unit, key, &entry);
        Some(entry)
    }

    fn keeps(&self, unit: &str) -> bool {
        self.recorder.keeps(unit)
    }

    fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        self.recorder.write(unit, key, entry);
    }
}

/// The check cache, written only while every file of the project is as on
/// disk (an entry for unsaved text would only churn the cache). A library
/// file's entry says nothing of the project's text, so it is always written.
struct GatedCache {
    inner: CheckCache,
    writable: Rc<Cell<bool>>,
    /// Told of each library file read, if the client shows progress.
    library: Option<Rc<LibraryProgress>>,
}

/// What the user sees while the library is checked for a project: minutes
/// in a folder whose cache has none of it. The files that the open file uses
/// come first, and then its diagnostics; the rest after them
/// (`LiveProject::grow_library`). It begins at the first library file with
/// no entry, so a full cache shows nothing.
struct LibraryProgress {
    sender: Sender<Message>,
    waiting: Waiting,
    files: usize,
    /// The units of the library files looked up: a file is again after each
    /// rewind below it.
    seen: RefCell<BTreeSet<String>>,
    /// The most files that were ready.
    ready: Cell<usize>,
    shown: Cell<bool>,
    /// How often it has begun: a token serves once.
    begun: Cell<usize>,
    /// The open file's diagnostics have been published.
    answered: Cell<bool>,
    /// The load is over: a library file looked up later is no wait.
    over: Cell<bool>,
}

/// What waits for the library ([`LibraryProgress`]).
enum Waiting {
    /// A project's check, in this folder.
    Project(String),
    /// A search from a file on its own, which looks in all of the library:
    /// the search's number, since a token serves once.
    Search(usize),
}

impl LibraryProgress {
    fn new(sender: &Sender<Message>, project: &Path, files: usize) -> Rc<Self> {
        Self::waiting(
            sender,
            Waiting::Project(project.display().to_string()),
            files,
        )
    }

    fn for_search(sender: &Sender<Message>, files: usize) -> Rc<Self> {
        static SEARCHES: AtomicUsize = AtomicUsize::new(0);
        let number = SEARCHES.fetch_add(1, Ordering::Relaxed);
        Self::waiting(sender, Waiting::Search(number), files)
    }

    fn waiting(sender: &Sender<Message>, waiting: Waiting, files: usize) -> Rc<Self> {
        Rc::new(LibraryProgress {
            sender: sender.clone(),
            waiting,
            files: files.max(1),
            seen: RefCell::default(),
            ready: Cell::new(0),
            shown: Cell::new(false),
            begun: Cell::new(0),
            answered: Cell::new(false),
            over: Cell::new(false),
        })
    }

    /// A library file was looked up, and its entry found or not. The file is
    /// checked after this, so it isn't among those that are ready.
    fn looked_up(&self, unit: &str, found: bool) {
        if self.over.get() {
            return;
        }
        let ready = {
            let mut seen = self.seen.borrow_mut();
            seen.remove(unit);
            let ready = seen.len().clamp(self.ready.get(), self.files);
            seen.insert(unit.to_string());
            ready
        };
        self.ready.set(ready);
        if !found && !self.shown.replace(true) {
            self.begun.set(self.begun.get() + 1);
            let token = self.token();
            let create = Request::new(
                lsp_server::RequestId::from(format!("{token}-create")),
                "window/workDoneProgress/create".to_string(),
                serde_json::json!({ "token": token }),
            );
            let _ = self.sender.send(create.into());
            self.send(serde_json::json!({
                "kind": "begin",
                "title": "Checking the standard library",
                "cancellable": false,
                "percentage": 0,
            }));
        }
        self.report();
    }

    fn report(&self) {
        if !self.shown.get() {
            return;
        }
        let (ready, files) = (self.ready.get(), self.files);
        let then = match &self.waiting {
            Waiting::Search(_) => "The search looks in all of them, once they are checked.",
            Waiting::Project(_) if self.answered.get() => {
                "Errors in the open file are shown already."
            }
            Waiting::Project(_) => {
                "Those that the open file uses come first, and then its errors are shown."
            }
        };
        self.send(serde_json::json!({
            "kind": "report",
            "message": format!("{ready} of {files} files. {then}"),
            "percentage": ready * 100 / files,
        }));
    }

    /// The threads that check the library have `ready` files.
    fn filled(&self, ready: usize) {
        if ready.min(self.files) > self.ready.get() {
            self.ready.set(ready.min(self.files));
            self.report();
        }
    }

    /// The open file has to be checked (again): the library files looked up
    /// next are those it uses.
    fn unanswered(&self) {
        self.answered.set(false);
    }

    /// The open file's diagnostics have been published.
    fn answered(&self) {
        if !self.answered.replace(true) {
            self.report();
        }
    }

    fn token(&self) -> String {
        let begun = self.begun.get();
        match &self.waiting {
            Waiting::Project(folder) => format!("stitchwort-library-{begun}-{folder}"),
            Waiting::Search(number) => format!("stitchwort-library-search-{begun}-{number}"),
        }
    }

    fn send(&self, value: serde_json::Value) {
        let _ = self.sender.send(progress_message(&self.token(), value));
    }

    /// The library is loaded, or its load was given up.
    fn end(&self) {
        self.over.set(true);
        self.pause();
    }

    /// Nothing is being checked for the project now.
    fn pause(&self) {
        if self.shown.replace(false) {
            self.send(serde_json::json!({"kind": "end"}));
        }
    }
}

/// Ends the progress with the project's session, a panic included.
impl Drop for LibraryProgress {
    fn drop(&mut self) {
        self.pause();
    }
}

impl Store for GatedCache {
    fn compiler(&self) -> &str {
        self.inner.compiler()
    }
    fn kernel(&self) -> &str {
        self.inner.kernel()
    }
    fn read_others(&self, unit: &str, key: &Key) -> Vec<Vec<u8>> {
        self.inner.read_others(unit, key)
    }
    fn salt(&self, unit: &str) -> [u8; 16] {
        self.inner.salt(unit)
    }
    fn peek(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        let found = self.inner.peek(unit, key);
        if let (Some(_), Some(progress)) = (&found, &self.library)
            && unit.starts_with("std.")
        {
            progress.looked_up(unit, true);
        }
        found
    }
    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        let found = self.inner.read(unit, key);
        if let Some(progress) = &self.library
            && unit.starts_with("std.")
        {
            progress.looked_up(unit, found.is_some());
        }
        found
    }
    fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        if self.writable.get() || unit.starts_with("std.") {
            self.inner.write(unit, key, entry);
        }
    }
    fn keeps(&self, unit: &str) -> bool {
        (self.writable.get() || unit.starts_with("std.")) && self.inner.keeps(unit)
    }
}

/// A project the checker keeps.
struct ProjectWork {
    live: LiveProject,
    /// The source folders, from `stitchwort.yaml`.
    sources: Vec<String>,
    /// The texts on disk of the files open in the editor, by path.
    disk: BTreeMap<String, Option<String>>,
    writable: Rc<Cell<bool>>,
    /// How many units carried over from another build have been logged.
    carried_logged: usize,
    /// While the library is still being checked for it, what the user is
    /// shown of that, and what holds its searches back.
    library: Option<Rc<LibraryProgress>>,
    growing: Option<Growing>,
}

impl ProjectWork {
    /// Once a check of the project is done: a line saying how many units
    /// came from entries carried over from another build, if more have
    /// since it was last said, and whether it is the first time, when the
    /// user is shown it too (the label is the defence against taking a
    /// carried answer for a full one; check-cache-across-updates.md §6, §8).
    fn carried_over_note(&mut self, dir: &Path) -> Option<(String, bool)> {
        let stats = self.live.session.elab.check_cache_stats();
        if stats.carried_over() <= self.carried_logged {
            return None;
        }
        let first = self.carried_logged == 0;
        self.carried_logged = stats.carried_over();
        let units = stats.carried_over_units()?;
        Some((
            format!(
                "{}: {units} carried over from an earlier build of Stitchwort: its kernel \
                 accepted them, but this build hasn't elaborated them, so a change in what \
                 they mean or a new error can be hidden; `stitchwort check` checks them in full",
                dir.display(),
            ),
            first,
        ))
    }

    /// The whole library is loaded for it.
    fn library_grown(&mut self) {
        self.growing = None;
        if let Some(library) = self.library.take() {
            library.end();
        }
    }

    /// Whether `relative` (a path within the project) is one of its
    /// source files.
    fn holds(&self, relative: &str) -> bool {
        sources_hold(&self.sources, relative)
    }

    /// Whether every file is as on disk.
    fn saved(&self) -> bool {
        self.disk
            .iter()
            .all(|(path, disk)| self.live.text(path) == disk.as_deref())
    }
}

/// The in-memory check caches of the projects loaded so far, by project
/// folder, kept for the life of the checker so that loading the same project
/// again (the page re-opening it, SW-3072) replays what the first check
/// wrote instead of elaborating it again. Entries are keyed by content, so a
/// store from an earlier load is sound for a later one: a changed file, a
/// changed dependency or another compiler build is a miss, not a stale hit.
///
/// All the stores share one [`LayerBudget`], so their entries together stay
/// under the 192 MB cap (`LAYER_CAP_BYTES`) rather than each having its own.
/// A newly loaded project makes room for itself by clearing the least
/// recently loaded projects' entries while the others hold more than half
/// the budget. The stores are kept (emptied) rather than dropped, since the
/// loaded project's session holds the same store and would keep it alive.
#[derive(Default)]
struct ProjectCaches {
    budget: LayerBudget,
    /// The number of the most recent load: each store's age.
    loaded: Cell<u64>,
    stores: RefCell<BTreeMap<PathBuf, (u64, Rc<LayeredStore>)>>,
}

impl ProjectCaches {
    /// The store for the project at `root`: the one an earlier load made, or
    /// a new one sharing the budget.
    fn store(
        &self,
        root: &Path,
        bundle: &Arc<LibraryBundle>,
        log: Option<&stitchwort_driver::check_cache::StoreLog>,
        options: &Options,
    ) -> Rc<LayeredStore> {
        let mut stores = self.stores.borrow_mut();
        let loaded = self.loaded.get() + 1;
        self.loaded.set(loaded);
        if let Some((age, store)) = stores.get_mut(root) {
            *age = loaded;
            return store.clone();
        }
        while self.budget.used() > LAYER_CAP_BYTES / 2 {
            let oldest = (stores.iter())
                .min_by_key(|(_, (age, _))| *age)
                .map(|(root, _)| root.clone());
            let Some(oldest) = oldest else { break };
            if let Some((_, store)) = stores.remove(&oldest) {
                store.clear();
            }
        }
        let mut store = LayeredStore::with_budget(bundle.clone(), self.budget.clone());
        if let Some(log) = log {
            store = store.logging(log.clone());
        }
        if let Some(sink) = &options.entry_sink {
            store = store.with_sink(&root.to_string_lossy(), sink.clone());
        }
        let store = Rc::new(store);
        let restored = options
            .restored
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(root);
        for (unit, key, entry) in restored.into_iter().flatten() {
            store.restore(&unit, &key, &entry);
        }
        stores.insert(root.to_path_buf(), (loaded, store.clone()));
        store
    }

    /// Moves the entries the host handed over ([`Options::restored`]) since
    /// the last call into the stores of projects already loaded: the
    /// playground fetches a day's shipped entries when the day is opened,
    /// which may be after its project's first check began (SW-3061). Entries
    /// for a project not loaded yet stay until its store is made.
    fn restore_pending(&self, options: &Options) {
        let stores = self.stores.borrow();
        let mut pending = options.restored.lock().unwrap_or_else(|e| e.into_inner());
        for (root, (_, store)) in stores.iter() {
            for (unit, key, entry) in pending.remove(root).into_iter().flatten() {
                store.restore(&unit, &key, &entry);
            }
        }
    }
}

enum Work {
    Project(Box<ProjectWork>),
    File(Box<LiveFile>),
}

impl Work {
    /// Whether what the client is looking at (the file being edited, and the
    /// files it asked for with `stitchwort/focus`) still has to be checked.
    fn focus_pending(&self) -> bool {
        match self {
            Work::Project(p) => p.live.focus_pending(),
            Work::File(f) => f.pending(),
        }
    }

    fn pending(&self) -> bool {
        match self {
            Work::Project(p) => p.live.pending(),
            Work::File(f) => f.pending(),
        }
    }

    /// Whether library files are still to be checked for the project, once
    /// nothing of it is pending (`LiveProject::growing`).
    fn growing(&self) -> bool {
        matches!(self, Work::Project(p) if p.live.growing())
    }
}

struct Checker {
    options: Options,
    source: Arc<dyn Source>,
    sender: Sender<Message>,
    nav: Arc<RwLock<Nav>>,
    cancel: Arc<Interrupt>,
    /// By project folder, or a file's path.
    work: BTreeMap<PathBuf, Work>,
    /// The version of each open document's text.
    versions: HashMap<PathBuf, i32>,
    /// The workspace edited last: checked first.
    last: Option<PathBuf>,
    /// The files the client asked to have checked next (`stitchwort/focus`).
    also: Vec<PathBuf>,
    /// The client asked for the whole of each project (`stitchwort/checkProject`).
    whole: bool,
    /// The versions last announced (`stitchwort/checked`).
    announced: BTreeMap<String, i32>,
    /// The ids of the requests to the client so far (the refreshes).
    requests: u32,
    /// The diagnostics last published for each file, and its version then.
    published: HashMap<Url, (Option<i32>, Vec<lsp_types::Diagnostic>)>,
    /// The files whose client has been told something else since, because of
    /// an error held back (`held.rs`): whether one is shown there now.
    held: BTreeMap<Url, bool>,
    /// An edit's diagnostics are still to be published (for
    /// `Options::cancellations`).
    unanswered: bool,
    /// When a document was last opened or changed (`Options::sweep_quiet`).
    last_edit: Option<Instant>,
    /// The text and version of each open document, recorded before an edit
    /// is applied, so that a successor can open them again ([`Keeper`]).
    open: BTreeMap<PathBuf, (i32, String)>,
    /// The workspace each open document is kept under: its project's folder,
    /// or its own path. Decided once, when the document is opened, and then
    /// the only key for it: in `work`, for checking, and for quarantine,
    /// suspicion, retirement and blame. Working it out again from the disk
    /// can give another answer (the configuration reads but the project
    /// doesn't load, or reading it panics), and a panic stored under one key
    /// and looked up under another is never contained. It changes only when
    /// the project it names can't be loaded or doesn't list the document,
    /// which then stays on its own (`open_workspace`), and it goes when the
    /// document is closed. The one other place that changes it is
    /// rereading a changed `stitchwort.yaml` (`config_changed`, SW-1950).
    homes: BTreeMap<PathBuf, PathBuf>,
    /// The workspaces not checked, with the panic that led to it, until one
    /// of their files is edited.
    quarantined: BTreeMap<PathBuf, String>,
    /// The workspaces that panicked since they were last edited: another
    /// panic quarantines them.
    suspects: BTreeSet<PathBuf>,
    /// The quarantined workspaces whose own restart budget is spent: only a
    /// new session checks them again.
    retired: BTreeSet<PathBuf>,
    /// Checking has stopped for good (the restart budget is spent): why.
    stopped: Option<String>,
    /// Where recovered errors are shown; none when driven inline.
    notices: Option<Arc<Notices>>,
    /// The standard-library fault (rendered) the user was last told of.
    std_fault_told: Option<String>,
    /// The rename last refused for its problems, which can be applied anyway.
    anyway: Option<rename::Anyway>,
    /// Warnings kept on the declarations a rename changed the meaning of.
    warnings: rename::Warnings,
    /// The projects' in-memory check caches, kept across loads (SW-3072).
    caches: ProjectCaches,
    /// Where the edits arrive, to see whether any is waiting: set by
    /// [`Checker::run`] and [`Checker::pump`].
    waiting: Option<Receiver<Edit>>,
    /// The workspaces whose answers weren't published because an edit was
    /// waiting when they were ready ([`Checker::step`]): published once it
    /// is applied, unless a step of the edited text publishes them first.
    deferred: BTreeSet<PathBuf>,
    /// The project dropped when its last file closed, the most recent one
    /// only: opening a file of it again takes it back instead of loading it
    /// (SW-1950). There is no timer, so it stays until another project is
    /// dropped; the disk changes that arrive meanwhile are applied to it.
    lingering: Option<(PathBuf, ProjectWork)>,
}

/// A panic in the checker: the workspace it was working on, if known.
struct Panic {
    workspace: Option<PathBuf>,
    message: String,
}

/// How a checker thread ended.
enum Exit {
    /// The client has gone.
    Closed,
    /// A panic: what is left to hand to the successor.
    Panicked(Panic, Box<Keeper>),
}

/// What a checker thread hands to its successor when it panics: plain data
/// only. The sessions it held (`Rc`s, caches and whatever per-thread state
/// the panic left behind) are dropped with the thread; the successor builds
/// them again from the open texts.
#[derive(Default)]
struct Keeper {
    open: BTreeMap<PathBuf, (i32, String)>,
    homes: BTreeMap<PathBuf, PathBuf>,
    last: Option<PathBuf>,
    also: Vec<PathBuf>,
    whole: bool,
    announced: BTreeMap<String, i32>,
    requests: u32,
    published: HashMap<Url, (Option<i32>, Vec<lsp_types::Diagnostic>)>,
    quarantined: BTreeMap<PathBuf, String>,
    suspects: BTreeSet<PathBuf>,
    retired: BTreeSet<PathBuf>,
    stopped: Option<String>,
}

/// Restarts of the checker, from panics anywhere, that stop checking for the
/// whole session: three projects' worth of their own budget
/// ([`Budget::RESTARTS`]), so that a few broken projects can't reach it
/// before each has been retired. The panic that retires a project is not
/// counted, since it is the project's budget running out.
const BACKSTOP: usize = 15;

/// Runs the checker, and starts a new thread for it, from what the old one
/// kept, whenever it panics. A workspace that panics again with no edit in
/// between is quarantined; one that spends its own [`Budget`] is quarantined
/// for the rest of the session. Every panic but one that retires a workspace also counts against a larger
/// budget for the whole session (`BACKSTOP`), which stops checking
/// altogether: it is the only limit on panics that no workspace can be
/// blamed for.
fn keep_checker(
    options: Options,
    source: Arc<dyn Source>,
    sender: Sender<Message>,
    nav: Arc<RwLock<Nav>>,
    cancel: Arc<Interrupt>,
    edits: Receiver<Edit>,
    notices: Arc<Notices>,
) {
    let mut keeper = Keeper::default();
    let mut session = Budget::of(BACKSTOP);
    let mut budgets: BTreeMap<PathBuf, Budget> = BTreeMap::new();
    let mut told: BTreeSet<PathBuf> = BTreeSet::new();
    loop {
        let thread = {
            let (options, source, sender) = (options.clone(), source.clone(), sender.clone());
            let (nav, cancel, edits) = (nav.clone(), cancel.clone(), edits.clone());
            let notices = notices.clone();
            std::thread::Builder::new()
                .name("stitchwort-checker".into())
                .stack_size(options.stack)
                .spawn(move || {
                    Checker::resume(options, source, sender, nav, cancel, keeper, notices)
                        .run(&edits)
                })
        };
        let exit = match thread.map(|t| t.join()) {
            Ok(Ok(exit)) => exit,
            Ok(Err(_)) | Err(_) => {
                // Nothing to build a successor from.
                notices.recovery(
                    lsp_types::MessageType::ERROR,
                    "Stitchwort stopped checking after an internal error. \
                     Restart the server.",
                );
                return;
            }
        };
        let Exit::Panicked(panic, mut kept) = exit else {
            return;
        };
        let place = panic
            .workspace
            .as_ref()
            .map_or(String::new(), |w| format!(" in {}", w.display()));
        let what = format!("the checker panicked{place}: {}", panic.message);
        eprintln!("stitchwort lsp: {what}");
        if panic.workspace.is_none() {
            // Nothing to quarantine, and a successor given the same files
            // asked for would panic in the same place: it starts without
            // them, until the client asks again.
            kept.also.clear();
        }
        // Once stopped, a panic only restarts the thread: the pop-up has
        // been shown, and every file already shows why.
        let spent = kept.stopped.is_none()
            && (panic.workspace.as_ref()).is_some_and(|w| {
                !kept.retired.contains(w) && !budgets.entry(w.clone()).or_default().spend()
            });
        if kept.stopped.is_some() {
        } else if spent {
            // The panic that retires a project isn't charged to the session
            // (later ones are):
            // the project's own budget is what it costs, so `BACKSTOP` holds
            // that many projects' worth.
            if let Some(workspace) = panic.workspace {
                quarantine(&notices, &mut kept, workspace, true, true, &panic.message);
            }
        } else if !session.spend() {
            notices.recovery(
                lsp_types::MessageType::ERROR,
                "Stitchwort stopped checking after repeated internal errors. Edits no \
                 longer try again: restart the server.",
            );
            kept.stopped = Some(
                "internal error: checking stopped after repeated internal errors, and \
                 edits no longer try again: restart the server"
                    .to_string(),
            );
        } else if let Some(workspace) = panic.workspace.clone()
            && !kept.suspects.insert(workspace.clone())
        {
            // Told once for each time it is quarantined: a retry that
            // panics again is quarantined again, silently.
            let tell = told.insert(workspace.clone());
            quarantine(&notices, &mut kept, workspace, false, tell, &panic.message);
        } else {
            if let Some(workspace) = &panic.workspace {
                // A first panic starts afresh.
                told.remove(workspace);
            }
            notices.tell_recovered();
        }
        keeper = *kept;
    }
}

/// Quarantines `workspace` in `kept`, for good if `retired`, with a pop-up
/// if `tell`.
fn quarantine(
    notices: &Notices,
    kept: &mut Keeper,
    workspace: PathBuf,
    retired: bool,
    tell: bool,
    message: &str,
) {
    let name =
        (workspace.file_name()).map_or("a file".to_string(), |n| n.to_string_lossy().into_owned());
    if tell {
        notices.recovery(
            lsp_types::MessageType::ERROR,
            &format!(
                "Stitchwort stopped checking {name} after repeated internal errors. {}",
                if retired {
                    "Edits no longer try again: restart the server."
                } else {
                    "Edit one of its files to try again; if that keeps failing, restart the server."
                }
            ),
        );
    }
    kept.suspects.remove(&workspace);
    let why = if retired {
        format!(
            "checking {name} has stopped after repeated internal errors, and edits no longer \
             try again: restart the server. The last internal error: {message}"
        )
    } else {
        format!(
            "internal error while checking {name}: {message}; edit a file of it to try again, \
             or if that keeps failing, restart the server"
        )
    };
    if retired {
        kept.retired.insert(workspace.clone());
    }
    kept.quarantined.insert(workspace, why);
}

impl Checker {
    fn new(
        options: Options,
        source: Arc<dyn Source>,
        sender: Sender<Message>,
        nav: Arc<RwLock<Nav>>,
        cancel: Arc<Interrupt>,
    ) -> Self {
        Checker {
            options,
            source,
            sender,
            nav,
            cancel,
            work: BTreeMap::new(),
            versions: HashMap::default(),
            last: None,
            also: Vec::new(),
            whole: false,
            announced: BTreeMap::new(),
            requests: 0,
            published: HashMap::default(),
            held: BTreeMap::new(),
            unanswered: false,
            last_edit: None,
            open: BTreeMap::new(),
            homes: BTreeMap::new(),
            quarantined: BTreeMap::new(),
            suspects: BTreeSet::new(),
            retired: BTreeSet::new(),
            stopped: None,
            notices: None,
            std_fault_told: None,
            anyway: None,
            warnings: BTreeMap::new(),
            caches: ProjectCaches::default(),
            waiting: None,
            deferred: BTreeSet::new(),
            lingering: None,
        }
    }

    /// A checker that takes over from one that panicked: its documents are
    /// opened again from `keeper`, and nothing else is carried over.
    fn resume(
        options: Options,
        source: Arc<dyn Source>,
        sender: Sender<Message>,
        nav: Arc<RwLock<Nav>>,
        cancel: Arc<Interrupt>,
        keeper: Keeper,
        notices: Arc<Notices>,
    ) -> Self {
        let mut checker = Checker::new(options, source, sender, nav, cancel);
        checker.notices = Some(notices);
        let Keeper {
            open,
            homes,
            last,
            also,
            whole,
            announced,
            requests,
            published,
            quarantined,
            suspects,
            retired,
            stopped,
        } = keeper;
        checker.announced = announced;
        checker.requests = requests;
        checker.published = published;
        checker.quarantined = quarantined;
        checker.suspects = suspects;
        checker.retired = retired;
        checker.stopped = stopped;
        checker.also = also;
        checker.whole = whole;
        checker.open = open;
        checker.homes = homes;
        checker.last = last;
        checker
    }

    /// Opens the recorded documents again, each under the catch: a panic
    /// is blamed on the workspace of the document, as with an edit, and
    /// `open` stays whole for the next successor.
    fn reopen(&mut self) -> Result<(), Panic> {
        let last = self.last.clone();
        let result = self.reopen_documents();
        self.last = last;
        result
    }

    fn reopen_documents(&mut self) -> Result<(), Panic> {
        let open = self.open.clone();
        if let Some(why) = self.stopped.clone() {
            let keys: Vec<PathBuf> = {
                let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
                nav.workspaces.keys().cloned().collect()
            };
            for key in keys {
                self.forget(&key);
            }
            for (path, (version, _)) in open {
                self.versions.insert(path.clone(), version);
                self.show_error(&path, &why);
            }
            return Ok(());
        }
        let keys: Vec<PathBuf> = self.quarantined.keys().cloned().collect();
        for key in keys {
            self.forget(&key);
        }
        for (path, (version, text)) in open {
            self.caught(Some(&path), |c| c.open_text(&path, text, version))?;
        }
        self.caught(None, Checker::give_also)
    }

    /// The document `path` is open at `version` with `text`, unless its
    /// workspace is quarantined, which then shows why.
    fn open_text(&mut self, path: &Path, text: String, version: i32) {
        self.versions.insert(path.to_path_buf(), version);
        if let Some(key) = self.quarantine_key(path) {
            let why = self.quarantined[&key].clone();
            self.show_error(path, &why);
            return;
        }
        self.set_text(path, Some(text), true);
    }

    /// The quarantined workspace that `path` belongs to, if any.
    fn quarantine_key(&self, path: &Path) -> Option<PathBuf> {
        if self.quarantined.is_empty() {
            return None;
        }
        let key = self.workspace_of(path);
        self.quarantined.contains_key(&key).then_some(key)
    }

    /// The workspace of `path`: for an open document, its recorded home
    /// ([`Checker::homes`]); for any other path, where it would be kept if
    /// it were opened now.
    fn workspace_of(&self, path: &Path) -> PathBuf {
        match self.homes.get(path) {
            Some(home) => home.clone(),
            None => self.place(path),
        }
    }

    /// Records the home of the open document `path`, if it has none yet.
    fn settle_home(&mut self, path: &Path) {
        if !self.homes.contains_key(path) {
            let home = self.place(path);
            self.homes.insert(path.to_path_buf(), home);
        }
    }

    /// Where `path` would be kept if it were opened now: as it is already,
    /// or in a project already loaded that lists it, or else where
    /// [`Checker::home_of`] puts it, unless that is a loaded project that
    /// doesn't list it.
    fn place(&self, path: &Path) -> PathBuf {
        if self.work.contains_key(path) {
            return path.to_path_buf();
        }
        if let Some((key, _)) = self.project_of(path) {
            return key;
        }
        let home = self.home_of(path);
        if home != path && self.work.contains_key(&home) {
            return path.to_path_buf();
        }
        home
    }

    /// The folder of the project whose configuration lists `path` among its
    /// sources, or else `path` itself, for a file on its own. Reading the
    /// configuration may panic: that is caught here and logged, and the
    /// file is then on its own.
    fn home_of(&self, path: &Path) -> PathBuf {
        let in_project = || {
            let dir = self
                .source
                .find_project(path.parent().unwrap_or(Path::new("/")))?;
            let relative = relative(&dir, path)?;
            if self.options.faults.sources_panics_now(&dir) {
                panic!("injected fault reading a project's configuration");
            }
            let sources = self.source.sources(&dir)?;
            sources_hold(&sources, &relative).then_some(dir)
        };
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(in_project)) {
            Ok(home) => home.unwrap_or_else(|| path.to_path_buf()),
            Err(payload) => {
                let what = format!(
                    "internal error finding the project of {}: {}; checking it on its own",
                    path.display(),
                    panic_message(&*payload)
                );
                match &self.notices {
                    Some(notices) => notices.recovered(&what),
                    None => eprintln!("stitchwort lsp: {what}"),
                }
                path.to_path_buf()
            }
        }
    }

    /// A standard library with a fault in its source gives no session: the
    /// open file `path` shows it as its one diagnostic (the fault's own
    /// rendering, which names the library file), and the user is told once
    /// with a `window/showMessage` error. Nothing is checked until the
    /// library is fixed and the server restarted.
    fn show_std_fault(&mut self, path: &Path, fault: &StartFault) {
        let text = fault.to_string();
        eprintln!("stitchwort lsp: the standard library can't be used:\n{text}");
        self.show_error(path, &text);
        if self.std_fault_told.as_deref() != Some(text.as_str()) {
            if let Some(notices) = &self.notices {
                notices.plain(
                    lsp_types::MessageType::ERROR,
                    &format!("The standard library can't be used, so nothing is checked:\n{text}"),
                );
            }
            self.std_fault_told = Some(text);
        }
    }

    /// Shows `message` as the only diagnostic of the open file `path`.
    fn show_error(&mut self, path: &Path, message: &str) {
        let Ok(uri) = Url::from_file_path(path) else {
            return;
        };
        let version = self.versions.get(path).copied();
        let diagnostic = lsp_types::Diagnostic {
            severity: Some(DiagnosticSeverity::ERROR),
            source: Some("stitchwort".to_string()),
            message: message.to_string(),
            ..Default::default()
        };
        let shown = (version, vec![diagnostic]);
        if self.published.get(&uri) == Some(&shown) {
            return;
        }
        let params = PublishDiagnosticsParams {
            uri: uri.clone(),
            diagnostics: shown.1.clone(),
            version,
        };
        let n = Notification::new(notification::PublishDiagnostics::METHOD.to_string(), params);
        let _ = self.sender.send(n.into());
        self.published.insert(uri, shown);
    }

    /// What the successor needs, if the checker panicked, moved out of
    /// `self`: the sessions stay behind to be dropped afterwards.
    fn take_keeper(&mut self) -> Keeper {
        let open = std::mem::take(&mut self.open);
        let mut homes = std::mem::take(&mut self.homes);
        // A panic while closing a document can leave its home behind.
        homes.retain(|path, _| open.contains_key(path));
        Keeper {
            open,
            homes,
            last: self.last.take(),
            also: std::mem::take(&mut self.also),
            whole: self.whole,
            announced: std::mem::take(&mut self.announced),
            requests: self.requests,
            published: std::mem::take(&mut self.published),
            quarantined: std::mem::take(&mut self.quarantined),
            suspects: std::mem::take(&mut self.suspects),
            retired: std::mem::take(&mut self.retired),
            stopped: self.stopped.take(),
        }
    }

    /// Applies an edit, catching a panic.
    fn apply_caught(&mut self, edit: Edit) -> Result<(), Panic> {
        // `_done` answers the request that waits when it is dropped, after a
        // panic too.
        if let Edit::Library(_done) = edit {
            return self.library_caught();
        }
        if let Edit::LibraryText(std) = &edit {
            return self.caught(None, |c| c.notes_moved(std));
        }
        let path = edit.path().map(Path::to_path_buf);
        if let Edit::Disk { path } = &edit
            && let Some(dir) = config_dir(path)
        {
            // The project's own folder is the one to blame, not the
            // configuration file's path, which is no workspace's key.
            return self.caught(None, |c| c.apply(edit)).map_err(|mut panic| {
                panic.workspace = Some(dir);
                panic
            });
        }
        self.caught(path.as_deref(), |c| c.apply(edit))
    }

    /// Runs `f`, catching a panic and blaming it on the workspace of
    /// `path`, if there is one.
    fn caught<T>(
        &mut self,
        path: Option<&Path>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> Result<T, Panic> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(self))).map_err(|payload| {
            self.drop_held();
            Panic {
                workspace: path.map(|p| self.workspace_of(p)),
                message: checking_panic_message(&*payload),
            }
        })
    }

    /// [`Checker::step`], catching a panic.
    fn step_caught(&mut self, key: &Path) -> Result<(), Panic> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            if self.options.faults.checker_panics_now(key) {
                panic!("injected checker fault");
            }
            self.step(key)
        }))
        .map_err(|payload| {
            self.held_shown();
            self.drop_held();
            Panic {
                workspace: Some(key.to_path_buf()),
                message: checking_panic_message(&*payload),
            }
        })
    }

    /// Checks until the client goes or something panics. Only the catches
    /// are around the steps: the sessions are dropped here, after the unwind
    /// has finished, by the thread that is about to end. The [`Keeper`] is
    /// made before that, and the drop is under a catch, so a panic in a
    /// session's `Drop` can't lose it.
    fn run(mut self, edits: &Receiver<Edit>) -> Exit {
        let exit = match self.run_caught(edits) {
            Ok(()) => Exit::Closed,
            Err(panic) => Exit::Panicked(panic, Box::new(self.take_keeper())),
        };
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(self)));
        exit
    }

    fn run_caught(&mut self, edits: &Receiver<Edit>) -> Result<(), Panic> {
        self.waiting = Some(edits.clone());
        self.reopen()?;
        // An edit received while waiting for a start-up fill, so the
        // pause for typing still comes before the next step.
        let mut carried = false;
        loop {
            // Straight after a project's first answers are published and
            // announced: this thread has nothing the client waits for.
            self.library_caught()?;
            self.caught(None, Checker::complete_libraries)?;
            let idle = !self.work.values().any(Work::pending);
            let mut edited = std::mem::take(&mut carried);
            if idle && let Some(key) = self.growing_key() {
                // An edit before typing has paused needs the steps that
                // growing the library takes away.
                let filling = self.caught(Some(&key), |c| c.share_growth(&key))?;
                let quiet = if filling {
                    FILL_POLL
                } else {
                    (self.last_edit).map_or(Duration::ZERO, |t| {
                        self.options.sweep_quiet.saturating_sub(t.elapsed())
                    })
                };
                let mut waiting = edits.recv_timeout(quiet);
                if filling && matches!(waiting, Err(RecvTimeoutError::Timeout)) {
                    continue;
                }
                if let Err(RecvTimeoutError::Timeout) = waiting {
                    // Cleared before the last look, as for a step below.
                    self.cancel.clear();
                    waiting = edits.recv_timeout(Duration::ZERO);
                }
                match waiting {
                    Ok(edit) => {
                        self.apply_caught(edit)?;
                        edited = true;
                    }
                    Err(RecvTimeoutError::Timeout) => {
                        self.caught(Some(&key), |c| c.grow(&key))?;
                        continue;
                    }
                    Err(RecvTimeoutError::Disconnected) => return Ok(()),
                }
            } else if idle && self.awaits_library() {
                // Nothing tells this thread when the rest of the library
                // arrives: it looks again now and then.
                match edits.recv_timeout(FILL_POLL) {
                    Ok(edit) => {
                        self.apply_caught(edit)?;
                        edited = true;
                    }
                    Err(RecvTimeoutError::Timeout) => continue,
                    Err(RecvTimeoutError::Disconnected) => return Ok(()),
                }
            } else if idle {
                match edits.recv() {
                    Ok(edit) => {
                        self.apply_caught(edit)?;
                        edited = true;
                    }
                    Err(_) => return Ok(()),
                }
            }
            loop {
                match edits.try_recv() {
                    Ok(edit) => {
                        self.apply_caught(edit)?;
                        edited = true;
                    }
                    Err(TryRecvError::Empty) => break,
                    // The client has gone: the rest of the project isn't
                    // worth checking.
                    Err(TryRecvError::Disconnected) => return Ok(()),
                }
            }
            // Wait for typing to pause.
            while edited && !self.options.debounce.is_zero() {
                match edits.recv_timeout(self.options.debounce) {
                    Ok(edit) => self.apply_caught(edit)?,
                    Err(RecvTimeoutError::Timeout) => break,
                    Err(RecvTimeoutError::Disconnected) => return Ok(()),
                }
            }
            self.caught(None, Checker::publish_deferred)?;
            // Before a step, which a request waiting for them can't stop.
            self.library_caught()?;
            if let Some(key) = self.caught(None, |c| c.next_key())? {
                if self.caught(Some(&key), |c| c.awaits_fill(&key))? {
                    match edits.recv_timeout(FILL_POLL) {
                        Ok(edit) => {
                            self.apply_caught(edit)?;
                            carried = true;
                        }
                        Err(RecvTimeoutError::Timeout) => {}
                        Err(RecvTimeoutError::Disconnected) => return Ok(()),
                    }
                    continue;
                }
                if let Some(wait) = self.caught(None, |c| c.sweep_wait())? {
                    self.caught(None, Checker::announce)?;
                    match edits.recv_timeout(wait) {
                        Ok(edit) => {
                            self.apply_caught(edit)?;
                            carried = true;
                        }
                        Err(RecvTimeoutError::Timeout) => {}
                        Err(RecvTimeoutError::Disconnected) => return Ok(()),
                    }
                    continue;
                }
                // Cleared here, as the edits are taken in, and not as the
                // step begins: then an edit sent from now on stops the step
                // even while it plans, before it elaborates anything.
                self.cancel.clear();
                match edits.try_recv() {
                    Ok(edit) => {
                        self.apply_caught(edit)?;
                        carried = true;
                        continue;
                    }
                    Err(TryRecvError::Empty) => {}
                    Err(TryRecvError::Disconnected) => return Ok(()),
                }
                self.step_caught(&key)?;
            }
            self.caught(None, Checker::announce)?;
        }
    }

    /// The project to check the next library file for: the one edited last,
    /// if its library is still growing, or else the first whose is.
    fn growing_key(&self) -> Option<PathBuf> {
        let grows = |k: &PathBuf| self.work.get(k).is_some_and(Work::growing);
        (self.last.clone().filter(grows)).or_else(|| self.work.keys().find(|k| grows(k)).cloned())
    }

    /// Has threads of their own check the library for the project at `key`,
    /// whose first answers are published: whether they still are.
    fn share_growth(&mut self, key: &Path) -> bool {
        let cache = self.source.project_cache(key);
        let Some(Work::Project(p)) = self.work.get_mut(key) else {
            return false;
        };
        let files = p.live.session.elab.library_file_count();
        let Some(ready) = (p.growing.as_mut()).and_then(|g| g.share(&self.options, cache, files))
        else {
            return false;
        };
        if let Some(library) = &p.library {
            library.answered();
            library.filled(ready);
        }
        true
    }

    /// Checks the next library file for the project at `key`, whose first
    /// answers are published. An edit stops it.
    fn grow(&mut self, key: &Path) {
        let Some(Work::Project(p)) = self.work.get_mut(key) else {
            return;
        };
        stitchwort_syntax::record_files_of(&p.live.session.sources);
        if let Some(library) = &p.library {
            library.answered();
        }
        let grown = p.live.grow_library();
        trace(|| format!("{}: a library file: {grown:?}", key.display()));
        if !p.live.growing() {
            p.library_grown();
        }
    }

    /// Whether a project has only part of the library and the rest is
    /// still to come.
    fn awaits_library(&self) -> bool {
        (self.work.values()).any(|w| matches!(w, Work::Project(p) if p.live.library_partial()))
    }

    /// Once [`Options::library`] is whole, loads the rest of the library
    /// into each project that started with part of it
    /// (`LiveProject::complete_library`): what waited for it is checked
    /// at the next steps, and the library's answers are stored after them.
    fn complete_libraries(&mut self) {
        if !(self.options.library.get()).is_some_and(|bundle| bundle.is_whole()) {
            return;
        }
        for work in self.work.values_mut() {
            if let Work::Project(p) = work
                && p.live.library_partial()
            {
                p.live.complete_library();
            }
        }
    }

    /// Whether the next step of the project at `key` would check a
    /// namespace that its start-up fill may still write: then the checker
    /// waits, and the step replays the entry. Not while a file differs
    /// from the disk, which the fill read: the entry wouldn't be the one
    /// the step wants.
    fn awaits_fill(&mut self, key: &Path) -> bool {
        let Some(watch) = self.options.fills.running(key) else {
            return false;
        };
        let Some(Work::Project(p)) = self.work.get_mut(key) else {
            return false;
        };
        // The fill takes the project's namespaces in its own order, and the
        // open file's first answers don't wait for the others.
        if p.live.growing() {
            return false;
        }
        p.saved() && p.live.next_namespace().is_some_and(|n| watch.pending(n))
    }

    /// Tells the client, with `stitchwort/checked` (not LSP), the version of
    /// each open document that everything it is looking at has been checked
    /// and published for: once the files being edited and those it asked for
    /// (`stitchwort/focus`) are checked, though the rest of a project may not
    /// be. A document waits only for its own workspace: another one may still
    /// be checking in the background (the project edited before it), which
    /// mustn't hold back a document of the one now edited. Sent again when a
    /// version has changed, whether or not that changed any diagnostic (a
    /// document opened with the text the server has already).
    fn announce(&mut self) {
        let versions: BTreeMap<String, i32> = (self.versions.iter())
            .filter(|(path, _)| {
                let key = self.workspace_of(path);
                !self.deferred.contains(&key)
                    && self.work.get(&key).is_none_or(|work| !work.focus_pending())
            })
            .filter_map(|(path, v)| Some((Url::from_file_path(path).ok()?.to_string(), *v)))
            .collect();
        if versions == self.announced {
            return;
        }
        let params = serde_json::json!({ "versions": versions });
        self.announced = versions;
        let n = Notification::new("stitchwort/checked".to_string(), params);
        let _ = self.sender.send(n.into());
    }

    /// The workspace to check next: the one edited last, if it has work
    /// left, or else the first that has.
    fn next_key(&self) -> Option<PathBuf> {
        self.last
            .clone()
            .filter(|k| self.work.get(k).is_some_and(Work::pending))
            .or_else(|| {
                self.work
                    .iter()
                    .find(|(_, w)| w.pending())
                    .map(|(k, _)| k.clone())
            })
    }

    /// How much longer the step the checker would take next waits, because
    /// it is part of the sweep of a project and typing hasn't paused for
    /// `Options::sweep_quiet` (`None`: it can run).
    fn sweep_wait(&self) -> Option<Duration> {
        let quiet = self.options.sweep_quiet;
        let key = self.next_key()?;
        let swept = matches!(self.work.get(&key), Some(w @ Work::Project(_)) if !w.focus_pending());
        let since = self.last_edit?.elapsed();
        (swept && since < quiet).then(|| quiet - since)
    }

    /// [`Checker::run`] without blocking or waiting for typing to pause:
    /// applies the edits sent, then checks one namespace, unless it is one
    /// the sweep holds back (`sweep_wait`). Whether there is more to check.
    fn pump(&mut self, edits: &Receiver<Edit>) -> bool {
        if self.waiting.is_none() {
            self.waiting = Some(edits.clone());
        }
        while let Ok(edit) = edits.try_recv() {
            self.apply(edit);
        }
        // Cleared once the edits are taken in, as `run` does.
        self.cancel.clear();
        self.publish_deferred();
        self.caches.restore_pending(&self.options);
        self.complete_libraries();
        if let Some(key) = self.next_key()
            && self.sweep_wait().is_none()
        {
            self.step(&key);
        } else if !self.work.values().any(Work::pending)
            && let Some(key) = self.growing_key()
        {
            self.grow(&key);
        }
        self.announce();
        (self.work.values()).any(|w| w.pending() || w.growing())
    }

    /// Checks the next namespace of the workspace `key`, and publishes when
    /// it's the one being edited, or the last.
    fn step(&mut self, key: &Path) {
        let Some(work) = self.work.get(key) else {
            return;
        };
        let started = Instant::now();
        self.options
            .checks
            .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        let (sources, prefix) = match work {
            Work::Project(p) => (&p.live.session.sources, Some(p.live.name_prefix())),
            Work::File(f) => (&f.session.sources, None),
        };
        // This thread has a session for each workspace.
        stitchwort_syntax::record_files_of(sources);
        self.show_held(key, prefix);
        let Some(work) = self.work.get_mut(key) else {
            return;
        };
        let progress = match work {
            Work::Project(p) => {
                p.writable.set(p.saved());
                if let Some(library) = &p.library {
                    library.unanswered();
                }
                p.live.step()
            }
            Work::File(f) => f.step(),
        };
        self.held_shown();
        if progress.is_err() {
            self.drop_held();
        }
        let Some(work) = self.work.get_mut(key) else {
            return;
        };
        stitchwort_driver::live::phases::add("step", started.elapsed());
        // The files were read again: their outlines, for the workspace
        // search, before any namespace but the first is checked.
        let outlines = match work {
            Work::Project(p) => p.live.take_outlines(),
            Work::File(_) => None,
        };
        if let Some(outlines) = outlines {
            let mut nav = self.nav.write().unwrap_or_else(|e| e.into_inner());
            nav.workspaces
                .entry(key.to_path_buf())
                .or_insert_with(|| WorkspaceNav {
                    project: true,
                    ..Default::default()
                })
                .outlines = outlines;
        }
        let what = match work {
            // A cancelled step's namespace is put back first in the plan
            // (and no edit has been applied since to plan again).
            Work::Project(p) if progress.is_err() => {
                p.live.next_namespace().unwrap_or_default().to_string()
            }
            Work::Project(p) => p.live.last_checked().unwrap_or_default().to_string(),
            Work::File(_) => key.display().to_string(),
        };
        trace(|| format!("{what}: {progress:?} in {:?}", started.elapsed()));
        if let Work::Project(p) = work {
            *self
                .options
                .journal
                .lock()
                .unwrap_or_else(|e| e.into_inner()) = p.live.session.elab.journal_stats();
        }
        if self.whole
            && let Work::Project(p) = &*work
        {
            // Not LSP: how far the check of the whole project the client
            // asked for (`stitchwort/checkProject`) has come.
            let (checked, total) = p.live.progress();
            let n = Notification::new(
                "stitchwort/progress".to_string(),
                serde_json::json!({ "checked": checked, "total": total, "done": p.live.settled() }),
            );
            let _ = self.sender.send(n.into());
        }
        if progress.is_err() && self.unanswered {
            self.options
                .cancellations
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        }
        if let (Ok(Progress::Checked { done: true, .. }), Work::Project(p)) =
            (&progress, &mut *work)
            && let Some((note, first)) = p.carried_over_note(key)
        {
            eprintln!("stitchwort lsp: {note}");
            if first {
                let shown = Notification::new(
                    "window/showMessage".to_string(),
                    serde_json::json!({ "type": lsp_types::MessageType::INFO, "message": note }),
                );
                let _ = self.sender.send(shown.into());
            }
        }
        if let Ok(Progress::Checked { focus, done }) = progress
            && (focus || done)
        {
            if self.waiting.as_ref().is_some_and(|w| !w.is_empty()) {
                // An edit arrived after the check could be stopped: what it
                // found may be for text the edit replaces, and published
                // now would show the client a version it has moved on from.
                self.deferred.insert(key.to_path_buf());
                trace(|| "answers deferred: an edit is waiting".to_string());
            } else {
                self.answer(key, done);
            }
        }
    }

    /// Publishes the answers of the workspace `key` not published yet;
    /// `done` if it is checked to the end.
    fn answer(&mut self, key: &Path, done: bool) {
        let Some(work) = self.work.get_mut(key) else {
            return;
        };
        self.deferred.remove(key);
        let started = Instant::now();
        // Those of the namespaces checked since the last publish: the
        // others' are as published.
        let answers = match work {
            Work::Project(p) => p.live.fresh_answers(),
            Work::File(f) => f.answers(),
        };
        let project = matches!(work, Work::Project(_));
        let answered = started.elapsed();
        let published = Instant::now();
        self.publish(key, project, answers);
        stitchwort_driver::live::phases::add("publish", published.elapsed());
        if let Some(Work::Project(p)) = self.work.get(key)
            && let Some(growing) = &p.growing
        {
            growing.answered();
        }
        self.unanswered = false;
        // The quiet is counted from the answer: a check slower than it
        // mustn't let the sweep start the moment it ends.
        if !done {
            self.last_edit = Some(Instant::now());
        }
        trace(|| {
            format!(
                "answers in {answered:?}, published in {:?}",
                started.elapsed()
            )
        });
    }

    /// Stores the library files' answers of each workspace that waits for
    /// them ([`WorkspaceNav::library_due`]): the index of the whole
    /// library, which takes seconds, left out of the project's first
    /// answers so that its diagnostics didn't wait for it. Nothing is
    /// published: a library file has no diagnostics.
    fn library(&mut self) {
        for key in self.libraries_due() {
            self.library_of(&key);
        }
    }

    /// [`Checker::library`], catching a panic and blaming it on the
    /// workspace whose library was being indexed. Its answers stay due, so
    /// the successor indexes them again: a panic blamed on nobody would
    /// repeat until checking stopped for every project.
    fn library_caught(&mut self) -> Result<(), Panic> {
        for key in self.caught(None, |c| c.libraries_due())? {
            self.caught(Some(&key), |c| c.library_of(&key))?;
        }
        Ok(())
    }

    /// The workspaces whose library files' answers are still to be stored.
    fn libraries_due(&self) -> Vec<PathBuf> {
        let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
        (nav.workspaces.iter())
            .filter(|(_, ws)| ws.library_due)
            .map(|(key, _)| key.clone())
            .collect()
    }

    /// Stores the library files' answers of the workspace `key`.
    fn library_of(&mut self, key: &Path) {
        // With the project gone, nothing is left to index, and its
        // next answers ask again.
        let answers = match self.work.get_mut(key) {
            // Indexed once the rest of the library has loaded: it is
            // still due then.
            Some(Work::Project(p)) if p.live.library_partial() => return,
            Some(Work::Project(p)) => {
                if self.options.faults.library_panics_now(key) {
                    panic!("injected fault indexing the library");
                }
                Some(p.live.library_answers())
            }
            _ => None,
        };
        let mut nav = self.nav.write().unwrap_or_else(|e| e.into_inner());
        if let Some(ws) = nav.workspaces.get_mut(key) {
            ws.library_due = false;
            ws.library_stored = answers.is_some();
            for (place, file) in answers.into_iter().flatten() {
                ws.store(place, file);
            }
        }
        trace(|| format!("library answers stored for {}", key.display()));
    }

    /// Publishes the answers deferred ([`Checker::deferred`]) once the
    /// edits waiting then are applied: those of a workspace whose focus
    /// must be checked again wait for that check, which publishes them
    /// with its own.
    fn publish_deferred(&mut self) {
        for key in std::mem::take(&mut self.deferred) {
            match self.work.get(&key) {
                None => {}
                Some(work) if work.focus_pending() => {
                    self.deferred.insert(key);
                }
                Some(work) => {
                    let done = !work.pending();
                    self.answer(&key, done);
                }
            }
        }
    }

    fn publish(&mut self, key: &Path, project: bool, answers: Answers) {
        self.publish_as(key, project, answers, true);
    }

    /// Publishes `answers`; with `versioned` false the diagnostics aren't
    /// for any version of a document (they are for the text a rename left,
    /// which the client has yet to apply).
    fn publish_as(&mut self, key: &Path, project: bool, answers: Answers, versioned: bool) {
        let growing = self.work.get(key).is_some_and(Work::growing);
        // Before the lock, which requests wait for: it reads files.
        let moves = library_text::noted(
            &self.options.open_library,
            &*self.source,
            answers.values().flat_map(|file| &file.diagnostics),
        );
        let mut guard = self.nav.write().unwrap_or_else(|e| e.into_inner());
        let nav = &mut *guard;
        let nav_goals = &mut nav.goals;
        let ws = nav
            .workspaces
            .entry(key.to_path_buf())
            .or_insert_with(|| WorkspaceNav {
                project,
                ..Default::default()
            });
        // A project's answers leave the library files' out. Set under the
        // lock the answers are stored under, and before the client is told
        // of them: a request that reads the library never finds the
        // project's answers without the flag. While the library is still
        // being checked there is no index of it to wait for: such a request
        // is answered from the project's files.
        if project {
            ws.library_due = !ws.library_stored && !growing;
        }
        let mut notes = Vec::new();
        for (place, file) in answers {
            if let Place::Program(_) = place
                && let Some(uri) = ws.uri(key, &place)
            {
                let path = uri.to_file_path().ok();
                let version = path
                    .and_then(|p| self.versions.get(&p).copied())
                    .filter(|_| versioned);
                let mut diagnostics: Vec<lsp_types::Diagnostic> = file
                    .diagnostics
                    .iter()
                    .map(|d| diagnostic(ws, key, d, &moves))
                    .collect();
                diagnostics.extend(file.goal_marks.iter().filter_map(goal_mark));
                diagnostics.extend(rename::warnings_for(&self.warnings, &uri));
                let mut goals = pos::goals_of(&file);
                if let Some((_, before)) = self.published.get(&uri) {
                    let kept = goals_kept(before, &file);
                    // The kept goals' data is what was last answered for them.
                    let old = nav_goals.get(&uri).map(Vec::as_slice).unwrap_or_default();
                    goals.extend(
                        (kept.iter()).filter_map(|d| {
                            old.iter().find(|g| range(g.range) == d.range).cloned()
                        }),
                    );
                    diagnostics.extend(kept);
                }
                nav_goals.insert(uri.clone(), goals);
                // Only what changed, or is for a newer version of the text.
                let shown = (version, diagnostics.clone());
                if self.published.get(&uri) == Some(&shown) && !self.held.contains_key(&uri) {
                    ws.store(place, file);
                    continue;
                }
                notes.push(PublishDiagnosticsParams {
                    uri,
                    diagnostics,
                    version,
                });
            }
            ws.store(place, file);
        }
        drop(guard);
        for params in notes {
            let shown = (params.version, params.diagnostics.clone());
            let uri = params.uri.clone();
            let n = Notification::new(notification::PublishDiagnostics::METHOD.to_string(), params);
            let _ = self.sender.send(n.into());
            self.held.remove(&uri);
            self.published.insert(uri, shown);
        }
        // The names and types the editor draws are from these answers.
        for (wanted, method) in [
            (
                self.options.refresh_tokens,
                "workspace/semanticTokens/refresh",
            ),
            (self.options.refresh_hints, "workspace/inlayHint/refresh"),
        ] {
            if wanted {
                self.requests += 1;
                let id = lsp_server::RequestId::from(format!("stitchwort-{}", self.requests));
                let request = Request::new(id, method.to_string(), serde_json::Value::Null);
                let _ = self.sender.send(request.into());
            }
        }
    }

    /// Publishes again the errors with a note into the library file `std`,
    /// whose text has changed, each note where the text has it now. Nothing
    /// is checked: the library is as the server read it.
    fn notes_moved(&mut self, std: &str) {
        let noted = |d: &stitchwort_driver::live::LiveDiagnostic| {
            (d.labels.iter().skip(1))
                .any(|(at, _)| matches!(&at.place, Place::Library(of) if of == std))
        };
        let nav = self.nav.read().unwrap_or_else(|e| e.into_inner());
        let files: Vec<_> = (nav.workspaces.iter())
            .flat_map(|(key, ws)| {
                ws.files
                    .iter()
                    .map(move |(place, file)| (key, ws, place, file))
            })
            .filter(|(.., place, file)| {
                matches!(place, Place::Program(_)) && file.diagnostics.iter().any(noted)
            })
            .collect();
        let moves = library_text::noted(
            &self.options.open_library,
            &*self.source,
            files.iter().flat_map(|(.., file)| &file.diagnostics),
        );
        for (key, ws, place, file) in files {
            let Some(uri) = ws.uri(key, place) else {
                continue;
            };
            let Some((version, published)) = self.published.get_mut(&uri) else {
                continue;
            };
            // A file's own errors are published first and in their order
            // ([`Checker::publish_as`]), unless what is shown isn't of these
            // answers (why a workspace isn't checked).
            let mut moved = false;
            for (shown, d) in published.iter_mut().zip(&file.diagnostics) {
                let mut now = diagnostic(ws, key, d, &moves);
                let places = std::mem::replace(
                    &mut now.related_information,
                    shown.related_information.clone(),
                );
                if now == *shown && places != shown.related_information {
                    shown.related_information = places;
                    moved = true;
                }
            }
            // While an error is shown that isn't settled, the answers to come
            // publish the file, or taking that error back does.
            if moved && self.held.get(&uri) != Some(&true) {
                held::send(&self.sender, uri, *version, published.clone());
            }
        }
    }

    /// Clears what was published for the workspace `key`.
    fn forget(&mut self, key: &Path) {
        let mut nav = self.nav.write().unwrap_or_else(|e| e.into_inner());
        let Some(ws) = nav.workspaces.remove(key) else {
            return;
        };
        for place in ws.files.keys() {
            if let (Place::Program(_), Some(uri)) = (place, ws.uri(key, place)) {
                nav.goals.remove(&uri);
            }
        }
        drop(nav);
        for place in ws.files.keys() {
            if let (Place::Program(_), Some(uri)) = (place, ws.uri(key, place)) {
                self.published.remove(&uri);
                let params = PublishDiagnosticsParams {
                    uri,
                    diagnostics: Vec::new(),
                    version: None,
                };
                let n =
                    Notification::new(notification::PublishDiagnostics::METHOD.to_string(), params);
                let _ = self.sender.send(n.into());
            }
        }
    }

    /// Notes an open document's new text first, so that a panic while
    /// applying the edit doesn't lose it.
    fn record(&mut self, edit: &Edit) {
        match edit {
            Edit::Open {
                path,
                text,
                version,
                ..
            }
            | Edit::Change {
                path,
                text,
                version,
            } => {
                self.open.insert(path.clone(), (*version, text.clone()));
                if self.stopped.is_none() {
                    self.settle_home(path);
                }
            }
            Edit::Close { path } => {
                self.open.remove(path);
            }
            _ => {}
        }
    }

    /// An open file of a workspace was edited: it is no longer under
    /// suspicion, and if it was quarantined, it is checked again.
    fn edited(&mut self, path: &Path) {
        if self.suspects.is_empty() && self.quarantined.is_empty() {
            return;
        }
        let workspace = self.workspace_of(path);
        if self.retired.contains(&workspace) {
            return;
        }
        // A workspace let out of quarantine stays a suspect, so that if the
        // retry panics it is quarantined again, at one restart per edit.
        if self.quarantined.remove(&workspace).is_none() {
            self.suspects.remove(&workspace);
            return;
        }
        self.suspects.insert(workspace.clone());
        let others: Vec<_> = (self.open.iter())
            .filter(|(p, _)| p.as_path() != path)
            .map(|(p, (v, t))| (p.clone(), *v, t.clone()))
            .collect();
        for (other, version, text) in others {
            if self.workspace_of(&other) == workspace {
                self.open_text(&other, text, version);
            }
        }
    }

    /// The open file `path` was closed while it shows only an error:
    /// forgets it and clears the error.
    fn close_error(&mut self, path: &Path) {
        self.versions.remove(path);
        if let Ok(uri) = Url::from_file_path(path) {
            self.published.remove(&uri);
            let params = PublishDiagnosticsParams {
                uri,
                diagnostics: Vec::new(),
                version: None,
            };
            let n = Notification::new(notification::PublishDiagnostics::METHOD.to_string(), params);
            let _ = self.sender.send(n.into());
        }
    }

    fn apply(&mut self, edit: Edit) {
        self.apply_edit(edit);
        self.drop_held();
    }

    fn apply_edit(&mut self, mut edit: Edit) {
        if edit.interrupts() {
            self.cancel.taken();
        }
        // Its project's searches wait until this returns, or unwinds.
        let _opening = match &mut edit {
            Edit::Open { opening, .. } => opening.take(),
            _ => None,
        };
        if let Edit::Rename(job) = edit {
            self.rename_job(job);
            return;
        }
        if let Edit::Library(done) = edit {
            self.library();
            drop(done);
            return;
        }
        if let Edit::LibraryText(std) = &edit {
            self.notes_moved(std);
            return;
        }
        if let Edit::Change { path, text, .. } = &edit {
            self.rename_warnings_stale(path, text);
        }
        self.unanswered = true;
        if matches!(edit, Edit::Open { .. } | Edit::Change { .. }) {
            self.last_edit = Some(Instant::now());
        }
        self.record(&edit);
        if let Some(path) = edit.path()
            && self.options.faults.apply_panics_now(path)
        {
            panic!("injected fault applying an edit");
        }
        if let Some(why) = self.stopped.clone() {
            match &edit {
                Edit::Open { path, version, .. } | Edit::Change { path, version, .. } => {
                    self.versions.insert(path.clone(), *version);
                    self.show_error(path, &why);
                }
                Edit::Close { path } => {
                    self.close_error(path);
                    self.homes.remove(path);
                }
                _ => {}
            }
            return;
        }
        match &edit {
            // Only a change to the text lifts a quarantine: opening a file
            // of a quarantined workspace shows why it isn't checked.
            Edit::Open { path, .. } if self.quarantine_key(path).is_none() => self.edited(path),
            Edit::Change { path, .. } => self.edited(path),
            Edit::Close { path } if self.quarantine_key(path).is_some() => {
                self.close_error(path);
                self.homes.remove(path);
                return;
            }
            _ => {}
        }
        match edit {
            Edit::Open {
                path,
                text,
                version,
                ..
            }
            | Edit::Change {
                path,
                text,
                version,
            } => {
                self.open_text(&path, text, version);
                self.give_scope();
            }
            Edit::Close { path } => {
                self.versions.remove(&path);
                let home = self.workspace_of(&path);
                if home == path {
                    // A file on its own: forgotten.
                    self.work.remove(&path);
                    self.forget(&path);
                } else {
                    let disk = self.source.read(&path);
                    self.set_text(&path, disk, false);
                    if let Some((key, relative)) = self.project_of(&path)
                        && let Some(Work::Project(p)) = self.work.get_mut(&key)
                    {
                        p.disk.remove(&relative);
                    }
                }
                self.homes.remove(&path);
                self.unload_if_unused(&home);
            }
            Edit::Saved { path, text } => {
                let text = text.or_else(|| self.source.read(&path));
                if let Some((key, relative)) = self.project_of(&path)
                    && let Some(Work::Project(p)) = self.work.get_mut(&key)
                    && p.disk.contains_key(&relative)
                {
                    p.disk.insert(relative, text);
                }
            }
            Edit::Focus { paths } => {
                self.also = paths;
                self.give_also();
            }
            Edit::Whole => {
                self.whole = true;
                self.give_scope();
            }
            Edit::Rename(_) | Edit::Library(_) | Edit::LibraryText(_) => {
                unreachable!("handled first")
            }
            Edit::Disk { path } => {
                if let Some(dir) = config_dir(&path) {
                    self.config_changed(&dir);
                    return;
                }
                let open = self.versions.contains_key(&path);
                let disk = self.source.read(&path);
                if let Some((key, p)) = &mut self.lingering
                    && let Some(relative) = relative(key, &path)
                    && p.holds(&relative)
                {
                    p.live.set_text(&relative, disk.clone());
                }
                if let Some((key, relative)) = self.project_of(&path)
                    && let Some(Work::Project(p)) = self.work.get_mut(&key)
                {
                    if open {
                        p.disk.insert(relative, disk);
                    } else if p.holds(&relative) {
                        p.live.set_text(&relative, disk);
                    }
                }
            }
        }
    }

    /// Drops the project at `home` once none of its files is open, keeping
    /// it as the one [`Checker::lingering`] (and dropping the one kept
    /// before). Not while the client asked for whole projects or for files
    /// of it, which are checked without being open.
    fn unload_if_unused(&mut self, home: &Path) {
        if self.whole
            || !matches!(self.work.get(home), Some(Work::Project(_)))
            || self.homes.values().any(|h| h == home)
            || self.also.iter().any(|p| p.starts_with(home))
        {
            return;
        }
        if let Some(Work::Project(mut p)) = self.work.remove(home) {
            self.forget(home);
            p.growing = None;
            if let Some(library) = &p.library {
                library.pause();
            }
            self.lingering = Some((home.to_path_buf(), *p));
        }
    }

    /// The project's `stitchwort.yaml` in `dir` changed on disk: the project
    /// is loaded again, and each open document under it, or kept in it, is
    /// placed again by the new configuration: one now listed joins the
    /// project, one no longer listed is checked on its own. A quarantined
    /// project is left: its next edit loads it afresh anyway.
    fn config_changed(&mut self, dir: &Path) {
        if self.lingering.as_ref().is_some_and(|(key, _)| key == dir) {
            self.lingering = None;
        }
        if self.quarantined.contains_key(dir) {
            return;
        }
        let affected: Vec<PathBuf> = (self.open.keys())
            .filter(|p| p.starts_with(dir) || self.homes.get(*p).is_some_and(|h| h == dir))
            .cloned()
            .collect();
        if affected.is_empty() && !self.work.contains_key(dir) {
            return;
        }
        if self.work.remove(dir).is_some() {
            self.forget(dir);
        }
        for path in &affected {
            self.homes.remove(path);
            if self.work.remove(path).is_some() {
                self.forget(path);
            }
        }
        for path in affected {
            if let Some((version, text)) = self.open.get(&path).cloned() {
                self.settle_home(&path);
                self.open_text(&path, text, version);
            }
        }
        self.give_also();
    }

    /// Tells each project its files among those the client asked for.
    fn give_also(&mut self) {
        if self.options.faults.focus_panics_now(&self.also) {
            panic!("injected fault giving the projects the files asked for");
        }
        let mut by_project: BTreeMap<PathBuf, Vec<String>> = BTreeMap::new();
        for path in &self.also {
            if let Some((key, relative)) = self.project_of(path) {
                by_project.entry(key).or_default().push(relative);
            }
        }
        for (key, work) in &mut self.work {
            if let Work::Project(p) = work {
                p.live.set_also(by_project.remove(key).unwrap_or_default());
            }
        }
        self.give_scope();
    }

    /// With `Options::open_scope`, limits each project's check to its open
    /// files (and those the client asked for) and what they use and what
    /// uses them, until the client asks for the whole project. A scope only
    /// widens what is checked, so closing a file loses nothing.
    fn give_scope(&mut self) {
        if !self.options.open_scope {
            return;
        }
        let mut by_project: BTreeMap<PathBuf, BTreeSet<String>> = BTreeMap::new();
        for path in self.versions.keys().chain(&self.also) {
            if let Some((key, relative)) = self.project_of(path) {
                by_project.entry(key).or_default().insert(relative);
            }
        }
        let whole = self.whole;
        for (key, work) in &mut self.work {
            if let Work::Project(p) = work {
                let scope = (!whole).then(|| stitchwort_driver::live::Scope {
                    namespaces: BTreeSet::new(),
                    files: by_project.remove(key).unwrap_or_default(),
                });
                p.live.set_scope(scope);
            }
        }
    }

    /// The project that `path` is a source file of, if it's one the
    /// checker keeps: its folder, and the path within it. For an open
    /// document, only the project its home names.
    fn project_of(&self, path: &Path) -> Option<(PathBuf, String)> {
        let listing = |(key, work): (&PathBuf, &Work)| {
            let Work::Project(p) = work else { return None };
            let relative = relative(key, path)?;
            p.holds(&relative).then(|| (key.clone(), relative))
        };
        match self.homes.get(path) {
            Some(home) => self.work.get_key_value(home).and_then(listing),
            None => self.work.iter().find_map(listing),
        }
    }

    /// The text of the file at `path` is `text` (`None`: it's gone). With
    /// `edited`, it's open in the editor and being edited.
    fn set_text(&mut self, path: &Path, text: Option<String>, edited: bool) {
        if !self.work.contains_key(path) && self.project_of(path).is_none() && edited {
            self.open_workspace(path);
            self.give_also();
        }
        if let Some((key, relative)) = self.project_of(path) {
            let Some(Work::Project(p)) = self.work.get_mut(&key) else {
                return;
            };
            if edited && !p.disk.contains_key(&relative) {
                p.disk.insert(relative.clone(), self.source.read(path));
            }
            p.live.set_text(&relative, text);
            if edited {
                p.live.set_focus(&relative);
                self.last = Some(key);
            }
        } else if let Some(Work::File(f)) = self.work.get_mut(path) {
            if let Some(text) = text {
                f.set_text(text);
            }
            self.last = Some(path.to_path_buf());
        }
    }

    /// Starts keeping the open document `path` in the project its home
    /// names, or on its own: when its home is itself, or the project can't
    /// be loaded or doesn't list it. Its home then says which.
    fn open_workspace(&mut self, path: &Path) {
        let folder = path.parent().unwrap_or(Path::new("/"));
        self.settle_home(path);
        let home = self.workspace_of(path);
        if home != path && !self.work.contains_key(&home) {
            let began = Instant::now();
            let kept = match self.lingering.take() {
                Some((key, p))
                    if key == home && self.source.sources(&home) == Some(p.sources.clone()) =>
                {
                    Some(p)
                }
                _ => None,
            };
            let work = kept.or_else(|| self.load_project(&home));
            stitchwort_driver::live::phases::add("load project", began.elapsed());
            if let Some(mut work) = work {
                if work.live.growing() {
                    work.growing = Some(Growing::new(&self.options, &home));
                }
                self.work
                    .insert(home.clone(), Work::Project(Box::new(work)));
            }
        }
        if self.project_of(path).is_some() {
            return;
        }
        if home != path {
            eprintln!(
                "stitchwort lsp: {} is checked on its own: its project in {} can't be read \
                 or doesn't list it",
                path.display(),
                home.display()
            );
        }
        self.homes.insert(path.to_path_buf(), path.to_path_buf());
        // Kept on its own and quarantined before it was last closed: the
        // check `open_text` made was under the project's folder.
        if let Some(why) = self.quarantined.get(path).cloned() {
            self.show_error(path, &why);
            return;
        }
        let mut session = match try_session_for(&self.options) {
            Ok(session) => session,
            Err(fault) => {
                self.show_std_fault(path, &fault);
                return;
            }
        };
        session.share_cancel_flag(self.cancel.flag());
        if let Some(bundle) = self.options.library.get() {
            session
                .elab
                .set_check_cache(Rc::new(BundleStore(bundle.clone())));
        }
        let session = with_lone_library(session, &self.options, &*self.source, path);
        let include: Option<(Rc<dyn stitchwort_elab::project::IncludeFiles>, String)> = path
            .file_name()
            .and_then(|n| n.to_str())
            .and_then(|name| Some((self.source.files(folder).include_files()?, name.to_string())));
        let name = path.to_string_lossy().into_owned();
        let text = self.source.read(path).unwrap_or_default();
        let mut live = LiveFile::new(session, &name, text, include);
        live.share_exhausted(self.options.exhausted.clone());
        live.caller_clears_cancel();
        self.work
            .insert(path.to_path_buf(), Work::File(Box::new(live)));
    }

    /// Forgets the project at `root`, as a host that closed it would: the
    /// next document opened or edited under it loads the project again. Its
    /// in-memory check cache is kept ([`ProjectCaches`]), so the reload
    /// replays what the first load checked (SW-3072).
    fn forget_project(&mut self, root: &Path) {
        self.work.remove(root);
    }

    /// Reads the project in folder `dir`.
    fn load_project(&self, dir: &Path) -> Option<ProjectWork> {
        if self.options.faults.load_panics_now(dir) {
            panic!("injected load fault");
        }
        let name = dir
            .file_name()
            .map_or("project".to_string(), |n| n.to_string_lossy().into_owned());
        if self.options.faults.project_unreadable(dir) {
            return None;
        }
        let project = self.source.project(dir)?;
        // A broken standard library fails the same way for the file's own
        // session, which tells the user (`open_workspace`).
        let mut session = try_session_for(&self.options).ok()?;
        session.share_cancel_flag(self.cancel.flag());
        session.elab.set_stop_flag(self.options.stop.clone());
        let writable = Rc::new(Cell::new(true));
        let mut skip = BTreeSet::new();
        let mut partial = false;
        let mut progress = None;
        if let Some(cache) = self.source.project_cache(dir) {
            let workers = self.options.settings.startup_workers();
            if workers >= 2
                && let Some(files) = self.source.fill_files(dir)
            {
                (self.options.fills).start(
                    &self.options,
                    dir,
                    &name,
                    files,
                    cache.clone(),
                    workers,
                );
            }
            progress = (self.options.work_done_progress).then(|| {
                LibraryProgress::new(&self.sender, dir, session.elab.library_file_count())
            });
            session.elab.set_check_cache(Rc::new(GatedCache {
                inner: CheckCache::at(&cache),
                writable: writable.clone(),
                library: progress.clone(),
            }));
            // The editor starts warm after an update to Stitchwort that left
            // the kernel side alone; what was carried over is logged (`step`)
            // (docs/proposals/check-cache-across-updates.md §6).
            session.elab.set_carry_over(self.source.carries_over());
        } else if let Some(bundle) = self.options.library.get() {
            // The same project loaded again (the page re-opened it) gets the
            // store the first load filled (SW-3072): its entries are keyed by
            // content, so they are found again unless something changed.
            let store = self.caches.store(
                dir,
                bundle,
                self.options.namespace_log.as_ref(),
                &self.options,
            );
            session.elab.set_check_cache(store);
            skip = bundle.left_out.clone();
            partial = !bundle.is_whole();
        }
        if let Some(include) = self.source.files(dir).include_files() {
            session.include_from(include);
        }
        let mut live = if partial {
            let list = (self.options.library_lists.lock())
                .unwrap_or_else(|e| e.into_inner())
                .get(dir)
                .cloned()
                .unwrap_or_default();
            let (config, files) = (project.config, project.files);
            LiveProject::new_partial(session, &name, config, files, &skip, &list)
        } else if self.source.project_cache(dir).is_some() {
            LiveProject::new_growing(session, &name, project.config, project.files, &skip)
        } else {
            LiveProject::new_except(session, &name, project.config, project.files, &skip)
        };
        live.share_exhausted(self.options.exhausted.clone());
        // Cleared as the edits waiting are applied (`Checker::run_caught`).
        live.caller_clears_cancel();
        // Stored after the project's first answers (`Checker::library`).
        live.skip_library_answers();
        let mut work = ProjectWork {
            live,
            sources: project
                .sources
                .iter()
                .map(|s| s.trim_end_matches('/').to_string())
                .collect(),
            disk: BTreeMap::new(),
            writable,
            carried_logged: 0,
            library: progress,
            growing: None,
        };
        if !work.live.growing() {
            work.library_grown();
        }
        Some(work)
    }
}

// ---- without threads ------------------------------------------------------

/// The server without threads or standard input and output, for a host that
/// has neither (the playground's worker). The host hands it each message
/// from the client ([`Inline::receive`]) and, between messages, lets it do
/// its background work a piece at a time ([`Inline::tick`]): the check of
/// one namespace, or a queued search. An edit received between two ticks
/// makes the next tick check the new text first; a host that installs a
/// cancel hook (`stitchwort_core::budget::Budget::set_cancel_hook`) can
/// also stop a check part way through a namespace. Waiting for typing to
/// pause is the host's.
///
/// A search takes seconds, so a host with a second worker takes the
/// searches as they are queued ([`Inline::take_searches`]), runs them there
/// ([`Searcher`]) and hands back the results ([`Inline::searched`]). A
/// search the server has answered meanwhile (with null: the document was
/// edited, or a newer request superseded it) is stale, and the host can
/// stop it.
pub struct Inline {
    main: Main,
    /// The client's end: where what the server sends arrives.
    client: Connection,
    checker: Checker,
    edits: Receiver<Edit>,
    jobs: Receiver<SearchJob>,
    /// The searches handed to the host, not answered yet: their requests,
    /// and the document versions they're computed from.
    handed: HashMap<lsp_server::RequestId, (Arc<PendingSearch>, i32)>,
    options: Options,
}

impl Inline {
    /// A server reading files from `source`; the standard library must be
    /// loaded already.
    pub fn new(options: Options, source: Arc<dyn Source>) -> Result<Self, String> {
        stitchwort_elab::load_std_text()?;
        let (server, client) = Connection::memory();
        let nav = Arc::new(RwLock::new(Nav::default()));
        let cancel = Arc::new(Interrupt::default());
        let (to_checker, edits) = crossbeam_channel::unbounded();
        let (to_searches, jobs) = crossbeam_channel::unbounded::<SearchJob>();
        let checker = Checker::new(
            options.clone(),
            source.clone(),
            server.sender.clone(),
            nav.clone(),
            cancel.clone(),
        );
        let notices = Arc::new(Notices::new(server.sender.clone(), options.offer_buttons));
        let main = Main {
            connection: server,
            source,
            nav,
            cancel,
            to_checker,
            texts: Default::default(),
            open_library: options.open_library.clone(),
            library_outline: Default::default(),
            formatter_bugs: Default::default(),
            searches: Arc::default(),
            to_searches,
            opening: options.opening.clone(),
            document_changes: false,
            apply_edit: false,
            show_document: false,
            faults: options.faults.clone(),
            notices,
            settings: options.settings.clone(),
            refreshes: AtomicU64::new(0),
            refresh_tokens: AtomicBool::new(false),
            work_done_progress: false,
            refresh_hints: AtomicBool::new(false),
        };
        Ok(Inline {
            main,
            client,
            checker,
            edits,
            jobs,
            handed: HashMap::default(),
            options,
        })
    }

    /// For tests: forgets the project at `root` as if the page had closed it,
    /// so that the next edit or open under it loads the project again; the
    /// in-memory check cache kept by [`ProjectCaches`] is reused (SW-3072).
    #[doc(hidden)]
    pub fn forget_project(&mut self, root: &Path) {
        self.checker.forget_project(root);
    }

    /// For tests: the folders of the projects held, and of the one dropped
    /// when its last file closed and kept for reopening.
    #[doc(hidden)]
    pub fn held_projects(&self) -> (Vec<PathBuf>, Option<PathBuf>) {
        let held = (self.checker.work.iter())
            .filter(|(_, w)| matches!(w, Work::Project(_)))
            .map(|(k, _)| k.clone())
            .collect();
        (
            held,
            self.checker.lingering.as_ref().map(|(k, _)| k.clone()),
        )
    }

    /// For tests: whether the library files' answers of the project at
    /// `root` are stored (they are left out of its first answers, and
    /// stored when a request first reads them).
    #[doc(hidden)]
    pub fn library_stored(&self, root: &Path) -> bool {
        let nav = self.main.nav.read().unwrap_or_else(|e| e.into_inner());
        (nav.workspaces.get(root)).is_some_and(|ws| ws.library_stored)
    }

    /// For tests: the check cache's statistics of the session of the project
    /// at `root`, or of the file there on its own, and whether it is a
    /// project's with only part of the library.
    #[doc(hidden)]
    pub fn project_cache_stats(
        &self,
        root: &Path,
    ) -> Option<(stitchwort_elab::cache::Stats, bool)> {
        match self.checker.work.get(root) {
            Some(Work::Project(p)) => Some((p.live.check_cache_stats(), p.live.library_partial())),
            Some(Work::File(f)) => Some((f.check_cache_stats(), false)),
            None => None,
        }
    }

    /// The searches queued since the last call, for the host to run:
    /// `{"id": …, "search": …}` each, the search for [`Searcher::run`].
    pub fn take_searches(&mut self) -> Vec<String> {
        let mut out = Vec::new();
        let aside = std::mem::take(&mut *lock(&self.main.searches.aside));
        for job in aside.into_iter().chain(self.jobs.try_iter()) {
            if job.pending.cancel.load(Ordering::Relaxed) {
                lock(&self.main.searches.pending).remove(&job.id);
                continue;
            }
            let Ok(search) = serde_json::to_value(&job.search) else {
                continue;
            };
            out.push(serde_json::json!({"id": job.id, "search": search}).to_string());
            self.handed.insert(job.id, (job.pending, job.version));
        }
        self.handed
            .retain(|_, (p, _)| !p.answered.load(Ordering::SeqCst));
        out
    }

    /// The result of a search handed out (`id` as `take_searches` gave it,
    /// `result` as [`Searcher::run`] answered): answers its request, unless
    /// that has been answered already. Returns what the server sent.
    pub fn searched(&mut self, id: &str, result: &str) -> Vec<String> {
        let found = serde_json::from_str::<lsp_server::RequestId>(id)
            .ok()
            .and_then(|id| Some((self.handed.remove(&id)?, id)));
        if let Some(((pending, version), id)) = found {
            let result = serde_json::from_str(result).unwrap_or_default();
            let sender = &self.main.connection.sender;
            searched(&id, &pending, version, result, sender, &self.main.searches);
        }
        self.sent()
    }

    /// Handles one message from the client (JSON-RPC text), and returns
    /// what the server sends at once, each as JSON-RPC text. `exit` is
    /// ignored: the host ends the server by dropping it (the worker by
    /// being terminated).
    pub fn receive(&mut self, text: &str) -> Vec<String> {
        match serde_json::from_str::<Message>(text) {
            Ok(Message::Request(request)) => match request.method.as_str() {
                request::Initialize::METHOD => {
                    let (reply, document_changes) = initialize(&request.params, &mut self.options);
                    self.main.document_changes = document_changes;
                    self.main.apply_edit = self.options.apply_edit;
                    self.main.show_document = self.options.show_document;
                    self.main.work_done_progress = self.options.work_done_progress;
                    self.options.progress_to = (self.options.work_done_progress)
                        .then(|| self.main.connection.sender.clone());
                    (self.main.refresh_tokens)
                        .store(self.options.refresh_tokens, Ordering::Relaxed);
                    (self.main.refresh_hints).store(self.options.refresh_hints, Ordering::Relaxed);
                    self.main.notices.set_buttons(self.options.offer_buttons);
                    self.checker.options = self.options.clone();
                    let response = Response::new_ok(request.id, reply);
                    let _ = self.main.connection.sender.send(response.into());
                }
                request::Shutdown::METHOD => self.main.answer_null(request.id),
                _ => {
                    // No checker thread to store them meanwhile, and none
                    // to wait for: they are stored when first read.
                    if self.main.library_due(&request) {
                        self.checker.library();
                    }
                    self.main.request(request)
                }
            },
            Ok(Message::Notification(n)) => self.main.notified(n),
            Ok(Message::Response(response)) => self.main.replied(response),
            Err(e) => trace(|| format!("unreadable message: {e}")),
        }
        self.sent()
    }

    /// Does the next piece of background work, and returns what the server
    /// sent, and whether there is more to do.
    pub fn tick(&mut self) -> (Vec<String>, bool) {
        lock(&self.main.searches.aside).extend(self.jobs.try_iter());
        let more = match no_longer_waiting(&self.main.searches, &self.options) {
            Some(job) => {
                run_search(
                    job,
                    &self.main.connection.sender,
                    &self.main.searches,
                    &self.options,
                    &*self.main.source,
                );
                true
            }
            None => self.checker.pump(&self.edits),
        };
        (
            self.sent(),
            more || !lock(&self.main.searches.aside).is_empty() || !self.edits.is_empty(),
        )
    }

    /// How long the host may wait before the next `tick` has anything to do,
    /// when it is waiting for typing to pause (`Options::sweep_quiet`).
    pub fn wait(&self) -> Option<Duration> {
        self.checker.sweep_wait()
    }

    fn sent(&self) -> Vec<String> {
        self.client
            .receiver
            .try_iter()
            .map(|message| {
                let mut value = serde_json::to_value(&message).unwrap_or_default();
                if let Some(object) = value.as_object_mut() {
                    object.insert("jsonrpc".into(), "2.0".into());
                }
                value.to_string()
            })
            .collect()
    }
}

/// What the standard library has for this where the target has no files
/// (`wasm32-unknown-unknown`).
#[cfg(target_family = "wasm")]
mod wasm {
    use std::path::{Path, PathBuf};

    use lsp_types::Url;

    /// `file:` URIs as plain paths, `/` separated.
    pub trait FileUrl: Sized {
        fn to_file_path(&self) -> Result<PathBuf, ()>;
        fn from_file_path(path: impl AsRef<Path>) -> Result<Self, ()>;
    }

    impl FileUrl for Url {
        fn to_file_path(&self) -> Result<PathBuf, ()> {
            if self.scheme() != "file" {
                return Err(());
            }
            let path = percent_decode(self.path());
            Ok(PathBuf::from(path))
        }
        fn from_file_path(path: impl AsRef<Path>) -> Result<Self, ()> {
            let path = path.as_ref().to_str().ok_or(())?;
            if !path.starts_with('/') {
                return Err(());
            }
            Url::parse(&format!("file://{path}")).map_err(|_| ())
        }
    }

    fn percent_decode(text: &str) -> String {
        let bytes = text.as_bytes();
        let mut out = Vec::with_capacity(bytes.len());
        let mut i = 0;
        while i < bytes.len() {
            let hex = |b: u8| (b as char).to_digit(16);
            if bytes[i] == b'%'
                && let (Some(Some(h)), Some(Some(l))) = (
                    bytes.get(i + 1).map(|b| hex(*b)),
                    bytes.get(i + 2).map(|b| hex(*b)),
                )
            {
                out.push((h * 16 + l) as u8);
                i += 3;
            } else {
                out.push(bytes[i]);
                i += 1;
            }
        }
        String::from_utf8_lossy(&out).into_owned()
    }
}

/// With `STITCHWORT_LSP_TRACE` set, writes what the checker does, and how
/// long it takes, to standard error (the client's log).
fn trace(line: impl FnOnce() -> String) {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *ON.get_or_init(|| stitchwort_core::env_flag::env_flag("STITCHWORT_LSP_TRACE")) {
        eprintln!("stitchwort lsp: {}", line());
    }
}

/// The folder of the project whose `stitchwort.yaml` is `path`, if it is one.
fn config_dir(path: &Path) -> Option<PathBuf> {
    (path.file_name()? == "stitchwort.yaml").then(|| path.parent().map(Path::to_path_buf))?
}

/// `path` within the folder `dir`, components joined by `/`.
fn relative(dir: &Path, path: &Path) -> Option<String> {
    let rest = path.strip_prefix(dir).ok()?;
    let parts: Option<Vec<&str>> = rest.iter().map(|c| c.to_str()).collect();
    Some(parts?.join("/"))
}

/// A diagnostic for the client: the message, then the first label's
/// explanation (unless it is the bare `here` most errors use) and the notes,
/// one per line (as the extension showed them). A later label is a related
/// place; one in a library file of `moves` is where that file has it now, and
/// is left out if its declaration is gone.
fn diagnostic(
    ws: &WorkspaceNav,
    root: &Path,
    d: &stitchwort_driver::live::LiveDiagnostic,
    moves: &BTreeMap<String, library_text::Moves>,
) -> lsp_types::Diagnostic {
    let mut message = d.message.clone();
    if let Some((_, first)) = d.labels.first()
        && !first.is_empty()
        && *first != d.message
        && first != "here"
    {
        message.push('\n');
        message.push_str(first);
    }
    for note in pos::note_lines(&d.notes) {
        message.push('\n');
        message.push_str(&note);
    }
    let related: Vec<DiagnosticRelatedInformation> = d
        .labels
        .iter()
        .skip(1)
        .filter_map(|(loc, message)| {
            let mut location = ws.location(root, loc)?;
            if let Place::Library(std) = &loc.place
                && let Some(moves) = moves.get(std)
            {
                location.range = range(moves.note(loc.range)?);
            }
            Some(DiagnosticRelatedInformation {
                location,
                message: message.clone(),
            })
        })
        .collect();
    lsp_types::Diagnostic {
        range: range(d.range),
        severity: Some(match d.severity {
            Severity::Error => DiagnosticSeverity::ERROR,
            Severity::Warning => DiagnosticSeverity::WARNING,
            Severity::Goal => DiagnosticSeverity::INFORMATION,
            // Not Information, which open goals use, and which VS Code
            // lists in Problems (docs/proposals/lint.md §2.2).
            Severity::Hint => DiagnosticSeverity::HINT,
        }),
        code: Some(NumberOrString::String(d.code.to_string())),
        code_description: None,
        source: Some("stitchwort".to_string()),
        message,
        related_information: (!related.is_empty()).then_some(related),
        // An arm that can't be chosen is shown faded, as unused code is.
        tags: (d.code == "W-UNREACHABLE"
            || stitchwort_elab::lint::by_code(d.code).is_some_and(|l| l.unnecessary()))
        .then(|| vec![lsp_types::DiagnosticTag::UNNECESSARY]),
        data: match (&d.import, &d.missing, d.replacement.as_deref()) {
            (Some(i), _, _) => {
                Some(serde_json::json!({ "import": { "path": i.path, "item": i.item } }))
            }
            (None, Some(m), _) if !m.fills.is_empty() => Some(serde_json::json!({
                "missing": { "arms": &m.fills[..m.fills.len().min(MissingCases::CAP)], "more": m.more() }
            })),
            (None, _, Some(name)) => Some(serde_json::json!({ "replacement": name })),
            _ => None,
        },
    }
}

/// A declaration's reliance on an open goal, for the client: a hint, which
/// stays out of VS Code's Problems list, since an exercise book has many;
/// information for one that isn't checked at all. No code: it is neither an
/// error to look up nor a lint to allow. `None` for one that relies only on an
/// error, which the hover and the Goals panel say: errors come and go at each
/// keystroke, and marks on names would with them.
fn goal_mark(mark: &stitchwort_driver::live::LiveGoalMark) -> Option<lsp_types::Diagnostic> {
    Some(lsp_types::Diagnostic {
        range: range(mark.range),
        severity: Some(match mark.waits {
            None => DiagnosticSeverity::HINT,
            Some(_) => DiagnosticSeverity::INFORMATION,
        }),
        source: Some("stitchwort".to_string()),
        message: mark.line.clone()?,
        ..Default::default()
    })
}

/// The answer to `stitchwort/contextAt` at `line` and `character` of the
/// document `target` ([`Main::context_at`]).
fn context_at(
    server: &Options,
    source: &dyn Source,
    target: SearchTarget,
    line: u32,
    character: u32,
    cancel: Arc<AtomicBool>,
) -> serde_json::Value {
    let found = with_context(server, source, target, line, character, cancel, |_, c| c).flatten();
    match found {
        Some(c) => {
            let kind = |proof: bool| if proof { "proof" } else { "program" };
            let step = c.step.as_ref().map(|s| {
                serde_json::json!({
                    "form": s.form,
                    "description": s.description,
                    "range": range(s.range),
                    "index": s.index,
                    "of": s.of,
                    "kind": kind(s.proof),
                    "before": s.before,
                    "beforeComputed": s.before_computed,
                    "after": s.after,
                    "afterComputed": s.after_computed,
                    "adds": s.adds,
                    "rule": s.rule,
                    "target": s.target,
                })
            });
            serde_json::json!({
                "range": range(c.range),
                "type": c.ty,
                "typeComputed": c.ty_computed,
                "checked": c.checked,
                "kind": kind(c.proof),
                "hasType": c.found,
                "locals": c.locals,
                "facts": c.facts,
                "notes": c.notes,
                "declaration": c.declaration,
                "step": step,
            })
        }
        None => serde_json::Value::Null,
    }
}

/// Checks the document `target` with a probe at `line` and `character`, and
/// gives `then` the session it ran in and the context found there.
fn with_context<R>(
    server: &Options,
    source: &dyn Source,
    target: SearchTarget,
    line: u32,
    character: u32,
    cancel: Arc<AtomicBool>,
    then: impl FnOnce(&Session, Option<pos::Context>) -> R,
) -> Option<R> {
    match target.project {
        Some((root, relative, open)) => {
            let base = source.files(&root);
            let files = stitchwort_driver::search_at::Overlay {
                base: &*base,
                texts: open,
            };
            let name = root
                .file_name()
                .map_or("project".to_string(), |n| n.to_string_lossy().into_owned());
            let cache = source.project_cache(&root);
            with_probe_session(server, &root, cache.as_deref(), cancel, |session| {
                let found = session.context_at_project(
                    &name,
                    &files,
                    &relative,
                    cache.as_deref(),
                    line,
                    character,
                );
                then(session, found)
            })
            .map(|(found, _)| found)
        }
        None => {
            let mut session = lone_file_session(server, source, &target.path, cancel);
            let name = target
                .path
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("file.sw");
            let found = session.context_at_text(name, &target.text, line, character);
            note_lone_file_search(&session);
            Some(then(&session, found))
        }
    }
}

/// Checks the document `target`, with `text` in its place if given, and says
/// what was found, with the context at the line and column `at`. The document
/// is read as [`with_context`] reads it.
fn check_file(
    server: &Options,
    source: &dyn Source,
    target: &SearchTarget,
    text: Option<&str>,
    at: Option<(u32, u32)>,
    cancel: &Arc<AtomicBool>,
) -> Option<pos::FileCheck> {
    let text = text.unwrap_or(&target.text);
    checked_by(
        server,
        source,
        target,
        text,
        cancel,
        |session, name| session.check_file_at_text(name, text, at),
        |session, name, files, relative, cache| {
            session.check_file_at_project(name, files, relative, cache, at)
        },
    )
}

/// What the check of `text`, in place of the file's own, finds in the
/// declaration on line `line`, leaving out the theorems it doesn't use, with
/// the context at `at` ([`Session::check_declaration_at_text`]).
fn check_declaration(
    server: &Options,
    source: &dyn Source,
    target: &SearchTarget,
    text: &str,
    line: u32,
    at: Option<(u32, u32)>,
    cancel: &Arc<AtomicBool>,
) -> Option<pos::FileCheck> {
    checked_by(
        server,
        source,
        target,
        text,
        cancel,
        |session, name| session.check_declaration_at_text(name, text, line, at),
        |session, name, files, relative, cache| {
            session.check_declaration_at_project(name, files, relative, cache, line, at)
        },
    )
}

/// What `alone`, for a file on its own, or `in_project` finds with `text` in
/// place of the file's own: given the session and the name of the file or
/// the project, and of a project its files, the file's path and the cache.
fn checked_by(
    server: &Options,
    source: &dyn Source,
    target: &SearchTarget,
    text: &str,
    cancel: &Arc<AtomicBool>,
    alone: impl FnOnce(&mut Session, &str) -> pos::FileCheck,
    in_project: impl FnOnce(
        &mut Session,
        &str,
        &dyn stitchwort_driver::project::Files,
        &str,
        Option<&Path>,
    ) -> Option<pos::FileCheck>,
) -> Option<pos::FileCheck> {
    let Some((root, relative, open)) = &target.project else {
        let mut session = lone_file_session(server, source, &target.path, cancel.clone());
        let name = (target.path.file_name())
            .and_then(|n| n.to_str())
            .unwrap_or("file.sw");
        let found = alone(&mut session, name);
        note_lone_file_search(&session);
        return Some(found);
    };
    let base = source.files(root);
    let mut texts = open.clone();
    texts.insert(relative.clone(), text.to_string());
    let files = stitchwort_driver::search_at::Overlay {
        base: &*base,
        texts,
    };
    let name = root
        .file_name()
        .map_or("project".to_string(), |n| n.to_string_lossy().into_owned());
    let cache = source.project_cache(root);
    with_probe_session(server, root, cache.as_deref(), cancel.clone(), |session| {
        in_project(session, &name, &files, relative, cache.as_deref())
    })
    .and_then(|(found, _)| found)
}

/// Makes `cancel` stop what `session` checks from now on, within a few
/// thousand steps and between a search's candidates: a search whose request
/// was cancelled or superseded gives its worker back (SW-4948). What it
/// returns then is partial, and the caller's `searched` answers null for a
/// cancelled request.
fn watch_cancel(session: &mut Session, cancel: Arc<AtomicBool>) {
    session.share_cancel_flag(cancel);
    session.elab.kernel.machine.budget.watch_cancel(true);
}

/// A session for a search, made as the checker's are, so that its keys are
/// those of the library's entries that the checker wrote to the project's
/// cache and of the ones that an installed binary has: with others, the first
/// search checks the whole library again, for minutes. Navigation recording
/// only adds to what a session keeps; it doesn't change what it elaborates.
fn search_session(server: &Options) -> Session {
    library_session(server)
}

/// The check cache that everything the server does for the file at `path`, on
/// its own, reads the library from and writes it to ([`Source::lone_cache`]).
/// `None` where the library bundle gives it.
fn lone_library(server: &Options, source: &dyn Source, path: &Path) -> Option<PathBuf> {
    if server.library.get().is_some() {
        return None;
    }
    path.parent().and_then(|dir| source.lone_cache(dir))
}

/// `session`, one of the server's own, reading the library as
/// [`lone_library`] says, for the file at `path` on its own. The file's own
/// text is checked afresh, and nothing of it is kept.
fn with_lone_library(
    mut session: Session,
    server: &Options,
    source: &dyn Source,
    path: &Path,
) -> Session {
    if let Some(dir) = lone_library(server, source, path) {
        use_cache(&mut session, &dir, true);
    }
    session
}

/// A session for a question about a place in the file at `path`, on its own,
/// which costs a check of the file. A new one loads only the library files the
/// file uses (about 0.17 s); a kept one, with all of it loaded, took about 1 s
/// and found no context or members (SW-1807).
fn lone_file_session(
    server: &Options,
    source: &dyn Source,
    path: &Path,
    cancel: Arc<AtomicBool>,
) -> Session {
    let mut session = with_lone_library(search_session(server), server, source, path);
    watch_cancel(&mut session, cancel);
    session
}

/// A session with the library loaded that a search thread keeps between the
/// searches of projects' files, rewound to just after the load: a rewound
/// session gives what a fresh one does (`rewind.rs`), and loading the
/// library again is most of a search of a small project.
struct Warm {
    /// What the session was made from; another stack or library bundle
    /// makes another session. The bundle's key is its content hash, not its
    /// address, which another bundle could reuse.
    key: (usize, Option<Key>),
    session: Session,
    mark: stitchwort_driver::rewind::Mark,
    /// The library bundle as the session's check cache, with a layer above
    /// it that keeps the library's put-off equations (`eqs.` units): a
    /// search makes them, and the rewind after it forgets them, so without
    /// the layer every search of a host with no cache folder makes them
    /// again (seconds natively, SW-4976).
    store: Option<Rc<LayeredStore>>,
    /// Whether the library's put-off equations are made before `mark`, so
    /// that a rewind keeps them (SW-4978). Only a search needs them, so the
    /// first search makes them, not the load.
    equations: bool,
}

thread_local! {
    static WARM: std::cell::RefCell<Option<Warm>> = const { std::cell::RefCell::new(None) };
    /// The library-file counts of the calling thread's last lone-file
    /// context, member completion or expansion, for tests.
    static LONE_FILE_COUNTS: std::cell::Cell<Option<(usize, usize)>> =
        const { std::cell::Cell::new(None) };
}

/// The put-off equations the calling thread's search session has replayed
/// from its store and made, as `(hits, misses)`, once it has searched. For
/// tests of what a search keeps.
#[doc(hidden)]
pub fn warm_search_equation_counts() -> Option<(usize, usize)> {
    WARM.with(|w| {
        (w.borrow().as_ref()).map(|warm| {
            let stats = warm.session.elab.check_cache_stats();
            (stats.equation_hits, stats.equation_misses)
        })
    })
}

/// How many files the calling thread's search session replayed from its
/// check cache and how many it checked, as `(hits, misses)`, once it has
/// searched. For tests of where a search gets the library.
#[doc(hidden)]
pub fn warm_search_file_counts() -> Option<(usize, usize)> {
    WARM.with(|w| {
        (w.borrow().as_ref()).map(|warm| {
            let stats = warm.session.elab.check_cache_stats();
            (stats.hits, stats.misses)
        })
    })
}

/// How many files the calling thread's last lone-file `stitchwort/contextAt`,
/// member completion or "Expand rewrite repeatedly" replayed from its check
/// cache and how many it checked, as `(hits, misses)`, once it has run. For tests of where those requests get
/// the library.
#[doc(hidden)]
pub fn lone_file_search_counts() -> Option<(usize, usize)> {
    LONE_FILE_COUNTS.with(|c| c.get())
}

fn note_lone_file_search(session: &Session) {
    let stats = session.elab.check_cache_stats();
    LONE_FILE_COUNTS.with(|c| c.set(Some((stats.hits, stats.misses))));
}

/// Makes the library's put-off equations in the warm session, with the cache
/// a search would read them from, and moves the session's mark after them:
/// the rewind after each search then keeps them, where it forgot them and the
/// next search replayed 895 segments from the cache (0.5 s) or made them
/// (seconds). They are std's only (`eqs.std.`; a project's are made on demand,
/// after the mark), and std can't change in a running server, so what is kept
/// can't go stale. A cancelled or failed generation is rewound away.
fn keep_equations(mut warm: Warm, cache: Option<&Path>, library_only: bool) -> Warm {
    warm.session.elab.clear_check_cache();
    if let Some(store) = &warm.store {
        warm.session.elab.set_check_cache(store.clone());
    }
    if let Some(dir) = cache {
        use_cache(&mut warm.session, dir, library_only);
    }
    let made = warm.session.elab.generate_deferred_equations().is_ok()
        && !warm.session.elab.kernel.machine.budget.cancelled();
    if made {
        // Only the newest mark can be released: the old one goes before the
        // new one is made.
        let Warm {
            key,
            mut session,
            mark,
            store,
            ..
        } = warm;
        session.release(mark);
        let mark = session.mark();
        warm = Warm {
            key,
            session,
            mark,
            store,
            equations: true,
        };
    } else {
        warm.session.rewind(&warm.mark);
    }
    warm.session.elab.clear_check_cache();
    if let Some(store) = &warm.store {
        warm.session.elab.set_check_cache(store.clone());
    }
    warm
}

/// Runs `f` on a session for a search of a project's file, set up as
/// [`search_session`] makes one except that the library is loaded already:
/// from the project's check cache `cache` (the first time, or when the
/// library bundle changes) or the bundle. The session is kept, rewound,
/// for the next search on this thread: about 0.45 GB for as long as the
/// thread lives. In the browser that thread is the page's one search
/// worker, so only its first search loads the library (17 s there).
fn with_project_session<T>(
    server: &Options,
    cache: Option<&Path>,
    equations: bool,
    cancel: Arc<AtomicBool>,
    f: impl FnOnce(&mut Session) -> T,
) -> Option<T> {
    with_cached_session(server, cache, false, equations, cancel, f)
}

/// [`with_project_session`] for a question about a place in a file of the
/// project at `root`, which needs only what the file uses of the library.
/// While the check cache lacks some of the library, `f` gets a new session
/// that loads library files as the file needs them
/// ([`Session::probe_on_demand`]), once the project's first answers have come,
/// for which the checker is checking the same files. Also whether `f` had
/// the whole library.
fn with_probe_session<T>(
    server: &Options,
    root: &Path,
    cache: Option<&Path>,
    cancel: Arc<AtomicBool>,
    f: impl FnOnce(&mut Session) -> T,
) -> Option<(T, bool)> {
    if let Some(dir) = cache {
        let kept = WARM.with(|w| (w.borrow().as_ref()).is_some_and(|w| w.key == warm_key(server)));
        // The checker may not have come to the project yet: then the cache
        // itself says whether the library is there.
        let whole = kept
            || server.growing(root).is_none()
                && match new_warm(server, cache, false, true, &cancel) {
                    Some(warm) => {
                        WARM.with(|w| *w.borrow_mut() = Some(warm));
                        true
                    }
                    None => false,
                };
        if !whole {
            while server.growing(root) == Some(false)
                && !cancel.load(Ordering::Relaxed)
                && !server.stop.load(Ordering::Relaxed)
            {
                std::thread::sleep(FILL_POLL);
            }
            let mut session = search_session(server);
            use_cache(&mut session, dir, false);
            session.probe_on_demand();
            watch_cancel(&mut session, cancel);
            return Some((f(&mut session), false));
        }
    }
    with_project_session(server, cache, false, cancel, f).map(|found| (found, true))
}

/// What a kept session is made from ([`Warm::key`]).
fn warm_key(server: &Options) -> (usize, Option<Key>) {
    (server.stack, server.library.get().map(|b| b.id()))
}

/// A session to keep ([`Warm`]), with the library loaded through the check
/// cache in `cache`; `None` if it doesn't load, or `cancel` was set, or with
/// `replay` if the cache lacks some of it.
fn new_warm(
    server: &Options,
    cache: Option<&Path>,
    library_only: bool,
    replay: bool,
    cancel: &Arc<AtomicBool>,
) -> Option<Warm> {
    let mut session = search_session(server);
    // A project's check tells of the library itself.
    let progress = (server.progress_to.as_ref())
        .filter(|_| library_only && !replay)
        .map(|sender| LibraryProgress::for_search(sender, session.elab.library_file_count()));
    match (cache, &progress) {
        (Some(dir), Some(progress)) => {
            session
                .elab
                .set_check_cache(Rc::new(LibraryOnly(GatedCache {
                    inner: CheckCache::at(dir),
                    writable: Rc::new(Cell::new(true)),
                    library: Some(progress.clone()),
                })));
        }
        (Some(dir), None) => use_cache(&mut session, dir, library_only),
        (None, _) => {}
    }
    // The request's cancellation (a cancel, a newer request or
    // the server stopping) ends a cold load between files,
    // rather than the search waiting it out. The session is
    // then dropped, not kept: what was loaded is only in it,
    // and the files' cache entries are each written whole.
    session.elab.set_stop_flag(cancel.clone());
    session.elab.set_replay_only(replay);
    // A failed load isn't repeated by the search in the same request:
    // its probe or search would load the library again.
    let loaded = session.load_libraries_for_probes();
    session.elab.set_replay_only(false);
    session.elab.clear_stop_flag();
    if let Some(progress) = progress {
        progress.end();
    }
    if !loaded {
        return None;
    }
    let mark = session.mark();
    let store =
        (server.library.get()).map(|bundle| Rc::new(LayeredStore::for_equations(bundle.clone())));
    Some(Warm {
        key: warm_key(server),
        session,
        mark,
        store,
        equations: false,
    })
}

/// `session` reading and writing the check cache in `dir`: the library's
/// entries only when the folder is shared by files from any folder
/// ([`Source::lone_cache`]), so it doesn't collect their own namespaces'.
fn use_cache(session: &mut Session, dir: &Path, library_only: bool) {
    if library_only {
        session.use_library_check_cache(dir);
    } else {
        session.use_check_cache(dir);
    }
}

/// [`with_project_session`] with the cache's `library_only` stated.
fn with_cached_session<T>(
    server: &Options,
    cache: Option<&Path>,
    library_only: bool,
    equations: bool,
    cancel: Arc<AtomicBool>,
    f: impl FnOnce(&mut Session) -> T,
) -> Option<T> {
    {
        let key = warm_key(server);
        // Taken out while in use, so that a panic leaves none behind.
        let kept = WARM.with(|w| w.borrow_mut().take());
        let mut warm = match kept.filter(|w| w.key == key) {
            Some(warm) => warm,
            None => new_warm(server, cache, library_only, false, &cancel)?,
        };
        // The check cache isn't part of what a rewind restores: back to the
        // bundle's, or none, as in a new session.
        warm.session.elab.clear_check_cache();
        if let Some(store) = &warm.store {
            warm.session.elab.set_check_cache(store.clone());
        }
        watch_cancel(&mut warm.session, cancel);
        if equations && !warm.equations {
            warm = keep_equations(warm, cache, library_only);
        }
        let found = f(&mut warm.session);
        warm.session.elab.kernel.machine.budget.watch_cancel(false);
        warm.session.rewind(&warm.mark);
        WARM.with(|w| *w.borrow_mut() = Some(warm));
        Some(found)
    }
}

/// The completion items after the `.` at byte `dot` of the document
/// `target` ([`SearchKind::Members`]). It costs a check of the file.
fn members_at(
    server: &Options,
    source: &dyn Source,
    target: SearchTarget,
    dot: usize,
    wanted: usize,
    cancel: Arc<AtomicBool>,
) -> serde_json::Value {
    let key = members_key(&target, dot, wanted);
    // What was found with part of the library serves as long as there is no
    // more of it, under a key of its own.
    let part = |key: &str| format!("part of the library\n{key}");
    let growing = (target.project.as_ref()).is_some_and(|(r, ..)| server.growing(r).is_some());
    let cached = lock(&server.members).as_ref().and_then(|(k, found)| {
        let whole = *k == key;
        (whole || growing && *k == part(&key)).then(|| (found.clone(), whole))
    });
    let (found, whole) = match cached {
        Some((found, whole)) => (Some(found), whole),
        None => {
            let mut whole = true;
            let found = match target.project {
                Some((root, relative, mut open)) => {
                    let base = source.files(&root);
                    let text = pos::with_dummy(&target.text, dot, wanted);
                    open.insert(relative.clone(), text);
                    let files = stitchwort_driver::search_at::Overlay {
                        base: &*base,
                        texts: open,
                    };
                    let name = root
                        .file_name()
                        .map_or("project".to_string(), |n| n.to_string_lossy().into_owned());
                    let cache = source.project_cache(&root);
                    with_probe_session(server, &root, cache.as_deref(), cancel.clone(), |session| {
                        session.members_at_project(&name, &files, &relative, cache.as_deref(), dot)
                    })
                    .and_then(|(found, all)| {
                        whole = all;
                        found
                    })
                }
                None => {
                    let mut session =
                        lone_file_session(server, source, &target.path, cancel.clone());
                    let name = target
                        .path
                        .file_name()
                        .and_then(|n| n.to_str())
                        .unwrap_or("file.sw");
                    let found = session.members_at_text(name, &target.text, dot, wanted);
                    note_lone_file_search(&session);
                    found
                }
            };
            if let Some(found) = found.as_ref().filter(|_| !cancel.load(Ordering::Relaxed)) {
                let key = if whole { key } else { part(&key) };
                *lock(&server.members) = Some((key, found.clone()));
            }
            (found, whole)
        }
    };
    // Most of a type's members are lemmas (a list has ~450 members): they
    // wait for a first letter, which makes the client ask again.
    let found = found.unwrap_or_default();
    let bare = wanted == 0;
    let (found, hidden): (Vec<_>, Vec<_>) = found
        .into_iter()
        .partition(|n| !(bare && n.kind == "theorem"));
    serde_json::json!({
        // The client asks again at each letter typed, and gets the rest once
        // the library is there; the server can't tell it to ask sooner.
        "isIncomplete": !hidden.is_empty() || !whole,
        "items": complete::member_items(&found),
    })
}

/// What [`members_at`] finds depends on the document with the typed part of
/// the name replaced by the dummy, not on the part typed: the same before
/// and after a letter is typed.
fn members_key(target: &SearchTarget, dot: usize, wanted: usize) -> String {
    let text = pos::with_dummy(&target.text, dot, wanted);
    let others = target.project.as_ref().map(|(root, relative, open)| {
        let others: Vec<_> = open.iter().filter(|(p, _)| *p != relative).collect();
        (root, relative, others)
    });
    format!("{:?}\n{others:?}\n{text}", target.path)
}

/// The kind of the action that applies every same-term lint fix in a file.
const FIX_ALL_KIND: &str = "source.fixAll.stitchwort";

/// The edit that applies `edits` to the document, named by `versioned`
/// when the client checks versions.
fn workspace_edit(
    uri: &Url,
    versioned: Option<i32>,
    edits: &[lsp_types::TextEdit],
) -> serde_json::Value {
    match versioned {
        Some(version) => serde_json::json!({"documentChanges": [{
            "textDocument": {"uri": uri.as_str(), "version": version},
            "edits": edits,
        }]}),
        None => serde_json::json!({"changes": {uri.as_str(): edits}}),
    }
}

/// A code action that splits a variable.
fn split_action(
    title: &str,
    uri: &Url,
    versioned: Option<i32>,
    edits: &[lsp_types::TextEdit],
) -> serde_json::Value {
    serde_json::json!({
        "title": title,
        "kind": "refactor.rewrite",
        "edit": workspace_edit(uri, versioned, edits),
    })
}

/// The "Split `x`" actions for the `?` at `hole`: one for each variable in
/// scope there that can be split (all of them, or just `only`).
#[allow(clippy::too_many_arguments)]
fn hole_splits(
    server: &Options,
    source: &dyn Source,
    target: SearchTarget,
    text: &str,
    hole: Position,
    only: Option<&str>,
    uri: &Url,
    versioned: Option<i32>,
    cancel: Arc<AtomicBool>,
) -> Vec<serde_json::Value> {
    let variables = with_context(
        server,
        source,
        target,
        hole.line,
        hole.character,
        cancel,
        |session, context| context.map(|c| session.splittable(&c)),
    )
    .flatten();
    variables
        .into_iter()
        .flatten()
        .filter(|(name, _)| only.is_none_or(|o| o == name))
        .filter_map(|(name, patterns)| {
            let edits = arms::split_hole(text, hole, &name, &patterns)?;
            Some(with_cursor(
                serde_json::json!({
                    "title": format!("Split on `{name}`"),
                    "kind": "refactor.rewrite",
                    "edit": workspace_edit(uri, versioned, &edits),
                }),
                uri,
                text,
                &edits,
            ))
        })
        .collect()
}

/// What replaces the goal `?` at `range` of `text` (the file at `path`, on
/// its own) with a proof that closes it.
fn closing_actions(
    server: &Options,
    source: &dyn Source,
    path: &Path,
    text: &str,
    range: lsp_types::Range,
    cancel: Arc<AtomicBool>,
    options: &stitchwort_driver::search_at::AtOptions,
) -> Option<Vec<pos::Action>> {
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("file.sw");
    let new_session = || lone_file_session(server, source, path, cancel.clone());
    // The search thread's kept session already has the library loaded,
    // which a fresh one would load again for every search (about 30 s cold,
    // SW-1241).
    let shared = lone_library(server, source, path);
    with_cached_session(
        server,
        shared.as_deref(),
        true,
        true,
        cancel.clone(),
        |session| {
            pos::actions_at_text_in(session, &new_session, name, text, ranged(range), options)
        },
    )
    .flatten()
}

/// [`closing_actions`] for a goal in the file `relative` of the project in
/// folder `root`, read from `source` except for the files open in the
/// editor (`open`, by path in the project).
#[allow(clippy::too_many_arguments)]
fn project_closing_actions(
    server: &Options,
    source: &dyn Source,
    root: &Path,
    relative: &str,
    open: BTreeMap<String, String>,
    range: lsp_types::Range,
    cancel: Arc<AtomicBool>,
    options: &stitchwort_driver::search_at::AtOptions,
) -> Option<Vec<pos::Action>> {
    use stitchwort_driver::search_at::Overlay;
    let text = open.get(relative).cloned()?;
    let base = source.files(root);
    let files = Overlay {
        base: &*base,
        texts: open,
    };
    let name = root
        .file_name()
        .map_or("project".to_string(), |n| n.to_string_lossy().into_owned());
    let cache = source.project_cache(root);
    with_project_session(server, cache.as_deref(), true, cancel, |session| {
        session.actions_at_project(
            &name,
            &files,
            relative,
            cache.as_deref(),
            &text,
            ranged(range),
            options,
        )
    })
    .flatten()
}

/// A range as the driver has it.
fn ranged(r: lsp_types::Range) -> [u32; 4] {
    [r.start.line, r.start.character, r.end.line, r.end.character]
}

/// The command a split or "add the missing arms" action carries: the client
/// runs it after the edit, to put the cursor on the first new `?` (D3530).
/// A `WorkspaceEdit` cannot move the cursor, so this is the one rule for
/// every editor; its argument is `{uri, range}` of that `?` in the text as
/// it is after the edit.
pub const SELECT_RANGE: &str = "stitchwort.selectRange";

/// `action` with the [`SELECT_RANGE`] command for the first `?` the `edits`
/// (non-overlapping, in any order) insert into `text`; unchanged when they
/// insert none.
fn with_cursor(
    mut action: serde_json::Value,
    uri: &Url,
    text: &str,
    edits: &[lsp_types::TextEdit],
) -> serde_json::Value {
    let mut spans: Vec<(usize, usize, &str)> = edits
        .iter()
        .map(|e| {
            (
                offset_at(text, e.range.start),
                offset_at(text, e.range.end),
                e.new_text.as_str(),
            )
        })
        .collect();
    spans.sort_by_key(|s| s.0);
    let mut after = String::new();
    let mut copied = 0;
    let mut first = None;
    for (from, to, new_text) in spans {
        after.push_str(text.get(copied..from).unwrap_or_default());
        if first.is_none() {
            first = new_text.find('?').map(|i| after.len() + i);
        }
        after.push_str(new_text);
        copied = to;
    }
    after.push_str(text.get(copied..).unwrap_or_default());
    if let Some(at) = first {
        let range = lsp_types::Range::new(position_at(&after, at), position_at(&after, at + 1));
        action["command"] = serde_json::json!({
            "title": "Select the first new ?",
            "command": SELECT_RANGE,
            "arguments": [{"uri": uri.as_str(), "range": range}],
        });
    }
    action
}

/// The command of the code action that searches for a proof of a `?`
/// (D3519): the search runs when it is picked, not in the code-action
/// request, which answers at once.
pub const SEARCH_PROOF: &str = "stitchwort.searchProof";
const SEARCH_TITLE: &str = "Search for a proof";

/// The custom request for the goal at the cursor (docs/proposals/
/// lsp-goal-holes.md §5, D640).
const GOAL_AT: &str = "stitchwort/goalAt";

/// The custom request for the expected type and the names in scope at the
/// cursor, wherever it is in an expression.
const CONTEXT_AT: &str = "stitchwort/contextAt";

/// The open goal at `at` ([`pos::goal_at`]). Answers from the goals last
/// published, kept ones included, so it is the goal the editor already
/// shows as a diagnostic; there is no second check. The answer is
/// `{range, owner, goal, context: [{name, type, value?}], facts, text}`, or
/// null. In a declaration that relies on another's open goal or error or
/// waits for one it also has `reliance`, the line that says so in pieces, `[{text,
/// uri?, range?}]`, a piece with a `uri` being a link; without a goal of its
/// own the answer is only that.
fn goal_at(nav: &Nav, uri: &Url, position: Position) -> Option<serde_json::Value> {
    let goals = nav.goals.get(uri)?;
    let located =
        locate(nav, uri).and_then(|(root, ws, place)| Some((root, ws, ws.files.get(&place)?)));
    let file = located.map(|(_, _, file)| file);
    let mut answer = serde_json::Map::new();
    if let Some(found) = pos::goal_at(goals, file, position.line, position.character) {
        for (key, value) in [
            ("range", serde_json::json!(range(found.range))),
            ("owner", serde_json::json!(found.owner)),
            ("goal", serde_json::json!(found.goal)),
            ("goalComputed", serde_json::json!(found.goal_computed)),
            ("context", serde_json::json!(found.context)),
            ("facts", serde_json::json!(found.facts)),
            ("text", serde_json::json!(found.text)),
        ] {
            answer.insert(key.to_string(), value);
        }
    }
    if let Some((root, ws, file)) = located
        && let Some(mark) = pos::goal_mark_at(file, position.line, position.character)
    {
        let pieces = (pos::linked(mark).into_iter())
            .map(|(text, loc)| match loc.and_then(|l| ws.location(root, l)) {
                Some(to) => serde_json::json!({"text": text, "uri": to.uri, "range": to.range}),
                None => serde_json::json!({ "text": text }),
            })
            .collect();
        answer.insert("reliance".to_string(), serde_json::Value::Array(pieces));
    }
    (!answer.is_empty()).then_some(serde_json::Value::Object(answer))
}

/// The custom request for the lines `check` ends with when goals are open:
/// what relies on them and what can't be checked yet. `{uris}`, the files
/// to count, gives `{lines}`.
const RELIANCE: &str = "stitchwort/reliance";

#[derive(serde::Deserialize)]
struct RelianceParams {
    uris: Vec<Url>,
}

fn reliance(nav: &Nav, params: &RelianceParams) -> serde_json::Value {
    let mut relying = 0;
    let mut blocked = Vec::new();
    for uri in &params.uris {
        let file = locate(nav, uri).and_then(|(_, ws, place)| ws.files.get(&place));
        for mark in file.into_iter().flat_map(|f| &f.goal_marks) {
            match &mark.waits {
                Some(why) => blocked.push((mark.name.clone(), why.clone())),
                None if mark.line.is_some() => relying += 1,
                // It relies on an error, which these lines aren't about.
                None => {}
            }
        }
    }
    let lines = stitchwort_driver::reliance::summary_lines(relying, &blocked, "");
    serde_json::json!({ "lines": lines })
}

/// Whether `diagnostic` is an open goal.
fn is_goal(diagnostic: &lsp_types::Diagnostic) -> bool {
    diagnostic.severity == Some(DiagnosticSeverity::INFORMATION)
        && diagnostic.code == Some(NumberOrString::String("GOAL".to_string()))
}

/// The goals of the last publication that stay while the text between two
/// declarations doesn't parse. Parser recovery drops a whole broken
/// declaration, and its goals with it; without this they would vanish
/// while the next token is typed, and flicker back. A goal stays when it
/// lies in a stretch outside every declaration that parses, and a parse
/// error is in the same stretch. It keeps its old place (docs/proposals/
/// lsp-goal-holes.md §4.1). A declaration whose body didn't parse is kept
/// in the outline with a range covering that body (SW-3199); for this, its
/// name alone is the declaration, so a goal in the broken body stays in the
/// stretch the parse error is in.
fn goals_kept(before: &[lsp_types::Diagnostic], file: &FileAnswers) -> Vec<lsp_types::Diagnostic> {
    let position = |p: Position| (p.line, p.character);
    // The stretch a position is in: the end of the declaration before it
    // and the start of the one after; `None` inside a declaration.
    let stretch = |at: (u32, u32)| {
        let mut previous_end = (0, 0);
        let mut next_start = (u32::MAX, u32::MAX);
        for item in file.outline.iter().filter(|item| item.parent.is_none()) {
            let full = item.full_range;
            let [l1, c1, l2, c2] = if item.body_error { item.range } else { full };
            let (start, end) = ((l1, c1), (l2, c2));
            if start <= at && at <= end {
                return None;
            }
            if end < at {
                previous_end = previous_end.max(end);
            } else {
                next_start = next_start.min(start);
            }
        }
        Some((previous_end, next_start))
    };
    let broken: Vec<_> = file
        .diagnostics
        .iter()
        .filter(|d| d.code == PARSE_ERROR)
        .filter_map(|d| stretch((d.range[0], d.range[1])))
        .collect();
    before
        .iter()
        .filter(|d| is_goal(d))
        .filter(|d| stretch(position(d.range.start)).is_some_and(|s| broken.contains(&s)))
        .cloned()
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::temp_folder::TempFolder;

    /// A project on disk whose check cache holds entries an earlier build
    /// of Stitchwort wrote, with this build's kernel side: the editor's
    /// session loads its namespaces from them (carried over), and says so
    /// once in the log (docs/proposals/check-cache-across-updates.md §6).
    #[test]
    fn the_editor_carries_over_an_earlier_builds_entries() {
        use stitchwort_driver::driver::{LibraryReader, fill_library_cache, test_std_cache_dir};
        // With this stack the library's entries are those that the command
        // line's server tests share, which `task test:warm` fills.
        const STACK: usize = 64 * 1024 * 1024;
        stitchwort_driver::driver::with_stack(STACK, || {
            stitchwort_elab::load_std_text().unwrap();
            let dir = TempFolder::new("stitchwort-lsp-carry");
            let write = |path: &str, text: &str| {
                let full = dir.join(path);
                std::fs::create_dir_all(full.parent().unwrap()).unwrap();
                std::fs::write(full, text).unwrap();
            };
            write("stitchwort.yaml", "sources: [src]\n");
            write("src/A.sw", "namespace A\n\ndef one: Nat := 1\n");
            write(
                "src/B.sw",
                "namespace B\n\nimport A (one)\n\ndef two: Nat := one + one\n",
            );
            let options = Options::new(STACK);
            options
                .settings
                .apply(&serde_json::json!({ "startupWorkers": "off" }));
            let source: Arc<dyn Source> = Arc::new(Disk::default());
            let cache = source.project_cache(&dir).unwrap();
            let project = source.project(&dir).unwrap();
            let target = test_std_cache_dir(STACK);
            let target = target.ancestors().nth(2).unwrap();
            let shared = target.join("tmp/lsp-check-cache");
            fill_library_cache(&shared, STACK, LibraryReader::Editor).unwrap();
            stitchwort_driver::check_cache::share_library_entries(&shared, &cache).unwrap();
            let check = |live: &mut LiveProject| {
                while !matches!(live.step(), Ok(Progress::Done | Progress::Waiting)) {}
            };

            let mut session = session_for(&options);
            session.use_check_cache_as_build(
                &cache,
                "earlierbuild",
                stitchwort_driver::driver::KERNEL_FINGERPRINT,
            );
            // It takes the library from this build's entries, the other way
            // round.
            session.elab.set_carry_over(true);
            let name = dir.file_name().unwrap().to_string_lossy().into_owned();
            let mut earlier = LiveProject::new_except(
                session,
                &name,
                project.config,
                project.files,
                &BTreeSet::new(),
            );
            check(&mut earlier);
            assert_eq!(
                earlier.session.elab.check_cache_stats().namespace_written,
                2
            );

            assert_eq!(earlier.session.elab.check_cache_stats().misses, 0);

            let (sender, received) = crossbeam_channel::unbounded();
            let mut checker = Checker::new(options, source, sender, Arc::default(), Arc::default());
            let work = checker.load_project(&dir).unwrap();
            checker
                .work
                .insert(dir.clone(), Work::Project(Box::new(work)));
            while checker.work.values().any(Work::pending) {
                checker.step(&dir);
            }
            let Some(Work::Project(work)) = checker.work.get(&*dir) else {
                panic!("the project is kept");
            };
            let stats = work.live.session.elab.check_cache_stats();
            assert_eq!(stats.namespace_carried, 2, "{stats:?}");
            let shown: Vec<String> = received
                .try_iter()
                .filter_map(|m| match m {
                    Message::Notification(n) if n.method == "window/showMessage" => {
                        Some(n.params["message"].as_str().unwrap_or_default().to_string())
                    }
                    _ => None,
                })
                .collect();
            assert_eq!(shown.len(), 1, "shown once: {shown:?}");
            assert!(shown[0].contains("2 namespaces"), "{shown:?}");
        });
    }

    /// Answers ready while an edit waits are not published: they may be for
    /// the text it replaces. Once it is applied, its own check publishes,
    /// and the client never sees the older version's (SW-5591).
    #[test]
    fn answers_ready_while_an_edit_waits_are_not_published() {
        const STACK: usize = 16 * 1024 * 1024;
        stitchwort_driver::driver::with_stack(STACK, || {
            stitchwort_elab::load_std_text().unwrap();
            let dir = TempFolder::new("stitchwort-lsp-waiting");
            let path = dir.join("Lone.sw");
            std::fs::write(&path, "namespace Lone\n").unwrap();
            let options = Options::new(STACK);
            let (sender, received) = crossbeam_channel::unbounded();
            let (to_checker, edits) = crossbeam_channel::unbounded();
            let mut checker = Checker::new(
                options,
                Arc::new(Disk::default()),
                sender,
                Arc::default(),
                Arc::default(),
            );
            checker.waiting = Some(edits.clone());
            checker.apply(Edit::Open {
                opening: None,
                path: path.clone(),
                text: "namespace Lone\n\ndef broken: Nat := \"a\"\n".to_string(),
                version: 1,
            });
            to_checker
                .send(Edit::Change {
                    path: path.clone(),
                    text: "namespace Lone\n\ndef one: Nat := 1\n".to_string(),
                    version: 2,
                })
                .unwrap();
            // Checks version 1 with version 2 waiting.
            let key = checker.next_key().unwrap();
            checker.step(&key);
            while checker.pump(&edits) {}
            let versions: Vec<Option<i64>> = received
                .try_iter()
                .filter_map(|m| match m {
                    Message::Notification(n)
                        if n.method == notification::PublishDiagnostics::METHOD =>
                    {
                        Some(n.params["version"].as_i64())
                    }
                    _ => None,
                })
                .collect();
            assert_eq!(versions, [Some(2)]);
        });
    }

    /// The start-up fill is on by default (D3739); the setting still
    /// switches it off, and a number sets it.
    #[test]
    fn the_startup_fill_defaults_to_auto_and_can_be_switched_off() {
        let settings = Settings::default();
        assert_eq!(
            settings.startup_workers(),
            stitchwort_driver::parallel::auto_jobs()
        );
        settings.apply(&serde_json::json!({ "startupWorkers": "off" }));
        assert_eq!(settings.startup_workers(), 0);
        settings.apply(&serde_json::json!({ "stitchwort": { "startupWorkers": 3 } }));
        assert_eq!(settings.startup_workers(), 3);
    }

    #[test]
    fn subsequence_ignores_case() {
        assert!(subsequence("dfp", "Aoc.Year2025.Day01.findPassword"));
        assert!(!subsequence("zz", "Aoc.Year2025.Day01.findPassword"));
    }

    #[test]
    fn a_formatter_bug_is_flagged_and_a_refused_file_is_not() {
        let internal = stitchwort_fmt::Error::Internal("the token `a` became `b`".into());
        let (edits, bug) = format_edits(Err(internal), "def a := 1\n", None);
        assert!(edits.is_empty() && bug);
        let refused = stitchwort_fmt::Error::Refused(Vec::new());
        let (edits, bug) = format_edits(Err(refused), "def a := )\n", None);
        assert!(edits.is_empty() && !bug);
        let (edits, bug) = format_edits(Ok("def a := 1\n".into()), "def a:=1\n", None);
        assert_eq!(edits.len(), 1);
        assert!(!bug);
    }

    #[test]
    fn the_formatter_bug_warning_is_shown_once_per_document_version() {
        let (a, b) = (
            Url::parse("file:///a.sw").unwrap(),
            Url::parse("file:///b.sw").unwrap(),
        );
        let mut shown = FormatterBugsShown::default();
        assert!(shown.first_time(&a, 1));
        assert!(!shown.first_time(&a, 1));
        assert!(shown.first_time(&b, 1));
        assert!(shown.first_time(&a, 2));
        assert!(!shown.first_time(&a, 2));
    }

    #[test]
    fn library_uris_name_the_path_under_std() {
        let uri = Url::parse("stitchwort-std:core/Data.sw").unwrap();
        assert_eq!(std_path(&uri).as_deref(), Some("core/Data.sw"));
        let ws = WorkspaceNav {
            project: true,
            ..Default::default()
        };
        let back = ws.uri(Path::new("/p"), &Place::Library("List/Toolkit.sw".into()));
        let back = back.unwrap();
        // The real file when the library was read from a directory.
        match stitchwort_elab::std_text().dir.as_deref() {
            Some(dir) => assert_eq!(
                back.to_file_path().unwrap(),
                dir.join("List").join("Toolkit.sw")
            ),
            None => assert_eq!(back.as_str(), "stitchwort-std:List/Toolkit.sw"),
        }
        assert_eq!(std_path(&back).as_deref(), Some("List/Toolkit.sw"));
    }
}
