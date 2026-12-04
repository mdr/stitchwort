//! The language server in the editor's worker (`stitchwort-lsp`'s
//! [`Inline`](stitchwort_lsp::Inline)), driven without threads or standard
//! input and output. The worker hands it each JSON-RPC message from the
//! editor and, while it says there is more to do, calls `tick` between
//! messages; both answer with the messages the server sent, as a JSON array.

use std::sync::{Arc, OnceLock};

use stitchwort_driver::check_cache::LibraryBundle;
use stitchwort_lsp::{Memory, MemoryProject};
use wasm_bindgen::prelude::wasm_bindgen;

#[wasm_bindgen]
pub struct LanguageServer {
    inner: stitchwort_lsp::Inline,
    /// The projects the page has given it.
    projects: Arc<Memory>,
    /// The server's [`Options::library`](stitchwort_lsp::Options::library).
    library: Arc<OnceLock<Arc<LibraryBundle>>>,
    /// The server's [`Options::library_lists`](stitchwort_lsp::Options::library_lists).
    library_lists:
        Arc<std::sync::Mutex<std::collections::BTreeMap<std::path::PathBuf, Vec<String>>>>,
    /// The server's [`Options::exhausted`](stitchwort_lsp::Options::exhausted).
    exhausted: Arc<stitchwort_driver::live::Exhausted>,
    /// The server's [`Options::restored`](stitchwort_lsp::Options::restored).
    restored: Arc<std::sync::Mutex<stitchwort_lsp::RestoredEntries>>,
    /// The server's [`Options::time_functions_apart`](stitchwort_lsp::Options::time_functions_apart).
    time_functions_apart: Arc<std::sync::atomic::AtomicBool>,
}

#[wasm_bindgen]
impl LanguageServer {
    /// A server; call after `load_std`.
    #[wasm_bindgen(constructor)]
    pub fn new() -> Result<LanguageServer, String> {
        let projects = Arc::new(Memory::default());
        let mut options = options();
        options.entry_sink = Some(stitchwort_driver::check_cache::EntrySink(Arc::new(
            |root, unit, key, entry| js_cache_entry(root, unit, key, entry),
        )));
        let library = options.library.clone();
        let library_lists = options.library_lists.clone();
        let exhausted = options.exhausted.clone();
        let restored = options.restored.clone();
        let time_functions_apart = options.time_functions_apart.clone();
        Ok(LanguageServer {
            inner: stitchwort_lsp::Inline::new(options, projects.clone())?,
            projects,
            library,
            library_lists,
            exhausted,
            restored,
            time_functions_apart,
        })
    }

    /// For the build's maker of a project's shipped entries
    /// (`web/bundle-aoc-cache.mjs`), before the project is added: an entry
    /// restored that holds a step-count function (`f.time`) of a definition
    /// outside its namespace is not used, and the namespace is checked and
    /// its entry written again to depend on `f.time`. Which entry holds
    /// `f.time` follows the order the namespaces were checked in; a reader
    /// who opens another day checks them in another order, and makes
    /// `f.time` before the entry that holds it arrives, which then can't be
    /// used. Checked again with this until nothing is written, the entries
    /// replay in any order.
    pub fn set_time_functions_apart(&self, on: bool) {
        (self.time_functions_apart).store(on, std::sync::atomic::Ordering::Relaxed);
    }

    /// An entry of the project in `root`'s check cache that an earlier
    /// instance wrote (`stitchwortCacheEntry` was told it), kept by the page:
    /// the project, added after this, replays it instead of checking the
    /// namespace again. Call before the project is added. An entry is found
    /// only by a key covering its namespace's text and configuration, and
    /// replayed only if its dependencies are as they were, so one that no
    /// longer fits is simply not used.
    pub fn restore_cache_entry(&self, root: &str, unit: &str, key: &[u8], entry: &[u8]) {
        let Ok(key) = <[u8; 32]>::try_from(key) else {
            return;
        };
        (self.restored.lock().unwrap_or_else(|e| e.into_inner()))
            .entry(std::path::PathBuf::from(root))
            .or_default()
            .push((unit.to_string(), key, entry.to_vec()));
    }

    /// The engine's stack ran out checking namespace `name` in an earlier
    /// instance (`checking_namespace`, read after the crash): this server
    /// reports `E-RESOURCE` for it instead of checking it, until its text
    /// changes. Call before the project is added.
    pub fn mark_exhausted(&self, name: &str) {
        self.exhausted.insert(name);
    }

    /// Reads the standard library's check cache (`pkg/std.cache.gz`, decompressed by the worker; made by
    /// [`build_library_cache`] when the page was built). The projects and
    /// files loaded after it replay the library files instead of checking
    /// them, so a project's first check takes seconds, not tens of them.
    /// `false` if the bytes aren't a cache this build made (from another
    /// build, say), or one was read already: the library is then checked as
    /// before.
    pub fn load_library_cache(&self, bytes: &[u8]) -> bool {
        LibraryBundle::decode(bytes).is_some_and(|b| self.library.set(Arc::new(b)).is_ok())
    }

    /// Starts the standard library's check cache in parts
    /// (`pkg/std.cache/`): its `index` (`index.json`), and `records`, the
    /// files of the entries fetched so far, decompressed and joined in any
    /// order (none at all is fine). Instead of `load_library_cache`.
    /// Until every entry has arrived ([`LanguageServer::add_library_records`]),
    /// a project added starts with the library files
    /// [`LanguageServer::set_library_list`] gave for it, and checks only
    /// what replays from the entries it has: an AoC day's namespaces, from
    /// their shipped entries, are checked and published; edits, and
    /// anything else that would be checked in the tab, wait for the rest.
    /// `false` if the index isn't this build's, a record isn't one it
    /// lists, or a cache was read already.
    pub fn start_library_cache(&self, index: &str, records: &[u8]) -> bool {
        let Some(bundle) = LibraryBundle::from_index(index) else {
            return false;
        };
        bundle.add_records(records).is_some() && self.library.set(Arc::new(bundle)).is_ok()
    }

    /// More of the library cache started with
    /// [`LanguageServer::start_library_cache`]: entries' files, joined in
    /// any order. Returns how many entries were new, or `None` (nothing
    /// added) if the bytes aren't records the index lists, or no cache was
    /// started. Once the cache is whole, the next `tick` loads the rest of
    /// the library and checks what waited for it: call `tick` after this
    /// while it says there is more to do.
    pub fn add_library_records(&self, records: &[u8]) -> Option<u32> {
        let added = self.library.get()?.add_records(records)?;
        Some(added as u32)
    }

    /// Whether every entry of the library cache has arrived (true for one
    /// loaded whole; false before any).
    pub fn library_cache_whole(&self) -> bool {
        self.library.get().is_some_and(|b| b.is_whole())
    }

    /// The library files (paths under `std/`, `List/Sort.sw`) that the
    /// project in `root` starts with while the library cache isn't whole:
    /// the day's `library` list in `projects/aoc.cache/index.json`. Call
    /// before the project is added. Without one, a project started then
    /// loads no library file, and waits for the rest before checking what
    /// uses one.
    pub fn set_library_list(&self, root: &str, paths: Vec<String>) {
        (self.library_lists.lock().unwrap_or_else(|e| e.into_inner()))
            .insert(std::path::PathBuf::from(root), paths);
    }

    /// Adds the project in folder `root` (`/playground/aoc`), whose
    /// `stitchwort.yaml` lists the source folders `sources`: its files are
    /// `paths` (within the project) and `texts`, the sources and the files
    /// `include` reads. A document opened as `file:///playground/aoc/src/…`
    /// is then checked as a file of the project.
    pub fn add_project(
        &mut self,
        root: &str,
        sources: Vec<String>,
        paths: Vec<String>,
        texts: Vec<String>,
    ) {
        self.projects
            .add(memory_project(root, sources, paths, texts));
    }

    /// The file `path` of the project in `root` has this text, changed by
    /// the page (a rename edited a file the editor hasn't opened).
    pub fn set_project_file(&mut self, root: &str, path: &str, text: String) {
        self.projects
            .set_file(std::path::Path::new(root), path, text);
    }

    /// Handles one message from the client: what the server sent at once.
    pub fn receive(&mut self, message: &str) -> String {
        array(self.inner.receive(message))
    }

    /// The next piece of background work: `{"sent": [...], "more": bool,
    /// "wait": ms}`, the time to leave before the next tick when it only
    /// waits for typing to pause (0 otherwise).
    pub fn tick(&mut self) -> String {
        let (sent, more) = self.inner.tick();
        let wait = self.inner.wait().map_or(0, |d| d.as_millis() as u64 + 1);
        format!(r#"{{"sent":{},"more":{more},"wait":{wait}}}"#, array(sent))
    }

    /// Stops a check whenever `globalThis.stitchwortEditsWaiting()` says
    /// that the page has sent a document message the worker hasn't read yet:
    /// the worker's shared counter (lsp-worker.js). For the whole instance.
    pub fn watch_edits(&self) {
        stitchwort_core::budget::Budget::set_cancel_hook(edits_waiting);
    }

    /// Time per phase of the project check since the last call (SW-3113), as JSON.
    pub fn phases(&self) -> String {
        stitchwort_driver::live::phases::take()
    }

    /// The proof searches queued, for the search worker: a JSON array of
    /// `{"id", "search"}`. Those not taken run in `tick`.
    pub fn take_searches(&mut self) -> String {
        array(self.inner.take_searches())
    }

    /// A search's result from the search worker (`id` as JSON): what the
    /// server sent.
    pub fn searched(&mut self, id: &str, result: &str) -> String {
        array(self.inner.searched(id, result))
    }
}

/// The search worker's end: runs the proof searches the language server
/// hands out, over the same projects.
#[wasm_bindgen]
pub struct SearchWorker {
    inner: stitchwort_lsp::Searcher,
    projects: Arc<Memory>,
    library: Arc<OnceLock<Arc<LibraryBundle>>>,
}

#[wasm_bindgen]
impl SearchWorker {
    /// A search worker; call after `load_std`.
    #[wasm_bindgen(constructor)]
    pub fn new() -> SearchWorker {
        let projects = Arc::new(Memory::default());
        let options = search_options();
        let library = options.library.clone();
        SearchWorker {
            inner: stitchwort_lsp::Searcher::new(options, projects.clone()),
            projects,
            library,
        }
    }

    /// As [`LanguageServer::load_library_cache`]: the searches then replay
    /// the library instead of checking it again.
    pub fn load_library_cache(&self, bytes: &[u8]) -> bool {
        LibraryBundle::decode(bytes).is_some_and(|b| self.library.set(Arc::new(b)).is_ok())
    }

    /// As [`LanguageServer::add_project`].
    pub fn add_project(
        &mut self,
        root: &str,
        sources: Vec<String>,
        paths: Vec<String>,
        texts: Vec<String>,
    ) {
        self.projects
            .add(memory_project(root, sources, paths, texts));
    }

    /// As [`LanguageServer::set_project_file`].
    pub fn set_project_file(&mut self, root: &str, path: &str, text: String) {
        self.projects
            .set_file(std::path::Path::new(root), path, text);
    }

    /// Runs the search `job` (a `search` of `take_searches`), and returns
    /// its result as JSON.
    pub fn run(&self, job: &str) -> String {
        self.inner.run(job)
    }

    /// Loads the library the searches replay, so the first doesn't wait for
    /// it (`stitchwort_lsp::Searcher::warm`).
    pub fn warm(&self) {
        self.inner.warm();
    }
}

impl Default for SearchWorker {
    fn default() -> Self {
        SearchWorker::new()
    }
}

/// Checks the standard library as the language server's projects load it
/// in the worker and returns its check cache, for `pkg/std.cache.gz`
/// (`web/bundle-std-cache.mjs`, from `web/build.sh`). Call after
/// `load_std`. Fails if the cache doesn't load back; `describe_library_cache`
/// says what it holds.
#[wasm_bindgen]
pub fn build_library_cache() -> Result<Vec<u8>, String> {
    stitchwort_lsp::library_bundle(&options()).map(|(bytes, _)| bytes)
}

/// What the library cache in `bytes` holds, for the build's log.
#[wasm_bindgen]
pub fn describe_library_cache(bytes: &[u8]) -> String {
    LibraryBundle::decode(bytes).map_or("not a library cache of this build".to_string(), |b| {
        format!("{b:?}")
    })
}

/// The library cache `build_library_cache` made, split for a page that
/// fetches the entries a program needs before the rest
/// (`pkg/std.cache/`, written by `web/bundle-std-cache.mjs`).
#[wasm_bindgen]
pub struct SplitLibraryCache {
    index: String,
    records: Vec<Vec<u8>>,
}

#[wasm_bindgen]
impl SplitLibraryCache {
    /// Fails if `bytes` aren't a library cache of this build.
    #[wasm_bindgen(constructor)]
    pub fn new(bytes: &[u8]) -> Result<SplitLibraryCache, String> {
        let bundle = LibraryBundle::decode(bytes).ok_or("not a library cache of this build")?;
        Ok(SplitLibraryCache {
            index: bundle.index(),
            records: (bundle.records().into_iter())
                .map(|(_, _, record)| record)
                .collect(),
        })
    }

    /// The cache without its entries, as JSON (`LibraryBundle::index`).
    pub fn index(&self) -> String {
        self.index.clone()
    }

    /// The `i`th of the index's entries as a record: the bytes of its
    /// file, before compression. Empty past the last.
    pub fn record(&self, i: usize) -> Vec<u8> {
        self.records.get(i).cloned().unwrap_or_default()
    }
}

/// The library cache put together again from its index (JSON) and all its
/// files' records, joined in any order: the bytes `build_library_cache`
/// gave, so that the build can check what it wrote. `None` if the index
/// isn't this build's, a record isn't one it lists, or any is missing.
#[wasm_bindgen]
pub fn join_library_cache(index: &str, records: &[u8]) -> Option<Vec<u8>> {
    let bundle = LibraryBundle::from_index(index)?;
    bundle.add_records(records)?;
    bundle.is_whole().then(|| bundle.encode())
}

/// The namespace the project check last began on: after a crash, the one
/// that crashed. Not a method: a crash leaves the server borrowed.
#[wasm_bindgen]
pub fn checking_namespace() -> String {
    stitchwort_driver::live::phases::current()
}

/// The server's options in the worker, and the search worker's: the
/// playground sessions' guard (`STITCHWORT_GUARD`, see `build.rs`).
pub(crate) fn options() -> stitchwort_lsp::Options {
    crate::GUARD_READ.with(|r| r.set(true));
    let mut options = stitchwort_lsp::Options::new(stack_for_guard(crate::guard()));
    // A key pressed 400 ms after the last found the worker still sweeping
    // the rest of the project, which the key threw away (SW-4928).
    options.sweep_quiet = std::time::Duration::from_millis(300);
    options
}

/// Proof searches run in a worker of their own, with the same guard.
fn search_options() -> stitchwort_lsp::Options {
    options()
}

/// The stack to tell the server it has, so that the guard it derives from it
/// (`Limits::for_stack`, which keeps a quarter, at least 256 KiB, in
/// reserve) is `guard`: the worker has no threads of its own, and its real
/// limit is the engine's stack, which the guard was measured against.
fn stack_for_guard(guard: usize) -> usize {
    let reserve = 256 * 1024;
    if guard <= 3 * reserve {
        guard + reserve
    } else {
        guard.div_ceil(3) * 4
    }
}

pub(crate) fn memory_project(
    root: &str,
    sources: Vec<String>,
    paths: Vec<String>,
    texts: Vec<String>,
) -> MemoryProject {
    MemoryProject {
        root: root.into(),
        sources: (sources.iter())
            .map(|s| s.trim_end_matches('/').to_string())
            .collect(),
        files: Arc::new(paths.into_iter().zip(texts).collect()),
    }
}

#[wasm_bindgen]
extern "C" {
    #[wasm_bindgen(js_name = stitchwortEditsWaiting)]
    fn js_edits_waiting() -> bool;

    /// A namespace entry written to a project's check cache (lsp-worker.js
    /// sends it to the page, which keeps it for the next worker).
    #[wasm_bindgen(js_name = stitchwortCacheEntry)]
    fn js_cache_entry(root: &str, unit: &str, key: &[u8], entry: &[u8]);
}

fn edits_waiting() -> bool {
    js_edits_waiting()
}

fn array(messages: Vec<String>) -> String {
    format!("[{}]", messages.join(","))
}
