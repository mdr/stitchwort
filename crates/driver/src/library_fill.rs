//! Checking the whole library with several workers, for a command that
//! loads all of it (`search`).
//!
//! In a folder whose check cache has no library entries, `search` checks
//! every library file from source before it compares anything, which on one
//! thread is minutes in which it looks hung. A [`LibraryFill`] shares that
//! work: at the first library file that the command's session finds no entry
//! for, helper threads start, each with a session of its own, and walk the
//! library's files in canonical order. The files are claimed
//! ([`ClaimStore`]), so no two threads check the same one; the command's
//! session carries on as it would have alone, replaying what a helper has
//! already written and waiting for a file that one is in the middle of.
//! While that goes on, the host can say how many files are ready
//! (`stitchwort_elab::library_wait`).
//!
//! What the command prints doesn't depend on the helpers: an entry holds the
//! same bytes whoever writes it, and a file that a helper couldn't check has
//! no entry, so the command's session checks it and reports it. When every
//! entry is there nothing starts.

use std::cell::Cell;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread::JoinHandle;

use stitchwort_core::collections::HashMap;
use stitchwort_elab::LibraryIndex;
use stitchwort_elab::cache::{Key, Store};

use crate::check_cache::{ClaimStore, Claims, LIBRARY_UNIT_PREFIX};
use crate::driver::Session;
use crate::parallel::CLAIM_LOOK_EVERY;

/// The most workers a fill uses, the command's own thread among them: each
/// comes to hold the whole library.
const MOST_WORKERS: usize = 4;

/// How a [`LibraryFill`] runs.
#[derive(Clone)]
pub struct Help {
    /// How many workers, the command's own thread among them.
    pub workers: usize,
    /// The stack each helper's thread gets, which the sessions of
    /// `make_session` must be for.
    pub stack: usize,
    /// A session with the options of the command's own, without a check
    /// cache: with others, the entries' keys would differ.
    pub make_session: Arc<dyn Fn() -> Session + Send + Sync>,
    /// A thread's handle on the check cache.
    pub make_store: Arc<dyn Fn() -> Rc<dyn Store> + Send + Sync>,
}

/// What the threads share.
struct Shared {
    claims: Arc<Claims>,
    /// The library file the next free helper takes (0 is the core, which
    /// every session starts with).
    next: AtomicUsize,
    files: usize,
    /// The files in another order, for a fill that nothing else waits on
    /// file by file ([`fill_and_wait`]).
    chains: Option<Chains>,
    /// The units of the library files that have an entry, as far as any
    /// thread has seen.
    ready: Mutex<BTreeSet<String>>,
    /// Set when the host wants no more help: the command's session has
    /// loaded the library, or the server is done with the project.
    stop: Arc<AtomicBool>,
    /// The helpers still loading files.
    walking: AtomicUsize,
}

impl Shared {
    fn new(files: usize) -> Shared {
        Shared {
            claims: Arc::new(Claims::new(CLAIM_LOOK_EVERY)),
            next: AtomicUsize::new(1),
            files,
            chains: None,
            ready: Mutex::default(),
            stop: Arc::default(),
            walking: AtomicUsize::new(0),
        }
    }

    /// The next library file for a helper, if there is one.
    fn take(&self) -> Option<usize> {
        match &self.chains {
            Some(chains) => chains.take(),
            None => {
                let file = self.next.fetch_add(1, Ordering::Relaxed);
                (file <= self.files).then_some(file)
            }
        }
    }

    /// The helper that took `file` is done with it: `checked` or not.
    fn done(&self, file: usize, checked: bool) {
        if let Some(chains) = &self.chains {
            chains.done(file, checked);
        }
    }

    fn ready(&self) -> MutexGuard<'_, BTreeSet<String>> {
        self.ready.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn note(&self, unit: &str) {
        if unit.starts_with(LIBRARY_UNIT_PREFIX) {
            self.ready().insert(unit.to_string());
        }
    }
}

/// The library's files in the order that ends soonest. A helper takes a file
/// only when those that it needs are checked, so it never waits for one that
/// another helper is in the middle of while there are others to check; and
/// among those, the one with the longest chain of files waiting for it. In
/// canonical order two of four helpers stood still for most of a fill,
/// waiting for the long files of `Sql/`, one after the other.
struct Chains {
    /// By file: the files that need it.
    needed_by: HashMap<usize, Vec<usize>>,
    /// By file: the text of the longest chain that begins with it, in bytes.
    lengths: HashMap<usize, usize>,
    work: Mutex<Work>,
    changed: Condvar,
}

struct Work {
    /// By file: how many of those it needs aren't checked yet.
    lacking: HashMap<usize, usize>,
    /// The files to take, with their chains' lengths.
    free: BTreeSet<(usize, usize)>,
    /// How many files helpers have taken and aren't done with.
    taken: usize,
}

impl Chains {
    /// For the files `roots` and those they need.
    fn new(index: &LibraryIndex, roots: &BTreeSet<usize>) -> Chains {
        // The files of a cycle are the caller's to report.
        let order = index.load_order(roots, &|_| false).unwrap_or_default();
        let mut needed_by: HashMap<usize, Vec<usize>> = HashMap::default();
        let mut lengths: HashMap<usize, usize> = HashMap::default();
        let mut lacking: HashMap<usize, usize> = HashMap::default();
        for &file in &order {
            let needs = &index.files[file].edges;
            lacking.insert(file, needs.len());
            for &needed in needs {
                needed_by.entry(needed).or_default().push(file);
            }
        }
        // Those that need a file come after it.
        for &file in order.iter().rev() {
            let after = (needed_by.get(&file).into_iter().flatten())
                .map(|next| lengths[next])
                .max();
            lengths.insert(file, index.files[file].text.len() + after.unwrap_or(0));
        }
        let free = (lacking.iter())
            .filter(|(_, n)| **n == 0)
            .map(|(file, _)| (lengths[file], *file))
            .collect();
        Chains {
            needed_by,
            lengths,
            work: Mutex::new(Work {
                lacking,
                free,
                taken: 0,
            }),
            changed: Condvar::new(),
        }
    }

    fn work(&self) -> MutexGuard<'_, Work> {
        self.work.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The next file to check, waiting for one while a helper may yet free
    /// some. `None` when no more will come.
    fn take(&self) -> Option<usize> {
        let mut work = self.work();
        loop {
            if let Some((_, file)) = work.free.pop_last() {
                work.taken += 1;
                return Some(file);
            }
            if work.taken == 0 {
                return None;
            }
            work = (self.changed.wait(work)).unwrap_or_else(|e| e.into_inner());
        }
    }

    /// Frees the files that lacked only `file`, if it is `checked`.
    fn done(&self, file: usize, checked: bool) {
        let mut work = self.work();
        work.taken -= 1;
        let next = self.needed_by.get(&file).filter(|_| checked);
        for &next in next.into_iter().flatten() {
            if let Some(lacking) = work.lacking.get_mut(&next) {
                *lacking -= 1;
                if *lacking == 0 {
                    work.free.insert((self.lengths[&next], next));
                }
            }
        }
        drop(work);
        self.changed.notify_all();
    }
}

/// One thread's store: its library files claimed, and those ready noted.
struct FillStore {
    claims: ClaimStore,
    shared: Arc<Shared>,
    /// In the command's session: whether a library file had no entry, and
    /// what starts the helpers when one hasn't.
    start: Option<Rc<Starter>>,
}

struct Starter {
    help: Help,
    started: Cell<bool>,
    threads: Cell<Vec<JoinHandle<()>>>,
}

impl Store for FillStore {
    fn compiler(&self) -> &str {
        self.claims.compiler()
    }

    fn kernel(&self) -> &str {
        self.claims.kernel()
    }

    fn salt(&self, unit: &str) -> [u8; 16] {
        self.claims.salt(unit)
    }

    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        let found = self.claims.read(unit, key);
        if found.is_some() {
            self.shared.note(unit);
        } else if unit.starts_with(LIBRARY_UNIT_PREFIX)
            && let Some(starter) = &self.start
            && !self.shared.stop.load(Ordering::Relaxed)
            && !starter.started.replace(true)
        {
            starter.threads.set(start(&starter.help, &self.shared));
        }
        found
    }

    fn peek(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        (self.claims.peek(unit, key)).inspect(|_| self.shared.note(unit))
    }

    fn read_others(&self, unit: &str, key: &Key) -> Vec<Vec<u8>> {
        self.claims.read_others(unit, key)
    }

    fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        self.claims.write(unit, key, entry);
        self.shared.note(unit);
    }

    fn abandon(&self, unit: &str, key: &Key) {
        self.claims.abandon(unit, key);
    }

    fn keeps(&self, unit: &str) -> bool {
        self.claims.keeps(unit)
    }

    fn read_interface(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        self.claims.read_interface(unit, key)
    }
}

/// The help a command's session has while it loads the library. Dropped, it
/// stops the helpers and waits for them, so drop it once the library is
/// loaded.
pub struct LibraryFill {
    store: Rc<FillStore>,
    starter: Rc<Starter>,
}

impl LibraryFill {
    /// Makes `session` load through the check cache that `help` names,
    /// with helpers from the first library file that has no entry on.
    pub fn new(session: &mut Session, help: Help) -> LibraryFill {
        let shared = Arc::new(Shared::new(session.elab.library_file_count()));
        let claims = ClaimStore::new((help.make_store)(), shared.claims.clone(), 0);
        claims.begin_job();
        let starter = Rc::new(Starter {
            help,
            started: Cell::new(false),
            threads: Cell::default(),
        });
        let store = Rc::new(FillStore {
            claims,
            shared,
            start: Some(starter.clone()),
        });
        session.elab.set_check_cache(store.clone());
        LibraryFill { store, starter }
    }

    /// Whether a library file had no entry, so that helpers were started.
    pub fn started(&self) -> bool {
        self.starter.started.get()
    }
}

impl Drop for LibraryFill {
    fn drop(&mut self) {
        let shared = &self.store.shared;
        shared.stop.store(true, Ordering::Relaxed);
        self.store.claims.end_job();
        for thread in self.starter.threads.take() {
            // A panic of a helper lost its help and nothing else.
            let _ = thread.join();
        }
    }
}

/// The check of the whole library into a check cache on threads of its own,
/// for a host that goes on answering meanwhile (the language server) and
/// replays the library once this is over. What a thread couldn't check has
/// no entry, and is the host's to check and report. Dropped, it stops the
/// threads, each within a few thousand steps, without waiting for them.
pub struct BackgroundFill {
    shared: Arc<Shared>,
}

impl BackgroundFill {
    /// Starts `help.workers` threads on the library's `files` files. Nothing starts, and the fill is over, if the
    /// system refuses every thread.
    pub fn start(files: usize, help: &Help) -> BackgroundFill {
        let shared = Arc::new(Shared::new(files));
        for worker in 0..help.workers.min(MOST_WORKERS) {
            let (help, walked) = (help.clone(), shared.clone());
            shared.walking.fetch_add(1, Ordering::SeqCst);
            let thread = std::thread::Builder::new()
                .name(format!("stitchwort-library-{worker}"))
                .stack_size(help.stack)
                .spawn(move || {
                    // A panic loses one thread's help, as for a command.
                    let session = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        walk(worker, &help, &walked)
                    }));
                    // Freeing the session takes a while, and nothing waits
                    // for it.
                    walked.walking.fetch_sub(1, Ordering::SeqCst);
                    drop(session);
                });
            if thread.is_err() {
                shared.walking.fetch_sub(1, Ordering::SeqCst);
            }
        }
        BackgroundFill { shared }
    }

    /// Whether every thread has come to its end.
    pub fn over(&self) -> bool {
        self.shared.walking.load(Ordering::SeqCst) == 0
    }

    /// How many of the library's files are known to be ready.
    pub fn ready(&self) -> usize {
        self.shared.ready().len().min(self.shared.files)
    }
}

impl Drop for BackgroundFill {
    fn drop(&mut self) {
        self.shared.stop.store(true, Ordering::Relaxed);
    }
}

/// Checks the library files `files` and those they need into a check cache
/// with `help.workers` threads, and waits for them: for the tests' caches.
/// What a thread couldn't check has no entry, and is the caller's to check
/// and report. A process stopped meanwhile leaves the entries written so far,
/// each whole, and the next call goes on from there.
pub(crate) fn fill_and_wait(index: &LibraryIndex, files: &BTreeSet<usize>, help: &Help) {
    let shared = Arc::new(Shared {
        chains: Some(Chains::new(index, files)),
        ..Shared::new(files.len())
    });
    std::thread::scope(|threads| {
        for worker in 0..help.workers.min(MOST_WORKERS) {
            let shared = &shared;
            // A thread that the system refuses, or that panics, is help lost
            // and nothing else.
            let _ = std::thread::Builder::new()
                .stack_size(help.stack)
                .spawn_scoped(threads, move || {
                    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        drop(walk(worker, help, shared));
                    }));
                });
        }
    });
}

/// Starts the helpers.
fn start(help: &Help, shared: &Arc<Shared>) -> Vec<JoinHandle<()>> {
    let helpers = (1..help.workers.min(MOST_WORKERS)).map(|worker| {
        let (help, shared) = (help.clone(), shared.clone());
        std::thread::Builder::new()
            .stack_size(help.stack)
            .spawn(move || {
                // Freeing it takes longer than the command has left.
                std::mem::forget(walk(worker, &help, &shared));
            })
    });
    // A thread that the system refuses is help the command does without.
    helpers.flatten().collect()
}

/// A helper: loads the library's files, each the next that no helper has
/// taken, until there are none or the host wants no more. Its session, which
/// the caller frees or doesn't.
fn walk(worker: usize, help: &Help, shared: &Arc<Shared>) -> Session {
    let store = Rc::new(FillStore {
        claims: ClaimStore::new((help.make_store)(), shared.claims.clone(), worker),
        shared: shared.clone(),
        start: None,
    });
    let mut session = (help.make_session)();
    session.elab.set_check_cache(store.clone());
    // Nothing written depends on the proofs below it (`parallel.rs`).
    session.elab.set_load_without_proofs(true);
    session.share_cancel_flag(shared.stop.clone());
    session.elab.kernel.machine.budget.watch_cancel(true);
    while !shared.stop.load(Ordering::Relaxed)
        && let Some(file) = shared.take()
    {
        store.claims.begin_job();
        let loaded = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            session.elab.load_library_number(file)
        }));
        // Whatever it couldn't check is the command's session's to report.
        store.claims.end_job();
        let checked = matches!(loaded, Ok(Ok(())));
        shared.done(file, checked);
        if !checked {
            break;
        }
    }
    session
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    use crate::check_cache::CheckCache;

    const STACK: usize = 256 << 20;

    /// The help starts at the first library file without an entry, and what
    /// the command's session loads is then in the cache, so that another
    /// starts nothing.
    #[test]
    fn helps_only_where_an_entry_is_missing() {
        let test = std::thread::Builder::new().stack_size(STACK);
        let test = test.spawn(loads_twice).expect("a thread");
        assert!(test.join().is_ok());
    }

    /// What the background's threads check is in the cache once it is over:
    /// a session loads those files and checks none.
    #[test]
    fn the_background_leaves_every_file_in_the_cache() {
        let test = std::thread::Builder::new().stack_size(STACK);
        let test = test.spawn(|| {
            let (dir, help) = in_a_new_folder("background");
            let files = 4;
            let fill = BackgroundFill::start(files, &help);
            while !fill.over() {
                std::thread::sleep(Duration::from_millis(20));
            }
            assert!(fill.ready() >= files, "{}", fill.ready());
            let mut session = (help.make_session)();
            session.elab.set_check_cache((help.make_store)());
            for file in 1..=files {
                assert!(session.elab.load_library_number(file).is_ok(), "{file}");
            }
            assert_eq!(session.elab.check_cache_stats().misses, 0);
            let _ = std::fs::remove_dir_all(&dir);
        });
        assert!(test.expect("a thread").join().is_ok());
    }

    /// A helper waits for a file that another is in the middle of however
    /// long that takes, so none is checked twice (SW-9025: after a minute it
    /// checked the file too, and any file may take that on a busy machine).
    #[test]
    fn no_file_is_checked_twice() {
        let (dir, help) = in_a_new_folder("once");
        let shared = Arc::new(Shared {
            claims: Arc::new(Claims::new(Duration::from_millis(1))),
            ..Shared::new(6)
        });
        let checked: usize = std::thread::scope(|threads| {
            let helpers: Vec<_> = (0..2)
                .map(|worker| {
                    let (help, shared) = (&help, &shared);
                    let helper = std::thread::Builder::new().stack_size(STACK);
                    let helper = helper.spawn_scoped(threads, move || {
                        let session = walk(worker, help, shared);
                        session.elab.check_cache_stats().misses
                    });
                    helper.expect("a thread")
                })
                .collect();
            (helpers.into_iter())
                .map(|helper| helper.join().expect("the files check"))
                .sum()
        });
        assert_eq!(shared.claims.gave_up(), 0);
        assert_eq!(checked, shared.ready().len());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Every file is taken once, after those it needs, and the longest chain
    /// first; and a file that doesn't check keeps back those that need it and
    /// no others.
    #[test]
    fn a_file_is_taken_after_those_it_needs() {
        let files = [
            ("Long.sw", "def Long.a: Nat := 1\ndef Long.b: Nat := 2\n"),
            ("Next.sw", "def Next.a: Nat := Long.a\n"),
            ("Own.sw", "def Own.a: Nat := 1\n"),
        ];
        let index = LibraryIndex::build("", &files, STACK).unwrap_or_else(|_| panic!("the index"));
        let named = |path: &str| {
            let file = index.files.iter().position(|f| f.path == path);
            file.expect("a file of the index")
        };
        let (long, next, own) = (named("Long.sw"), named("Next.sw"), named("Own.sw"));
        assert_eq!(index.files[next].edges, [long]);
        let all = BTreeSet::from([long, next, own]);

        let chains = Chains::new(&index, &all);
        assert_eq!(chains.take(), Some(long));
        assert_eq!(chains.take(), Some(own));
        chains.done(long, true);
        assert_eq!(chains.take(), Some(next));
        chains.done(own, true);
        chains.done(next, true);
        assert_eq!(chains.take(), None);

        let chains = Chains::new(&index, &all);
        assert_eq!(chains.take(), Some(long));
        chains.done(long, false);
        assert_eq!(chains.take(), Some(own));
        chains.done(own, true);
        assert_eq!(chains.take(), None);
    }

    /// A fill that was stopped part way is taken up again: the files it wrote
    /// aren't checked twice. And its entries, under the keys of a session
    /// with 2 MiB of stack, are those that such a session writes itself, byte
    /// for byte, and all that it needs to load the files.
    #[test]
    fn a_fill_goes_on_where_one_stopped_and_serves_another_stack() {
        use crate::check_cache::copy_under_keys;
        let entries = |dir: &std::path::Path| {
            let names = std::fs::read_dir(dir.join("check")).expect("the folder");
            names
                .flatten()
                .map(|e| (e.file_name(), std::fs::read(e.path()).expect("an entry")))
                .collect::<std::collections::BTreeMap<_, _>>()
        };
        // A write renames a new file into place; a read only sets the time.
        let written = |dir: &std::path::Path| {
            use std::os::unix::fs::MetadataExt;
            let names = std::fs::read_dir(dir.join("check")).expect("the folder");
            (names.flatten())
                .map(|e| (e.file_name(), e.metadata().expect("an entry").ino()))
                .collect::<BTreeSet<_>>()
        };
        let (dir, help) = in_a_new_folder("stopped");
        let index = LibraryIndex::standard(STACK).unwrap_or_else(|_| panic!("the index"));
        // Those soonest checked, with the files that they need.
        let mut files: Vec<usize> = (1..index.files.len()).collect();
        files.sort_by_cached_key(|&file| {
            let needed = index.load_order(&BTreeSet::from([file]), &|_| false);
            let needed = needed.expect("no cycle");
            (needed.iter())
                .map(|&f| index.files[f].text.len())
                .sum::<usize>()
        });
        files.truncate(4);
        fill_and_wait(&index, &files[..2].iter().copied().collect(), &help);
        let first = written(&dir);
        assert!(first.len() > 2, "{first:?}");
        fill_and_wait(&index, &files.iter().copied().collect(), &help);
        assert!(written(&dir).is_superset(&first), "an entry written again");

        const SMALL: usize = 2 << 20;
        let small = |dir: &std::path::Path| {
            let store = Rc::new(CheckCache::at(dir).without_installed());
            let mut session = Session::for_stack(SMALL);
            session.elab.set_check_cache(store.clone());
            (session, store)
        };
        let limit = |stack| stitchwort_core::Limits::for_stack(stack).stack;
        let (served, itself) = (dir.with_extension("served"), dir.with_extension("itself"));
        // The same salt, or no two entries would be the same.
        for folder in [&served, &itself] {
            let _ = std::fs::remove_dir_all(folder);
            std::fs::create_dir_all(folder.join("check")).expect("a folder");
            std::fs::copy(dir.join("check/header"), folder.join("check/header")).expect("a copy");
        }
        stitchwort_host::with_stack(SMALL, || {
            let (mut session, store) = small(&served);
            let from = session.elab.library_entries_at_stack(limit(STACK));
            let to = session.elab.library_entries_at_stack(limit(SMALL));
            assert_ne!(from, to);
            let both = from.into_iter().zip(to).map(|((u, f), (_, t))| (u, f, t));
            copy_under_keys(&CheckCache::at(&dir).without_installed(), &store, both);
            let copies = entries(&served);
            for &file in &files {
                assert!(session.elab.load_library_number(file).is_ok(), "{file}");
            }
            assert_eq!(session.elab.check_cache_stats().misses, 0);
            assert_eq!(copies, entries(&served));
        });
        stitchwort_host::with_stack(SMALL, || {
            let (mut session, _) = small(&itself);
            for &file in &files {
                assert!(session.elab.load_library_number(file).is_ok(), "{file}");
            }
        });
        assert!(entries(&served) == entries(&itself), "an entry differs");
        for folder in [&dir, &served, &itself] {
            let _ = std::fs::remove_dir_all(folder);
        }
    }

    /// A session of a small stack that loads only what it uses takes its
    /// files from the cache that was filled for the large one, once that is
    /// full, and doesn't check them again (SW-9026).
    #[test]
    fn a_full_cache_serves_a_session_of_another_stack_that_loads_two_files() {
        use crate::driver::TestCacheTurn;
        const FILL: usize = 64 << 20;
        const SMALL: usize = 2 << 20;
        let (root, _) = in_a_new_folder("serves");
        let folder = |stack: usize| root.join(stack.to_string());
        let limit = |stack| stitchwort_core::Limits::for_stack(stack).stack;
        let full = folder(limit(FILL));
        let store = full.clone();
        let help = Help {
            workers: 1,
            stack: FILL,
            make_session: Arc::new(|| Session::for_stack(FILL)),
            make_store: Arc::new(move || Rc::new(CheckCache::at(&store).without_installed())),
        };
        let index = LibraryIndex::standard(STACK).unwrap_or_else(|_| panic!("the index"));
        fill_and_wait(&index, &BTreeSet::from([1, 2]), &help);
        let misses = || {
            stitchwort_host::with_stack(SMALL, || {
                let mut session = Session::for_stack(SMALL);
                let own = CheckCache::at(&folder(limit(SMALL))).without_installed();
                session.elab.set_check_cache(Rc::new(own));
                session.take_library_from_full_test_cache(&folder);
                // Not into the cache: the next call would find them there.
                session.elab.set_replay_only(true);
                (1..3)
                    .filter(|&file| session.elab.load_library_number(file).is_err())
                    .count()
            })
        };
        assert_eq!(misses(), 2, "a cache that isn't full was waited for");
        TestCacheTurn::take(&full).finish();
        assert_eq!(misses(), 0);
        let own = folder(limit(SMALL));
        assert!(
            !TestCacheTurn::is_full(&own),
            "it has two files of them all"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A driver test that loads the whole library waits, after a compiler
    /// change, for whichever test checks it, and nextest's default limit is
    /// about as long as that takes on a busy machine. So each module with
    /// such a test is named in an override of `.config/nextest.toml` that
    /// gives it thirty minutes.
    #[test]
    fn a_test_that_loads_the_whole_library_may_wait_for_it() {
        let driver = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let settings = std::fs::read_to_string(driver.join("../../.config/nextest.toml"));
        let settings = settings.expect("nextest's settings");
        // The filters of the overrides with the longer limit.
        let filters: Vec<&str> = (settings.split("\n[[profile.default.overrides]]\n").skip(1))
            .filter(|block| {
                let limit = block.split("\n\n").next().and_then(|own| {
                    let (_, limit) = own.split_once("terminate-after = ")?;
                    limit.split_once(' ')?.0.parse::<u32>().ok()
                });
                limit.is_some_and(|periods| periods >= 30)
            })
            .filter_map(|block| block.split("\nslow-timeout").next())
            .collect();
        let named = |binary: &str, module: &str| {
            let word = |c: char| !(c.is_alphanumeric() || c == '_');
            (filters.iter())
                .flat_map(|filter| filter.split("binary(").skip(1))
                .filter_map(|part| part.strip_prefix(binary)?.strip_prefix(')'))
                .any(|tests| tests.split(word).any(|name| name == module))
        };
        let mut missing = BTreeSet::new();
        for binary in ["elaboration", "library", "projects", "proofs"] {
            let root = driver.join("tests").join(binary);
            let mut folders = vec![root.clone()];
            while let Some(folder) = folders.pop() {
                for entry in std::fs::read_dir(folder).expect("the tests").flatten() {
                    let path = entry.path();
                    if path.is_dir() {
                        folders.push(path);
                        continue;
                    }
                    if path.extension().is_none_or(|e| e != "rs") {
                        continue;
                    }
                    let text = std::fs::read_to_string(&path).expect("a test's source");
                    let loads = (text.lines())
                        .filter(|line| !line.trim_start().starts_with("//"))
                        .any(|line| {
                            line.contains("Session::eager()") || line.contains("eager_for_stack")
                        });
                    let module = path.strip_prefix(&root).expect("a file of the binary");
                    let module = module.iter().next().expect("a name").to_string_lossy();
                    let module = module.trim_end_matches(".rs");
                    if loads && !named(binary, module) {
                        missing.insert(format!("{binary}: {module}"));
                    }
                }
            }
        }
        assert!(
            missing.is_empty(),
            "in no override of .config/nextest.toml with `terminate-after = 30`: {missing:?}"
        );
    }

    /// Two workers on a check cache in a new folder.
    fn in_a_new_folder(name: &str) -> (std::path::PathBuf, Help) {
        let dir =
            std::env::temp_dir().join(format!("stitchwort-fill-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = dir.clone();
        let help = Help {
            workers: 2,
            stack: STACK,
            make_session: Arc::new(|| {
                Session::try_for_stack(STACK).unwrap_or_else(|_| panic!("the core"))
            }),
            make_store: Arc::new(move || Rc::new(CheckCache::at(&cache).without_installed())),
        };
        (dir, help)
    }

    fn loads_twice() {
        let (dir, help) = in_a_new_folder("twice");
        let started = |help: &Help| {
            let mut session = (help.make_session)();
            let fill = LibraryFill::new(&mut session, help.clone());
            for file in 1..3 {
                assert!(session.elab.load_library_number(file).is_ok(), "{file}");
            }
            fill.started()
        };
        assert!(started(&help));
        assert!(!started(&help));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
