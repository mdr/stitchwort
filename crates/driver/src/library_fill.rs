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
//! While that goes on, the host is told how many files are ready.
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
use std::time::Duration;

use stitchwort_elab::cache::{Key, Store};

use crate::check_cache::{ClaimStore, Claims, LIBRARY_UNIT_PREFIX};
use crate::driver::Session;
use crate::parallel::CLAIM_PATIENCE;

/// The most workers a fill uses, the command's own thread among them: each
/// comes to hold the whole library.
const MOST_WORKERS: usize = 4;

/// How often the host is told how far the check has come.
const TELL_EVERY: Duration = Duration::from_secs(15);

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
    pub make_session: fn() -> Session,
    /// A thread's handle on the check cache.
    pub make_store: Arc<dyn Fn() -> Rc<dyn Store> + Send + Sync>,
    /// Told how many of the library's files are ready, and how many there
    /// are, every [`TELL_EVERY`] while the library is being checked.
    pub tell: fn(usize, usize),
}

/// What the threads share.
struct Shared {
    claims: Arc<Claims>,
    /// The library file the next free helper takes (0 is the core, which
    /// every session starts with).
    next: AtomicUsize,
    files: usize,
    /// The units of the library files that have an entry, as far as any
    /// thread has seen.
    ready: Mutex<BTreeSet<String>>,
    /// Set when the command's session has loaded the library.
    stop: Arc<AtomicBool>,
    stopped: Condvar,
}

impl Shared {
    fn ready(&self) -> MutexGuard<'_, BTreeSet<String>> {
        self.ready.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn note(&self, unit: &str) {
        if unit.starts_with(LIBRARY_UNIT_PREFIX) {
            self.ready().insert(unit.to_string());
        }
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

    fn salt(&self) -> [u8; 16] {
        self.claims.salt()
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
        let shared = Arc::new(Shared {
            claims: Arc::new(Claims::new(CLAIM_PATIENCE)),
            next: AtomicUsize::new(1),
            files: session.elab.library_file_count(),
            ready: Mutex::default(),
            stop: Arc::default(),
            stopped: Condvar::new(),
        });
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
        // Under the lock, so that the thread that tells can't check the
        // flag before this and wait after it.
        {
            let _ready = shared.ready();
            shared.stop.store(true, Ordering::Relaxed);
        }
        shared.stopped.notify_all();
        self.store.claims.end_job();
        for thread in self.starter.threads.take() {
            // A panic of a helper lost its help and nothing else.
            let _ = thread.join();
        }
    }
}

/// Starts the helpers, and the thread that tells how far they are.
fn start(help: &Help, shared: &Arc<Shared>) -> Vec<JoinHandle<()>> {
    let (tell, telling) = (help.tell, shared.clone());
    let teller = std::thread::Builder::new().spawn(move || {
        let mut ready = telling.ready();
        loop {
            let (now, timeout) = (telling.stopped)
                .wait_timeout_while(ready, TELL_EVERY, |_| !telling.stop.load(Ordering::Relaxed))
                .unwrap_or_else(|e| e.into_inner());
            if !timeout.timed_out() {
                return;
            }
            ready = now;
            tell(ready.len().min(telling.files), telling.files);
        }
    });
    let helpers = (1..help.workers.min(MOST_WORKERS)).map(|worker| {
        let (help, shared) = (help.clone(), shared.clone());
        std::thread::Builder::new()
            .stack_size(help.stack)
            .spawn(move || walk(worker, &help, &shared))
    });
    // A thread that the system refuses is help the command does without.
    std::iter::once(teller).chain(helpers).flatten().collect()
}

/// A helper: loads the library's files, each the next that no helper has
/// taken, until there are none or the command's session has them all.
fn walk(worker: usize, help: &Help, shared: &Arc<Shared>) {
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
    while !shared.stop.load(Ordering::Relaxed) {
        let file = shared.next.fetch_add(1, Ordering::Relaxed);
        if file > shared.files {
            break;
        }
        store.claims.begin_job();
        let loaded = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            session.elab.load_library_number(file)
        }));
        // Whatever it couldn't check is the command's session's to report.
        store.claims.end_job();
        if !matches!(loaded, Ok(Ok(()))) {
            break;
        }
    }
    // Freeing it takes longer than the command has left.
    std::mem::forget(session);
}

#[cfg(test)]
mod tests {
    use super::*;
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

    fn loads_twice() {
        let dir = std::env::temp_dir().join(format!("stitchwort-fill-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = dir.clone();
        let help = Help {
            workers: 2,
            stack: STACK,
            make_session: || Session::try_for_stack(STACK).unwrap_or_else(|_| panic!("the core")),
            make_store: Arc::new(move || Rc::new(CheckCache::at(&cache).without_installed())),
            tell: |_, _| {},
        };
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
