//! Where the check cache keeps its entries (docs/proposals/check-cache.md
//! §6): `check/` in a cache directory (`.stitchwort/cache` in the project,
//! next to `tests/`), one file per entry.
//!
//! - **Names.** An entry's file is `{fingerprint}-{unit}-{key}`: the
//!   compiler build that wrote it, the unit (a library file,
//!   `std.List.Toolkit`, or a project namespace, `ns.Aoc.Year2025.Day05`;
//!   `+nav` when navigation is recorded), and the entry's key in hex. The
//!   unit is escaped (`%XX`) where a file name can't hold it as it is, as
//!   a test's label with a `/` or a space, so a unit is one file whatever
//!   it is called. The key covers only the source
//!   (docs/proposals/check-cache-across-updates.md §4.1), so another
//!   build's entry for the same unit and key is a candidate for a
//!   carried-over hit ([`Store::read_others`]); the build in the name keeps
//!   each build's own entries apart, so two builds sharing a folder don't
//!   overwrite each other's.
//! - **The header.** `check/header` holds the directory's random salt
//!   (§3.1), made the first time the directory is used. Every entry
//!   carries it, so an entry copied from another cache directory is a miss.
//! - **Writing** goes to a temporary file that is then renamed, so a reader
//!   never sees half an entry, and two writers at once (the editor and a
//!   command) just leave the last one. The temporary file's name holds the
//!   process id, a counter for the process and the thread's id, so writers
//!   in one process don't share one either.
//! - **Eviction (D283).** Writing an entry deletes the unit's other entries
//!   for this build, but for a project namespace unit (`ns.`) and a proof
//!   or definition record or read list unit, whose three most recently
//!   written or replayed are kept, one per key ([`KEPT_PER_UNIT`]), so an
//!   edit's undo finds the entry for
//!   the text before it (a namespace's entry is looked up by its key, which
//!   covers its text and its dependencies', so entries of one unit with
//!   different keys never shadow one another, and an interface entry is
//!   never on disk, so no companion can fall out of step); the first write of a
//!   run deletes entries of other builds that are more than an hour old
//!   unless the build is one of the two most recently used (two builds may
//!   share a project folder, hence the grace period),
//!   except each unit's newest entry, which a later build may carry over.
//!
//! The library's entries may be in a folder that every project shares
//! instead ([`crate::library_cache`]), as the command line's are.
//!
//! The elaborator encodes, checks and replays entries; this only stores
//! them.

use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

use stitchwort_elab::cache::{Key, Store};

use crate::driver::{FINGERPRINT, KERNEL_FINGERPRINT};
use crate::library_cache::{self, SharedLibrary};

/// How long entries of other builds are kept.
pub(crate) const GRACE: Duration = Duration::from_secs(24 * 60 * 60);

/// How long a build's entries are kept, beyond the newest few builds'
/// ([`OTHER_BUILDS_KEPT`]): two builds sharing a folder write to it at
/// once, and a build that has just been replaced is still running.
pub(crate) const CHECK_GRACE: Duration = Duration::from_secs(60 * 60);

/// How many other builds' entries a sweep keeps whatever their age, the
/// builds that wrote or replayed an entry most recently: this checkout's
/// previous build, whose entries carry-over reads, and one more for a
/// worktree sharing the folder. Main rebuilds several times a day and each
/// build writes about 17,000 entries (250 MB) of tools/fmt, so a day's
/// grace alone kept 1.9 GB (SW-6530).
pub(crate) const OTHER_BUILDS_KEPT: usize = 2;

/// A check cache in a directory.
pub struct CheckCache {
    dir: PathBuf,
    /// The build, as entries' file names give it: [`FINGERPRINT`].
    build: String,
    compiler: String,
    /// The kernel side's fingerprint ([`KERNEL_FINGERPRINT`]).
    kernel: String,
    /// Other builds' entries by the rest of their names (unit and key),
    /// listed once, when carrying over first looks: the candidates for
    /// carried-over hits. Never listed again (SW-6530: listing a folder of
    /// 120,000 entries on every lookup that followed one of this build's
    /// writes was as slow as SW-6524's per-write listing). An entry
    /// written or deleted since is missed or found gone when read, which
    /// is a miss.
    others: std::cell::RefCell<Option<std::collections::BTreeMap<String, Vec<String>>>>,
    salt: [u8; 16],
    /// Whether this run has written yet (the first write sweeps).
    written: Cell<bool>,
    /// This build's entries in the folder, sorted, as the first write's
    /// sweep listed them and this cache's own writes and deletions have
    /// changed them since, so later writes find a unit's siblings without
    /// listing the folder again (SW-6524: in a folder of 120,000 entries,
    /// that listing was nearly all of a check's time). Entries another
    /// process writes meanwhile are missed, so they outlive their eviction
    /// until a later run's sweep: more files, never a wrong hit, since
    /// entries are found by their key.
    own_names: std::cell::RefCell<std::collections::BTreeSet<String>>,
    /// How long entries of other builds are kept.
    grace: Duration,
    /// How many of the newest other builds are kept whatever their age.
    other_builds_kept: usize,
    /// The library's entries to read when this directory has none: the
    /// installed binary's ([`LibraryBundle::installed`]), unless a test
    /// gave one.
    installed: Option<std::sync::Arc<LibraryBundle>>,
    use_installed: bool,
    /// Where the library's entries are, if not in `dir`: the folder that
    /// every project shares ([`crate::library_cache`]).
    library: Option<SharedLibrary>,
}

impl CheckCache {
    /// The check cache in the cache directory `cache_dir` (its `check/`
    /// folder, made if needed), with the library's entries in the user's
    /// folder if this process shares them ([`library_cache::use_user_folder`]).
    pub fn at(cache_dir: &Path) -> CheckCache {
        let cache = Self::with_grace(cache_dir, CHECK_GRACE);
        let Some(folder) = library_cache::shared_folder() else {
            return cache;
        };
        let library = SharedLibrary::of_this_process(&folder, &cache.build);
        cache.with_library(library)
    }

    /// This cache with the library's entries in `library`, not in its own
    /// folder.
    pub(crate) fn with_library(mut self, library: SharedLibrary) -> CheckCache {
        self.library = Some(library);
        self
    }

    /// The shared folder, if `unit`'s entries are kept there.
    fn library_of(&self, unit: &str) -> Option<&SharedLibrary> {
        self.library.as_ref().filter(|_| is_library_unit(unit))
    }

    /// [`CheckCache::at`], keeping other builds' entries for `grace` only:
    /// the tests' cache, where every build of the code is a new build.
    pub fn with_grace(cache_dir: &Path, grace: Duration) -> CheckCache {
        Self::for_build(cache_dir, grace, FINGERPRINT, KERNEL_FINGERPRINT)
    }

    /// For tests: the check cache in `cache_dir` as a build whose
    /// fingerprint is `build` and whose kernel side's is `kernel` would
    /// use it, to stand for another build of the compiler.
    #[doc(hidden)]
    pub fn as_build(cache_dir: &Path, build: &str, kernel: &str) -> CheckCache {
        Self::for_build(cache_dir, CHECK_GRACE, build, kernel)
    }

    fn for_build(cache_dir: &Path, grace: Duration, build: &str, kernel: &str) -> CheckCache {
        let dir = cache_dir.join("check");
        let salt = salt(&dir);
        let (compiler, kernel_name) = stamp_names(build, kernel);
        CheckCache {
            dir,
            build: build.to_string(),
            compiler,
            kernel: kernel_name,
            others: std::cell::RefCell::new(None),
            salt,
            written: Cell::new(false),
            own_names: Default::default(),
            grace,
            other_builds_kept: OTHER_BUILDS_KEPT,
            installed: None,
            use_installed: true,
            library: None,
        }
    }

    /// For tests: this cache reads library entries from `bundle` when its
    /// directory has none, in place of the installed binary's.
    #[doc(hidden)]
    pub fn with_installed(mut self, bundle: std::sync::Arc<LibraryBundle>) -> CheckCache {
        self.installed = Some(bundle);
        self
    }

    /// For tests: this cache never reads library entries from an installed
    /// bundle.
    #[doc(hidden)]
    pub fn without_installed(mut self) -> CheckCache {
        self.installed = None;
        self.use_installed = false;
        self
    }

    /// The installed bundle's entry for library file `unit` at `key`, sealed
    /// for this directory: what the directory would hold if this build had
    /// checked the file here. An entry the directory has is always read
    /// first, so a file the user's std edit changes, or any other miss, is
    /// checked as without a bundle.
    fn installed_entry(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        if !unit.starts_with("std.") {
            return None;
        }
        let bundle = match &self.installed {
            Some(bundle) => bundle.clone(),
            None if self.use_installed => LibraryBundle::installed()?,
            None => return None,
        };
        let entry = bundle.entry(unit, key)?;
        stitchwort_elab::cache::reseal(&entry, key, BUNDLE_SALT, self.salt(unit))
    }

    fn file(&self, unit: &str, key: &Key) -> PathBuf {
        self.dir
            .join(format!("{}-{}-{}", self.build, escaped(unit), hex(key)))
    }

    /// The names of other builds' entries named `suffix` (unit and key),
    /// from the folder's one listing.
    fn others_named(&self, suffix: &str) -> Vec<String> {
        let mut others = self.others.borrow_mut();
        let index = others.get_or_insert_with(|| {
            let mine = format!("{}-", self.build);
            let mut index: std::collections::BTreeMap<String, Vec<String>> = Default::default();
            for entry in std::fs::read_dir(&self.dir).into_iter().flatten().flatten() {
                let Ok(name) = entry.file_name().into_string() else {
                    continue;
                };
                if name.starts_with(&mine) {
                    continue;
                }
                if let Some((_, rest)) = name.split_once('-') {
                    index.entry(rest.to_string()).or_default().push(name);
                }
            }
            index
        });
        index.get(suffix).cloned().unwrap_or_default()
    }

    /// Deletes this unit's other entries for this build (all but the newest
    /// few of a proof record unit's: [`entries_kept`]), and on the first
    /// write of a run, other builds' entries older than [`GRACE`] and
    /// temporary files left behind. Only that first write lists the folder;
    /// later ones find the unit's entries in [`CheckCache::own_names`].
    fn evict(&self, unit: &str, keep: &Path) {
        let own = format!("{}-{}-", self.build, escaped(unit));
        let kept_per_unit = entries_kept(unit);
        // This unit's other entries for this build, with when each was
        // written or last replayed, where more than one is kept: all but
        // the newest are deleted.
        let mut siblings: Vec<(SystemTime, PathBuf)> = Vec::new();
        if self.written.replace(true) {
            let mut names = self.own_names.borrow_mut();
            let found: Vec<String> = names
                .range::<str, _>((
                    std::ops::Bound::Included(own.as_str()),
                    std::ops::Bound::Unbounded,
                ))
                .take_while(|name| name.starts_with(&own))
                .filter(|name| keep.file_name().and_then(|k| k.to_str()) != Some(name.as_str()))
                .cloned()
                .collect();
            for name in found {
                let path = self.dir.join(&name);
                if kept_per_unit > 1
                    && let Ok(modified) = std::fs::metadata(&path).and_then(|m| m.modified())
                {
                    siblings.push((modified, path));
                    continue;
                }
                let _ = std::fs::remove_file(&path);
                names.remove(&name);
            }
        } else {
            self.sweep(&own, keep, kept_per_unit, &mut siblings);
        }
        siblings.sort_by_key(|(modified, _)| std::cmp::Reverse(*modified));
        let mut names = self.own_names.borrow_mut();
        for (_, path) in siblings.into_iter().skip(kept_per_unit - 1) {
            let _ = std::fs::remove_file(&path);
            if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
                names.remove(name);
            }
        }
        if let Some(name) = keep.file_name().and_then(|n| n.to_str()) {
            names.insert(name.to_string());
        }
    }

    /// The first write's pass over the whole folder: deletes the entries
    /// of this build's unit whose names start with `own` (all of them where
    /// one entry is kept, else putting them in `siblings` to trim), other
    /// builds' entries older than the grace period but for each unit's
    /// newest, and stale temporary files; and notes this build's entries
    /// in [`CheckCache::own_names`].
    fn sweep(
        &self,
        own: &str,
        keep: &Path,
        kept_per_unit: usize,
        siblings: &mut Vec<(SystemTime, PathBuf)>,
    ) {
        let Ok(entries) = std::fs::read_dir(&self.dir) else {
            return;
        };
        let mine = format!("{}-", self.build);
        let now = SystemTime::now();
        let mut names = self.own_names.borrow_mut();
        // Other builds' entries past the grace period, by unit, with when
        // each was written and its build: all but each unit's newest are
        // deleted if their build is not among the newest few.
        let mut old: std::collections::BTreeMap<String, Vec<(SystemTime, PathBuf, String)>> =
            std::collections::BTreeMap::new();
        // When each other build last wrote or replayed an entry.
        let mut builds: std::collections::BTreeMap<String, SystemTime> = Default::default();
        // The newest entry of each unit, of any build.
        let mut newest: std::collections::BTreeMap<String, SystemTime> =
            std::collections::BTreeMap::new();
        for entry in entries.flatten() {
            let path = entry.path();
            let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if name == "header" || path == keep {
                continue;
            }
            if name.starts_with(own) {
                if kept_per_unit > 1
                    && let Ok(modified) = entry.metadata().and_then(|m| m.modified())
                {
                    names.insert(name.to_string());
                    siblings.push((modified, path));
                    continue;
                }
                let _ = std::fs::remove_file(&path);
                continue;
            }
            if name.starts_with(&mine) {
                names.insert(name.to_string());
            }
            let modified = entry.metadata().and_then(|m| m.modified()).ok();
            let age = modified.and_then(|t| now.duration_since(t).ok());
            if name.starts_with(".tmp-") {
                if age.is_some_and(|age| age > self.grace) {
                    let _ = std::fs::remove_file(&path);
                }
                continue;
            }
            let (Some(unit), Some(modified)) = (entry_unit(name), modified) else {
                continue;
            };
            let latest = newest.entry(unit.to_string()).or_insert(modified);
            *latest = (*latest).max(modified);
            if !name.starts_with(&mine)
                && let Some((build, _)) = name.split_once('-')
            {
                let last = builds.entry(build.to_string()).or_insert(modified);
                *last = (*last).max(modified);
                if age.is_some_and(|age| age > self.grace) {
                    old.entry(unit.to_string()).or_default().push((
                        modified,
                        path.clone(),
                        build.to_string(),
                    ));
                }
            }
        }
        let mut ranked: Vec<(&String, &SystemTime)> = builds.iter().collect();
        ranked.sort_by_key(|&(_, &last)| std::cmp::Reverse(last));
        let recent: std::collections::BTreeSet<&String> = ranked
            .into_iter()
            .take(self.other_builds_kept)
            .map(|(build, _)| build)
            .collect();
        for (unit, entries) in old {
            for (modified, path, build) in entries {
                if !recent.contains(&build) && newest.get(&unit).is_some_and(|&n| n > modified) {
                    let _ = std::fs::remove_file(&path);
                }
            }
        }
    }
}

impl Store for CheckCache {
    fn compiler(&self) -> &str {
        &self.compiler
    }

    fn kernel(&self) -> &str {
        &self.kernel
    }

    fn read_others(&self, unit: &str, key: &Key) -> Vec<Vec<u8>> {
        if let Some(library) = self.library_of(unit) {
            return library.read_others(unit, key);
        }
        let suffix = format!("{}-{}", escaped(unit), hex(key));
        let mut found: Vec<(SystemTime, PathBuf)> = self
            .others_named(&suffix)
            .into_iter()
            .filter_map(|name| {
                let path = self.dir.join(name);
                let modified = std::fs::metadata(&path).and_then(|m| m.modified()).ok()?;
                Some((modified, path))
            })
            .collect();
        found.sort_by_key(|(modified, _)| std::cmp::Reverse(*modified));
        found
            .into_iter()
            .filter_map(|(_, path)| std::fs::read(path).ok())
            .collect()
    }

    fn salt(&self, unit: &str) -> [u8; 16] {
        (self.library_of(unit)).map_or(self.salt, SharedLibrary::salt)
    }

    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        let found = self.peek(unit, key);
        if found.is_none() && unit.starts_with(LIBRARY_UNIT_PREFIX) {
            let own = self.dir.parent().unwrap_or(&self.dir);
            library_file_has_no_entry(self.library_of(unit).map_or(own, SharedLibrary::root));
        }
        found
    }

    fn peek(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        let kept = match self.library_of(unit) {
            Some(library) => library.read(unit, key),
            None => {
                let path = self.file(unit, key);
                // A hit marks the entry used, so eviction (the newest three
                // by time, `KEPT_PER_UNIT`) keeps what a check replayed.
                std::fs::read(&path).ok().inspect(|_| touch(&path))
            }
        };
        kept.or_else(|| self.installed_entry(unit, key))
    }

    fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        if let Some(library) = self.library_of(unit) {
            library.write(unit, key, entry);
            return;
        }
        let path = self.file(unit, key);
        if write_atomically(&self.dir, &path, entry).is_ok() {
            self.evict(unit, &path);
        }
    }
}

/// How many of a unit's entries a build keeps, for the units that keep
/// more than one (proof and definition records, read lists, project
/// namespaces): one per key, the three most recently written or replayed.
/// Keeping three
/// namespace entries makes an edit and its undo a whole-namespace hit, not
/// a run of record replays (SW-6404). A
/// component's record is filed under the read list its check wrote, and
/// the answers on that list flip back and forth more often than a
/// namespace's text does: an edit and its undo, a failed declaration below
/// and its fix, a parallel fill's worker and the sequential recheck after
/// it reading another interface (SW-6366). Each of those needs the earlier
/// record, and the list it is filed under, still there to be a hit. Each
/// needs two; three cover two at once (a fill's two keys, then an edit and
/// its undo), at up to three times the records' disk space (day 7 of AoC
/// 2026: 75 KB a record on average, 1.4 MB at most; a list is a few KB).
const KEPT_PER_UNIT: usize = 3;

/// How many entries of `unit` a build keeps (D283: one, the newest, but for
/// project namespaces, proof and definition records and read lists).
fn entries_kept(unit: &str) -> usize {
    use stitchwort_elab::cache::{
        DEF_RECORD_UNIT_PREFIX, PROOF_RECORD_UNIT_PREFIX, READ_LIST_UNIT_PREFIX,
    };
    if unit.starts_with("ns.")
        || [
            PROOF_RECORD_UNIT_PREFIX,
            DEF_RECORD_UNIT_PREFIX,
            READ_LIST_UNIT_PREFIX,
        ]
        .iter()
        .any(|p| unit.starts_with(p))
    {
        KEPT_PER_UNIT
    } else {
        1
    }
}

/// How a library file's unit starts (`std.List.Append`; the elaborator's
/// `cache_unit`).
pub(crate) const LIBRARY_UNIT_PREFIX: &str = "std.";

/// Whether the check cache's file `name` is this build's entry for a library
/// file, its equations or its types in the index of a search, or for the core.
#[doc(hidden)]
pub fn is_library_entry(name: &str) -> bool {
    (name.strip_prefix(FINGERPRINT))
        .and_then(|rest| rest.strip_prefix('-'))
        .and_then(|rest| Some(rest.rsplit_once('-')?.0))
        .is_some_and(is_library_unit)
}

/// Whether `unit` is a library file, its equations or its types in the index
/// of a search, or the core (`core`, `core+nav`): what depends on nothing of
/// a project.
pub(crate) fn is_library_unit(unit: &str) -> bool {
    [LIBRARY_UNIT_PREFIX, "eqs.", "tix."]
        .iter()
        .any(|kind| unit.starts_with(kind))
        || unit == "core"
        || unit.starts_with("core+")
}

/// Puts this build's library entries of the cache folder `from` in the cache
/// folder `to` as well, as links, for tests that read the library from
/// several folders. An entry is only good under the header it was written
/// with, so a `to` with another header is emptied first. No two processes may
/// do this to one `to` at a time; one that reads `to` meanwhile finds entries
/// missing, and checks those files.
#[doc(hidden)]
pub fn share_library_entries(from: &Path, to: &Path) -> std::io::Result<()> {
    let (from, to) = (from.join("check"), to.join("check"));
    let header = std::fs::read(from.join("header"))?;
    if std::fs::read(to.join("header")).is_ok_and(|other| other != header) {
        std::fs::remove_dir_all(&to)?;
    }
    std::fs::create_dir_all(&to)?;
    let names: Vec<String> = (std::fs::read_dir(&from)?.flatten())
        .filter_map(|entry| entry.file_name().into_string().ok())
        .filter(|name| is_library_entry(name))
        .collect();
    for name in std::iter::once("header").chain(names.iter().map(String::as_str)) {
        let (entry, link) = (from.join(name), to.join(name));
        match std::fs::hard_link(&entry, &link) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            // Replaced meanwhile: the reader's check writes it again.
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            // Another volume.
            Err(_) => {
                std::fs::copy(&entry, &link)?;
            }
        }
    }
    Ok(())
}

/// Writes the entries of `from` in `to` under other keys, those that `to`
/// lacks: each `(unit, key in from, key in to)`. For the tests' caches, where
/// the two keys differ in the session's stack alone
/// (`crate::driver::fill_test_std_cache` says why the entries don't). An
/// entry that `from` lacks is left out.
pub(crate) fn copy_under_keys(
    from: &CheckCache,
    to: &CheckCache,
    entries: impl IntoIterator<Item = (String, Key, Key)>,
) {
    for (unit, from_key, to_key) in entries {
        if to.peek(&unit, &to_key).is_some() {
            continue;
        }
        let copy = from.peek(&unit, &from_key).and_then(|entry| {
            let (from, to) = (from.salt(&unit), to.salt(&unit));
            stitchwort_elab::cache::rekey(&entry, (&from_key, from), (&to_key, to))
        });
        if let Some(copy) = copy {
            to.write(&unit, &to_key, &copy);
        }
    }
}

static LIBRARY_MISSES: std::sync::Mutex<Option<LibraryMisses>> = std::sync::Mutex::new(None);

/// Library files a check cache had no entry for, and when to say so.
struct LibraryMisses {
    tell: fn(&Path),
    after: Duration,
    /// When the first one was met.
    since: Option<std::time::Instant>,
    told: bool,
}

impl LibraryMisses {
    /// Counts a miss at `now`: whether to tell of it, which is once, at the
    /// first miss that comes `after` or longer since the first of all.
    fn miss(&mut self, now: std::time::Instant) -> bool {
        let since = *self.since.get_or_insert(now);
        let tell = !self.told && now.duration_since(since) >= self.after;
        self.told |= tell;
        tell
    }
}

/// Calls `tell` once, in this process, with the cache directory, when library
/// files have no entry in its check cache and so are checked from source:
/// a cold library takes a minute or more, and a warm one a second or two, so
/// a command can say what the wait is for. `tell` is called at the first such
/// file that is met `after` or longer since the first of all: with
/// `Duration::ZERO` before any is checked, for a command that loads the whole
/// library (`search`), and with a few seconds only when there is a wait. The
/// first `tell` installed stays.
pub fn on_library_misses(after: Duration, tell: fn(&Path)) {
    let mut misses = LIBRARY_MISSES.lock().unwrap_or_else(|e| e.into_inner());
    misses.get_or_insert(LibraryMisses {
        tell,
        after,
        since: None,
        told: false,
    });
}

fn library_file_has_no_entry(cache_dir: &Path) {
    let mut misses = LIBRARY_MISSES.lock().unwrap_or_else(|e| e.into_inner());
    let tell = (misses.as_mut())
        .filter(|m| !m.told)
        .and_then(|m| m.miss(std::time::Instant::now()).then_some(m.tell));
    drop(misses);
    if let Some(tell) = tell {
        tell(cache_dir);
    }
}

/// The folder of the cache directory `cache_dir` that keeps the library's
/// name index (`stitchwort_elab::IndexCache`).
pub fn std_index_dir(cache_dir: &Path) -> PathBuf {
    cache_dir.join("std-index")
}

/// The library index cache in the cache directory `cache_dir`, for this
/// build: its entries are named by the check cache's compiler stamp.
pub fn std_index_cache(cache_dir: &Path) -> stitchwort_elab::IndexCache {
    stitchwort_elab::IndexCache::new(
        &std_index_dir(cache_dir),
        &stamp_names(FINGERPRINT, KERNEL_FINGERPRINT).0,
    )
}

/// Makes this process read the library's name index from, and write it to,
/// the cache directory `cache_dir`, if it hasn't made the index yet
/// (`stitchwort_elab::use_index_cache`), or the folder that this process
/// shares the library in ([`library_cache::use_user_folder`]). Call it before
/// the first session starts.
pub fn use_std_index_cache(cache_dir: &Path) {
    let shared = library_cache::shared_folder();
    let cache_dir = shared.as_deref().unwrap_or(cache_dir);
    stitchwort_elab::use_index_cache(
        &std_index_dir(cache_dir),
        &stamp_names(FINGERPRINT, KERNEL_FINGERPRINT).0,
    );
}

/// Makes the sessions this process starts from now on load the core from,
/// and keep it in, the check cache in `cache_dir` (SW-4814): checked
/// through this kernel's checking calls with `recheck` (`check
/// --recheck`). Only a session whose result the core's entry can stand for
/// uses it: the standard library's index, no library tests, no stale pins
/// falling back (`Session::start`). Call it before the first session starts;
/// tests never do, so they check the core from source.
pub fn use_core_cache(cache_dir: &Path, recheck: bool) {
    *CORE_CACHE.lock().unwrap_or_else(|e| e.into_inner()) = Some(CoreCache {
        dir: cache_dir.to_path_buf(),
        recheck,
        refuse_after: None,
    });
}

/// Where [`use_core_cache`] said to keep the core, if it was called.
#[derive(Clone)]
pub(crate) struct CoreCache {
    pub(crate) dir: std::path::PathBuf,
    pub(crate) recheck: bool,
    /// For a test: the replay is refused after this declaration
    /// (`Session::with_core_cache`).
    pub(crate) refuse_after: Option<String>,
}

static CORE_CACHE: std::sync::Mutex<Option<CoreCache>> = std::sync::Mutex::new(None);

/// [`use_core_cache`]'s setting.
pub(crate) fn core_cache() -> Option<CoreCache> {
    CORE_CACHE.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

/// What [`Store::compiler`] and [`Store::kernel`] say for the build whose
/// fingerprint is `build` and whose kernel side's is `kernel`.
fn stamp_names(build: &str, kernel: &str) -> (String, String) {
    let version = env!("CARGO_PKG_VERSION");
    (
        format!("stitchwort-{version}-{build}"),
        format!("stitchwort-{version}-kernel-{kernel}"),
    )
}

/// The check cache of one parallel `check --no-cache` (`check --jobs N`,
/// [`crate::parallel`]): a map in memory that lives for the run, shared by
/// its workers and the check after them, so that what one worker checked
/// another replays instead of checking it again. Nothing on disk is read or
/// written. It has this build's stamp and a salt made for the run, so an
/// entry in it is one this process wrote; each is written only once the
/// kernel has accepted every declaration in it, as a cache directory's.
///
/// Clones share the map: each thread wraps its own in an `Rc<dyn Store>`.
/// Each entry of a [`MemoryStore`], by unit and key.
type MemoryEntries = std::collections::BTreeMap<(String, Key), std::sync::Arc<[u8]>>;

#[derive(Clone)]
pub struct MemoryStore(std::sync::Arc<MemoryShared>);

struct MemoryShared {
    entries: std::sync::Mutex<MemoryEntries>,
    compiler: String,
    kernel: String,
    salt: [u8; 16],
}

impl Default for MemoryStore {
    fn default() -> Self {
        let (compiler, kernel) = stamp_names(FINGERPRINT, KERNEL_FINGERPRINT);
        MemoryStore(std::sync::Arc::new(MemoryShared {
            entries: Default::default(),
            compiler,
            kernel,
            salt: random_salt(),
        }))
    }
}

impl MemoryStore {
    /// How many entries it holds.
    pub fn len(&self) -> usize {
        self.entries().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn entries(&self) -> std::sync::MutexGuard<'_, MemoryEntries> {
        self.0.entries.lock().unwrap_or_else(|e| e.into_inner())
    }
}

impl Store for MemoryStore {
    fn compiler(&self) -> &str {
        &self.0.compiler
    }

    fn kernel(&self) -> &str {
        &self.0.kernel
    }

    fn salt(&self, _unit: &str) -> [u8; 16] {
        self.0.salt
    }

    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        self.entries()
            .get(&(unit.to_string(), *key))
            .map(|entry| entry.to_vec())
    }

    fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        self.entries()
            .insert((unit.to_string(), *key), std::sync::Arc::from(entry));
    }
}

/// The library files the workers of a parallel check are elaborating, so
/// that two of them needing the same uncached file don't both elaborate it
/// ([`ClaimStore`]). Shared by the workers, in memory.
pub struct Claims {
    table: std::sync::Mutex<ClaimTable>,
    changed: std::sync::Condvar,
    /// How often a worker that waits for another's file looks whether that
    /// one's thread is still there.
    look_every: Duration,
    /// How many waits were given up.
    gave_up: AtomicU64,
}

#[derive(Default)]
struct ClaimTable {
    /// Each library file's unit and key, with the worker elaborating it.
    held: std::collections::BTreeMap<(String, Key), Claim>,
    /// By worker: the file it waits for.
    waiting: std::collections::BTreeMap<usize, (String, Key)>,
}

struct Claim {
    worker: usize,
    /// Gone once the worker's thread has ended, however it ended.
    thread: std::sync::Weak<()>,
}

thread_local! {
    static THIS_THREAD: std::sync::Arc<()> = std::sync::Arc::new(());
}

impl ClaimTable {
    /// Whether `worker` would wait for ever for the file `id`: the thread
    /// that has it, or one that this one waits for in turn, has ended, or
    /// waits for `worker`.
    fn never_comes(&self, id: &(String, Key), worker: usize) -> bool {
        let mut next = Some(id);
        // No further than there are waits: others may wait in a circle that
        // `worker` isn't in, which one of them breaks.
        for _ in 0..=self.waiting.len() {
            let Some(claim) = next.and_then(|id| self.held.get(id)) else {
                return false;
            };
            if claim.worker == worker || claim.thread.strong_count() == 0 {
                return true;
            }
            next = self.waiting.get(&claim.worker);
        }
        false
    }
}

impl Claims {
    /// Claims whose waiting workers look every `look_every` whether the
    /// thread they wait for is still there.
    pub fn new(look_every: Duration) -> Claims {
        Claims {
            table: Default::default(),
            changed: std::sync::Condvar::new(),
            look_every,
            gave_up: AtomicU64::new(0),
        }
    }

    /// How many waits were given up, so a worker elaborated a file another
    /// had claimed.
    pub fn gave_up(&self) -> u64 {
        self.gave_up.load(Ordering::Relaxed)
    }

    fn table(&self) -> std::sync::MutexGuard<'_, ClaimTable> {
        self.table.lock().unwrap_or_else(|e| e.into_inner())
    }
}

/// A worker's check cache in a parallel check: its own store, with the
/// library files' entries claimed in a table the workers share ([`Claims`]).
/// While the worker has a job ([`ClaimStore::begin_job`]), a read of a
/// library file that finds no entry claims the file, and the worker
/// elaborates and writes it as it would anyway; a read of a file another
/// worker has claimed waits until that one writes it or ends its job, then
/// reads again. Namespaces' entries, and everything outside a job, go
/// straight to the store.
///
/// - **No deadlock.** A worker waits only for a library file needed by the
///   one it is elaborating (or, elaborating none, by its namespace), and
///   holds unwritten claims only on the files it is in the middle of, each
///   needing the next; the library's files have no cycle, so the waits
///   can't make one. A file whose elaboration fails is never written, and
///   its claim is let go as its elaboration ends ([`Store::abandon`]).
/// - **How long a wait lasts.** As long as the other worker takes, which for
///   the longest files is minutes on a busy machine. Only a file that would
///   never come does the waiting worker elaborate itself, which changes no
///   result: a thread has ended with a claim or (against the above) the
///   waits go round in a circle.
/// - **Exactness.** A claim decides only who elaborates first. Whoever
///   does writes the same bytes the other would have, by the cache's own
///   invariant (replay equals elaboration); a worker that finds the entry
///   replays it, as a sequential check does in the next namespace.
pub struct ClaimStore {
    inner: std::rc::Rc<dyn Store>,
    claims: std::sync::Arc<Claims>,
    worker: usize,
    active: Cell<bool>,
}

impl ClaimStore {
    pub fn new(
        inner: std::rc::Rc<dyn Store>,
        claims: std::sync::Arc<Claims>,
        worker: usize,
    ) -> ClaimStore {
        ClaimStore {
            inner,
            claims,
            worker,
            active: Cell::new(false),
        }
    }

    /// From now until [`ClaimStore::end_job`], library files are claimed.
    pub fn begin_job(&self) {
        self.active.set(true);
    }

    /// Lets go of every claim this worker still holds (files whose
    /// elaboration failed), waking those waiting for them.
    pub fn end_job(&self) {
        self.active.set(false);
        let mut table = self.claims.table();
        table.held.retain(|_, claim| claim.worker != self.worker);
        drop(table);
        self.claims.changed.notify_all();
    }

    /// Lets go of this worker's claim on a file, waking those waiting for
    /// it: it has been written, or won't be.
    fn release(&self, unit: &str, key: &Key) {
        if self.claimed(unit) {
            let id = (unit.to_string(), *key);
            let mut table = self.claims.table();
            if (table.held.get(&id)).is_some_and(|claim| claim.worker == self.worker) {
                table.held.remove(&id);
            }
            drop(table);
            self.claims.changed.notify_all();
        }
    }

    fn claimed(&self, unit: &str) -> bool {
        self.active.get() && unit.starts_with("std.")
    }
}

impl Store for ClaimStore {
    fn compiler(&self) -> &str {
        self.inner.compiler()
    }

    fn kernel(&self) -> &str {
        self.inner.kernel()
    }

    fn salt(&self, unit: &str) -> [u8; 16] {
        self.inner.salt(unit)
    }

    fn read_others(&self, unit: &str, key: &Key) -> Vec<Vec<u8>> {
        self.inner.read_others(unit, key)
    }

    fn peek(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        self.inner.peek(unit, key)
    }

    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        if !self.claimed(unit) {
            return self.inner.read(unit, key);
        }
        if let Some(entry) = self.inner.read(unit, key) {
            return Some(entry);
        }
        let id = (unit.to_string(), *key);
        let mut table = self.claims.table();
        while let Some(claim) = table.held.get(&id) {
            if claim.worker == self.worker {
                return None;
            }
            if table.never_comes(&id, self.worker) {
                self.claims.gave_up.fetch_add(1, Ordering::Relaxed);
                break;
            }
            table.waiting.insert(self.worker, id.clone());
            table = (self.claims.changed)
                .wait_timeout(table, self.claims.look_every)
                .unwrap_or_else(|e| e.into_inner())
                .0;
            table.waiting.remove(&self.worker);
        }
        // Read again under the lock: the owner writes before it lets go, so
        // an entry that isn't here now isn't being made by anyone.
        if let Some(entry) = self.inner.read(unit, key) {
            return Some(entry);
        }
        let claim = Claim {
            worker: self.worker,
            thread: THIS_THREAD.with(std::sync::Arc::downgrade),
        };
        table.held.insert(id, claim);
        None
    }

    fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        self.inner.write(unit, key, entry);
        self.release(unit, key);
    }

    fn abandon(&self, unit: &str, key: &Key) {
        self.inner.abandon(unit, key);
        self.release(unit, key);
    }

    fn keeps(&self, unit: &str) -> bool {
        self.inner.keeps(unit)
    }
}

/// Numbers this process's temporary files, so that two threads writing in
/// the same nanosecond don't pick the same one.
static TEMP_FILE: AtomicU64 = AtomicU64::new(0);

/// Writes `bytes` to `path` in `dir` by way of a temporary file there.
pub(crate) fn write_atomically(dir: &Path, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    write_and_place(dir, bytes, |temp| std::fs::rename(temp, path))
}

/// Writes `bytes` to a temporary file in `dir`, which `place` then puts
/// where it belongs.
fn write_and_place(
    dir: &Path,
    bytes: &[u8],
    place: impl FnOnce(&Path) -> std::io::Result<()>,
) -> std::io::Result<()> {
    std::fs::create_dir_all(dir)?;
    let nanos = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let count = TEMP_FILE.fetch_add(1, Ordering::Relaxed);
    let temp = dir.join(format!(
        ".tmp-{}-{nanos}-{count}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let result = std::fs::write(&temp, bytes).and_then(|()| place(&temp));
    if result.is_err() {
        let _ = std::fs::remove_file(&temp);
    }
    result
}

/// The unit of the entry file `name` (`{build}-{unit}-{key}`).
fn entry_unit(name: &str) -> Option<&str> {
    let (_, rest) = name.split_once('-')?;
    let (unit, _) = rest.rsplit_once('-')?;
    Some(unit)
}

/// Marks the entry at `path` as used now, for eviction's order: best
/// effort, since a store that can't be written just means a miss next
/// time.
pub(crate) fn touch(path: &Path) {
    let Ok(file) = std::fs::OpenOptions::new().write(true).open(path) else {
        return;
    };
    let _ = file.set_modified(SystemTime::now());
}

/// `unit` as a file name holds it: the separator (`-`) and anything a name
/// shouldn't carry (a `/`, a space, a quote from a test's label) written
/// as `%XX`, so a unit is one file whatever it is called, and no unit's
/// prefix is another's. The escape is reversible; `+`, which a navigation
/// tag adds, stays as it is.
pub(crate) fn escaped(unit: &str) -> String {
    let mut out = String::with_capacity(unit.len());
    for b in unit.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'+') {
            out.push(char::from(b));
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

const HEADER: &str = "stitchwort check cache\nsalt ";

/// The salt in `dir`'s header, making the header if there isn't one. If it
/// can't be written, a new salt for this run only (its entries can't be
/// read by a later run, which is just a miss).
pub(crate) fn salt(dir: &Path) -> [u8; 16] {
    let header = dir.join("header");
    let read = || -> Option<[u8; 16]> {
        let text = std::fs::read_to_string(&header).ok()?;
        let hex = text.strip_prefix(HEADER)?.trim();
        let mut salt = [0u8; 16];
        if hex.len() != 32 {
            return None;
        }
        for (i, byte) in salt.iter_mut().enumerate() {
            *byte = u8::from_str_radix(hex.get(2 * i..2 * i + 2)?, 16).ok()?;
        }
        Some(salt)
    };
    if let Some(salt) = read() {
        return salt;
    }
    let fresh = random_salt();
    let text = format!("{HEADER}{}\n", hex(&fresh));
    // Another store may make the header at the same time (the editor's
    // checker and its start-up fill do, in a new folder). The first one to
    // make it wins, whoever reads it when: one replaced after it was read
    // would leave a store whose entries no other can read. A link fails where
    // there is a header, as a rename doesn't.
    let _ = write_and_place(dir, text.as_bytes(), |temp| {
        let linked = std::fs::hard_link(temp, &header);
        let _ = std::fs::remove_file(temp);
        linked
    });
    if let Some(salt) = read() {
        return salt;
    }
    // A header that can't be read, or no links on this file system.
    if write_atomically(dir, &header, text.as_bytes()).is_err() {
        return fresh;
    }
    read().unwrap_or(fresh)
}

/// 16 random bytes, from the standard library's randomly keyed hasher.
fn random_salt() -> [u8; 16] {
    use std::hash::BuildHasher;
    let nanos = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let mut salt = [0u8; 16];
    for (i, chunk) in salt.chunks_mut(8).enumerate() {
        let state = std::hash::RandomState::new();
        let word = state.hash_one((nanos, std::process::id(), i));
        chunk.copy_from_slice(&word.to_le_bytes());
    }
    salt
}

/// A check cache for the standard library made ahead of time and shipped
/// with a host that has no cache directory: the playground's `std.cache`,
/// written by `web/build.sh` with the same WebAssembly the page runs
/// (docs/proposals/playground-editor.md §5.2.4).
///
/// - **What it holds:** the compiler that made it, a salt, an entry per
///   library file (unit, key, entry, as a [`CheckCache`] stores them), and
///   the library files that don't check under the limits it was made with
///   (`left_out`), which a session like it should not load up front.
/// - **Validity:** an entry is looked up by its key, which covers the
///   modes and limits, and the file's text and its dependencies' keys, and
///   its stamp names the compiler build; so a session made differently
///   finds only misses, and the file is checked as without a cache. A
///   bundle from another compiler is not read at all
///   ([`LibraryBundle::decode`]), so its `left_out` isn't used either.
/// - **Any order:** its files replay with a hit each in any order that
///   loads a file's needs first (a program's files, then the rest), since
///   no entry holds a time function of another file's definition.
/// - **In parts:** so a host can fetch a program's files' entries before
///   the rest: the playground's `pkg/std.cache/` is the bundle's
///   [`index`](LibraryBundle::index) and a file per entry
///   ([`records`](LibraryBundle::records)), and the reader starts from
///   the index ([`from_index`](LibraryBundle::from_index)) and adds the
///   files as they arrive ([`add_records`](LibraryBundle::add_records)).
///   A store already reading the bundle sees them.
/// - **Trust:** its entries are admitted without the kernel's checks, as
///   a cache directory's are (check-cache.md, D1660). The salt that keeps a
///   directory from reading another's entries doesn't apply: the bundle
///   comes from the build that made the WebAssembly reading it. The same
///   holds for the file an installed binary reads beside its canonical
///   executable (`share/stitchwort/std.cache`, SW-2163, D3120); a file
///   beside a link to the binary is never read.
#[derive(Default)]
pub struct LibraryBundle {
    compiler: String,
    /// Behind a lock only for a bundle that arrives in parts
    /// ([`LibraryBundle::from_index`]); any other never changes.
    entries: std::sync::RwLock<Entries>,
    /// Paths under `std/` (`Float/Theory.sw`).
    pub left_out: std::collections::BTreeSet<String>,
    /// A hash of the content above, for a key that outlives the bundle's
    /// address: the language server's kept search session. For a bundle
    /// in parts it is the whole bundle's, from the first.
    id: Key,
    /// For a bundle that arrives in parts: every entry of the whole
    /// bundle, with its length. Empty otherwise.
    listed: std::collections::BTreeMap<(String, Key), usize>,
}

type Entries = std::collections::BTreeMap<(String, Key), Vec<u8>>;

/// A [`LibraryBundle`] without its entries, as JSON
/// ([`LibraryBundle::index`]): what a host fetching the entries one by one
/// reads first. A host may add fields of its own to it and to each entry
/// (the playground's build adds each entry's file and compressed size);
/// they are ignored here.
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "camelCase")]
struct BundleIndex {
    format: u32,
    compiler: String,
    /// [`LibraryBundle::id`], in hex.
    id: String,
    left_out: Vec<String>,
    entries: Vec<IndexEntry>,
}

#[derive(serde::Serialize, serde::Deserialize)]
struct IndexEntry {
    /// The library file, as a path under `std/` (`List/Sort.sw`): what a
    /// list of the files a program needs names.
    path: String,
    /// The entry's unit (`std.List.Sort+nav+ty`) and its key, in hex.
    unit: String,
    key: String,
    /// The entry's length in bytes.
    size: usize,
}

const INDEX_FORMAT: u32 = 1;

fn unhex(text: &str) -> Option<Key> {
    let mut key = [0; 32];
    if text.len() != 64 || !text.is_ascii() {
        return None;
    }
    for (i, byte) in key.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(key)
}

/// One cache entry as a record: the unit's length (u32, little-endian as
/// all the lengths are), the unit, the 32-byte key, the entry's length
/// (u32), the entry. Records are simply joined, so a file may hold one or
/// many. The playground serves the library's entries
/// (`pkg/std.cache/`) and each AoC day's (`pkg/projects/aoc.cache/`) this
/// way.
pub fn record(unit: &str, key: &Key, entry: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(unit.len() + entry.len() + 40);
    out.extend((unit.len() as u32).to_le_bytes());
    out.extend(unit.as_bytes());
    out.extend(key);
    out.extend((entry.len() as u32).to_le_bytes());
    out.extend(entry);
    out
}

/// The entries in `bytes`, [`record`]s joined: (unit, key, entry) each.
/// `None` if the bytes aren't whole records.
pub fn records(bytes: &[u8]) -> Option<Vec<(String, Key, Vec<u8>)>> {
    let mut r = bytes;
    let mut take = |n: usize| -> Option<&[u8]> {
        let (head, tail) = r.split_at_checked(n)?;
        r = tail;
        Some(head)
    };
    let mut out = Vec::new();
    loop {
        let Some(n) = take(4) else {
            // Nothing left, or a few stray bytes.
            return take(1).is_none().then_some(out);
        };
        let n = u32::from_le_bytes(n.try_into().ok()?) as usize;
        let unit = String::from_utf8(take(n)?.to_vec()).ok()?;
        let key: Key = take(32)?.try_into().ok()?;
        let n = u32::from_le_bytes(take(4)?.try_into().ok()?) as usize;
        out.push((unit, key, take(n)?.to_vec()));
    }
}

const BUNDLE_MAGIC: &[u8] = b"stitchwort library bundle 1\n";

/// The bundle's salt, the same for every bundle so that one build makes
/// the same bytes each time.
const BUNDLE_SALT: [u8; 16] = *b"playground std\0\0";

impl LibraryBundle {
    /// The compiler this build's entries are made by.
    fn this_compiler() -> String {
        format!("stitchwort-{}-{}", env!("CARGO_PKG_VERSION"), FINGERPRINT)
    }

    /// A hash of a bundle's content, independent of where it is in memory.
    fn content_id(
        compiler: &str,
        entries: &Entries,
        left_out: &std::collections::BTreeSet<String>,
    ) -> Key {
        let mut hasher = blake3::Hasher::new();
        // Each field with its length, so adjacent ones can't run together.
        let mut field = |bytes: &[u8]| {
            hasher.update(&(bytes.len() as u64).to_le_bytes());
            hasher.update(bytes);
        };
        field(compiler.as_bytes());
        for ((unit, key), entry) in entries {
            field(unit.as_bytes());
            field(key);
            field(entry);
        }
        for path in left_out {
            field(path.as_bytes());
        }
        *hasher.finalize().as_bytes()
    }

    /// The bundle's content hash: equal bundles have the same id, whatever
    /// their address, for a session key that outlives the bundle's address.
    pub fn id(&self) -> Key {
        self.id
    }

    /// The entries it holds: for a bundle in parts, those that have
    /// arrived.
    pub fn len(&self) -> usize {
        self.held().len()
    }

    fn held(&self) -> std::sync::RwLockReadGuard<'_, Entries> {
        self.entries.read().unwrap_or_else(|e| e.into_inner())
    }

    /// The entry of `unit` with `key`, if it holds one.
    fn entry(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        self.held().get(&(unit.to_string(), *key)).cloned()
    }

    fn whole(
        compiler: String,
        entries: Entries,
        left_out: std::collections::BTreeSet<String>,
    ) -> LibraryBundle {
        let id = Self::content_id(&compiler, &entries, &left_out);
        LibraryBundle {
            compiler,
            entries: entries.into(),
            left_out,
            id,
            listed: Default::default(),
        }
    }

    /// The bundle without its entries, as JSON, for a host that fetches
    /// the entries one by one ([`LibraryBundle::from_index`] reads it):
    /// `{"format": 1, "compiler", "id", "leftOut": [paths], "entries":
    /// [{"path", "unit", "key", "size"}]}`. `id` and `key` are in hex,
    /// `path` is the library file under `std/` (`List/Sort.sw`), `size`
    /// the entry's length. The entries are in the order of their units'
    /// names, which says nothing of the order to load them in: a session
    /// works that out from the library's text.
    pub fn index(&self) -> String {
        let entries = (self.held().iter())
            .map(|((unit, key), entry)| IndexEntry {
                path: stitchwort_elab::cache::library_unit_path(unit).unwrap_or_default(),
                unit: unit.clone(),
                key: hex(key),
                size: entry.len(),
            })
            .collect();
        let index = BundleIndex {
            format: INDEX_FORMAT,
            compiler: self.compiler.clone(),
            id: hex(&self.id),
            left_out: self.left_out.iter().cloned().collect(),
            entries,
        };
        serde_json::to_string(&index).expect("strings and numbers")
    }

    /// A bundle that arrives in parts, from the whole one's
    /// [`index`](LibraryBundle::index): it has the whole bundle's id and
    /// `left_out` and none of its entries, which
    /// [`add_records`](LibraryBundle::add_records) gives it, in any order
    /// and any number of calls. `None` if `json` isn't an index, or is
    /// another build's.
    ///
    /// Until it [`is_whole`](LibraryBundle::is_whole), a session reading
    /// it finds no entry for the files in [`lacking`](LibraryBundle::lacking)
    /// and would check them itself; a host that mustn't do that loads only
    /// files that aren't lacking. The entries are trusted as the whole
    /// bundle's are; the id is the index's and isn't checked against them.
    pub fn from_index(json: &str) -> Option<LibraryBundle> {
        let index: BundleIndex = serde_json::from_str(json).ok()?;
        if index.format != INDEX_FORMAT || index.compiler != Self::this_compiler() {
            return None;
        }
        let mut listed = std::collections::BTreeMap::new();
        for entry in index.entries {
            listed.insert((entry.unit, unhex(&entry.key)?), entry.size);
        }
        Some(LibraryBundle {
            compiler: index.compiler,
            entries: Default::default(),
            left_out: index.left_out.into_iter().collect(),
            id: unhex(&index.id)?,
            listed,
        })
    }

    /// Adds the entries in `bytes` ([`record`]s joined: one file of the
    /// playground's `pkg/std.cache/`, or several joined) to a bundle made
    /// by [`from_index`](LibraryBundle::from_index), and returns how many
    /// it didn't have yet. `None`, with nothing added, if the bytes aren't
    /// whole records or hold an entry the index doesn't list with that
    /// key and length (so always for a bundle not made from an index).
    pub fn add_records(&self, bytes: &[u8]) -> Option<usize> {
        let new = records(bytes)?;
        let listed = |(unit, key, entry): &(String, Key, Vec<u8>)| {
            self.listed.get(&(unit.clone(), *key)) == Some(&entry.len())
        };
        if !new.iter().all(listed) {
            return None;
        }
        let mut entries = self.entries.write().unwrap_or_else(|e| e.into_inner());
        let before = entries.len();
        entries.extend(
            new.into_iter()
                .map(|(unit, key, entry)| ((unit, key), entry)),
        );
        Some(entries.len() - before)
    }

    /// Whether every entry is here: always, unless it was made by
    /// [`from_index`](LibraryBundle::from_index) and entries are still to
    /// come.
    pub fn is_whole(&self) -> bool {
        self.held().len() >= self.listed.len()
    }

    /// The library files (paths under `std/`) whose entries are still to
    /// come, in the order of their names.
    pub fn lacking(&self) -> Vec<String> {
        let held = self.held();
        (self.listed.keys())
            .filter(|id| !held.contains_key(*id))
            .filter_map(|(unit, _)| stitchwort_elab::cache::library_unit_path(unit))
            .collect()
    }

    /// Each entry as a [`record`], with its unit and key, in the order of
    /// [`index`](LibraryBundle::index)'s entries.
    pub fn records(&self) -> Vec<(String, Key, Vec<u8>)> {
        (self.held().iter())
            .map(|((unit, key), entry)| (unit.clone(), *key, record(unit, key, entry)))
            .collect()
    }

    /// The entries of both. They are keyed by unit, which names the modes
    /// they were made in, so bundles of different modes don't collide.
    pub fn merged(a: &LibraryBundle, b: &LibraryBundle) -> LibraryBundle {
        let mut entries = a.held().clone();
        entries.extend(b.held().iter().map(|(k, v)| (k.clone(), v.clone())));
        let left_out: std::collections::BTreeSet<String> =
            a.left_out.union(&b.left_out).cloned().collect();
        Self::whole(a.compiler.clone(), entries, left_out)
    }

    pub fn is_empty(&self) -> bool {
        self.held().is_empty()
    }

    /// The bundle in `bytes`, or `None` if they aren't one or it was made by
    /// another build of the compiler.
    pub fn decode(bytes: &[u8]) -> Option<LibraryBundle> {
        let mut r = bytes.strip_prefix(BUNDLE_MAGIC)?;
        let mut take = |n: usize| -> Option<&[u8]> {
            let (head, tail) = r.split_at_checked(n)?;
            r = tail;
            Some(head)
        };
        let mut chunk = || -> Option<Vec<u8>> {
            let n = u64::from_le_bytes(take(8)?.try_into().ok()?);
            Some(take(usize::try_from(n).ok()?)?.to_vec())
        };
        let compiler = String::from_utf8(chunk()?).ok()?;
        if compiler != Self::this_compiler() {
            return None;
        }
        let count = u64::from_le_bytes(chunk()?.try_into().ok()?);
        let mut entries = std::collections::BTreeMap::new();
        for _ in 0..count {
            let unit = String::from_utf8(chunk()?).ok()?;
            let key: Key = chunk()?.try_into().ok()?;
            entries.insert((unit, key), chunk()?);
        }
        let left = String::from_utf8(chunk()?).ok()?;
        let left_out: std::collections::BTreeSet<String> =
            left.lines().map(str::to_string).collect();
        Some(Self::whole(compiler, entries, left_out))
    }

    /// The length of the magic that starts an encoded bundle, for tests that
    /// edit its bytes.
    #[doc(hidden)]
    pub const MAGIC_LEN: usize = BUNDLE_MAGIC.len();

    /// Where an installed binary keeps its bundle, relative to the folder
    /// the binary is in: beside the installed `std/` (`std_dir`).
    const INSTALLED: &'static str = "../share/stitchwort/std.cache";

    /// The bundle installed beside the executable `exe`
    /// (`../share/stitchwort/std.cache`), if there is one and this build made
    /// it ([`LibraryBundle::decode`]); else `None`, as for a build from a
    /// checkout.
    pub fn installed_beside(exe: &Path) -> Option<LibraryBundle> {
        let file = exe.parent()?.join(Self::INSTALLED);
        Self::decode(&std::fs::read(file).ok()?)
    }

    /// [`LibraryBundle::installed_beside`] for the executable `exe` once
    /// links are resolved: a file beside a link isn't read.
    pub fn installed_for(exe: &Path) -> Option<LibraryBundle> {
        Self::installed_beside(&std::fs::canonicalize(exe).ok()?)
    }

    /// [`LibraryBundle::installed_beside`] for this process's executable,
    /// read the first time it is asked for.
    pub fn installed() -> Option<std::sync::Arc<LibraryBundle>> {
        static INSTALLED: std::sync::OnceLock<Option<std::sync::Arc<LibraryBundle>>> =
            std::sync::OnceLock::new();
        INSTALLED
            .get_or_init(|| {
                // `installed_for` resolves links, as `std_dir` does.
                let exe = std::env::current_exe().ok()?;
                Self::installed_for(&exe).map(std::sync::Arc::new)
            })
            .clone()
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = BUNDLE_MAGIC.to_vec();
        let mut chunk = |bytes: &[u8]| {
            out.extend((bytes.len() as u64).to_le_bytes());
            out.extend(bytes);
        };
        chunk(self.compiler.as_bytes());
        let entries = self.held();
        chunk(&(entries.len() as u64).to_le_bytes());
        for ((unit, key), entry) in entries.iter() {
            chunk(unit.as_bytes());
            chunk(key);
            chunk(entry);
        }
        let left: Vec<&str> = self.left_out.iter().map(String::as_str).collect();
        chunk(left.join("\n").as_bytes());
        out
    }
}

/// The library checked as the CLI checks it (`Session::for_stack(stack)`,
/// no navigation: what `check`, `run`, `test` and `search` key their entries
/// by), as a [`LibraryBundle`] to install beside the binary
/// ([`LibraryBundle::installed`], SW-2163). Fails unless every library file
/// checks and a second session reads every entry back from the bundle, as a
/// session with the installed bundle would: a key that didn't match would
/// make a shipped bundle save nothing. The `String` says what it holds.
pub fn cli_library_bundle(stack: usize) -> Result<(std::sync::Arc<LibraryBundle>, String), String> {
    library_bundle_with(|| crate::driver::Session::for_stack(stack))
}

/// [`cli_library_bundle`] for the language server's sessions
/// (`Session::editor_for_stack`: navigation and expression types, whose
/// entries are keyed `+nav+ty`), which a server run from the installed
/// binary reads the library's entries from (SW-4960).
pub fn editor_library_bundle(
    stack: usize,
) -> Result<(std::sync::Arc<LibraryBundle>, String), String> {
    library_bundle_with(|| crate::driver::Session::editor_for_stack(stack))
}

/// The bundle an installed binary ships: the CLI's entries and the
/// editor's, whose unit names differ by their modes (`std.List+nav+ty`), so
/// that one file serves both. Each is checked as in [`cli_library_bundle`].
pub fn installed_library_bundle(
    stack: usize,
) -> Result<(std::sync::Arc<LibraryBundle>, String), String> {
    let (cli, cli_summary) = cli_library_bundle(stack)?;
    let (editor, editor_summary) = editor_library_bundle(stack)?;
    let merged = LibraryBundle::merged(&cli, &editor);
    let summary = format!(
        "{} entries: CLI {} ({cli_summary}), editor {} ({editor_summary})",
        merged.len(),
        cli.len(),
        editor.len()
    );
    Ok((std::sync::Arc::new(merged), summary))
}

/// Checks the library in a session made by `make`, records its entries, and
/// loads it again from them (see [`cli_library_bundle`]).
fn library_bundle_with(
    make: impl Fn() -> crate::driver::Session,
) -> Result<(std::sync::Arc<LibraryBundle>, String), String> {
    let mut session = make();
    let recorder = std::rc::Rc::new(BundleRecorder::default());
    session.elab.set_check_cache(recorder.clone());
    session.elab.load_all_libraries().map_err(|ds| {
        format!(
            "the library doesn't check: {}",
            ds.first().map_or(String::new(), |d| d.message.clone())
        )
    })?;
    let made = session.elab.check_cache_stats();
    drop(session);
    let bundle = std::sync::Arc::new(recorder.finish(Default::default()));
    let mut again = make();
    again
        .elab
        .set_check_cache(std::rc::Rc::new(BundleStore(bundle.clone())));
    let loaded = again.elab.load_all_libraries();
    let replayed = again.elab.check_cache_stats();
    let summary = format!(
        "{} library files' entries; {} not cacheable",
        bundle.len(),
        made.uncacheable
    );
    if loaded.is_err() || replayed.hits != bundle.len() || replayed.misses != made.uncacheable {
        return Err(format!(
            "the library doesn't load from its bundle: {} hits and {} misses ({summary})",
            replayed.hits, replayed.misses
        ));
    }
    Ok((bundle, summary))
}

/// A [`LibraryBundle`] as a session's check cache: read only, since what
/// a session checks itself may differ from what the bundle was made with.
pub struct BundleStore(pub std::sync::Arc<LibraryBundle>);

impl Store for BundleStore {
    fn compiler(&self) -> &str {
        &self.0.compiler
    }

    fn salt(&self, _unit: &str) -> [u8; 16] {
        BUNDLE_SALT
    }

    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        self.0.entry(unit, key)
    }

    fn write(&self, _: &str, _: &Key, _: &[u8]) {}

    fn keeps(&self, _: &str) -> bool {
        false
    }
}

/// What a [`LayeredStore`] did with a namespace's entry, for tests that check
/// which namespaces a re-check replays: a namespace that is replayed is read
/// and not written; one that is elaborated is written, whether or not the
/// read found an entry (an entry whose dependencies changed is found, then
/// refused by the elaborator).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreEvent {
    Found,
    Missing,
    Wrote,
}

pub type StoreLog = std::sync::Arc<std::sync::Mutex<Vec<(String, StoreEvent)>>>;

/// The playground's check cache for a project: the library's [`LibraryBundle`]
/// underneath, read only, and a writable layer in memory above it for the
/// project's namespaces. Without the layer every edit re-elaborates every
/// namespace after the edited one (the session rewinds to the edit), because
/// nothing the check wrote could be read back (SW-2919).
///
/// - **Only `ns.` and `eqs.` units are written.** Library entries come from
///   the bundle, which was made by a session with the same limits; one a
///   session wrote itself would only duplicate it or, for a file the bundle
///   `left_out`, hold what the session chose not to load. The put-off
///   equations (`eqs.`, SW-4954) are in no bundle: seconds to make, a few
///   MB for the whole library, and a search session is rewound after each
///   search, which forgets them, so the store is what spares the next
///   search making them again (SW-4976).
/// - **No disk gate.** A native server writes only while every file matches
///   disk, so unsaved text doesn't fill the cache directory. Nothing here
///   outlives the tab, and an entry for unsaved text is found again by its
///   key (the text is in it), so undoing an edit hits.
/// - **Soundness is the keys'.** An entry is found only by a key covering the
///   namespace's text, the configuration and the namespace set, and its
///   header lists its dependencies' hashes, so editing a dependency misses
///   its dependents (an `Early` miss) instead of replaying them stale.
/// - **Bounded.** A write replaces the unit's older entries but the newest
///   two, so an undo still hits, and the total is capped, dropping the
///   oldest first. Stores sharing a [`LayerBudget`] are capped together, so
///   the server can keep one per project without multiplying the cap.
pub struct LayeredStore {
    bundle: std::sync::Arc<LibraryBundle>,
    local: std::cell::RefCell<Layer>,
    log: Option<StoreLog>,
    budget: LayerBudget,
    sink: Option<(String, EntrySink)>,
    /// Keeps `eqs.` units alone: for a search session, whose namespaces a
    /// suggestion's check would otherwise churn.
    equations_only: bool,
}

/// Told each namespace entry a [`LayeredStore`] writes (its project's
/// folder, unit, key, entry):
/// the playground's page keeps them, so that a new worker can start from
/// what the last one had checked (SW-4871).
#[derive(Clone)]
pub struct EntrySink(pub std::sync::Arc<SinkFn>);

type SinkFn = dyn Fn(&str, &str, &Key, &[u8]) + Send + Sync;

impl std::fmt::Debug for EntrySink {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("EntrySink")
    }
}

#[derive(Default)]
struct Layer {
    /// Each entry with the order it was written in.
    entries: std::collections::BTreeMap<(String, Key), (u64, Vec<u8>)>,
    written: u64,
    bytes: usize,
}

/// Entries kept per unit: the current text and the one before it.
const ENTRIES_PER_UNIT: usize = 2;

/// The size limit of a [`LayeredStore`], or of the stores sharing one
/// [`LayerBudget`]. A whole AoC project is est. 45-60 MB; wasm memory never
/// shrinks, so this bounds what a long session can pile up.
pub const LAYER_CAP_BYTES: usize = 192 * 1024 * 1024;

/// The bytes of the namespace entries that a group of [`LayeredStore`]s may
/// hold together: the playground keeps one store per project (SW-3072), and
/// shares this budget between them so that keeping several projects' entries
/// doesn't multiply the cap.
///
/// A store that writes while the budget is full drops its own oldest entries
/// (never another store's), down to the newest one, which it keeps; so the
/// total can exceed the cap by at most that one entry per store.
#[derive(Clone, Default)]
pub struct LayerBudget(std::rc::Rc<std::cell::Cell<usize>>);

impl LayerBudget {
    /// The bytes the stores sharing it hold.
    pub fn used(&self) -> usize {
        self.0.get()
    }

    fn add(&self, bytes: usize) {
        self.0.set(self.0.get() + bytes);
    }

    fn remove(&self, bytes: usize) {
        self.0.set(self.0.get().saturating_sub(bytes));
    }
}

impl Layer {
    /// Removes `id`, returning the bytes it held.
    fn remove(&mut self, id: &(String, Key)) -> usize {
        self.entries.remove(id).map_or(0, |(_, entry)| {
            self.bytes -= entry.len();
            entry.len()
        })
    }

    fn oldest<'a>(
        of: impl Iterator<Item = (&'a (String, Key), &'a (u64, Vec<u8>))>,
    ) -> Option<(String, Key)> {
        of.min_by_key(|(_, (order, _))| *order)
            .map(|(id, _)| id.clone())
    }
}

impl LayeredStore {
    pub fn new(bundle: std::sync::Arc<LibraryBundle>) -> Self {
        Self::with_budget(bundle, LayerBudget::default())
    }

    /// A store whose entries count against `budget`, shared with the other
    /// stores of the same budget.
    pub fn with_budget(bundle: std::sync::Arc<LibraryBundle>, budget: LayerBudget) -> Self {
        LayeredStore {
            bundle,
            local: Default::default(),
            log: None,
            budget,
            sink: None,
            equations_only: false,
        }
    }

    /// A store that keeps only the library's put-off equations (`eqs.`
    /// units): what a proof search's session needs kept between searches
    /// (SW-4976).
    pub fn for_equations(bundle: std::sync::Arc<LibraryBundle>) -> Self {
        let mut store = Self::new(bundle);
        store.equations_only = true;
        store
    }

    /// Tells `sink` of every namespace entry written from now on, as the
    /// entries of the project in `root`.
    pub fn with_sink(mut self, root: &str, sink: EntrySink) -> Self {
        self.sink = Some((root.to_string(), sink));
        self
    }

    /// Adds an entry an earlier store of this build wrote (the sink was
    /// told it), as if it had been written here. Sound for the same
    /// reason a written entry is: it is found only by its key, which
    /// covers the namespace's text, configuration and namespace set, and
    /// replayed only if its header's dependencies are still what they were.
    pub fn restore(&self, unit: &str, key: &Key, entry: &[u8]) {
        if unit.starts_with("ns.") {
            self.insert(unit, key, entry);
        }
    }

    /// Records every namespace lookup in `log`.
    pub fn logging(mut self, log: StoreLog) -> Self {
        self.log = Some(log);
        self
    }

    fn note(&self, unit: &str, event: StoreEvent) {
        if let (Some(log), true) = (&self.log, unit.starts_with("ns.")) {
            log.lock().unwrap().push((unit.to_string(), event));
        }
    }

    /// Drops every entry, giving their bytes back to the budget: for a
    /// server that keeps several projects' stores and makes room for a
    /// newly loaded one.
    pub fn clear(&self) {
        let mut layer = self.local.borrow_mut();
        let bytes = std::mem::take(&mut layer.bytes);
        layer.entries.clear();
        self.budget.remove(bytes);
    }

    /// How many namespace entries it holds.
    pub fn namespace_entries(&self) -> usize {
        self.local.borrow().entries.len()
    }

    /// The bytes of the namespace entries it holds.
    pub fn namespace_bytes(&self) -> usize {
        self.local.borrow().bytes
    }
}

impl Drop for LayeredStore {
    fn drop(&mut self) {
        self.budget.remove(self.local.borrow().bytes);
    }
}

impl Store for LayeredStore {
    fn compiler(&self) -> &str {
        &self.bundle.compiler
    }

    fn salt(&self, _unit: &str) -> [u8; 16] {
        BUNDLE_SALT
    }

    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        let found = self.peek(unit, key);
        if found.is_none() {
            self.note(unit, StoreEvent::Missing);
        }
        found
    }

    fn peek(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        let found = self
            .local
            .borrow()
            .entries
            .get(&(unit.to_string(), *key))
            .map(|(_, entry)| entry.clone())
            .or_else(|| self.bundle.entry(unit, key));
        if found.is_some() {
            self.note(unit, StoreEvent::Found);
        }
        found
    }

    fn keeps(&self, unit: &str) -> bool {
        unit.starts_with("eqs.") || (!self.equations_only && unit.starts_with("ns."))
    }

    fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        if !self.keeps(unit) {
            return;
        }
        self.note(unit, StoreEvent::Wrote);
        // The sink is for the project's namespaces: a new worker's check
        // starts from them; the equations are made by searches.
        if let (Some((root, sink)), true) = (&self.sink, unit.starts_with("ns.")) {
            (sink.0)(root, unit, key, entry);
        }
        self.insert(unit, key, entry);
    }
}

impl LayeredStore {
    fn insert(&self, unit: &str, key: &Key, entry: &[u8]) {
        let mut layer = self.local.borrow_mut();
        let id = (unit.to_string(), *key);
        self.budget.remove(layer.remove(&id));
        layer.written += 1;
        let order = layer.written;
        layer.bytes += entry.len();
        self.budget.add(entry.len());
        layer.entries.insert(id, (order, entry.to_vec()));
        let range = (unit.to_string(), [0; 32])..=(unit.to_string(), [255; 32]);
        while layer.entries.range(range.clone()).count() > ENTRIES_PER_UNIT {
            let oldest = Layer::oldest(layer.entries.range(range.clone()));
            self.budget
                .remove(layer.remove(&oldest.expect("more than none")));
        }
        while self.budget.used() > LAYER_CAP_BYTES && layer.entries.len() > 1 {
            let oldest = Layer::oldest(layer.entries.iter());
            self.budget
                .remove(layer.remove(&oldest.expect("more than none")));
        }
    }
}

/// A check cache that keeps the library files' entries written to it, to
/// make a [`LibraryBundle`] of them.
pub struct BundleRecorder {
    compiler: String,
    entries: std::cell::RefCell<std::collections::BTreeMap<(String, Key), Vec<u8>>>,
    /// Read from, where nothing was written since.
    under: Option<std::sync::Arc<LibraryBundle>>,
}

impl Default for BundleRecorder {
    fn default() -> Self {
        BundleRecorder {
            compiler: LibraryBundle::this_compiler(),
            entries: Default::default(),
            under: None,
        }
    }
}

impl BundleRecorder {
    /// A recorder that starts with `bundle`'s entries, which its session
    /// reads: an entry written replaces the one `bundle` had.
    pub fn over(bundle: std::sync::Arc<LibraryBundle>) -> Self {
        let entries = bundle.held().clone();
        BundleRecorder {
            entries: std::cell::RefCell::new(entries),
            under: Some(bundle),
            ..Default::default()
        }
    }

    /// The entries written so far, and `left_out`.
    pub fn finish(&self, left_out: std::collections::BTreeSet<String>) -> LibraryBundle {
        LibraryBundle::whole(self.compiler.clone(), self.entries.take(), left_out)
    }
}

impl Store for BundleRecorder {
    fn compiler(&self) -> &str {
        &self.compiler
    }

    fn salt(&self, _unit: &str) -> [u8; 16] {
        BUNDLE_SALT
    }

    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        // As the bundle had it, not as rewritten since: a file is read
        // once, before it is written.
        let under = self.under.as_ref()?;
        under.entry(unit, key)
    }

    fn keeps(&self, unit: &str) -> bool {
        unit.starts_with("std.")
    }

    fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        if self.keeps(unit) {
            (self.entries.borrow_mut()).insert((unit.to_string(), *key), entry.to_vec());
        }
    }
}

impl std::fmt::Debug for LibraryBundle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LibraryBundle")
            .field("compiler", &self.compiler)
            .field("entries", &self.len())
            .field("left_out", &self.left_out)
            .finish()
    }
}

/// A check cache that keeps only the library's entries (unit names `std.…`,
/// and its files' equations, `eqs.std.…`), not those of project
/// namespaces: `--no-project-cache`.
pub struct LibraryOnly(pub CheckCache);

impl Store for LibraryOnly {
    fn compiler(&self) -> &str {
        self.0.compiler()
    }
    fn kernel(&self) -> &str {
        self.0.kernel()
    }
    fn salt(&self, unit: &str) -> [u8; 16] {
        self.0.salt(unit)
    }
    fn keeps(&self, unit: &str) -> bool {
        unit.starts_with("std.") || unit.starts_with("eqs.std.")
    }
    fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        self.keeps(unit).then(|| self.0.read(unit, key))?
    }
    fn peek(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        self.keeps(unit).then(|| self.0.peek(unit, key))?
    }
    fn read_others(&self, unit: &str, key: &Key) -> Vec<Vec<u8>> {
        if self.keeps(unit) {
            self.0.read_others(unit, key)
        } else {
            Vec::new()
        }
    }
    fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        if self.keeps(unit) {
            self.0.write(unit, key, entry);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Stores opened at the same time in a new folder agree on its salt, so
    /// that each reads the others' entries (SW-8879).
    #[test]
    fn stores_opened_at_once_in_a_new_folder_share_its_salt() {
        let dir = std::env::temp_dir().join(format!("stitchwort-salt-{}", std::process::id()));
        for _ in 0..200 {
            let _ = std::fs::remove_dir_all(&dir);
            let together = std::sync::Barrier::new(4);
            let salts: Vec<_> = std::thread::scope(|s| {
                let open = || {
                    together.wait();
                    CheckCache::at(&dir).salt("std.List.Sort")
                };
                let threads: Vec<_> = (0..4).map(|_| s.spawn(open)).collect();
                threads.into_iter().map(|t| t.join().unwrap()).collect()
            });
            let kept = CheckCache::at(&dir).salt("std.List.Sort");
            assert!(salts.iter().all(|s| *s == kept), "{salts:?}, then {kept:?}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_library_bundle_reads_back_and_only_in_its_own_build() {
        let recorder = BundleRecorder::default();
        recorder.write("std.List.Sort+nav+ty", &[1; 32], b"entry");
        // Only library files' entries are kept.
        recorder.write("ns.Aoc.Common+nav+ty", &[2; 32], b"namespace");
        let bundle = recorder.finish(["Float/Theory.sw".to_string()].into());
        let bytes = bundle.encode();
        let read = LibraryBundle::decode(&bytes).expect("this build's bundle");
        assert_eq!(read.len(), 1);
        assert_eq!(read.left_out, bundle.left_out);
        // The id is the content's, not the address's: it survives a round
        // trip, and other content has another.
        assert_eq!(read.id(), bundle.id());
        let different = BundleRecorder::default();
        different.write("std.List.Sort+nav+ty", &[4; 32], b"other entry");
        assert_ne!(different.finish(Default::default()).id(), bundle.id());
        let store = BundleStore(std::sync::Arc::new(read));
        assert_eq!(
            store.read("std.List.Sort+nav+ty", &[1; 32]).as_deref(),
            Some(&b"entry"[..])
        );
        assert_eq!(store.read("std.List.Sort+nav+ty", &[3; 32]), None);
        assert_eq!(store.salt("std.List.Sort"), recorder.salt("std.List.Sort"));
        assert_eq!(store.compiler(), recorder.compiler());

        // Another build's bundle isn't read at all, and nor are bytes cut
        // short.
        let mut other = bytes.clone();
        let at = BUNDLE_MAGIC.len() + 8;
        other[at] ^= 1;
        assert!(LibraryBundle::decode(&other).is_none());
        assert!(LibraryBundle::decode(&bytes[..bytes.len() - 1]).is_none());
    }

    #[test]
    fn a_library_bundle_in_parts_takes_its_listed_entries_in_any_order() {
        let recorder = BundleRecorder::default();
        recorder.write("std.List.Sort+nav+ty", &[1; 32], b"sort");
        recorder.write("std.Map.Map+nav+ty", &[2; 32], b"the map");
        recorder.write("std.Nat.Arith+nav+ty", &[3; 32], b"");
        let whole = recorder.finish(["Float/Theory.sw".to_string()].into());
        assert!(whole.is_whole() && whole.lacking().is_empty());
        let index = whole.index();
        let parts = whole.records();
        let units: Vec<&str> = parts.iter().map(|(unit, ..)| unit.as_str()).collect();
        assert_eq!(
            units,
            [
                "std.List.Sort+nav+ty",
                "std.Map.Map+nav+ty",
                "std.Nat.Arith+nav+ty"
            ]
        );

        // From the index: the whole bundle's id, and nothing to read yet.
        let bundle = std::sync::Arc::new(LibraryBundle::from_index(&index).expect("an index"));
        assert_eq!(bundle.id(), whole.id());
        assert_eq!(bundle.left_out, whole.left_out);
        assert_eq!((bundle.len(), bundle.is_whole()), (0, false));
        assert_eq!(
            bundle.lacking(),
            ["List/Sort.sw", "Map/Map.sw", "Nat/Arith.sw"]
        );
        let store = BundleStore(bundle.clone());
        assert_eq!(store.read("std.Map.Map+nav+ty", &[2; 32]), None);

        // One file's record; a store made before it arrived reads it.
        assert_eq!(bundle.add_records(&parts[1].2), Some(1));
        assert_eq!(
            store.read("std.Map.Map+nav+ty", &[2; 32]).as_deref(),
            Some(&b"the map"[..])
        );
        assert_eq!(bundle.lacking(), ["List/Sort.sw", "Nat/Arith.sw"]);
        // The rest joined in one file, with one it has already.
        let rest = [&parts[2].2[..], &parts[1].2[..], &parts[0].2[..]].concat();
        assert_eq!(bundle.add_records(&rest), Some(2));
        assert!(bundle.is_whole() && bundle.lacking().is_empty());
        assert_eq!(bundle.encode(), whole.encode());

        // Nothing is added from bytes cut short, or holding an entry the
        // index doesn't list: another key, another length, another unit.
        let fresh = || LibraryBundle::from_index(&index).unwrap();
        let cut = &rest[..rest.len() - 1];
        let other_key = record("std.List.Sort+nav+ty", &[9; 32], b"sort");
        let other_length = record("std.List.Sort+nav+ty", &[1; 32], b"sorted");
        let other_unit = record("ns.Aoc.Common+nav+ty", &[1; 32], b"sort");
        for bad in [cut, &other_key, &other_length, &other_unit] {
            let bundle = fresh();
            let both = [&parts[0].2[..], bad].concat();
            assert_eq!(bundle.add_records(&both), None);
            assert_eq!(bundle.len(), 0);
        }
        // A whole bundle lists nothing, so takes nothing.
        assert_eq!(whole.add_records(&parts[0].2), None);

        // The index may carry a host's own fields; another build's, or
        // another format's, isn't read.
        let mut json: serde_json::Value = serde_json::from_str(&index).unwrap();
        json["entries"][0]["file"] = "List.Sort.gz".into();
        json["bytes"] = 12.into();
        assert!(LibraryBundle::from_index(&json.to_string()).is_some());
        let mut other = json.clone();
        other["compiler"] = "stitchwort-0-other".into();
        assert!(LibraryBundle::from_index(&other.to_string()).is_none());
        json["format"] = 2.into();
        assert!(LibraryBundle::from_index(&json.to_string()).is_none());
        assert!(LibraryBundle::from_index("{}").is_none());
    }

    /// A list literal of more items than the stack has room for is built in
    /// chunks (`LITERAL_BYTES` in `crates/elab/src/check.rs`: 2,400 bytes of
    /// the limit an item, 655 items at 2 MiB). The library has none near
    /// that, which is why the test std cache may hold one session's entries
    /// for another's stack (`Session::fill_test_std_cache_ahead`). A comma
    /// right inside a literal's brackets counts here, in a comment too, and
    /// one inside an item's own brackets doesn't.
    #[test]
    fn no_list_literal_of_the_library_depends_on_the_stack() {
        const MOST: usize = 500;
        let core = ("the core", stitchwort_elab::prelude());
        for (path, text) in std::iter::once(&core).chain(stitchwort_elab::library_files()) {
            // The brackets open, each with the commas right inside it.
            let mut open: Vec<(char, usize)> = Vec::new();
            for c in text.chars() {
                match c {
                    '[' => open.push((']', 0)),
                    '(' => open.push((')', 0)),
                    ',' => open.last_mut().into_iter().for_each(|(_, n)| *n += 1),
                    // One that closes nothing is of a text or a comment.
                    ')' | ']' if open.last().is_some_and(|(close, _)| *close == c) => {
                        let commas = open.pop().map_or(0, |(_, n)| n);
                        let items = if c == ']' { commas + 1 } else { 0 };
                        assert!(
                            items <= MOST,
                            "{path} has a list literal of {items} items: over 655 it is another \
                             term at 2 MiB of stack than at 64 MiB, and \
                             `Session::fill_test_std_cache_ahead` must not share its entry"
                        );
                    }
                    _ => {}
                }
            }
        }
    }

    /// The tests' folders of the library: every kind of entry that a search
    /// reads of it, and nothing of a program's. A folder with entries sealed
    /// under another salt is started again, or none of the shared ones would
    /// be read.
    #[test]
    fn shared_library_entries_are_read_and_nothing_else_is_shared() {
        let dir =
            std::env::temp_dir().join(format!("stitchwort-share-library-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let (from, to) = (dir.join("from"), dir.join("to"));
        let store = CheckCache::at(&from);
        let library = ["std.List.Sort", "eqs.std.List.Sort", "tix.std.List.Sort"];
        for unit in library.iter().chain(&["ns.Shop", "pr.Shop.fine"]) {
            store.write(unit, &[1; 32], b"entry");
        }
        CheckCache::at(&to).write("std.Map.Map", &[1; 32], b"sealed otherwise");
        for _ in 0..2 {
            share_library_entries(&from, &to).unwrap();
            let shared = CheckCache::at(&to);
            assert_eq!(shared.salt("std.List.Sort"), store.salt("std.List.Sort"));
            for unit in library {
                assert_eq!(
                    shared.read(unit, &[1; 32]).as_deref(),
                    Some(&b"entry"[..]),
                    "{unit}"
                );
            }
            for unit in ["ns.Shop", "pr.Shop.fine", "std.Map.Map"] {
                assert_eq!(shared.read(unit, &[1; 32]), None, "{unit}");
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_library_only_cache_keeps_library_entries_and_no_namespace_entries() {
        let dir =
            std::env::temp_dir().join(format!("stitchwort-library-only-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let store = LibraryOnly(CheckCache::at(&dir));
        store.write("std.List.Sort+nav+ty", &[1; 32], b"entry");
        store.write("ns.Aoc.Common+nav+ty", &[2; 32], b"namespace");
        assert_eq!(
            store.read("std.List.Sort+nav+ty", &[1; 32]).as_deref(),
            Some(&b"entry"[..])
        );
        assert_eq!(store.read("ns.Aoc.Common+nav+ty", &[2; 32]), None);
        // Not even written, so a plain cache on the same folder finds none.
        assert_eq!(
            CheckCache::at(&dir).read("ns.Aoc.Common+nav+ty", &[2; 32]),
            None
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A read that finds no entry for a library file tells the host, once
    /// for the process, with the cache directory; a hit, and a miss of
    /// anything else, tell nothing.
    #[test]
    fn the_first_library_miss_is_told_once() {
        static TOLD: std::sync::Mutex<Vec<PathBuf>> = std::sync::Mutex::new(Vec::new());
        on_library_misses(Duration::ZERO, |dir| {
            TOLD.lock().unwrap().push(dir.to_path_buf())
        });
        let dir = std::env::temp_dir().join(format!(
            "stitchwort-check-cache-first-miss-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = CheckCache::at(&dir).without_installed();
        let key = [3u8; 32];
        cache.write("std.List.Sort", &key, b"entry");
        assert!(cache.read("std.List.Sort", &key).is_some());
        assert!(cache.read("ns.Demo", &key).is_none());
        assert!(TOLD.lock().unwrap().is_empty());
        assert!(cache.read("std.List.Append", &key).is_none());
        assert!(cache.read("std.Nat.Arith", &key).is_none());
        assert_eq!(*TOLD.lock().unwrap(), vec![dir.clone()]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// With a wait asked for, a miss is told of only once that long has gone
    /// by since the first, and then no more.
    #[test]
    fn a_library_miss_is_told_after_the_wait_and_once() {
        let mut misses = LibraryMisses {
            tell: |_| (),
            after: Duration::from_secs(3),
            since: None,
            told: false,
        };
        let start = std::time::Instant::now();
        let at = |seconds| start + Duration::from_secs(seconds);
        let told: Vec<bool> = [0, 1, 2, 4, 5, 60].map(|s| misses.miss(at(s))).into();
        assert_eq!(told, [false, false, false, true, false, false]);
    }

    /// Claims whose waiting workers look every few milliseconds whether the
    /// other is still there, and a maker of the workers' stores.
    fn claims() -> (
        std::sync::Arc<Claims>,
        impl Fn(usize) -> ClaimStore + Send + Sync + Clone,
    ) {
        let claims = std::sync::Arc::new(Claims::new(Duration::from_millis(10)));
        let (memory, table) = (MemoryStore::default(), claims.clone());
        let store = move |worker| {
            let store = ClaimStore::new(std::rc::Rc::new(memory.clone()), table.clone(), worker);
            store.begin_job();
            store
        };
        (claims, store)
    }

    /// A worker waits for a library file as long as another takes to check it
    /// (SW-9025: it checked the file too after a minute).
    #[test]
    fn a_library_file_that_takes_long_is_waited_for() {
        let (claims, store) = claims();
        let (unit, key) = ("std.Long", [7u8; 32]);
        let owner = store(0);
        assert_eq!(owner.read(unit, &key), None);
        let waited = std::thread::scope(|threads| {
            let waiter = threads.spawn(|| store(1).read(unit, &key));
            std::thread::sleep(Duration::from_millis(300));
            owner.write(unit, &key, b"entry");
            waiter.join().unwrap()
        });
        assert_eq!(waited.as_deref(), Some(&b"entry"[..]));
        assert_eq!(claims.gave_up(), 0);
    }

    /// A worker whose thread has ended with a claim is waited for no longer,
    /// by one that waits for it nor by one that waits for that one, though it
    /// never let go of the claim.
    #[test]
    fn a_library_file_whose_worker_has_gone_is_taken_over() {
        let (claims, store) = claims();
        let key = [7u8; 32];
        std::thread::scope(|threads| {
            let gone = threads.spawn(|| {
                let store = store(0);
                assert_eq!(store.read("std.Left", &key), None);
                std::mem::forget(store);
            });
            gone.join().unwrap();
        });
        let next = store(1);
        assert_eq!(next.read("std.Left", &key), None);
        assert_eq!(claims.gave_up(), 1);
        next.write("std.Left", &key, b"entry");
        assert!(store(2).read("std.Left", &key).is_some());
    }

    /// Two workers that wait for each other, which the library's files can't
    /// bring about, don't wait for ever.
    #[test]
    fn library_files_that_wait_for_each_other_are_checked() {
        let (claims, store) = claims();
        let key = [7u8; 32];
        let first = store(0);
        assert_eq!(first.read("std.One", &key), None);
        std::thread::scope(|threads| {
            let (claimed, is_claimed) = std::sync::mpsc::channel();
            let store = store.clone();
            let second = threads.spawn(move || {
                let second = store(1);
                assert_eq!(second.read("std.Two", &key), None);
                claimed.send(()).unwrap();
                let one = second.read("std.One", &key);
                second.write("std.Two", &key, b"two");
                one
            });
            is_claimed.recv().unwrap();
            let two = first.read("std.Two", &key);
            first.write("std.One", &key, b"one");
            let one = second.join().unwrap();
            assert!(two.is_none() || one.is_none());
        });
        assert_eq!(claims.gave_up(), 1);
    }

    /// A folder holding many old builds is trimmed to the two newest other
    /// builds (and the unit's newest entry, which is among them), and the
    /// carry-over listing still finds the newest build's entries.
    #[test]
    fn a_sweep_keeps_only_the_newest_other_builds() {
        let nanos = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "stitchwort-check-cache-builds-{}-{nanos}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let units = ["ns.A", "ns.B", "ns.C"];
        let key = [7u8; 32];
        let now = SystemTime::now();
        // Builds 1 to 5, oldest first, 10 to 6 hours old.
        for build in 1..=5u64 {
            let cache = CheckCache::as_build(&dir, &format!("build{build}"), "kernel");
            for unit in units {
                cache.write(unit, &key, format!("{build}").as_bytes());
            }
            let age = Duration::from_secs((11 - build) * 60 * 60);
            for entry in std::fs::read_dir(dir.join("check")).unwrap().flatten() {
                if entry
                    .file_name()
                    .to_string_lossy()
                    .starts_with(&format!("build{build}-"))
                {
                    let file = std::fs::OpenOptions::new()
                        .write(true)
                        .open(entry.path())
                        .unwrap();
                    file.set_modified(now - age).unwrap();
                }
            }
        }
        let current = CheckCache::as_build(&dir, "current", "kernel");
        current.write("ns.A", &key, b"current");
        let mut left: Vec<String> = std::fs::read_dir(dir.join("check"))
            .unwrap()
            .flatten()
            .filter_map(|e| e.file_name().into_string().ok())
            .filter(|name| name != "header")
            .map(|name| name.split('-').next().unwrap().to_string())
            .collect();
        left.sort();
        left.dedup();
        assert_eq!(left, ["build4", "build5", "current"]);
        // A later run carrying over finds the newest build's entry.
        let next = CheckCache::as_build(&dir, "next", "kernel");
        assert_eq!(
            next.read_others("ns.B", &key),
            vec![b"5".to_vec(), b"4".to_vec()]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn writes_from_many_threads_at_once_keep_their_own_temp_files() {
        const THREADS: usize = 8;
        const ENTRIES: usize = 32;
        let nanos = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "stitchwort-check-cache-threads-{}-{nanos}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        // Make the folder and its header first, so that what the threads
        // race is writing entries, not making the header.
        let _ = CheckCache::at(&dir);
        let key = |thread: usize, entry: usize| {
            let mut key = [0u8; 32];
            key[0] = thread as u8;
            key[1] = entry as u8;
            key
        };
        let unit = |thread: usize, entry: usize| format!("ns.Thread{thread}.Entry{entry}+nav+ty");
        let content = |thread: usize, entry: usize| format!("entry {thread} {entry}");
        let start = std::sync::Barrier::new(THREADS);
        let dir = &dir;
        std::thread::scope(|scope| {
            for thread in 0..THREADS {
                let (start, key, unit, content) = (&start, &key, &unit, &content);
                scope.spawn(move || {
                    // Its own cache over the shared folder, as two threads of
                    // one process would have (a cache isn't `Sync`).
                    let cache = CheckCache::at(dir);
                    start.wait();
                    for entry in 0..ENTRIES {
                        cache.write(
                            &unit(thread, entry),
                            &key(thread, entry),
                            content(thread, entry).as_bytes(),
                        );
                    }
                });
            }
        });
        // Every write landed, each file with its own thread's contents.
        let cache = CheckCache::at(dir);
        for thread in 0..THREADS {
            for entry in 0..ENTRIES {
                assert_eq!(
                    cache
                        .read(&unit(thread, entry), &key(thread, entry))
                        .as_deref(),
                    Some(content(thread, entry).as_bytes()),
                    "thread {thread}, entry {entry}"
                );
            }
        }
        // And none left a temporary file behind.
        let temps: Vec<PathBuf> = std::fs::read_dir(dir.join("check"))
            .unwrap()
            .flatten()
            .filter(|entry| entry.file_name().to_string_lossy().starts_with(".tmp-"))
            .map(|entry| entry.path())
            .collect();
        assert!(temps.is_empty(), "temporary files left: {temps:?}");
        let _ = std::fs::remove_dir_all(dir);
    }

    #[test]
    fn a_layered_store_reads_the_bundle_and_keeps_namespaces_only_two_to_a_unit() {
        let recorder = BundleRecorder::default();
        recorder.write("std.List.Sort+nav+ty", &[1; 32], b"entry");
        let bundle = std::sync::Arc::new(recorder.finish(Default::default()));
        let store = LayeredStore::new(bundle);
        assert_eq!(store.salt("std.List.Sort"), recorder.salt("std.List.Sort"));
        assert_eq!(store.compiler(), recorder.compiler());
        assert_eq!(
            store.read("std.List.Sort+nav+ty", &[1; 32]).as_deref(),
            Some(&b"entry"[..])
        );

        // The library is not written to; a namespace is, and found again.
        store.write("std.List.Sort+nav+ty", &[2; 32], b"other");
        assert_eq!(store.read("std.List.Sort+nav+ty", &[2; 32]), None);
        assert_eq!(store.namespace_entries(), 0);
        store.write("ns.A+nav+ty", &[1; 32], b"one");
        assert_eq!(
            store.read("ns.A+nav+ty", &[1; 32]).as_deref(),
            Some(&b"one"[..])
        );
        assert_eq!(store.read("ns.A+nav+ty", &[9; 32]), None);

        // Two to a unit: the third write drops the oldest, so the one before
        // the edit is still there for an undo. Other units are untouched.
        store.write("ns.B+nav+ty", &[1; 32], b"b");
        store.write("ns.A+nav+ty", &[2; 32], b"two");
        store.write("ns.A+nav+ty", &[3; 32], b"three");
        assert_eq!(store.read("ns.A+nav+ty", &[1; 32]), None);
        assert!(store.read("ns.A+nav+ty", &[2; 32]).is_some());
        assert!(store.read("ns.A+nav+ty", &[3; 32]).is_some());
        assert!(store.read("ns.B+nav+ty", &[1; 32]).is_some());
        assert_eq!(store.namespace_entries(), 3);
        assert_eq!(
            store.namespace_bytes(),
            "two".len() + "three".len() + "b".len()
        );

        // Writing the same key again replaces it without counting it twice.
        store.write("ns.A+nav+ty", &[3; 32], b"3");
        assert_eq!(store.namespace_entries(), 3);
        assert_eq!(store.namespace_bytes(), "two".len() + "3".len() + "b".len());
    }

    #[test]
    fn a_layered_store_stays_under_its_cap_dropping_the_oldest() {
        let store = LayeredStore::new(Default::default());
        let big = vec![0u8; LAYER_CAP_BYTES / 3 + 1];
        for i in 0..4u8 {
            store.write(&format!("ns.U{i}+nav+ty"), &[i; 32], &big);
        }
        assert!(store.namespace_bytes() <= LAYER_CAP_BYTES);
        assert_eq!(store.namespace_entries(), 2);
        assert_eq!(store.read("ns.U0+nav+ty", &[0; 32]), None);
        assert!(store.read("ns.U3+nav+ty", &[3; 32]).is_some());
    }

    #[test]
    fn a_layered_store_sharing_a_budget_is_capped_with_the_others() {
        // Two projects' stores share one cap (SW-3072): the second's writes
        // drop its own oldest entries rather than the first's.
        let budget = LayerBudget::default();
        let a = LayeredStore::with_budget(Default::default(), budget.clone());
        let b = LayeredStore::with_budget(Default::default(), budget.clone());
        let first = vec![0u8; LAYER_CAP_BYTES - 1024];
        a.write("ns.A+nav+ty", &[1; 32], &first);
        let small = vec![0u8; 2048];
        b.write("ns.B+nav+ty", &[1; 32], &small);
        // `b` keeps its newest entry, so the total may be one entry over.
        assert!(budget.used() <= LAYER_CAP_BYTES + small.len());
        assert!(b.read("ns.B+nav+ty", &[1; 32]).is_some());
        b.write("ns.B+nav+ty", &[2; 32], &small);
        assert_eq!(b.namespace_entries(), 1);
        assert!(b.read("ns.B+nav+ty", &[1; 32]).is_none());
        assert!(b.read("ns.B+nav+ty", &[2; 32]).is_some());
        assert!(a.read("ns.A+nav+ty", &[1; 32]).is_some());

        // Clearing a store gives its bytes back; dropping it does too.
        a.clear();
        assert_eq!(a.namespace_entries(), 0);
        assert!(budget.used() <= small.len());
        drop(a);
        assert_eq!(budget.used(), small.len());
        drop(b);
        assert_eq!(budget.used(), 0);
    }
}
