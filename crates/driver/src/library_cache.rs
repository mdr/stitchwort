//! One cache of the checked standard library for every folder (SW-8249).
//!
//! Checking the library from source takes a minute or more, and what it gives
//! doesn't depend on the program that asked. So the command line and the
//! editor keep it in the user's cache folder ([`user_folder`]), and a
//! project's own `.stitchwort/cache` keeps what is the project's: its
//! namespaces, its test results and its native code. A folder named with
//! `--cache-dir` holds everything, as before.
//!
//! - **Layout.** The folder is a cache directory of its own: `check/header`
//!   has the salt that all its entries are sealed with, `std-index/` the
//!   library's name indexes, and beside them there is one folder for each
//!   compiler and library, `BUILD-INTERFACE`, with a file `UNIT-KEY` for each
//!   library file checked. The editor's have positions to navigate by, and
//!   are units of their own (`std.List.Sort+nav+ty`), since it can't use one
//!   without them. A command reads them where it has none of its own, and
//!   leaves the positions out (`Elaborator::load_from_cache`).
//! - **What finds an entry.** `BUILD` is the fingerprint of everything the
//!   compiler is built from ([`crate::driver::FINGERPRINT`]), `INTERFACE` the
//!   core's text and the names that the library's files declare
//!   ([`stitchwort_elab::cache::standard_interface`]), and `KEY` the file's
//!   text, the keys of the files it needs, the limits and the modes. The
//!   entry holds all of them too and is compared with them when it is read, so
//!   its place saves time and nothing rests on it. Two copies of the library
//!   that declare the same names share a folder, and the entries of the files
//!   that are the same in both; two that don't have a folder each, or each
//!   would replace the other's entries: they have the same keys.
//! - **Development builds.** The fingerprint is of the sources, so a build
//!   with the test features or with debug assertions has the release build's.
//!   Its folders have a name of their own ([`VARIANT`]).
//! - **Switches.** Some `STITCHWORT_` variables change what the elaborator
//!   makes and aren't in the key. A run with one that isn't in [`HARMLESS`],
//!   nor known to `cache::switches` (which has such a run write none), writes
//!   to a folder of its own (`BUILD-INTERFACE-SWITCHES`), so that a
//!   debugging session in one folder can't change what every other folder
//!   reads. It reads the ordinary folder's entries too.
//! - **Several processes.** An entry is written under another name and
//!   renamed, so none is read half written. Nobody waits for another
//!   process's check: two that need the same file at once both check it.
//! - **Clean-up.** The process that makes a new folder removes all but the
//!   [`FOLDERS_KEPT`] most recently used, leaving any that a running process
//!   uses: each process holds a shared lock on the `in-use` file of the folder
//!   it uses, and a folder is removed only under an exclusive one. Within a
//!   folder, the first write of a process removes the entries of each file
//!   beyond the [`TEXTS_KEPT`] newest, if they haven't been used for an hour.

use std::cell::{Cell, OnceCell};
use std::collections::BTreeMap;
use std::fs::{File, OpenOptions, TryLockError};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, Weak};
use std::time::{Duration, SystemTime};

use stitchwort_elab::cache::{Key, switches};

use crate::check_cache::{CHECK_GRACE, escaped, hex, salt, touch, write_atomically};

/// How many folders, one for each compiler and library, are kept: about
/// 200 MB each at the most, 150 of them the editor's.
pub const FOLDERS_KEPT: usize = 10;

/// How many entries of one library file a folder keeps whatever their age:
/// one for each text that it, or a file it needs, has had.
const TEXTS_KEPT: usize = 3;

/// The variable that names the folder in place of the user's; `0` for none.
pub const VARIABLE: &str = "STITCHWORT_LIBRARY_CACHE";

/// The variables that don't change what the elaborator makes of a library
/// file. One missing here, and not among those that the keys see to
/// ([`switches::shares_the_library`]), costs a run that sets it nothing but a
/// folder of its own.
const HARMLESS: &[&str] = &[
    // Read by the build alone; cargo sets them for what it runs.
    "STITCHWORT_BUILT",
    "STITCHWORT_EVAL_FINGERPRINT",
    "STITCHWORT_EVAL_FINGERPRINT_CRATES",
    "STITCHWORT_FINGERPRINT",
    "STITCHWORT_FINGERPRINT_CRATES",
    "STITCHWORT_GIT_COMMIT",
    "STITCHWORT_KERNEL_FINGERPRINT",
    "STITCHWORT_NATIVE_FINGERPRINT",
    "STITCHWORT_PROFILE_SUBDIR",
    "STITCHWORT_CACHE_DEBUG",
    "STITCHWORT_CARRY_OVER",
    "STITCHWORT_JOBS",
    "STITCHWORT_JOBS_SEED",
    "STITCHWORT_LIBRARY_CACHE",
    "STITCHWORT_LIBRARY_NOTE",
    "STITCHWORT_LSP_TRACE",
    "STITCHWORT_RUNTIME",
    "STITCHWORT_SKIP_UNNEEDED",
    "STITCHWORT_STARTUP_WORKERS",
    "STITCHWORT_STATEMENTS_FIRST",
    "STITCHWORT_TEST_RUN",
    "STITCHWORT_TEST_THREADS",
    "STITCHWORT_THEME",
    "STITCHWORT_TIER",
    "STITCHWORT_TIMINGS",
    "STITCHWORT_UNTIMED_COUNTEREXAMPLES",
];

/// The part of a folder's name that keeps a development build's entries from
/// a release build of the same sources.
const VARIANT: &str = if cfg!(any(debug_assertions, feature = "test-bypass")) {
    "-dev"
} else {
    ""
};

static SHARED: Mutex<Option<PathBuf>> = Mutex::new(None);

/// Where the library is kept for every folder of the user's: what
/// [`VARIABLE`] names, else `stitchwort/library` in `$XDG_CACHE_HOME`, else in
/// `~/.cache`. `None` if there is no home folder, or the variable is `0`.
pub fn user_folder() -> Option<PathBuf> {
    let set = |name: &str| std::env::var_os(name).filter(|value| !value.is_empty());
    if let Some(folder) = set(VARIABLE) {
        return (folder != "0").then(|| PathBuf::from(folder));
    }
    let caches = (set("XDG_CACHE_HOME").map(PathBuf::from))
        .filter(|folder| folder.is_absolute())
        .or_else(|| Some(PathBuf::from(set("HOME")?).join(".cache")))?;
    Some(caches.join("stitchwort").join("library"))
}

/// From now on, every check cache that this process opens
/// ([`crate::check_cache::CheckCache::at`]) keeps the library in
/// [`user_folder`]. If that can't be written to, nothing changes: each cache
/// keeps the library beside the rest. For the hosts, never for tests in a
/// process of their own.
pub fn use_user_folder() {
    let mut shared = SHARED.lock().unwrap_or_else(|e| e.into_inner());
    if shared.is_none() {
        *shared = user_folder().filter(|folder| writable(folder));
    }
}

/// The folder that [`use_user_folder`] chose.
pub fn shared_folder() -> Option<PathBuf> {
    SHARED.lock().unwrap_or_else(|e| e.into_inner()).clone()
}

/// Whether files can be made in `folder`, which is made if there is none.
fn writable(folder: &Path) -> bool {
    let check = folder.join("check");
    let probe = check.join(format!(".tmp-probe-{}", std::process::id()));
    let made = write_atomically(&check, &probe, b"").is_ok();
    let _ = std::fs::remove_file(&probe);
    made
}

/// The library's entries in a shared folder, as one build of the compiler
/// reads and writes them.
pub(crate) struct SharedLibrary {
    root: PathBuf,
    salt: [u8; 16],
    build: String,
    /// The library's interface, where a test says it; else the process's.
    interface: Option<Key>,
    /// What [`HARMLESS`] says of this process's variables: the name's last
    /// part, empty for an ordinary run.
    switches: String,
    folder: OnceCell<Option<Arc<InUse>>>,
    written: Cell<bool>,
}

impl SharedLibrary {
    /// The library that this process reads, checked by the build `build`, in
    /// the shared folder `root`.
    pub(crate) fn of_this_process(root: &Path, build: &str) -> SharedLibrary {
        let set = std::env::vars_os().filter_map(|(name, value)| {
            Some((name.into_string().ok()?, value.to_string_lossy().into()))
        });
        Self::new(root, build, None, switches(set))
    }

    fn new(root: &Path, build: &str, interface: Option<Key>, switches: String) -> SharedLibrary {
        SharedLibrary {
            root: root.to_path_buf(),
            salt: salt(&root.join("check")),
            build: build.to_string(),
            interface,
            switches,
            folder: OnceCell::new(),
            written: Cell::new(false),
        }
    }

    pub(crate) fn root(&self) -> &Path {
        &self.root
    }

    pub(crate) fn salt(&self) -> [u8; 16] {
        self.salt
    }

    /// How the names of the folders of this build and library start. `None`
    /// before the process has read the library, when nothing asks for one of
    /// its files.
    fn build_and_library(&self) -> Option<String> {
        let interface = (self.interface).or_else(stitchwort_elab::cache::standard_interface)?;
        Some(format!("{}-{}", self.build, hex(&interface[..8])))
    }

    /// The name of the folder of a run without switches.
    fn name(&self) -> Option<String> {
        Some(self.build_and_library()? + VARIANT)
    }

    /// The folder to write to, held for as long as this is; made, and the old
    /// ones removed, if there was none.
    fn folder(&self) -> Option<&Path> {
        if self.folder.get().is_none() {
            let name = self.name()? + &self.switches;
            let folder = self.root.join(name);
            let new = !folder.is_dir();
            let held = InUse::hold(&folder);
            if new && held.is_some() {
                remove_old_folders(&self.root, FOLDERS_KEPT);
            }
            let _ = self.folder.set(held);
        }
        (self.folder.get()?.as_ref()).map(|held| held.folder.as_path())
    }

    pub(crate) fn read(&self, unit: &str, key: &Key) -> Option<Vec<u8>> {
        let file = file_name(unit, key);
        let own = self.folder()?.join(&file);
        let mut places = vec![own];
        if !self.switches.is_empty() {
            places.push(self.root.join(self.name()?).join(&file));
        }
        places.into_iter().find_map(|path| {
            let bytes = std::fs::read(&path).ok()?;
            touch(&path);
            Some(bytes)
        })
    }

    /// The entries for `unit` and `key` of the other builds and libraries,
    /// newest first: what may be carried over. Not those of this build and
    /// library with other features or switches: the stamp of one doesn't tell
    /// it from this run's own.
    pub(crate) fn read_others(&self, unit: &str, key: &Key) -> Vec<Vec<u8>> {
        let Some(own) = self.build_and_library() else {
            return Vec::new();
        };
        let is_own = |folder: &PathBuf| {
            (folder.file_name()).is_some_and(|name| name.to_string_lossy().starts_with(&own))
        };
        let file = file_name(unit, key);
        let mut found: Vec<(SystemTime, PathBuf)> = folders(&self.root)
            .into_iter()
            .filter(|folder| !is_own(folder))
            .filter_map(|folder| {
                let path = folder.join(&file);
                let modified = std::fs::metadata(&path).and_then(|m| m.modified()).ok()?;
                Some((modified, path))
            })
            .collect();
        found.sort_by_key(|(modified, _)| std::cmp::Reverse(*modified));
        (found.into_iter())
            .filter_map(|(_, path)| std::fs::read(path).ok())
            .collect()
    }

    pub(crate) fn write(&self, unit: &str, key: &Key, entry: &[u8]) {
        let Some(folder) = self.folder() else {
            return;
        };
        let written = write_atomically(folder, &folder.join(file_name(unit, key)), entry);
        if written.is_ok() && !self.written.replace(true) {
            remove_old_texts(folder, CHECK_GRACE);
        }
    }
}

fn file_name(unit: &str, key: &Key) -> String {
    format!("{}-{}", escaped(unit), hex(key))
}

/// The part of a folder's name for the variables among `set` that may change
/// what a library file gives; empty if there are none.
fn switches(set: impl Iterator<Item = (String, String)>) -> String {
    let set: BTreeMap<String, String> = set
        .filter(|(name, _)| name.starts_with("STITCHWORT_"))
        .filter(|(name, _)| !HARMLESS.contains(&name.as_str()))
        .filter(|(name, _)| !switches::shares_the_library(name))
        .collect();
    if set.is_empty() {
        return String::new();
    }
    let mut hash = blake3::Hasher::new();
    for text in set.iter().flat_map(|(name, value)| [name, value]) {
        hash.update(&(text.len() as u64).to_le_bytes());
        hash.update(text.as_bytes());
    }
    format!("-{}", hex(&hash.finalize().as_bytes()[..8]))
}

/// A folder that this process uses, so that none removes it.
struct InUse {
    folder: PathBuf,
    /// Locked, shared, until it is closed.
    _lock: File,
}

const IN_USE: &str = "in-use";

impl InUse {
    /// Makes `folder` if there is none, and holds it. `None` if it can't be
    /// made, or another process has been removing it for half a second.
    fn hold(folder: &Path) -> Option<Arc<InUse>> {
        /// A process holds a folder once, whatever number of caches use it.
        static HELD: Mutex<BTreeMap<PathBuf, Weak<InUse>>> = Mutex::new(BTreeMap::new());
        let mut held = HELD.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(in_use) = held.get(folder).and_then(Weak::upgrade) {
            return Some(in_use);
        }
        let lock = Self::lock(folder)?;
        let in_use = Arc::new(InUse {
            folder: folder.to_path_buf(),
            _lock: lock,
        });
        held.insert(folder.to_path_buf(), Arc::downgrade(&in_use));
        Some(in_use)
    }

    fn lock(folder: &Path) -> Option<File> {
        let path = folder.join(IN_USE);
        for _ in 0..50 {
            std::fs::create_dir_all(folder).ok()?;
            let file = match OpenOptions::new().create(true).append(true).open(&path) {
                Ok(file) => file,
                // Removed since it was made.
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(_) => return None,
            };
            match file.try_lock_shared() {
                Ok(()) if !is_at(&file, &path) => continue,
                // A file system without locks has no clean-up either.
                Ok(()) | Err(TryLockError::Error(_)) => {
                    // When it was last used, for the clean-up.
                    let _ = file.set_modified(SystemTime::now());
                    return Some(file);
                }
                Err(TryLockError::WouldBlock) => std::thread::sleep(Duration::from_millis(10)),
            }
        }
        None
    }
}

/// Whether `file` is still the one at `path`: a folder may be removed, and
/// made again, between opening its file and locking it.
#[cfg(unix)]
fn is_at(file: &File, path: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    let id = |m: std::fs::Metadata| (m.dev(), m.ino());
    match (file.metadata(), std::fs::metadata(path)) {
        (Ok(file), Ok(there)) => id(file) == id(there),
        _ => false,
    }
}

/// Without a file's identity to go by: whether there is one.
#[cfg(not(unix))]
fn is_at(_: &File, path: &Path) -> bool {
    path.exists()
}

/// The folders for a compiler and library in `root`.
fn folders(root: &Path) -> Vec<PathBuf> {
    (std::fs::read_dir(root).into_iter().flatten().flatten())
        .map(|entry| entry.path())
        .filter(|path| path.join(IN_USE).is_file())
        .filter(|path| !is_leaving(path))
        .collect()
}

/// How the name of a folder that is being removed starts.
const LEAVING: &str = ".old-";

fn is_leaving(path: &Path) -> bool {
    (path.file_name().and_then(|name| name.to_str())).is_some_and(|name| name.starts_with(LEAVING))
}

/// Removes the folders of `root` but for the `kept` most recently used and
/// those that a process uses.
fn remove_old_folders(root: &Path, kept: usize) {
    let mut found: Vec<(SystemTime, PathBuf)> = (folders(root).into_iter())
        .filter_map(|folder| {
            let used = std::fs::metadata(folder.join(IN_USE)).and_then(|m| m.modified());
            Some((used.ok()?, folder))
        })
        .collect();
    found.sort_by_key(|(used, _)| std::cmp::Reverse(*used));
    for (_, folder) in found.into_iter().skip(kept) {
        let path = folder.join(IN_USE);
        let Ok(file) = OpenOptions::new().append(true).open(&path) else {
            continue;
        };
        if file.try_lock().is_err() || !is_at(&file, &path) {
            continue;
        }
        // Out of the way at once, under the lock, and then taken apart.
        let Some(name) = folder.file_name() else {
            continue;
        };
        let leaving = root.join(format!("{LEAVING}{}", name.to_string_lossy()));
        let _ = std::fs::rename(&folder, &leaving);
    }
    // Those just renamed, and any that a process stopped in the middle of.
    for entry in std::fs::read_dir(root).into_iter().flatten().flatten() {
        if is_leaving(&entry.path()) {
            let _ = std::fs::remove_dir_all(entry.path());
        }
    }
}

/// Removes the entries of each unit in `folder` beyond the [`TEXTS_KEPT`]
/// newest, and what a stopped process left half written, unless they were
/// written or read less than `grace` ago.
fn remove_old_texts(folder: &Path, grace: Duration) {
    let now = SystemTime::now();
    let mut units: BTreeMap<String, Vec<(SystemTime, PathBuf)>> = BTreeMap::new();
    for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
        let (Ok(name), Ok(modified)) = (
            entry.file_name().into_string(),
            entry.metadata().and_then(|m| m.modified()),
        ) else {
            continue;
        };
        if name == IN_USE {
            continue;
        }
        let old = now.duration_since(modified).is_ok_and(|age| age > grace);
        if name.starts_with(".tmp-") {
            if old {
                let _ = std::fs::remove_file(entry.path());
            }
        } else if let Some((unit, _)) = name.rsplit_once('-') {
            let texts = units.entry(unit.to_string()).or_default();
            texts.push((modified, entry.path()));
        }
    }
    for mut texts in units.into_values() {
        texts.sort_by_key(|(modified, _)| std::cmp::Reverse(*modified));
        for (modified, path) in texts.into_iter().skip(TEXTS_KEPT) {
            if now.duration_since(modified).is_ok_and(|age| age > grace) {
                let _ = std::fs::remove_file(path);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_cache::{CheckCache, LibraryOnly};
    use stitchwort_elab::cache::Store;

    const UNIT: &str = "std.List.Sort";
    const KEY: Key = [1; 32];

    /// A new folder, removed when dropped.
    struct Scratch(PathBuf);

    impl Scratch {
        fn new(name: &str) -> Scratch {
            let name = format!("stitchwort-library-cache-{name}-{}", std::process::id());
            let folder = std::env::temp_dir().join(name);
            let _ = std::fs::remove_dir_all(&folder);
            std::fs::create_dir_all(&folder).unwrap();
            Scratch(folder)
        }

        /// The cache of the project `project`, for the build `build` and the
        /// library whose interface is `interface`, over the one shared folder.
        fn cache(&self, project: &str, build: &str, interface: u8) -> CheckCache {
            CheckCache::as_build(&self.0.join(project), build, "kernel")
                .without_installed()
                .with_library(self.library(build, interface, ""))
        }

        fn library(&self, build: &str, interface: u8, switches: &str) -> SharedLibrary {
            let interface = Some([interface; 32]);
            SharedLibrary::new(&self.shared(), build, interface, switches.to_string())
        }

        fn shared(&self) -> PathBuf {
            self.0.join("shared")
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn set_age(path: &Path, hours: u64) {
        let when = SystemTime::now() - Duration::from_secs(hours * 60 * 60);
        let file = OpenOptions::new().append(true).open(path).unwrap();
        file.set_modified(when).unwrap();
    }

    /// What one project's check writes of the library, another's reads; what
    /// it writes of its own stays in its folder.
    #[test]
    fn projects_share_the_library_and_nothing_else() {
        let scratch = Scratch::new("projects");
        let shop = scratch.cache("shop", "build", 1);
        let units = [
            "std.List.Sort+nav+ty",
            "eqs.std.List.Sort",
            "tix.std.List.Sort",
            "core",
        ];
        for unit in units {
            shop.write(unit, &KEY, unit.as_bytes());
        }
        shop.write("ns.Shop", &KEY, b"the shop's");
        let bakery = scratch.cache("bakery", "build", 1);
        for unit in units {
            assert_eq!(bakery.read(unit, &KEY).as_deref(), Some(unit.as_bytes()));
            assert_eq!(bakery.salt(unit), shop.salt(unit), "{unit}");
        }
        assert_eq!(bakery.read("ns.Shop", &KEY), None);
        assert_ne!(bakery.salt("ns.Shop"), shop.salt("ns.Shop"));
        let own = std::fs::read_dir(scratch.0.join("shop/check")).unwrap();
        let own: Vec<_> = own.flatten().map(|entry| entry.file_name()).collect();
        assert_eq!(own.len(), 2, "the header and the namespace: {own:?}");
        // `--no-project-cache`.
        let library_only = LibraryOnly(scratch.cache("shop", "build", 1));
        assert!(library_only.read(UNIT, &KEY).is_none());
        assert!(library_only.read("std.List.Sort+nav+ty", &KEY).is_some());
        assert!(library_only.read("ns.Shop", &KEY).is_none());
    }

    /// Two compilers, and two libraries that declare different names, have
    /// the same unit and key and keep an entry each, whoever writes last.
    #[test]
    fn compilers_and_libraries_stay_side_by_side() {
        let scratch = Scratch::new("side-by-side");
        let users = [("one", 1), ("two", 1), ("one", 2)];
        let entry = |(build, interface): (&str, u8)| format!("{build} {interface}").into_bytes();
        for user in users {
            let cache = scratch.cache("shop", user.0, user.1);
            assert_eq!(cache.read(UNIT, &KEY), None, "{user:?} has another's");
            cache.write(UNIT, &KEY, &entry(user));
        }
        for user in users {
            let cache = scratch.cache("shop", user.0, user.1);
            assert_eq!(cache.read(UNIT, &KEY), Some(entry(user)));
            // Offered apart, for `--carry-over` to look at.
            assert_eq!(cache.read_others(UNIT, &KEY).len(), 2);
        }
    }

    /// Two copies of the library that differ in a text and declare the same
    /// names: the file has two keys, and neither entry replaces the other.
    #[test]
    fn two_texts_of_a_file_stay_side_by_side() {
        let scratch = Scratch::new("texts");
        for text in [1, 2, 1, 2] {
            let cache = scratch.cache("shop", "build", 1);
            if cache.read(UNIT, &[text; 32]).is_none() {
                cache.write(UNIT, &[text; 32], &[text]);
            }
        }
        let cache = scratch.cache("shop", "build", 1);
        for text in [1, 2] {
            assert_eq!(cache.read(UNIT, &[text; 32]), Some(vec![text]));
        }
    }

    /// A new folder pushes out the ones used longest ago, but for one that
    /// is in use.
    #[test]
    fn a_new_folder_removes_the_oldest_that_nothing_uses() {
        let scratch = Scratch::new("clean-up");
        let build = |n: usize| format!("build{n}");
        let folder = |n: usize| {
            let name = scratch.library(&build(n), 1, "").name().unwrap();
            scratch.shared().join(name)
        };
        let mut oldest_in_use = None;
        for n in 0..FOLDERS_KEPT + 2 {
            let cache = scratch.cache("shop", &build(n), 1);
            // Before anything is removed: the eleventh and the twelfth would.
            let held: Vec<_> = (0..n).map(|m| InUse::hold(&folder(m)).unwrap()).collect();
            cache.write(UNIT, &KEY, b"entry");
            drop(held);
            if n == 0 {
                oldest_in_use = Some(cache);
            }
        }
        for n in 0..FOLDERS_KEPT + 2 {
            set_age(&folder(n).join(IN_USE), 100 - n as u64);
        }
        let new = scratch.cache("shop", "new", 1);
        new.write(UNIT, &KEY, b"entry");
        let left: Vec<usize> = (0..FOLDERS_KEPT + 2)
            .filter(|&n| folder(n).exists())
            .collect();
        // The ten newest are the new one and 3 to 11; 0 is in use.
        let expected: Vec<usize> = std::iter::once(0).chain(3..FOLDERS_KEPT + 2).collect();
        assert_eq!(left, expected);
        assert!(oldest_in_use.unwrap().read(UNIT, &KEY).is_some());
        assert!(new.read(UNIT, &KEY).is_some());
    }

    /// Within a folder, a file's old texts go once nothing has read them for
    /// a while, and not before.
    #[test]
    fn old_texts_of_a_file_are_removed() {
        let scratch = Scratch::new("old-texts");
        let cache = scratch.cache("shop", "build", 1);
        let folder = scratch.library("build", 1, "").name().unwrap();
        let folder = scratch.shared().join(folder);
        for text in 1..=6u8 {
            cache.write(UNIT, &[text; 32], b"entry");
        }
        let has = |text: u8| folder.join(file_name(UNIT, &[text; 32])).exists();
        assert!((1..=6).all(has), "all are in use");
        for text in 1..=5u8 {
            let age = 10 - u64::from(text);
            set_age(&folder.join(file_name(UNIT, &[text; 32])), age);
        }
        scratch
            .cache("shop", "build", 1)
            .write("std.Map.Map", &KEY, b"entry");
        let left: Vec<u8> = (1..=6).filter(|&text| has(text)).collect();
        assert_eq!(left, [4, 5, 6]);
    }

    /// While some threads replace an entry and others remove its folder, a
    /// reader has the whole of one or none.
    #[test]
    fn no_reader_sees_half_an_entry_or_waits() {
        let scratch = Scratch::new("at-once");
        let started = std::time::Instant::now();
        std::thread::scope(|threads| {
            for writer in 0..4u8 {
                let scratch = &scratch;
                threads.spawn(move || {
                    for _ in 0..50 {
                        let cache = scratch.cache("shop", "build", 1);
                        cache.write(UNIT, &KEY, &vec![writer; 100_000]);
                        if let Some(entry) = cache.read(UNIT, &KEY) {
                            assert_eq!(entry.len(), 100_000);
                            assert!(entry.iter().all(|byte| *byte == entry[0]));
                        }
                    }
                });
            }
            threads.spawn(|| {
                for _ in 0..200 {
                    remove_old_folders(&scratch.shared(), 0);
                }
            });
        });
        assert!(started.elapsed() < Duration::from_secs(30));
    }

    /// A variable that may change what a library file gives has a folder of
    /// its own to write to, and reads the ordinary one's entries.
    #[test]
    fn a_run_with_a_switch_writes_apart() {
        let names = |set: &[(&str, &str)]| {
            switches(set.iter().map(|(n, v)| (n.to_string(), v.to_string())))
        };
        assert_eq!(
            names(&[("STITCHWORT_JOBS", "2"), ("HOME", "/home/you")]),
            ""
        );
        // In the key.
        assert_eq!(names(&[("STITCHWORT_GLUE", "0")]), "");
        let odd = names(&[("STITCHWORT_ODD_", "0")]);
        assert_eq!(odd.len(), 17);
        assert_ne!(odd, names(&[("STITCHWORT_ODD_", "1")]));

        let scratch = Scratch::new("switches");
        let plain = scratch.cache("shop", "build", 1);
        plain.write(UNIT, &KEY, b"plain");
        let switched = scratch.library("build", 1, &odd);
        assert_eq!(switched.read(UNIT, &KEY).as_deref(), Some(&b"plain"[..]));
        switched.write("std.Map.Map", &KEY, b"switched");
        assert!(switched.read("std.Map.Map", &KEY).is_some());
        assert_eq!(plain.read("std.Map.Map", &KEY), None);
        let others = plain.read_others("std.Map.Map", &KEY);
        assert!(others.is_empty(), "nor is it offered to be carried over");
    }
}
