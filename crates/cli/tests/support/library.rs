//! The standard library from a check cache that the tests share, for a test
//! of what a command does with its own files. (Not the user's, which no test
//! reads or writes.) With `--no-cache` each run
//! checks the library files it uses from source: most of the run's time, and
//! minutes for the larger ones when several do so side by side.
//!
//! [`FRESH`] stands for `--no-cache` in the arguments of a [`Fresh`] run: the
//! run gets a new cache folder with the library's entries in it and nothing
//! else. So its own files are checked, its tests run and its native code is
//! compiled, whatever ran before it.
//!
//! Not for a test of the caches, of the library's own check, or of the time
//! or steps a check takes: those say `--no-cache`, or name a folder.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

use stitchwort_driver::check_cache::is_library_entry;
use stitchwort_driver::driver::{LibraryReader, fill_library_cache};

/// The argument that [`Fresh::fresh_output`] replaces. Not a flag of
/// `stitchwort`, which refuses it.
pub const FRESH: &str = "--fresh-but-for-the-library";

/// The cache whose library entries are shared: that of the `doc` and `search`
/// tests. None of them can be out of date: an entry is found by a key of the
/// compiler's sources, the library file's text and that of the files it needs.
fn shared() -> PathBuf {
    Path::new(env!("CARGO_TARGET_TMPDIR")).join("search-cache")
}

/// This build's library entries in the check cache folder `check`, those that
/// a search reads among them.
fn library_entries(check: &Path) -> BTreeSet<String> {
    (std::fs::read_dir(check).into_iter().flatten().flatten())
        .filter_map(|entry| entry.file_name().into_string().ok())
        .filter(|name| is_library_entry(name))
        .collect()
}

/// A new cache folder for one run, removed when dropped. The library's
/// entries are links to the shared cache's, and those that the run adds are
/// put there.
pub struct RunCache {
    dir: PathBuf,
    linked: BTreeSet<String>,
}

impl RunCache {
    pub fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        // Beside the shared cache: a hard link can't leave its volume.
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "run-cache-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let (from, to) = (shared().join("check"), dir.join("check"));
        std::fs::create_dir_all(&to).unwrap();
        // The library's names, which hold nothing of a run's own files.
        std::fs::create_dir_all(shared().join("std-index")).unwrap();
        std::os::unix::fs::symlink(shared().join("std-index"), dir.join("std-index")).unwrap();
        let mut linked = BTreeSet::new();
        // An entry is only good beside the header it was written under.
        if std::fs::hard_link(from.join("header"), to.join("header")).is_ok() {
            for name in library_entries(&from) {
                // Gone if a run beside this one replaced it.
                if std::fs::hard_link(from.join(&name), to.join(&name)).is_ok() {
                    linked.insert(name);
                }
            }
        }
        RunCache { dir, linked }
    }

    /// [`RunCache::new`] with an entry for every library file, for a run that
    /// loads the whole library: the first test that needs them all fills the
    /// shared cache, with several workers, while the others wait. The module
    /// of such a test is named in an override of `.config/nextest.toml` that
    /// gives it thirty minutes.
    #[allow(dead_code)] // Not every test binary has one.
    pub fn with_the_whole_library() -> Self {
        // Shown if the test is stopped at its time limit.
        eprintln!(
            "filling the library cache {} unless it is full, or waiting for the test that does: \
             minutes after a change to the compiler (docs/testing.md)",
            shared().display()
        );
        // 64 MiB is the stack of the command line's sessions, which is in
        // the entries' keys.
        fill_library_cache(&shared(), 64 << 20, LibraryReader::Search).unwrap();
        Self::new()
    }

    /// The folder, for a test that names it itself.
    #[allow(dead_code)] // Not every test binary has one.
    pub fn dir(&self) -> &Path {
        &self.dir
    }

    /// The flags that name the folder.
    pub fn flags(&self) -> [&str; 2] {
        ["--cache-dir", self.dir.to_str().unwrap()]
    }

    /// Puts the library entries that the run wrote in the shared cache, each
    /// in place of the file's older one.
    fn keep_new_entries(&self) {
        let (from, to) = (self.dir.join("check"), shared().join("check"));
        let new: Vec<String> = (library_entries(&from).difference(&self.linked).cloned()).collect();
        if new.is_empty() || std::fs::create_dir_all(&to).is_err() {
            return;
        }
        let _ = std::fs::hard_link(from.join("header"), to.join("header"));
        let header = |check: &Path| std::fs::read(check.join("header")).ok();
        // Another run made the shared cache meanwhile, with its own header.
        if header(&from).is_none() || header(&from) != header(&to) {
            return;
        }
        let old = library_entries(&to);
        for name in new {
            if std::fs::hard_link(from.join(&name), to.join(&name)).is_err() {
                continue;
            }
            // `BUILD-UNIT-KEY`: the same file at another text.
            let (file, _) = name.rsplit_once('-').unwrap();
            for other in old.iter().filter(|other| **other != name) {
                if other.rsplit_once('-').is_some_and(|(unit, _)| unit == file) {
                    let _ = std::fs::remove_file(to.join(other));
                }
            }
        }
    }
}

impl Drop for RunCache {
    fn drop(&mut self) {
        self.keep_new_entries();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

pub trait Fresh {
    /// Runs the command, with nothing on its standard input, and with
    /// [`RunCache::flags`] in place of [`FRESH`] if that is an argument.
    fn fresh_output(&self) -> Output;
}

impl Fresh for Command {
    fn fresh_output(&self) -> Output {
        let cache = (self.get_args().any(|arg| arg == FRESH)).then(RunCache::new);
        let mut command = Command::new(self.get_program());
        for arg in self.get_args() {
            match &cache {
                Some(cache) if arg == FRESH => command.args(cache.flags()),
                _ => command.arg(arg),
            };
        }
        for (name, value) in self.get_envs() {
            match value {
                Some(value) => command.env(name, value),
                None => command.env_remove(name),
            };
        }
        // Printed or not by how long the library takes to check.
        command.env("STITCHWORT_LIBRARY_NOTE", "0");
        if let Some(dir) = self.get_current_dir() {
            command.current_dir(dir);
        }
        let output = (command.stdin(Stdio::null()).output()).expect("run stitchwort");
        assert_natives_on(&output);
        output
    }
}

/// Fails if the run said that a library definition's native is off: a test
/// that compares natives with their definitions then compared nothing.
pub fn assert_natives_on(output: &Output) {
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(
        !errors.contains(stitchwort_driver::natives_off::NATIVES_OFF),
        "nothing to compare: {errors}"
    );
}
