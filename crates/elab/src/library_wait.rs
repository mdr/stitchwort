//! How far the check of the library's files has come, for a command that has
//! been at it for a while (SW-8249).
//!
//! A program needs some of the library's files, and one with no entry in the
//! check cache is checked from source, which takes a minute or more for all
//! of them. Every thread that loads library files says which it needs and
//! which are ready; once the first has been checked from source for
//! [`FIRST`], a thread of its own tells the host how many are, and again
//! every [`THEN`] until all are.

use std::collections::BTreeSet;
use std::sync::{Mutex, MutexGuard, OnceLock};
use std::time::Duration;

/// How long the library is checked before anything is said.
const FIRST: Duration = Duration::from_secs(10);

/// How often it is said after that.
const THEN: Duration = Duration::from_secs(15);

static TELL: OnceLock<fn(usize, usize)> = OnceLock::new();

/// The library's files by number, of every session of the process.
#[derive(Default)]
struct Wait {
    needed: BTreeSet<usize>,
    ready: BTreeSet<usize>,
    /// Whether a file has been checked from source, and so the thread that
    /// tells runs.
    telling: bool,
}

static WAIT: Mutex<Wait> = Mutex::new(Wait {
    needed: BTreeSet::new(),
    ready: BTreeSet::new(),
    telling: false,
});

fn wait() -> MutexGuard<'static, Wait> {
    WAIT.lock().unwrap_or_else(|e| e.into_inner())
}

/// Has `tell` called with how many of the library's files are ready, and how
/// many are needed as far as is known, while they are checked from source.
/// The first one installed stays; without one nothing is counted.
pub fn report_to(tell: fn(usize, usize)) {
    let _ = TELL.set(tell);
}

/// These files are about to be loaded.
pub(crate) fn needs(files: &[usize]) {
    if TELL.get().is_some() {
        wait().needed.extend(files);
    }
}

/// This file is loaded.
pub(crate) fn ready(file: usize) {
    if TELL.get().is_some() {
        wait().ready.insert(file);
    }
}

/// A file is about to be checked from source.
pub(crate) fn from_source() {
    let Some(&tell) = TELL.get() else {
        return;
    };
    if std::mem::replace(&mut wait().telling, true) {
        return;
    }
    // It ends with the process. Without it nothing is said.
    let _ = std::thread::Builder::new().spawn(move || {
        std::thread::sleep(FIRST);
        loop {
            let now = wait().progress();
            if let Some((ready, needed)) = now {
                tell(ready, needed);
            }
            std::thread::sleep(THEN);
        }
    });
}

impl Wait {
    /// How many files are ready and how many are needed, unless all are.
    fn progress(&self) -> Option<(usize, usize)> {
        let ready = self.needed.intersection(&self.ready).count();
        (ready < self.needed.len()).then_some((ready, self.needed.len()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Files needed twice, or by two sessions, count once, and there is
    /// nothing to say once all are ready.
    #[test]
    fn progress_counts_each_file_once_and_ends() {
        let mut wait = Wait::default();
        assert_eq!(wait.progress(), None);
        wait.needed.extend([1, 2, 3]);
        wait.needed.extend([3, 4]);
        wait.ready.extend([1, 3]);
        assert_eq!(wait.progress(), Some((2, 4)));
        wait.ready.extend([2, 4, 3]);
        assert_eq!(wait.progress(), None);
    }
}
