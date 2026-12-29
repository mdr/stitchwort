//! A temporary folder that goes when its test ends.

use std::ops::Deref;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

/// A new, empty folder, removed with what is in it when this is dropped, a
/// failing test's too: a copy of the library's cache is over 100 MB.
///
/// It reads as its path, so keep it for as long as the folder is used: a
/// `clone()` of it is only the path.
pub struct TempFolder(PathBuf);

impl TempFolder {
    pub fn new(prefix: &str) -> Self {
        // The clock alone isn't enough: threads asking at once can read the
        // same time (macOS counts microseconds).
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!("{prefix}-{}-{n}-{nanos}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        TempFolder(dir)
    }
}

impl Drop for TempFolder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

impl Deref for TempFolder {
    type Target = PathBuf;
    fn deref(&self) -> &PathBuf {
        &self.0
    }
}

/// As a path, and as the value of an environment variable.
impl<T: ?Sized> AsRef<T> for TempFolder
where
    PathBuf: AsRef<T>,
{
    fn as_ref(&self) -> &T {
        self.0.as_ref()
    }
}

#[test]
fn a_failing_tests_folder_is_removed() {
    let mut path = PathBuf::new();
    let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let folder = TempFolder::new("stitchwort-temp-folder");
        std::fs::create_dir(folder.join("check")).unwrap();
        std::fs::write(folder.join("check/header"), "").unwrap();
        path = folder.clone();
        assert!(!path.exists(), "as a test that fails");
    }));
    assert!(failed.is_err(), "there was a folder");
    assert!(!path.as_os_str().is_empty() && !path.exists());
}
