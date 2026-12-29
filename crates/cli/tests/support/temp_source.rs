//! A source file for one run of `stitchwort`, in a temporary folder that goes
//! with it.

use std::ops::Deref;
use std::path::PathBuf;

use crate::temp_folder::TempFolder;

/// A file in a new folder of its own, removed when this is dropped, a failing
/// test's too. It reads as its path, so keep it until the program that reads
/// it has ended.
pub struct TempSource {
    path: PathBuf,
    _folder: TempFolder,
}

impl TempSource {
    /// Writes `source` to a file called `name`, in a folder whose name starts
    /// with `prefix`.
    pub fn new(prefix: &str, name: &str, source: &str) -> Self {
        let folder = TempFolder::new(prefix);
        let path = folder.join(name);
        std::fs::write(&path, source).expect("write source");
        TempSource {
            path,
            _folder: folder,
        }
    }
}

impl Deref for TempSource {
    type Target = PathBuf;
    fn deref(&self) -> &PathBuf {
        &self.path
    }
}

impl<T: ?Sized> AsRef<T> for TempSource
where
    PathBuf: AsRef<T>,
{
    fn as_ref(&self) -> &T {
        self.path.as_ref()
    }
}
