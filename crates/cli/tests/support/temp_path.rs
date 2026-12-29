//! A path in a temporary folder that goes with it: a project in a folder of a
//! given name, or the folder's own path with its links followed.

use std::ops::Deref;
use std::path::PathBuf;

use crate::temp_folder::TempFolder;

/// A path in a [`TempFolder`], which is removed when this is dropped, a failing
/// test's too. It reads as the path, so keep it for as long as that is used.
pub struct TempPath {
    path: PathBuf,
    _folder: TempFolder,
}

impl TempPath {
    /// `path`, which is in `folder`.
    pub fn new(folder: TempFolder, path: PathBuf) -> Self {
        TempPath {
            path,
            _folder: folder,
        }
    }
}

impl Deref for TempPath {
    type Target = PathBuf;
    fn deref(&self) -> &PathBuf {
        &self.path
    }
}

impl<T: ?Sized> AsRef<T> for TempPath
where
    PathBuf: AsRef<T>,
{
    fn as_ref(&self) -> &T {
        self.path.as_ref()
    }
}
