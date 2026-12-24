//! The host side of `Files` (std/Files/Files.sw): its four operations on the
//! real disk, over `std::fs`, with the host's errors mapped onto
//! `FileError`'s kinds. They are the host operations `file.read`,
//! `file.write`, `file.list` and `file.info` ([`crate::host::table`]), which
//! `Files.onDisk` calls and whose answers it takes apart
//! (docs/proposals/file-io-and-text.md §2.3, host-abilities.md §5.3).
//!
//! The answers are those of `Files.simulate`'s disk wherever the host can
//! agree with it: a folder's size is 0, a listing is sorted by name in
//! `Text.compare`'s order (Rust's `str` order: by scalar value), and a write
//! never creates a folder. Symbolic links are followed.

use std::fs;
use std::io::{self, Read, Write as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};

use crate::host::table::Wire;

/// The four operations for the JavaScript runner (Node): an object
/// `__files` with `read`, `write`, `list` and `info`, which the table's rows
/// name. It follows this file's functions call for call, over Node's
/// `node:fs`, so the conformance tests hold for it as for the machine
/// (crates/cli/tests/running/files.rs). Where it can't agree: an error of
/// no `FileError` kind carries Node's words, not Rust's; a file Node can't
/// read whole or hold as one string (over about 512 MB of text) is such an
/// error, where the machine reads up to 4 GB; and a file that grows while it
/// is read is cut at the size it had. And a signal in the
/// middle of a write leaves the temporary file there: Node runs a signal's
/// handler only between a program's steps, so one that removed the file
/// would come too late, and would stop the signal ending a busy program.
pub const JS: &str = include_str!("files.js");

/// What a path is: `FileKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    File,
    Folder,
    Other,
}

/// Why an operation failed: `FileError`'s kinds, without the path, which
/// the runner puts back from the operation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    NotFound,
    NotPermitted,
    NotAFile,
    NotAFolder,
    NotText,
    /// The host's own words.
    Other(String),
}

/// A `Path` value as a host path: its parts as `Path.normal` takes them
/// (each split again at `/`, with empty parts and `.` dropped, `..` kept),
/// joined with `/`, after `/` if it is absolute; the starting folder (`.`)
/// if none is left. `Files.simulate`'s disk reads a path through the same
/// `Path.normal`, so a path built by hand means the same to both.
pub fn host_path(parts: &[String], absolute: bool) -> PathBuf {
    let joined = parts
        .iter()
        .flat_map(|part| part.split('/'))
        .filter(|part| !part.is_empty() && *part != ".")
        .collect::<Vec<_>>()
        .join("/");
    match (absolute, joined.is_empty()) {
        (true, _) => PathBuf::from(format!("/{joined}")),
        (false, true) => PathBuf::from("."),
        (false, false) => PathBuf::from(joined),
    }
}

fn failure(e: &io::Error) -> Failure {
    use io::ErrorKind as K;
    match e.kind() {
        K::NotFound => Failure::NotFound,
        K::PermissionDenied | K::ReadOnlyFilesystem => Failure::NotPermitted,
        K::IsADirectory => Failure::NotAFile,
        K::NotADirectory => Failure::NotAFolder,
        _ => Failure::Other(e.to_string()),
    }
}

fn kind_of(metadata: &fs::Metadata) -> Kind {
    if metadata.is_file() {
        Kind::File
    } else if metadata.is_dir() {
        Kind::Folder
    } else {
        Kind::Other
    }
}

/// `Files.read`: the whole file, as UTF-8. The checked bytes are returned
/// as they were read: a runner's `Text::from` takes an ASCII file's `String`
/// as its buffer with no copy. Only a regular file is read, links followed: a
/// pipe or a device could give nothing for ever, or never end.
pub fn read(path: &Path) -> Result<String, Failure> {
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        // Without the first, opening a pipe waits until somebody writes to
        // it. Without the second, a terminal's path could make that
        // terminal this process's own, whose hang-up would then end it.
        options.custom_flags(libc::O_NONBLOCK | libc::O_NOCTTY);
    }
    let file = options.open(path).map_err(|e| failure(&e))?;
    // Asked of what was opened, not of the path, which may by now name
    // something else.
    let metadata = file.metadata().map_err(|e| failure(&e))?;
    match kind_of(&metadata) {
        Kind::File => {}
        Kind::Folder => return Err(Failure::NotAFile),
        Kind::Other => return Err(Failure::Other(NOT_REGULAR.to_string())),
    }
    let bytes = contents(file, metadata.len(), crate::text::MAX_LEN)?;
    String::from_utf8(bytes).map_err(|_| Failure::NotText)
}

/// What [`read`] says of a pipe, a device or a socket.
const NOT_REGULAR: &str = "not a regular file, so it isn't read";

/// All of `source`, which says it holds `size` bytes, or that it is too long
/// if it holds more than `most`. The size only saves work: a file may grow
/// while it is read, and one of `/proc` says 0, so never more than a byte
/// past `most` is taken, whatever it says.
fn contents(source: impl Read, size: u64, most: usize) -> Result<Vec<u8>, Failure> {
    let too_long = || Failure::Other(crate::text::TOO_LONG.to_string());
    if size > most as u64 {
        return Err(too_long());
    }
    let mut bytes = Vec::new();
    usize::try_from(size)
        .ok()
        .and_then(|size| bytes.try_reserve_exact(size).ok())
        .ok_or_else(|| failure(&io::ErrorKind::OutOfMemory.into()))?;
    source
        .take(most as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| failure(&e))?;
    if bytes.len() > most {
        return Err(too_long());
    }
    Ok(bytes)
}

/// A number for each temporary file this process makes, so that two writes
/// at once never share one.
static TEMPORARY: AtomicU64 = AtomicU64::new(0);

/// `Files.write`: replaces the file whole, or creates it. The text goes to a
/// temporary file beside the target, which is then renamed over it, so the
/// target is never left half written: it has its old contents or the new
/// ones. An existing file must be writable, and keeps its permissions (not
/// its other hard links or its owner); the temporary file is never readable
/// more widely than the file will be. A link is written through to the file
/// it points at, even one that doesn't exist yet. Something that isn't a
/// regular file (a device or a pipe) is written in place: replacing it
/// whole means nothing.
pub fn write(path: &Path, text: &str) -> Result<(), Failure> {
    let target = resolve_link(path);
    let existing = match fs::metadata(&target) {
        Ok(m) if m.is_dir() => return Err(Failure::NotAFile),
        Ok(m) if !m.is_file() => {
            return fs::OpenOptions::new()
                .write(true)
                .truncate(true)
                .open(&target)
                .and_then(|mut file| file.write_all(text.as_bytes()))
                .map_err(|e| failure(&e));
        }
        Ok(m) => {
            // Renaming needs only the folder's permission: ask the system
            // whether the file itself may be written, as `>` would.
            fs::OpenOptions::new()
                .write(true)
                .open(&target)
                .map_err(|e| failure(&e))?;
            Some(m.permissions())
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(failure(&e)),
    };
    let Some(name) = target.file_name() else {
        // `..` or the root: a folder.
        return Err(Failure::NotAFile);
    };
    let number = TEMPORARY.fetch_add(1, Ordering::Relaxed);
    let name = name.to_string_lossy();
    // A long name would make the temporary one too long for the system.
    let temporary = target.with_file_name(if name.len() > 200 {
        format!(".sw-{}-{number}.tmp", std::process::id())
    } else {
        format!(".{name}.{}-{number}.tmp", std::process::id())
    });
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    if existing.is_some() {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = {
        // Made and noted under one lock, so a signal's clean-up
        // ([`remove_temporaries`]) never misses one that exists.
        let mut in_hand = in_hand();
        let file = options.open(&temporary).map_err(|e| failure(&e))?;
        in_hand.push(temporary.clone());
        file
    };
    let written = (|| {
        if let Some(permissions) = existing {
            file.set_permissions(permissions)?;
        }
        file.write_all(text.as_bytes())?;
        file.sync_all()?;
        // Under the lock again: once a signal's clean-up holds it, no
        // write finishes, so the file is the old one or the new one whole
        // and the temporary it removed isn't looked for.
        let mut in_hand = in_hand();
        let renamed = fs::rename(&temporary, &target);
        if renamed.is_ok() {
            in_hand.retain(|path| *path != temporary);
        }
        renamed
    })();
    written.map_err(|e| {
        let mut in_hand = in_hand();
        let _ = fs::remove_file(&temporary);
        in_hand.retain(|path| *path != temporary);
        failure(&e)
    })
}

/// The temporary files of the writes in hand: each exists from when it is
/// made until it is renamed onto its target or removed.
static IN_HAND: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

fn in_hand() -> MutexGuard<'static, Vec<PathBuf>> {
    IN_HAND.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Removes the temporary file of each [`write`] in hand, for whoever is
/// about to let a signal end the process: without this a write cut short
/// would leave `.NAME.PID-N.tmp` beside its target for the program's next
/// run to find. The targets are untouched, so each still holds what it did
/// before its write. No write starts or finishes while the result is
/// held; hold it until the process ends. For a thread that waits for
/// signals, not for a signal handler: it takes a lock.
#[must_use]
pub fn remove_temporaries() -> impl Sized {
    let in_hand = in_hand();
    remove_each(&in_hand);
    in_hand
}

/// Removes each of `temporaries` that is there.
fn remove_each(temporaries: &[PathBuf]) {
    for temporary in temporaries {
        let _ = fs::remove_file(temporary);
    }
}

/// Where a write to `path` goes: the file a link points at, or `path`
/// itself. A link to a file that doesn't exist yet resolves to that file's
/// path, beside the link, so the write creates it and the link survives.
fn resolve_link(path: &Path) -> PathBuf {
    match fs::symlink_metadata(path) {
        Ok(m) if m.file_type().is_symlink() => {
            fs::canonicalize(path).unwrap_or_else(|_| match fs::read_link(path) {
                Ok(to) => path.parent().unwrap_or(Path::new(".")).join(to),
                Err(_) => path.to_path_buf(),
            })
        }
        _ => path.to_path_buf(),
    }
}

/// `Files.list`: the folder's entries, sorted by name. A name that isn't
/// UTF-8 is given with each bad sequence replaced by U+FFFD; a link is
/// listed as what it points at, or `Other` if that is missing.
pub fn list(path: &Path) -> Result<Vec<(String, Kind)>, Failure> {
    let mut entries = Vec::new();
    for entry in fs::read_dir(path).map_err(|e| failure(&e))? {
        let entry = entry.map_err(|e| failure(&e))?;
        let kind = fs::metadata(entry.path()).map_or(Kind::Other, |m| kind_of(&m));
        entries.push((entry.file_name().to_string_lossy().into_owned(), kind));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(entries)
}

/// `Files.info`: what is at the path, and its size in bytes (0 for a
/// folder, whose size on the host means nothing portable).
pub fn info(path: &Path) -> Result<(Kind, u64), Failure> {
    let metadata = fs::metadata(path).map_err(|e| failure(&e))?;
    let kind = kind_of(&metadata);
    let size = if kind == Kind::Folder {
        0
    } else {
        metadata.len()
    };
    Ok((kind, size))
}

/// An answer as `Files.onDisk` reads it: `Items [Number 0, …payload]` for
/// success, `Items [Number kind]` for a `FileError` that carries only the
/// path (1 `NotFound`, 2 `NotPermitted`, 3 `NotAFile`, 4 `NotAFolder`,
/// 5 `NotText`), and `Items [Number 6, Words message]` for `OtherError`. The
/// wrapper puts the operation's own path back.
fn answer(result: Result<Vec<Wire>, Failure>) -> Wire {
    let number = |n: u8| Wire::Number(n.into());
    Wire::Items(match result {
        Ok(payload) => std::iter::once(number(0)).chain(payload).collect(),
        Err(Failure::NotFound) => vec![number(1)],
        Err(Failure::NotPermitted) => vec![number(2)],
        Err(Failure::NotAFile) => vec![number(3)],
        Err(Failure::NotAFolder) => vec![number(4)],
        Err(Failure::NotText) => vec![number(5)],
        Err(Failure::Other(message)) => vec![number(6), Wire::Words(message)],
    })
}

/// `FileKind` as a number: 0 `File`, 1 `Folder`, 2 `Other`.
fn kind_number(kind: Kind) -> Wire {
    Wire::Number(
        match kind {
            Kind::File => 0u8,
            Kind::Folder => 1,
            Kind::Other => 2,
        }
        .into(),
    )
}

/// The path a `Words` names, read as [`host_path`] reads one part.
fn place(wire: &Wire) -> Option<PathBuf> {
    match wire {
        Wire::Words(text) => Some(host_path(std::slice::from_ref(text), text.starts_with('/'))),
        _ => None,
    }
}

/// The host operation `file.read`, of a path: the file's text. An argument
/// of another shape gets `Absent`, as for each of these.
pub fn read_operation(argument: Wire) -> Wire {
    let Some(path) = place(&argument) else {
        return Wire::Absent;
    };
    answer(read(&path).map(|text| vec![Wire::Words(text)]))
}

/// The host operation `file.write`, of `Items [path, Words text]`.
pub fn write_operation(argument: Wire) -> Wire {
    let Wire::Items(parts) = argument else {
        return Wire::Absent;
    };
    let [path, Wire::Words(text)] = parts.as_slice() else {
        return Wire::Absent;
    };
    let Some(path) = place(path) else {
        return Wire::Absent;
    };
    answer(write(&path, text).map(|()| Vec::new()))
}

/// The host operation `file.list`, of a path: `Items` of an
/// `Items [Words name, Number kind]` for each entry.
pub fn list_operation(argument: Wire) -> Wire {
    let Some(path) = place(&argument) else {
        return Wire::Absent;
    };
    answer(list(&path).map(|entries| {
        let entries = entries
            .into_iter()
            .map(|(name, kind)| Wire::Items(vec![Wire::Words(name), kind_number(kind)]))
            .collect();
        vec![Wire::Items(entries)]
    }))
}

/// The host operation `file.info`, of a path: its kind and its size.
pub fn info_operation(argument: Wire) -> Wire {
    let Some(path) = place(&argument) else {
        return Wire::Absent;
    };
    answer(info(&path).map(|(kind, size)| vec![kind_number(kind), Wire::Number(size.into())]))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fresh, empty folder under the system's temporary folder.
    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "stitchwort-files-{name}-{}-{}",
            std::process::id(),
            TEMPORARY.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn read_refuses_a_file_too_long_for_a_text_without_reading_it() {
        let dir = scratch("too-long");
        let file = dir.join("big");
        // A sparse file one byte over: the refusal comes from its size, so
        // nothing is read.
        let f = fs::File::create(&file).unwrap();
        f.set_len(u64::from(u32::MAX) + 1).unwrap();
        drop(f);
        assert!(matches!(read(&file), Err(Failure::Other(_))));
        fs::remove_dir_all(&dir).unwrap();
    }

    /// What a file yields decides, not the size it says it has; and only a
    /// byte past the limit is taken from one that never ends.
    #[test]
    fn a_file_that_yields_more_than_it_said_is_read_only_to_the_limit() {
        let too_long = Err(Failure::Other(crate::text::TOO_LONG.to_string()));
        let mut growing = io::repeat(b'x').take(5000);
        assert_eq!(contents(&mut growing, 3, 1000), too_long);
        assert_eq!(growing.limit(), 5000 - 1001);
        // At the limit, and with a size that is right, short or over.
        for size in [1000, 3, 0] {
            let whole = contents(&[b'x'; 1000][..], size, 1000);
            assert_eq!(whole, Ok(vec![b'x'; 1000]), "{size}");
        }
        assert_eq!(contents(&b"abc"[..], 900, 1000), Ok(b"abc".to_vec()));
        assert_eq!(contents(&b"abc"[..], 1001, 1000), too_long);
    }

    /// A file of `/proc` says it is empty and isn't.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_file_that_says_it_is_empty_is_read_whole() {
        let status = Path::new("/proc/self/status");
        assert_eq!(info(status), Ok((Kind::File, 0)));
        assert!(read(status).unwrap().starts_with("Name:"));
    }

    /// Reading a pipe nobody writes to, by its own name or a link's, answers
    /// at once, as does reading a device; a file through a link is read.
    #[cfg(unix)]
    #[test]
    fn only_a_regular_file_is_read_and_a_pipe_is_not_waited_for() {
        let dir = scratch("pipe-read");
        let pipe = dir.join("pipe");
        let made = std::process::Command::new("mkfifo").arg(&pipe).status();
        assert!(made.unwrap().success());
        std::os::unix::fs::symlink("pipe", dir.join("to-pipe")).unwrap();
        fs::write(dir.join("a.txt"), "ordinary").unwrap();
        std::os::unix::fs::symlink("a.txt", dir.join("to-a")).unwrap();
        // On a thread of its own, so that a read which waits fails the test.
        let within = |path: PathBuf| {
            let (answer, heard) = std::sync::mpsc::channel();
            std::thread::spawn(move || answer.send(read(&path)));
            heard
                .recv_timeout(std::time::Duration::from_secs(10))
                .expect("an answer, not a wait for a writer")
        };
        let refused = Err(Failure::Other(NOT_REGULAR.to_string()));
        assert_eq!(within(pipe.clone()), refused);
        assert_eq!(within(dir.join("to-pipe")), refused);
        assert_eq!(within(PathBuf::from("/dev/null")), refused);
        assert_eq!(within(dir.join("to-a")).as_deref(), Ok("ordinary"));
        assert_eq!(within(dir.clone()), Err(Failure::NotAFile));
        assert_eq!(info(&pipe), Ok((Kind::Other, 0)));
        fs::remove_dir_all(&dir).unwrap();
    }

    /// What a signal in the middle of a write leaves: the old file, and no
    /// temporary. The write is stopped where a signal's clean-up would find
    /// it, with its temporary made and noted and not yet renamed.
    #[test]
    fn a_write_cut_short_leaves_the_old_file_and_no_temporary() {
        let dir = scratch("cut-short");
        let target = dir.join("out.txt");
        write(&target, "old").unwrap();
        let temporary = dir.join(".out.txt.1-0.tmp");
        fs::write(&temporary, "half of the ne").unwrap();
        in_hand().push(temporary.clone());
        // As `remove_temporaries` does, but only to this test's own: the
        // list is the whole process's, and another test may be writing.
        {
            let mut in_hand = in_hand();
            let ours: Vec<_> = in_hand
                .extract_if(.., |path| path.starts_with(&dir))
                .collect();
            assert_eq!(ours, std::slice::from_ref(&temporary));
            remove_each(&ours);
        }
        assert!(!temporary.exists());
        assert_eq!(fs::read_to_string(&target).unwrap(), "old");
        // A write that finishes or fails notes nothing.
        write(&target, "new").unwrap();
        assert_eq!(
            write(&dir.join("missing/a.txt"), "x"),
            Err(Failure::NotFound)
        );
        assert!(in_hand().iter().all(|path| !path.starts_with(&dir)));
        assert_eq!(list(&dir).unwrap(), [("out.txt".to_string(), Kind::File)]);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn host_files_each_operation_and_error() {
        let dir = scratch("ops");
        let file = dir.join("a.txt");
        assert_eq!(read(&file), Err(Failure::NotFound));
        assert_eq!(info(&file), Err(Failure::NotFound));
        assert_eq!(list(&file), Err(Failure::NotFound));
        assert_eq!(
            write(&dir.join("missing/a.txt"), "x"),
            Err(Failure::NotFound)
        );
        write(&file, "héllo").unwrap();
        assert_eq!(read(&file).as_deref(), Ok("héllo"));
        assert_eq!(info(&file), Ok((Kind::File, 6)));
        assert_eq!(info(&dir), Ok((Kind::Folder, 0)));
        // A folder where a file is wanted, and a file where a folder is.
        assert_eq!(read(&dir), Err(Failure::NotAFile));
        assert_eq!(write(&dir, "x"), Err(Failure::NotAFile));
        assert_eq!(list(&file), Err(Failure::NotAFolder));
        assert_eq!(read(&file.join("b")), Err(Failure::NotAFolder));
        assert_eq!(write(&file.join("b"), "x"), Err(Failure::NotAFolder));
        fs::write(dir.join("bad.txt"), [0x66, 0xff, 0x6f]).unwrap();
        assert_eq!(read(&dir.join("bad.txt")), Err(Failure::NotText));
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn host_files_listing_is_sorted_and_leaves_no_temporary() {
        let dir = scratch("list");
        for name in ["b", "a", "Z", "é", "c.txt"] {
            write(&dir.join(name), name).unwrap();
        }
        fs::create_dir(dir.join("d")).unwrap();
        write(&dir.join("b"), "again").unwrap();
        let names: Vec<_> = list(&dir).unwrap();
        assert_eq!(
            names,
            [
                ("Z".to_string(), Kind::File),
                ("a".to_string(), Kind::File),
                ("b".to_string(), Kind::File),
                ("c.txt".to_string(), Kind::File),
                ("d".to_string(), Kind::Folder),
                ("é".to_string(), Kind::File),
            ]
        );
        assert_eq!(read(&dir.join("b")).as_deref(), Ok("again"));
        fs::remove_dir_all(&dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn host_files_not_permitted_and_permissions_kept() {
        use std::os::unix::fs::PermissionsExt;
        let dir = scratch("perm");
        let file = dir.join("secret.txt");
        write(&file, "x").unwrap();
        fs::set_permissions(&file, fs::Permissions::from_mode(0o640)).unwrap();
        write(&file, "y").unwrap();
        let mode = fs::metadata(&file).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o640);
        // A file that may not be written isn't replaced, whatever its folder
        // allows.
        fs::set_permissions(&file, fs::Permissions::from_mode(0o444)).unwrap();
        if fs::OpenOptions::new().write(true).open(&file).is_err() {
            assert_eq!(write(&file, "z"), Err(Failure::NotPermitted));
            assert_eq!(read(&file).as_deref(), Ok("y"));
        }
        // Running as root, nothing is refused: there's nothing to test.
        fs::set_permissions(&file, fs::Permissions::from_mode(0o000)).unwrap();
        if fs::read(&file).is_err() {
            assert_eq!(read(&file), Err(Failure::NotPermitted));
            let locked = dir.join("locked");
            fs::create_dir(&locked).unwrap();
            fs::set_permissions(&locked, fs::Permissions::from_mode(0o500)).unwrap();
            assert_eq!(write(&locked.join("a"), "x"), Err(Failure::NotPermitted));
            fs::set_permissions(&locked, fs::Permissions::from_mode(0o700)).unwrap();
        }
        fs::set_permissions(&file, fs::Permissions::from_mode(0o600)).unwrap();
        fs::remove_dir_all(&dir).unwrap();
    }

    /// A pipe is written in place, not replaced; a link to a missing file
    /// creates the file and stays a link.
    #[cfg(unix)]
    #[test]
    fn host_files_pipes_and_dangling_links_survive_a_write() {
        let dir = scratch("special");
        let pipe = dir.join("pipe");
        assert!(
            std::process::Command::new("mkfifo")
                .arg(&pipe)
                .status()
                .unwrap()
                .success()
        );
        let reader = {
            let pipe = pipe.clone();
            std::thread::spawn(move || fs::read_to_string(pipe).unwrap())
        };
        write(&pipe, "through").unwrap();
        assert_eq!(reader.join().unwrap(), "through");
        assert!(!fs::symlink_metadata(&pipe).unwrap().is_file());
        let link = dir.join("link");
        std::os::unix::fs::symlink("target.txt", &link).unwrap();
        write(&link, "made").unwrap();
        assert!(
            fs::symlink_metadata(&link)
                .unwrap()
                .file_type()
                .is_symlink()
        );
        assert_eq!(read(&dir.join("target.txt")).as_deref(), Ok("made"));
        fs::remove_dir_all(&dir).unwrap();
    }

    /// A private file stays private across a write, and a name too long to
    /// lengthen still writes (through a short temporary name).
    #[cfg(unix)]
    #[test]
    fn host_files_private_and_long_names() {
        use std::os::unix::fs::PermissionsExt;
        let dir = scratch("private");
        let file = dir.join("token");
        write(&file, "old").unwrap();
        fs::set_permissions(&file, fs::Permissions::from_mode(0o600)).unwrap();
        write(&file, "new").unwrap();
        assert_eq!(
            fs::metadata(&file).unwrap().permissions().mode() & 0o777,
            0o600
        );
        let long = dir.join("n".repeat(250));
        write(&long, "long").unwrap();
        assert_eq!(read(&long).as_deref(), Ok("long"));
        fs::remove_dir_all(&dir).unwrap();
    }

    /// A write that fails partway leaves the target as it was: here the
    /// temporary file can't be made, as a folder already has its name.
    #[test]
    fn host_files_failed_write_leaves_the_target_whole() {
        let dir = scratch("atomic");
        let file = dir.join("a.txt");
        write(&file, "old").unwrap();
        // More than the next number: another test may take some meanwhile.
        let next = TEMPORARY.load(Ordering::Relaxed);
        for number in next..next + 100 {
            let blocker = dir.join(format!(".a.txt.{}-{number}.tmp", std::process::id()));
            fs::create_dir(&blocker).unwrap();
        }
        assert!(write(&file, "new").is_err());
        assert_eq!(read(&file).as_deref(), Ok("old"));
        fs::remove_dir_all(&dir).unwrap();
    }

    /// The host operations answer in the shapes `Files.onDisk` reads, and
    /// an argument of another shape gets `Absent` and touches nothing.
    #[test]
    fn host_operations_answer_in_wires_and_refuse_other_shapes() {
        let dir = scratch("wires");
        let at = |name: &str| Wire::Words(dir.join(name).to_str().unwrap().to_string());
        let number = |n: u8| Wire::Number(n.into());
        let words = |text: &str| Wire::Words(text.to_string());

        let written = write_operation(Wire::Items(vec![at("a.txt"), words("héllo")]));
        assert_eq!(written, Wire::Items(vec![number(0)]));
        assert_eq!(
            read_operation(at("a.txt")),
            Wire::Items(vec![number(0), words("héllo")])
        );
        assert_eq!(read_operation(at("none")), Wire::Items(vec![number(1)]));
        assert_eq!(read_operation(at("")), Wire::Items(vec![number(3)]));
        assert_eq!(list_operation(at("a.txt")), Wire::Items(vec![number(4)]));
        fs::write(dir.join("bytes"), [0x66, 0xff]).unwrap();
        assert_eq!(read_operation(at("bytes")), Wire::Items(vec![number(5)]));
        let Wire::Items(nul) = read_operation(at("a\0b")) else {
            panic!("not an answer")
        };
        assert!(matches!(&nul[..], [n, Wire::Words(_)] if *n == number(6)));
        assert_eq!(
            list_operation(at("")),
            Wire::Items(vec![
                number(0),
                Wire::Items(vec![
                    Wire::Items(vec![words("a.txt"), number(0)]),
                    Wire::Items(vec![words("bytes"), number(0)]),
                ])
            ])
        );
        assert_eq!(
            info_operation(at("a.txt")),
            Wire::Items(vec![number(0), number(0), number(6)])
        );
        assert_eq!(
            info_operation(at("")),
            Wire::Items(vec![number(0), number(1), number(0)])
        );

        for wrong in [
            Wire::Absent,
            number(1),
            Wire::Bytes(b"b.txt".to_vec()),
            Wire::Items(vec![]),
            Wire::Items(vec![at("b.txt")]),
            Wire::Items(vec![at("b.txt"), number(1)]),
            Wire::Items(vec![number(1), words("x")]),
            Wire::Items(vec![at("b.txt"), words("x"), words("y")]),
        ] {
            assert_eq!(write_operation(wrong.clone()), Wire::Absent, "{wrong:?}");
            if !matches!(wrong, Wire::Words(_)) {
                assert_eq!(read_operation(wrong.clone()), Wire::Absent);
                assert_eq!(list_operation(wrong.clone()), Wire::Absent);
                assert_eq!(info_operation(wrong), Wire::Absent);
            }
        }
        assert!(!dir.join("b.txt").exists());
        fs::remove_dir_all(&dir).unwrap();
    }

    /// A path arrives as one text, read as `host_path` reads a path's parts.
    #[test]
    fn a_path_in_a_wire_is_read_as_its_parts_are() {
        let place = |text: &str| place(&Wire::Words(text.to_string())).unwrap();
        assert_eq!(place("."), PathBuf::from("."));
        assert_eq!(place(""), PathBuf::from("."));
        assert_eq!(place("/"), PathBuf::from("/"));
        assert_eq!(place("a/b"), PathBuf::from("a/b"));
        assert_eq!(place("/a//./b/"), PathBuf::from("/a/b"));
        assert_eq!(place("../a"), PathBuf::from("../a"));
    }
}
