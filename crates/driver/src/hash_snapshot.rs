//! What the hash snapshots hold (`tests/library/hash_stability.rs`): the
//! hash of every declaration an accepted example adds, and of every one in
//! the library. The test and `stitchwort dev hashes`, which prints and
//! records the same lines with no test binary (SW-8743), both make them
//! here.

use std::path::{Path, PathBuf};

use stitchwort_core::hash::{ContentHash, data_hash, def_hash};
use stitchwort_core::{DataId, DefId};
use stitchwort_syntax::Diagnostic;

use crate::driver::{Session, test_std_cache_dir};
use crate::project::{DiskFiles, Target};
use crate::rewind::Mark;

/// Stack for a thread that makes the lines. It bounds how deep a program may
/// go, so the test and the command have the same.
pub const STACK: usize = 16 * 1024 * 1024;

/// The lines of the declarations of `session` from data type `first_data` and
/// definition `first_def` on: data types first, then definitions, each in
/// declaration order.
pub fn lines(session: &Session, first_data: usize, first_def: usize) -> String {
    let show = |hash: stitchwort_core::budget::Result<Option<ContentHash>>| match hash {
        Ok(Some(hash)) => hash.hex(),
        _ => "<none>".to_string(),
    };
    let g = &session.elab.ev();
    let mut out = String::new();
    for i in first_data..g.env.datas().len() {
        let h = show(data_hash(g, DataId(i)));
        out += &format!("data {} {h}\n", g.env.datas()[i].path());
    }
    for i in first_def..g.env.defs().len() {
        let h = show(def_hash(g, DefId(i)));
        out += &format!("{} {h}\n", g.env.defs()[i].path());
    }
    out
}

/// The library's lines: every declaration of the core and of each library
/// file, which `session` must have loaded and nothing more. Sorted by name,
/// so that moving a declaration between files leaves them as they are
/// (docs/proposals/std-library.md §4.8).
pub fn library_lines(session: &Session) -> String {
    let text = lines(session, 0, 0);
    let mut sorted: Vec<&str> = text.lines().collect();
    sorted.sort_by_key(|l| {
        (
            !l.starts_with("data "),
            l.strip_prefix("data ").unwrap_or(l).to_string(),
        )
    });
    sorted.join("\n") + "\n"
}

/// Whether `a` and `b` are the same lines but for where the library's time
/// functions and copy helpers stand among them, and blank space at the end.
/// A program that is checked, as one is for its lines ([`Worker`]), makes
/// each as the first declaration that names it comes up; a project replayed
/// from a check cache makes all it asked for first, and a snapshot may have
/// been recorded from such a replay (SW-9107). That each is there as often,
/// with its hash, still counts, and so does the order of every other line.
pub fn same_but_for_library_times(a: &str, b: &str) -> bool {
    let parts = |lines: &str| {
        let (mut times, others): (Vec<String>, Vec<String>) = (lines.trim_end().lines())
            .map(str::to_string)
            .partition(|line| is_library_time(line));
        times.sort_unstable();
        (times, others)
    };
    parts(a) == parts(b)
}

/// Whether a line is of a time function (`Std.List.reverse.time`,
/// `.failTime`) or a copy helper (`f.%copy0`) of a library definition.
fn is_library_time(line: &str) -> bool {
    let path = line.rsplit_once(' ').map_or(line, |(path, _)| path);
    let last = path.rsplit_once('.').map_or(path, |(_, last)| last);
    path.starts_with("Std.") && (last == "time" || last == "failTime" || last.starts_with("%copy"))
}

/// The helpers made twice under one name, which is a fault: a `match` or
/// lifted proof admitted early keeps its name when the body is retried.
pub fn helpers_made_twice(lines: &str) -> Vec<&str> {
    let mut names: Vec<&str> = lines
        .lines()
        .filter_map(|l| Some(l.rsplit_once(' ')?.0))
        .filter(|n| n.contains(".%"))
        .collect();
    names.sort_unstable();
    names
        .windows(2)
        .filter(|w| w[0] == w[1])
        .map(|w| w[0])
        .collect()
}

/// A program whose declarations are hashed: a file, or a project's folder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Example {
    pub path: PathBuf,
    /// Its snapshot's name, after `library__hash_stability__`: for a file of
    /// `examples/accept` or `examples/extract` and a project folder of
    /// `examples/projects/accept`, by the folders' names alone.
    pub snapshot: Option<String>,
}

impl Example {
    /// The program at `path`, whose folders are those the path names: an
    /// absolute path says them all.
    pub fn at(path: &Path) -> Example {
        let folder = |up: usize| path.ancestors().nth(up)?.file_name()?.to_str();
        let folders = (folder(1), folder(2), folder(3));
        let is_file = path.extension().is_some_and(|e| e == "sw");
        let stem = path.file_stem().unwrap_or_default().to_string_lossy();
        let name = path.file_name().unwrap_or_default().to_string_lossy();
        let snapshot = match folders {
            (Some("accept"), Some("examples"), _) if is_file => Some(stem.to_string()),
            (Some("extract"), Some("examples"), _) if is_file => Some(format!("extract-{stem}")),
            (Some("accept"), Some("projects"), Some("examples")) if !is_file => {
                Some(format!("project-{name}"))
            }
            _ => None,
        };
        let path = path.to_path_buf();
        Example { path, snapshot }
    }

    fn load(&self, session: &mut Session) -> Result<(), Vec<Diagnostic>> {
        if self.path.is_dir() {
            let name = self.path.file_name().unwrap_or_default().to_string_lossy();
            let root = self.path.clone();
            return session
                .load_project(&DiskFiles { root }, &name, &Target::Everything)
                .map(|_| ());
        }
        let file = self.path.display().to_string();
        let text = std::fs::read_to_string(&self.path).map_err(|e| {
            vec![Diagnostic::error(
                "E-IO",
                format!("can't read `{file}`: {e}"),
            )]
        })?;
        session.load(&file, &text).map(|_| ())
    }
}

/// Where a [`Worker`] gets the library's files.
#[derive(Clone)]
pub enum Library {
    /// Checked from source.
    Source,
    /// The tests' cache.
    TestCache,
    /// A cache in this folder, which no session with another stack shares:
    /// writing an entry evicts the one another stack's key has.
    Cache(PathBuf),
}

/// The lines of many examples, one after another on one thread: its sessions
/// are made when first needed, and rewound for each example, which gives
/// exactly what a new session does (the rewind tests). Only the library is
/// ever read from a cache: a program is checked each time.
pub struct Worker {
    library: Library,
    used_files_only: bool,
    named: Option<(Session, Mark)>,
    eager: Option<(Session, Mark)>,
}

impl Worker {
    /// `used_files_only` answers with [`Worker::named_lines`] where it can:
    /// seconds for a few examples, where loading the whole library first may
    /// take minutes.
    pub fn new(library: Library, used_files_only: bool) -> Worker {
        Worker {
            library,
            used_files_only,
            named: None,
            eager: None,
        }
    }

    /// The lines of the declarations `example` adds to a session with every
    /// library file loaded, or why it doesn't load.
    pub fn lines(&mut self, example: &Example) -> Result<String, Vec<Diagnostic>> {
        if self.used_files_only
            && let Some(lines) = self.named_lines(example)?
        {
            return Ok(lines);
        }
        if self.eager.is_none() {
            let mut session = self.eager_session()?;
            let mark = session.mark();
            self.eager = Some((session, mark));
        }
        let (session, mark) = self.eager.as_mut().expect("made above");
        // Every library file loaded first, so the lines are the program's own.
        session.rewind(mark);
        added_lines(session, example)
    }

    /// Of all the programs whose lines were made so far (a rewind leaves the
    /// counts): how many of their namespaces were checked, and how many
    /// replayed from a check cache, which should be none.
    #[doc(hidden)]
    pub fn checked_and_replayed(&self) -> (usize, usize) {
        let sessions = [&self.named, &self.eager];
        let stats = (sessions.into_iter().flatten())
            .map(|(session, _)| session.elab.check_cache_stats())
            .map(|stats| (stats.namespace_misses, stats.namespace_hits));
        stats.fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1))
    }

    fn eager_session(&self) -> Result<Session, Vec<Diagnostic>> {
        match &self.library {
            Library::Source => Ok(Session::eager_from_source_for_stack(STACK)),
            Library::TestCache => {
                let mut session = Session::eager_for_stack(STACK);
                // Its cache answers for a project's namespaces too, from an
                // entry that an earlier run wrote (SW-9111).
                let folder = test_std_cache_dir(session.elab.options.limits.stack);
                session.use_library_check_cache(&folder);
                Ok(session)
            }
            Library::Cache(_) => {
                let mut session = self.lazy_session()?;
                session.elab.load_all_libraries()?;
                Ok(session)
            }
        }
    }

    /// A session that loads library files as they are needed.
    fn lazy_session(&self) -> Result<Session, Vec<Diagnostic>> {
        let mut session = Session::try_for_stack(STACK).map_err(|fault| fault.diagnostics)?;
        match &self.library {
            Library::Source => {}
            // The folder the eager sessions use too: they name it by the
            // session's limit, not the thread's stack.
            Library::TestCache => {
                let folder = test_std_cache_dir(session.elab.options.limits.stack);
                session.use_library_check_cache(&folder);
                session.take_library_from_full_test_cache(&test_std_cache_dir);
            }
            Library::Cache(folder) => session.use_library_check_cache(folder),
        }
        Ok(session)
    }

    /// [`Worker::lines`] without the rest of the library: loads the program
    /// to see which library files it uses, then rewinds, loads those, and
    /// loads it again. The program itself is always checked.
    ///
    /// `None` where this could differ from the whole library's answer: a
    /// library or core declaration made on demand (`List.filter.eq1`,
    /// `Nat.decLessThan.time`) is among the lines. Some library file the
    /// program doesn't use may make it too, and then it isn't the program's.
    /// With none among them there is none in the whole library's answer
    /// either: what these files haven't made, the program would have to.
    ///
    /// Otherwise the program's own declarations, and whether it loads, are
    /// the same (`std_library`'s `lazy_loading_changes_nothing_for_…`).
    fn named_lines(&mut self, example: &Example) -> Result<Option<String>, Vec<Diagnostic>> {
        if self.named.is_none() {
            let mut session = self.lazy_session()?;
            let mark = session.mark();
            self.named = Some((session, mark));
        }
        let (session, mark) = self.named.as_mut().expect("made above");
        session.rewind(mark);
        example.load(session)?;
        let used = session.elab.loaded_library_files();
        session.rewind(mark);
        session.elab.check_library_targets(&used)?;
        let lines = added_lines(session, example)?;
        let own = |line: &str| !line.contains("Std.");
        Ok(lines.lines().all(own).then_some(lines))
    }
}

/// The lines of the declarations `example` adds to `session`.
fn added_lines(session: &mut Session, example: &Example) -> Result<String, Vec<Diagnostic>> {
    let (d, f) = (
        session.elab.kernel.env.datas().len(),
        session.elab.kernel.env.defs().len(),
    );
    example.load(session)?;
    Ok(lines(session, d, f))
}

/// A snapshot file of the hash tests, which `insta` reads and writes for them.
pub struct Snapshot {
    pub path: PathBuf,
}

impl Snapshot {
    /// The snapshot `name` (`prelude`, or an [`Example::snapshot`]) of the
    /// checkout at `root`.
    pub fn named(root: &Path, name: &str) -> Snapshot {
        let file = format!("library__hash_stability__{name}.snap");
        let folder = root.join("crates/driver/tests/library/snapshots");
        Snapshot {
            path: folder.join(file),
        }
    }

    /// The lines it holds, or `None` if there is no such file.
    pub fn lines(&self) -> std::io::Result<Option<String>> {
        Ok(self.parts()?.map(|(_, lines)| lines))
    }

    /// Its head, up to and with the second `---`, and its lines.
    fn parts(&self) -> std::io::Result<Option<(String, String)>> {
        let text = match std::fs::read_to_string(&self.path) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e),
        };
        let mark = "\n---\n";
        let Some(at) = text.find(mark) else {
            return Err(std::io::Error::other("it isn't a snapshot"));
        };
        let (head, lines) = text.split_at(at + mark.len());
        Ok(Some((head.to_string(), lines.to_string())))
    }

    /// Whether it holds `lines`, but for what
    /// [`same_but_for_library_times`] leaves free.
    pub fn holds(&self, lines: &str) -> std::io::Result<bool> {
        let held = self.lines()?;
        Ok(held.is_some_and(|held| same_but_for_library_times(&held, lines)))
    }

    /// The lines to compare with it exactly, as `insta` does: its own where
    /// it holds `lines`, otherwise `lines`, whose difference is then shown
    /// or recorded.
    pub fn as_recorded(&self, lines: String) -> std::io::Result<String> {
        Ok(match self.lines()? {
            Some(held) if same_but_for_library_times(&held, &lines) => held,
            _ => lines,
        })
    }

    /// Records `lines`, keeping the head of a file that is there.
    pub fn record(&self, lines: &str) -> std::io::Result<()> {
        let head = self.parts()?.map(|(head, _)| head).unwrap_or_else(|| {
            "---\nsource: crates/driver/tests/library/hash_stability.rs\nexpression: lines\n---\n"
                .to_string()
        });
        std::fs::write(&self.path, format!("{head}{}\n", lines.trim_end()))
    }
}
