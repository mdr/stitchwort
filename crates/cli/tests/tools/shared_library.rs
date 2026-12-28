//! The library's cache that all folders share (SW-8249), with the built
//! command: what a check in one folder leaves for one in another, and what
//! must not be shared.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

/// A program that uses six of the library's files.
const SORTED: &str =
    "def sorted: List Nat := [3, 1, 2].sort\n\ntest \"sorted\" := sorted = [1, 2, 3]\n";

/// A new folder, removed when dropped, with a shared cache of its own in it.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let name = format!("stitchwort-shared-library-{name}-{}", std::process::id());
        let folder = std::env::temp_dir().join(name);
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        Scratch(folder)
    }

    fn library(&self) -> PathBuf {
        self.0.join("library")
    }

    /// `stitchwort ARGS` in the folder `project`, which has `program` in
    /// `probe.sw`.
    fn command(&self, project: &str, program: &str, args: &[&str]) -> Command {
        let folder = self.0.join(project);
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join("probe.sw"), program).unwrap();
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        command
            .args(args)
            .current_dir(&folder)
            .env("STITCHWORT_LIBRARY_CACHE", self.library())
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        command
    }

    fn run(&self, project: &str, program: &str, args: &[&str]) -> Ran {
        Ran::from(self.command(project, program, args).output().unwrap())
    }

    /// The names of the library files with an entry in the shared folders.
    fn entries(&self) -> BTreeSet<String> {
        let folders = std::fs::read_dir(self.library()).into_iter().flatten();
        folders
            .flatten()
            .flat_map(|folder| std::fs::read_dir(folder.path()).into_iter().flatten())
            .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
            .filter(|name| name.starts_with("std."))
            .collect()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct Ran {
    ok: bool,
    said: String,
}

impl From<Output> for Ran {
    fn from(output: Output) -> Ran {
        let text = [output.stdout, output.stderr].concat();
        Ran {
            ok: output.status.success(),
            said: String::from_utf8_lossy(&text).into_owned(),
        }
    }
}

impl Ran {
    /// How many library files `--timings` says were `state`: `cached` or
    /// `cache miss`.
    fn files(&self, state: &str) -> usize {
        let state = format!("({state})");
        (self.said.lines())
            .filter(|line| line.starts_with("std/") && line.contains(&state))
            .count()
    }
}

const CHECK: [&str; 3] = ["check", "--timings", "probe.sw"];

/// The library entries in a project's own cache.
fn own_entries(folder: &Path) -> usize {
    (std::fs::read_dir(folder.join("check"))
        .into_iter()
        .flatten()
        .flatten())
    .filter(|entry| entry.file_name().to_string_lossy().contains("-std."))
    .count()
}

/// The first command in a second folder checks nothing of the library, and
/// neither folder has any of it. `test` finds what `check` left.
#[test]
fn a_second_folder_starts_with_the_library_checked() {
    let scratch = Scratch::new("second");
    let first = scratch.run("one", SORTED, &CHECK);
    assert!(first.ok && first.files("cache miss") > 0, "{}", first.said);
    let second = scratch.run("two", SORTED, &CHECK);
    assert!(second.ok, "{}", second.said);
    assert_eq!(second.files("cache miss"), 0, "{}", second.said);
    assert_eq!(second.files("cached"), first.files("cache miss"));
    let before = scratch.entries();
    let tested = scratch.run("three", SORTED, &["test", "probe.sw"]);
    assert!(tested.ok, "{}", tested.said);
    assert_eq!(
        scratch.entries(),
        before,
        "`test` checked a library file again"
    );
    for project in ["one", "two", "three"] {
        let own = scratch.0.join(project).join(".stitchwort/cache");
        assert!(own.is_dir());
        assert_eq!(own_entries(&own), 0, "{project}");
    }
}

/// Three copies of the library, two that declare the same names with other
/// definitions and one that lacks a name: a program gets the verdict of its
/// own library whichever was checked before, and after one round each copy's
/// files are all there.
#[test]
fn copies_of_the_library_that_differ_never_mix() {
    let scratch = Scratch::new("copies");
    let program = "import Std (Nat)\n\ntheorem probe: Nat.sharedCacheProbe 1 = 1 := byComputing\n";
    let standard = Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
    let copies = [
        ("same", Some("n"), true),
        ("next", Some("n + 1"), false),
        ("without", None, false),
    ];
    for (name, body, _) in copies {
        let copy = scratch.0.join(name);
        crate::std_dir::copy_tree(&standard, &copy);
        if let Some(body) = body {
            let file = copy.join("Nat/Iterate.sw");
            let text = std::fs::read_to_string(&file).unwrap();
            let added = format!("{text}\ndef Nat.sharedCacheProbe (n: Nat): Nat := {body}\n");
            std::fs::write(&file, added).unwrap();
        }
    }
    let mut said = Vec::new();
    for round in 0..2 {
        for (at, (name, _, passes)) in copies.into_iter().enumerate() {
            let library = scratch.0.join(name);
            let mut command = scratch.command("project", program, &CHECK);
            let ran = Ran::from(command.env("STITCHWORT_STD_DIR", library).output().unwrap());
            assert_eq!(ran.ok, passes, "{name}, round {round}:\n{}", ran.said);
            let errors: Vec<String> = (ran.said.lines())
                .take_while(|line| !line.starts_with("unit "))
                .map(str::to_string)
                .collect();
            if round == 0 {
                said.push(errors);
            } else {
                assert_eq!(ran.files("cache miss"), 0, "{name}:\n{}", ran.said);
                assert_eq!(errors, said[at], "{name}: the messages differ");
            }
        }
    }
}

/// A check killed part way leaves the library files that it finished, and
/// the next one, in another folder, checks only the rest.
#[test]
fn a_stopped_check_leaves_what_it_finished() {
    let scratch = Scratch::new("stopped");
    let mut child = scratch.command("one", SORTED, &CHECK).spawn().unwrap();
    while scratch.entries().is_empty() && child.try_wait().unwrap().is_none() {
        std::thread::sleep(std::time::Duration::from_millis(1));
    }
    child.kill().unwrap();
    assert!(!child.wait().unwrap().success(), "it was over too soon");
    let finished = scratch.entries().len();
    let next = scratch.run("two", SORTED, &CHECK);
    assert!(next.ok, "{}", next.said);
    assert!(
        finished > 0 && next.files("cached") >= finished,
        "{}",
        next.said
    );
    assert!(
        next.files("cache miss") > 0,
        "it had finished: {}",
        next.said
    );
}

/// Checks that start together in new folders each pass, and leave one whole
/// library.
#[test]
fn two_checks_at_once_fill_one_cache() {
    let scratch = Scratch::new("at-once");
    let start = |project| scratch.command(project, SORTED, &CHECK).spawn().unwrap();
    let running = ["one", "two"].map(start);
    for child in running {
        let ran = Ran::from(child.wait_with_output().unwrap());
        assert!(ran.ok, "{}", ran.said);
    }
    let after = scratch.run("three", SORTED, &CHECK);
    assert!(after.ok, "{}", after.said);
    assert_eq!(after.files("cache miss"), 0, "{}", after.said);
}

/// `--no-cache` neither reads nor writes the shared cache, `--cache-dir`
/// keeps the library in the folder it names, and `--no-project-cache` has it
/// from the shared one.
#[test]
fn the_cache_flags_keep_their_meaning() {
    let scratch = Scratch::new("flags");
    let ran = scratch.run("one", SORTED, &["check", "--no-cache", "probe.sw"]);
    assert!(ran.ok, "{}", ran.said);
    let ran = scratch.run("one", SORTED, &["check", "--cache-dir", "mine", "probe.sw"]);
    assert!(ran.ok, "{}", ran.said);
    assert!(own_entries(&scratch.0.join("one/mine")) > 0);
    assert!(!scratch.library().exists(), "neither uses the shared cache");
    for (project, missed) in [("two", true), ("three", false)] {
        let args = ["check", "--no-project-cache", "--timings", "probe.sw"];
        let ran = scratch.run(project, SORTED, &args);
        assert!(ran.ok, "{}", ran.said);
        assert_eq!(ran.files("cache miss") > 0, missed, "{}", ran.said);
    }
}

/// `check` reads the library that a command recording positions left
/// (`check --index`, as the editor), and says what it says with entries of its
/// own: warnings, an error and lints. The other way round, the command that
/// records positions checks the library again (SW-8974).
#[test]
fn a_check_reads_the_entries_that_hold_positions_too_and_not_the_other_way_round() {
    let program = "import Std (List)\n\ndef five: List Nat := List.range 1 5\n\n\
                   def wrong: Nat := five\n";
    let index = ["check", "--index", "index.json", "--timings", "probe.sw"];
    let without_times = |ran: &Ran| {
        let said = ran
            .said
            .lines()
            .take_while(|line| !line.starts_with("unit "));
        said.map(str::to_string).collect::<Vec<_>>()
    };
    let positions_first = Scratch::new("positions-first");
    let left = positions_first.run("one", program, &index);
    let loaded = left.files("cache miss");
    assert!(loaded > 0, "{}", left.said);
    let entries = positions_first.entries();
    let after = positions_first.run("two", program, &CHECK);
    assert_eq!(after.files("cache miss"), 0, "{}", after.said);
    assert_eq!(after.files("cached"), loaded, "{}", after.said);
    assert_eq!(positions_first.entries(), entries);

    let check_first = Scratch::new("check-first");
    let own = check_first.run("one", program, &CHECK);
    assert_eq!(own.files("cache miss"), loaded, "{}", own.said);
    assert!(own.said.contains("E-TYPE-MISMATCH"), "{}", own.said);
    assert_eq!(without_times(&after), without_times(&own));
    let indexed = check_first.run("two", program, &index);
    assert_eq!(indexed.files("cache miss"), loaded, "{}", indexed.said);
    let read = |scratch: &Scratch, project: &str| {
        std::fs::read_to_string(scratch.0.join(project).join("index.json")).unwrap()
    };
    assert_eq!(read(&check_first, "two"), read(&positions_first, "one"));
    for scratch in [&positions_first, &check_first] {
        let lints = scratch.run("three", program, &["lint", "probe.sw"]);
        assert!(lints.said.contains("as the range"), "{}", lints.said);
    }
}

/// Where the shared folder can't be made (no home folder, or one that can't
/// be written to), the project's own cache has the library, and the command
/// says nothing about it.
#[test]
fn without_a_home_the_project_keeps_the_library() {
    let scratch = Scratch::new("homeless");
    std::fs::write(scratch.0.join("file"), "not a folder").unwrap();
    for (project, home) in [("none", None), ("unwritable", Some(scratch.0.join("file")))] {
        let mut command = scratch.command(project, SORTED, &["check", "probe.sw"]);
        for name in ["STITCHWORT_LIBRARY_CACHE", "XDG_CACHE_HOME", "HOME"] {
            command.env_remove(name);
        }
        command.envs(home.map(|home| ("HOME", home)));
        let ran = Ran::from(command.output().unwrap());
        assert!(ran.ok, "{}", ran.said);
        assert_eq!(ran.said, "checked probe.sw\n");
        assert!(own_entries(&scratch.0.join(project).join(".stitchwort/cache")) > 0);
    }
}
