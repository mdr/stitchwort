//! Helpers shared by the CLI's test binaries.

#![allow(dead_code)] // each test binary uses some of these

use std::path::{Path, PathBuf};
use std::process::Command;

/// The test binary's `stitchwort` command for `subcommand`, with the
/// runner `STITCHWORT_TEST_RUN` asks for added after `run` and `build`:
/// unset leaves them as they are (native code, by default); `machine`
/// adds `--machine`; `native` adds `--native` (native code or an error).
/// See docs/testing.md.
///
/// Use [`cli_plain`] for a run that names its own backend (`--js`,
/// `--reference`, `--machine`) or needs the machine (`--profile`,
/// `--alloc-trace`): `--native` and `--machine` conflict with those.
pub fn cli(subcommand: &str) -> Command {
    let mut command = cli_plain(subcommand);
    if matches!(subcommand, "run" | "build") {
        match test_run() {
            TestRun::Default => {}
            TestRun::Machine => {
                command.arg("--machine");
            }
            TestRun::Native => {
                command.arg("--native");
            }
        }
    }
    command
}

/// [`cli`] with `flags` after the subcommand, except that a run which names
/// its own backend (`--js`, `--reference`, `--native`, `--machine`) or needs the machine
/// (`--profile`, `--alloc-trace`) stays as written.
pub fn cli_with(subcommand: &str, flags: &[&str]) -> Command {
    let own = |flag: &&str| {
        matches!(
            *flag,
            "--js" | "--reference" | "--native" | "--machine" | "--profile" | "--alloc-trace"
        )
    };
    let mut command = if flags.iter().any(own) {
        cli_plain(subcommand)
    } else {
        cli(subcommand)
    };
    command.args(flags);
    command
}

/// The test binary's `stitchwort` command for `subcommand`, whatever
/// `STITCHWORT_TEST_RUN` says.
pub fn cli_plain(subcommand: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
    command.arg(subcommand);
    command
}

/// What `STITCHWORT_TEST_RUN` asks for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TestRun {
    /// Unset: no runner flag, as a user types it.
    Default,
    /// `machine`: `--machine`.
    Machine,
    /// `native`: `--native`.
    Native,
}

/// `STITCHWORT_TEST_RUN`. Anything but `native` and `machine` is a typo,
/// and fails rather than quietly testing something else.
pub fn test_run() -> TestRun {
    match std::env::var("STITCHWORT_TEST_RUN").as_deref() {
        Err(_) | Ok("") => TestRun::Default,
        Ok("machine") => TestRun::Machine,
        Ok("native") => TestRun::Native,
        Ok(other) => panic!("STITCHWORT_TEST_RUN={other}: expected `native` or `machine`"),
    }
}

/// Whether a plain `run` of [`cli`] runs native code: `native`, or unset
/// in a build with the `native` feature (without it the default is the
/// machine).
pub fn native_wanted() -> bool {
    match test_run() {
        TestRun::Native => true,
        TestRun::Machine => false,
        TestRun::Default => cfg!(feature = "native"),
    }
}

/// Every name `EXAMPLES` can match: the `.sw` files in every folder under
/// `examples/` (except `examples/projects`), and every project folder under
/// `examples/projects/*/`.
///
/// Every test binary checks its filter against this same set, so a part that
/// names an example another binary sweeps still counts here.
pub fn all_names() -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut names = Vec::new();
    sw_files(&root, &mut names);
    let Ok(kinds) = std::fs::read_dir(root.join("projects")) else {
        return names;
    };
    for kind in kinds {
        let kind = kind.expect("readable directory entry").path();
        let Ok(projects) = std::fs::read_dir(kind) else {
            continue;
        };
        names.extend(
            projects
                .map(|entry| entry.expect("readable directory entry").path())
                .filter(|path| path.is_dir())
                // `.stitchwort/` (the cache `stitchwort check` keeps) is not a project.
                .filter(|path| !path.file_name().unwrap().to_string_lossy().starts_with('.'))
                .map(|path| path.file_name().unwrap().to_string_lossy().into_owned()),
        );
    }
    names
}

/// Adds the `.sw` file names under `dir` to `names`, recursively, skipping
/// `examples/projects` (projects match by folder name instead).
fn sw_files(dir: &Path, names: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries {
        let path = entry.expect("readable directory entry").path();
        if path.is_dir() {
            if path.file_name().is_some_and(|name| name == "projects") {
                continue;
            }
            sw_files(&path, names);
        } else if path.extension().is_some_and(|ext| ext == "sw") {
            names.push(path.file_name().unwrap().to_string_lossy().into_owned());
        }
    }
}

/// An empty folder for one test, this process's own, since two runs of the
/// tests may overlap; removed when this is dropped.
pub struct Temporary(pub PathBuf);

impl Temporary {
    pub fn new(name: &str) -> Temporary {
        let name = format!("{name}-{}", std::process::id());
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("make the test's folder");
        Temporary(dir)
    }
}

impl Drop for Temporary {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The non-empty parts of an `EXAMPLES` filter, in order.
fn parts(filter: &str) -> impl Iterator<Item = &str> {
    filter
        .split(',')
        .map(str::trim)
        .filter(|part| !part.is_empty())
}

/// `EXAMPLES` parts that match no example, beside parts that do. The test
/// runs what the others name, then fails here for these, when it returns: a
/// passing test's output isn't shown, so a warning alone would be missed.
#[must_use = "the test fails for the unknown names when this is dropped"]
pub struct UnknownNames(Option<String>);

impl Drop for UnknownNames {
    fn drop(&mut self) {
        if let Some(message) = self.0.take()
            && !std::thread::panicking()
        {
            panic!("{message}\nNothing else failed in this test.");
        }
    }
}

/// Fails when `EXAMPLES` is set and one of its parts matches none of `names`:
/// at once if no part matches, otherwise when the result is dropped, so keep
/// it to the end of the test.
///
/// `EXAMPLES` keeps the names containing a part, so a part that matches
/// nothing runs no tests and passes silently: the nearest names turn a typo
/// into a failure that says what it meant. `names` is every name the binary
/// would check, so a part that only matches in another test's sweep still
/// counts.
pub fn check_examples_env(names: &[String], noun: &str) -> UnknownNames {
    let filter = std::env::var("EXAMPLES").unwrap_or_default();
    unknown_names(&filter, names, noun)
}

/// [`check_examples_env`] for the filter `filter`.
pub fn unknown_names(filter: &str, names: &[String], noun: &str) -> UnknownNames {
    let message = filter_error(filter, names, noun);
    if let Some(message) = &message {
        let some_match = parts(filter).any(|part| names.iter().any(|name| name.contains(part)));
        assert!(some_match, "{message}");
        // Said now too: a failing example ends the test before the drop.
        eprintln!("{message}");
    }
    UnknownNames(message)
}

/// The message to fail with when an `EXAMPLES` part matches none of `names`,
/// or `None` when every non-empty part matches at least one. A filter of
/// commas and spaces alone would pick nothing, so it's an error too.
pub fn filter_error(filter: &str, names: &[String], noun: &str) -> Option<String> {
    if !filter.is_empty() && parts(filter).next().is_none() {
        return Some(format!("EXAMPLES={filter:?} names no example"));
    }
    let missing: Vec<&str> = parts(filter)
        .filter(|part| !names.iter().any(|name| name.contains(part)))
        .collect();
    if missing.is_empty() {
        return None;
    }
    let suggestion = |part: &str| {
        let nearest = nearest_names(part, names);
        if nearest.is_empty() {
            String::new()
        } else {
            format!(" (did you mean {}?)", quoted(&nearest))
        }
    };
    let what = match missing.as_slice() {
        [part] if filter.trim() == *part => {
            format!("EXAMPLES={filter} matches no example{}", suggestion(part))
        }
        [part] => format!(
            "EXAMPLES={filter} has a part that matches no example: `{part}`{}",
            suggestion(part)
        ),
        parts => {
            let clauses: Vec<String> = parts
                .iter()
                .map(|part| format!("`{part}`{}", suggestion(part)))
                .collect();
            format!(
                "EXAMPLES={filter} has parts that match no example: {}",
                clauses.join(", ")
            )
        }
    };
    Some(format!("{what}; EXAMPLES filters by {noun}"))
}

/// The `limit` `names` closest to `part`, nearest first.
fn nearest_names<'a>(part: &str, names: &'a [String]) -> Vec<&'a str> {
    let mut ranked: Vec<(&str, usize)> = names
        .iter()
        .map(|name| (name.as_str(), distance(part, name)))
        .collect();
    ranked.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(b.0)));
    ranked.into_iter().map(|(name, _)| name).take(3).collect()
}

/// The edit distance between `a` and `b`, in characters.
fn distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut previous: Vec<usize> = (0..=b.len()).collect();
    let mut current = vec![0; b.len() + 1];
    for (i, ca) in a.iter().enumerate() {
        current[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let substitution = previous[j] + usize::from(ca != cb);
            current[j + 1] = (previous[j + 1] + 1).min(current[j] + 1).min(substitution);
        }
        std::mem::swap(&mut previous, &mut current);
    }
    previous[b.len()]
}

/// `` `a`, `b` or `c` ``, for a message.
fn quoted(names: &[&str]) -> String {
    match names {
        [] => String::new(),
        [only] => format!("`{only}`"),
        [first, second] => format!("`{first}` or `{second}`"),
        _ => {
            let (last, rest) = names.split_last().unwrap();
            let rest: Vec<String> = rest.iter().map(|name| format!("`{name}`")).collect();
            format!("{} or `{last}`", rest.join(", "))
        }
    }
}
