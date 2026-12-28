//! Every environment variable the code reads is in the table in
//! `docs/testing.md` ("Every STITCHWORT_ environment variable", SW-7355), and
//! every row names one the code reads; `stitchwort dev env` prints the table.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

const PREFIX: &str = "STITCHWORT_";

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The `STITCHWORT_…` names in `text`; with `quoted`, only those that are a
/// whole string literal, which is how Rust reads one.
fn names_in(text: &str, quoted: bool) -> Vec<String> {
    let mut found = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find(PREFIX) {
        let start = from + at;
        let tail = &text[start..];
        let len = tail
            .find(|c: char| !(c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_'))
            .unwrap_or(tail.len());
        let name = &tail[..len];
        let wrapped = text[..start].ends_with('"') && tail[len..].starts_with('"');
        // A name ending in `_` is a prefix in prose (`STITCHWORT_*`), not a switch.
        if (wrapped || !quoted) && len > PREFIX.len() && !name.ends_with('_') {
            found.push(name.to_string());
        }
        from = start + len.max(1);
    }
    found
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("read a folder").flatten() {
        let path = entry.path();
        if path.is_dir() {
            if entry.file_name() != "target" {
                rust_files(&path, out);
            }
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

/// What the code reads: string literals in `crates/**/*.rs`, and any mention
/// in `Taskfile.yml` and the scripts directly in `dev/` (the memory guard and
/// the tier scripts read theirs from the shell's environment).
fn read_by_the_code() -> BTreeSet<String> {
    let root = root();
    let mut files = Vec::new();
    rust_files(&root.join("crates"), &mut files);
    let mut names = BTreeSet::new();
    for file in &files {
        let text = std::fs::read_to_string(file).expect("read a source file");
        names.extend(names_in(&text, true));
    }
    let mut scripts = vec![root.join("Taskfile.yml")];
    for entry in std::fs::read_dir(root.join("dev"))
        .expect("read dev/")
        .flatten()
    {
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        if path.is_file() && !name.ends_with("_test.py") && !name.ends_with(".md") {
            scripts.push(path);
        }
    }
    for script in scripts {
        if let Ok(text) = std::fs::read_to_string(&script) {
            names.extend(names_in(&text, false));
        }
    }
    names
}

fn listed() -> BTreeSet<String> {
    stitchwort_cli::env_switches::names()
        .into_iter()
        .map(String::from)
        .collect()
}

#[test]
fn every_switch_is_listed() {
    let read = read_by_the_code();
    let table = listed();
    let missing: Vec<_> = read.difference(&table).collect();
    let stale: Vec<_> = table.difference(&read).collect();
    assert!(
        missing.is_empty(),
        "read from the environment but missing from the table in docs/testing.md \
         (\"Every {PREFIX} environment variable\"): {missing:?}"
    );
    assert!(
        stale.is_empty(),
        "rows in docs/testing.md's environment variable table that no code reads: {stale:?}"
    );
}

/// The variables that the crates which check read, and no others, are in the
/// lists of `stitchwort_elab::cache::switches`, each in one: what changes a
/// check's result is in the check cache's keys (SW-7320).
#[test]
fn every_switch_of_the_checker_is_classified() {
    use stitchwort_elab::cache::switches;
    let mut files = Vec::new();
    for name in ["syntax", "core", "elab", "driver"] {
        rust_files(&root().join("crates").join(name).join("src"), &mut files);
    }
    let lists = Path::new("cache/switches.rs");
    let mut read = BTreeSet::new();
    for file in files.iter().filter(|file| !file.ends_with(lists)) {
        let text = std::fs::read_to_string(file).expect("read a source file");
        read.extend(names_in(&text, true));
    }
    let mut classified = BTreeSet::new();
    for name in [
        switches::KEYED,
        switches::IN_THE_KEY,
        switches::IN_A_NAMESPACE_S_KEY,
        switches::CHANGE_NOTHING,
    ]
    .concat()
    {
        assert!(
            classified.insert(name.to_string()),
            "{name} is listed twice"
        );
    }
    let missing: Vec<_> = read.difference(&classified).collect();
    assert!(
        missing.is_empty(),
        "{missing:?}: does it change what a check says or what an entry holds? Then put it in a \
         list of keys in crates/elab/src/cache/switches.rs (or make it an option, in \
         `Options::cache_key`), else in `CHANGE_NOTHING`"
    );
    let stale: Vec<_> = classified.difference(&read).collect();
    assert!(stale.is_empty(), "no code reads {stale:?}");
}

/// A run with a switch that changes results never gets what one without it
/// kept, nor leaves it anything; the library is shared by both where it is
/// the same.
#[test]
fn a_switch_that_changes_results_has_entries_of_its_own() {
    let folder = std::env::temp_dir().join(format!("stitchwort-switches-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(folder.join("src")).unwrap();
    std::fs::write(folder.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        folder.join("src/a.sw"),
        "namespace Probe\n\n\
         def twice: Nat → Nat\n  | 0 => 0\n  | Succ n => Succ (Succ (twice n))\n\n\
         theorem twiceZero: twice 0 = 0 := twice.eq1\n",
    )
    .unwrap();
    let run_in = |cache: &str, args: &[&str], set: Option<(&str, &str)>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
        (command.args(args).args(["--cache-dir", cache])).current_dir(&folder);
        let output = command.envs(set).output().expect("run stitchwort");
        let text = [output.stdout, output.stderr].concat();
        (
            output.status.success(),
            String::from_utf8_lossy(&text).into_owned(),
        )
    };
    let run = |args: &[&str], set| run_in("kept", args, set);
    // Twice: what the first run kept doesn't change what the second says.
    for round in 0..2 {
        let (passed, said) = run(&["check"], None);
        assert!(passed, "round {round}: {said}");
        let (passed, said) = run(&["check"], Some(("STITCHWORT_NO_EQUATIONS", "1")));
        assert!(!passed && said.contains("twice.eq1"), "{round}: {said}");
    }
    let key = |set| {
        let (passed, said) = run(&["dev", "keys"], set);
        assert!(passed, "{said}");
        let line = said.lines().find(|line| line.starts_with("Probe\t"));
        let entry = line.and_then(|line| line.split('\t').nth(1));
        entry.expect("the namespace's entry").to_string()
    };
    let plain = key(None);
    assert_eq!(key(Some(("STITCHWORT_JOBS", "1"))), plain);
    for set in [
        ("STITCHWORT_DECIDE_BOTH", "1"),
        ("STITCHWORT_CASES_RESTS", "off"),
        ("STITCHWORT_CASES_STEPS", "105"),
        ("STITCHWORT_READ_WORDS", "1000000000"),
        ("STITCHWORT_FULL_TERMS", "1"),
    ] {
        assert_ne!(key(Some(set)), plain, "{set:?}");
    }
    // The flag does what the variable does, so what either kept, both read.
    let (_, said) = run(&["dev", "keys", "--full-goals"], None);
    let full = key(Some(("STITCHWORT_FULL_TERMS", "1")));
    assert!(said.contains(&full), "`--full-goals`, not {full}: {said}");
    // The core's and the library's keys don't hold it, so it keeps neither.
    let library_entries = |cache: &str, set| {
        let (passed, said) = run_in(cache, &["check"], set);
        assert!(passed, "{said}");
        let kept = std::fs::read_dir(folder.join(cache).join("check")).unwrap();
        kept.map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .filter(|name| name.contains("-core") || name.contains("-std."))
            .count()
    };
    let switch = ("STITCHWORT_READ_WORDS", "1000000000");
    assert_eq!(library_entries("switched", Some(switch)), 0);
    assert!(library_entries("switched", None) > 0);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn the_table_has_no_name_twice() {
    let names = stitchwort_cli::env_switches::names();
    let mut seen = BTreeSet::new();
    let twice: Vec<_> = names.iter().filter(|n| !seen.insert(**n)).collect();
    assert!(twice.is_empty(), "listed twice: {twice:?}");
}

#[test]
fn dev_env_prints_the_set_switches_and_names_the_rest() {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["dev", "env"])
        .env("STITCHWORT_TRACE_UNIFY", "twice")
        .env_remove("STITCHWORT_TIMINGS")
        .output()
        .expect("run stitchwort");
    assert!(output.status.success());
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(
        text.lines().any(|l| l == "STITCHWORT_TRACE_UNIFY=twice"),
        "{text}"
    );
    let rest = text
        .lines()
        .find_map(|l| l.strip_prefix("not set: "))
        .expect("a `not set:` line");
    assert!(rest.split(' ').any(|n| n == "STITCHWORT_TIMINGS"), "{text}");
    assert!(!rest.split(' ').any(|n| n == "STITCHWORT_TRACE_UNIFY"));
}
