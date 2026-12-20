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
