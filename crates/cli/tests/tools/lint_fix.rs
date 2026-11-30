//! `stitchwort lint --fix` (docs/proposals/lint.md §3): `--dry-run` prints
//! the diff and writes nothing, `--json` reports each fix, and the fixed
//! file is what the formatters agree on. The trial per class is tested in
//! the driver (`crates/driver/tests/projects/lint_fix.rs`).

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use serde_json::Value;

fn stitchwort(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(dir)
        .env("STITCHWORT_JOBS", "1")
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort")
}

fn scratch(name: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("stitchwort-lint-fix-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    dir
}

/// The golden file both formatters are checked against
/// (`crates/fmt/tests/it/golden`; `task fmt:twin` compares the self-hosted
/// formatter on it).
fn golden() -> String {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../fmt/tests/it/golden/lint-fix-clause-lambdas.after.sw"
    );
    std::fs::read_to_string(path).expect("the golden file")
}

const HEADER: &str = "\
-- What `stitchwort lint --fix` makes of two clause-lambda lints (the test
-- lint_fix::the_fixed_file_is_the_golden_and_formats_as_both_formatters_do in
-- crates/cli/tests/tools): only the fixed declarations are formatted.
";

const LAMBDAS: &str = "\
namespace Fixes

import Std (List, Nat, Bool)

type Op = | Add | Multiply

def costs (operators: List Op): List Nat := operators.map (op =>
  match op with
    | Add => 1
    | Multiply => 2)

def adds (operators: List Op): List Op := operators.filter (op =>
  match op with
    | Add => True
    | _ => False)

def total (operators: List Op): Nat := (costs operators).sum
";

fn project(name: &str) -> (PathBuf, String, String) {
    let dir = scratch(name);
    std::fs::write(
        dir.join("stitchwort.yaml"),
        "sources: [src]\nlint:\n  exclude: [src/other.sw]\n",
    )
    .unwrap();
    let fixes = format!("{HEADER}{LAMBDAS}");
    let other = LAMBDAS.replace("namespace Fixes", "namespace Fixes.Other");
    std::fs::write(dir.join("src/fixes.sw"), &fixes).unwrap();
    std::fs::write(dir.join("src/other.sw"), &other).unwrap();
    (dir, fixes, other)
}

fn read(dir: &Path, path: &str) -> String {
    std::fs::read_to_string(dir.join(path)).unwrap()
}

#[test]
fn dry_run_prints_the_diff_and_writes_nothing() {
    let (dir, fixes, other) = project("dry-run");
    let out = stitchwort(&dir, &["lint", "--fix", "--dry-run"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.contains("--- src/fixes.sw\n+++ src/fixes.sw\n"),
        "{stdout}"
    );
    assert!(stdout.contains("+  | Multiply => 2)\n"), "{stdout}");
    assert!(stdout.contains("-    | _ => False)\n"), "{stdout}");
    assert!(stdout.contains("2 fixes, 0 refused, 0 skipped, in 1 file: not written (--dry-run)"));
    assert_eq!(read(&dir, "src/fixes.sw"), fixes);
    assert_eq!(read(&dir, "src/other.sw"), other);

    let out = stitchwort(&dir, &["lint", "--fix=matches", "--dry-run", "--json"]);
    let report: Value = serde_json::from_slice(&out.stdout).expect("JSON");
    assert_eq!(report["status"], "dry-run");
    let applied: Vec<(&str, &str)> = (report["applied"].as_array().unwrap().iter())
        .map(|f| {
            (
                f["lint"].as_str().unwrap(),
                f["declaration"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(applied, [("matches", "adds")]);
    assert_eq!(report["applied"][0]["class"], "same term");
    assert_eq!(read(&dir, "src/fixes.sw"), fixes);
}

#[test]
fn the_fixed_file_is_the_golden_and_formats_as_both_formatters_do() {
    let (dir, _, other) = project("write");
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("in 1 file: written"), "{stdout}");
    // The golden test formats it to itself with the Rust formatter, and
    // `task fmt:twin` compares the self-hosted one on it. That one refuses
    // clause lambdas for now (outside its slices), which is agreement by
    // refusal: it never formats the file differently.
    assert_eq!(read(&dir, "src/fixes.sw"), golden());
    assert_eq!(
        read(&dir, "src/other.sw"),
        other,
        "an excluded file is left alone"
    );
    // A second run finds nothing to do.
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("0 fixes, 0 refused, 0 skipped, in 0 files: nothing to write"),
        "{stdout}"
    );
}

#[test]
fn fix_names_a_lint_with_a_fix() {
    let (dir, fixes, _) = project("unknown");
    let out = stitchwort(&dir, &["lint", "--fix=match-sum"]);
    assert_eq!(out.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("`match-sum` isn't a lint: did you mean `match-some`?"),
        "{stderr}"
    );
    let out = stitchwort(&dir, &["lint", "--fix=allow-unused"]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(read(&dir, "src/fixes.sw"), fixes);
}

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// SW-5342: the library's lints are listed by `lint --std`, which `check`
/// never shows for it. `Parse.Tests.wordOf` is a `match` of its parameter
/// whose arms are `Some e` and `None` (SW-5336).
#[test]
fn lint_std_lists_a_hint_of_a_library_file() {
    let out = stitchwort(&repository(), &["lint", "--std", "Parse.Tokens"]);
    let table = String::from_utf8_lossy(&out.stdout);
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(
        table.contains("L-MATCH-SOME\tstd/Parse/Tokens.sw\t"),
        "{table}\n{report}"
    );
    assert!(report.contains("library file"), "{report}");
    let found = stitchwort(&repository(), &["check", "--std", "Parse.Tokens"]);
    assert!(
        !String::from_utf8_lossy(&found.stderr).contains("L-MATCH-SOME"),
        "check shows no library hint"
    );
}

/// SW-5342: `--std --fix=NAME --dry-run` finds the library's fixes and
/// writes nothing. `wordOf`'s fix moves its hash (convertible), which the
/// library's trial, comparing hashes, refuses.
#[test]
fn lint_std_fix_refuses_a_fix_that_moves_a_hash_and_writes_nothing() {
    let path = repository().join("crates/elab/src/std/Parse/Tokens.sw");
    let before = std::fs::read_to_string(&path).unwrap();
    let out = stitchwort(
        &repository(),
        &[
            "lint",
            "--std",
            "--fix=match-some",
            "--dry-run",
            "Parse.Tokens",
        ],
    );
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        text.contains("refused match-some: Parse/Tokens.sw:") && text.contains("would change"),
        "{text}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(std::fs::read_to_string(&path).unwrap(), before);
}

/// SW-5342: `--std --fix=NAME` writes a fix its trial accepted into the
/// library's source folder (a copy here), with the hashes kept.
#[test]
fn lint_std_fix_writes_a_fix_that_keeps_every_hash() {
    let copy =
        std::env::temp_dir().join(format!("stitchwort-lint-std-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&copy);
    copy_dir(&repository().join("crates/elab/src/std"), &copy);
    let out = stitchwort(
        &repository(),
        &[
            "lint",
            "--std",
            "--fix=unused-pattern",
            "--std-root",
            copy.to_str().unwrap(),
            "Parse.Tokens",
        ],
    );
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    let after = std::fs::read_to_string(copy.join("Parse/Tokens.sw")).unwrap();
    let _ = std::fs::remove_dir_all(&copy);
    assert!(
        text.contains("fixed unused-pattern (convertible): Parse/Tokens.sw:"),
        "{text}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(after.contains("| [token, .._] => token.offset"), "{after}");
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
}
