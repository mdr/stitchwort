//! `stitchwort check --fix` (SW-5443): applies the `Certain` fixes of
//! errors and checks again, never a `Check` one, and `--dry-run` writes
//! nothing.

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

fn project(name: &str, source: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "stitchwort-check-fix-test-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/a.sw"), source).unwrap();
    dir
}

fn read(dir: &Path) -> String {
    std::fs::read_to_string(dir.join("src/a.sw")).unwrap()
}

/// An unknown `Map` (an import to add) and a `match` missing two arms.
const TWO_FIXES: &str = "\
namespace A

type Op = | Add | Mul | Sub

def m (k: Nat): Map Nat Nat := Map.empty

def g (o: Op): Nat :=
  match o with
    | Add => 1
";

#[test]
fn two_certain_fixes_are_made_in_one_run() {
    let dir = project("two", TWO_FIXES);
    let out = stitchwort(&dir, &["check", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("fixed src/a.sw:2: E-UNKNOWN-NAME: Add `import Std (Map)`"),
        "{stdout}"
    );
    assert!(
        stdout.contains("E-NONEXHAUSTIVE: Add the missing arms"),
        "{stdout}"
    );
    let fixed = read(&dir);
    assert!(fixed.contains("import Std (Map)"), "{fixed}");
    assert!(
        fixed.contains("    | Mul => ?\n    | Sub => ?"),
        "one arm each, not the or-pattern: {fixed}"
    );
    // The arms' `?` bodies are open goals, warnings: the check passes.
    assert_eq!(out.status.code(), Some(0), "{stdout}");
    // Nothing is left to fix.
    let again = stitchwort(&dir, &["check", "--fix"]);
    assert!(
        String::from_utf8_lossy(&again.stdout).contains("0 fixes in 0 files"),
        "{}",
        String::from_utf8_lossy(&again.stdout)
    );
    assert_eq!(read(&dir), fixed);
}

#[test]
fn a_check_fix_is_left_alone() {
    let source = "namespace A\n\ndef n (xs: List Nat): Nat := xs.lenght\n";
    let dir = project("guess", source);
    let out = stitchwort(&dir, &["check", "--fix"]);
    assert_eq!(read(&dir), source);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("0 fixes in 0 files"), "{stdout}");
    // The error is still reported, and the exit status is check's.
    assert_eq!(out.status.code(), Some(1), "{stdout}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("E-UNKNOWN-FIELD")
            || stdout.contains("E-UNKNOWN-FIELD"),
        "{stdout}"
    );
}

#[test]
fn dry_run_prints_the_diff_and_writes_nothing() {
    let dir = project("dry", TWO_FIXES);
    let out = stitchwort(&dir, &["check", "--fix", "--dry-run"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("+import Std (Map)"), "{stdout}");
    assert!(stdout.contains("+    | Mul => ?"), "{stdout}");
    assert!(stdout.contains("not written (--dry-run)"), "{stdout}");
    assert_eq!(read(&dir), TWO_FIXES);
}

#[test]
fn json_reports_what_was_applied_and_what_remains() {
    let dir = project("json", TWO_FIXES);
    let out = stitchwort(&dir, &["check", "--fix", "--json"]);
    let v: Value = serde_json::from_slice(&out.stdout).expect("JSON");
    assert_eq!(v["version"], 1);
    assert_eq!(v["status"], "written");
    let codes: Vec<&str> = v["applied"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["code"].as_str().unwrap())
        .collect();
    assert_eq!(codes, ["E-UNKNOWN-NAME", "E-NONEXHAUSTIVE"]);
    assert_eq!(v["files"][0]["file"], "src/a.sw");
    assert_eq!(v["exit"], 0);
}

/// `source` after `check --fix`, which a second run leaves as it is.
fn fixed_once(name: &str, source: &str) -> String {
    let dir = project(name, source);
    let run = || stitchwort(&dir, &["check", "--fix"]);
    let first = run();
    let fixed = read(&dir);
    let again = run();
    let stdout = String::from_utf8_lossy(&again.stdout);
    assert!(
        stdout.contains("0 fixes in 0 files"),
        "{}{stdout}",
        String::from_utf8_lossy(&first.stdout)
    );
    assert_eq!(read(&dir), fixed);
    fixed
}

/// A `match` on one line at the end of the last arm would take the arms added
/// after it, so it is put in brackets, before the arms it took already
/// (SW-8375).
#[test]
fn an_inner_match_is_bracketed_so_that_the_outer_one_has_its_arms() {
    let types = "namespace A

type Op = | Add | Mul | Sub

";
    for (name, source, expected) in [
        // It took an arm that can only be the outer one's; `Sub` is missing.
        (
            "nested-type",
            "def f (o: Op) (p: Option Nat): Nat := match o with
  | Add => match p with | None => 0 | Some n => n
  | Mul => 1
",
            "def f (o: Op) (p: Option Nat): Nat := match o with
  | Add => (match p with | None => 0 | Some n => n)
  | Mul => 1
  | Sub => ?
",
        ),
        // It has the arm already.
        (
            "nested-same",
            "def f (o p: Option Nat): Nat := match o with
  | None => match p with | None => 0 | Some n => n -- the second
  | Some n => n
",
            "def f (o p: Option Nat): Nat := match o with
  | None => (match p with | None => 0 | Some n => n) -- the second
  | Some n => n
",
        ),
        // It took none, and would take the new one.
        (
            "nested-whole",
            "def f (o p: Option Nat): Nat := match o with
  | None => match p with | None => 0 | Some n => n
",
            "def f (o p: Option Nat): Nat := match o with
  | None => (match p with | None => 0 | Some n => n)
  | Some value => ?
",
        ),
        // Its arms are further in, so it takes no others.
        (
            "nested-lines",
            "def f (o p: Option Nat): Nat := match o with
  | None => match p with
    | None => 0
    | Some n => n
",
            "def f (o p: Option Nat): Nat := match o with
  | None => match p with
    | None => 0
    | Some n => n
  | Some value => ?
",
        ),
        // Whose the last arm is would be a guess: no fix.
        (
            "nested-guess",
            "def f (o p: Option Nat): Nat := match o with
  | None => match p with | None => 0
  | Some n => n
",
            "def f (o p: Option Nat): Nat := match o with
  | None => match p with | None => 0
  | Some n => n
",
        ),
    ] {
        let fixed = fixed_once(name, &format!("{types}{source}"));
        assert_eq!(fixed, format!("{types}{expected}"), "{name}");
    }
}

/// A project where `P.Spec` adds `Grid.probe` and `Grid.other` to `P`'s
/// `Grid`, and `Q` (whose source is `q`) calls `probe` on one.
fn extension_project(name: &str, q: &str) -> PathBuf {
    let dir = project(name, "namespace P\n\ntype Grid = { width: Nat }\n");
    std::fs::write(
        dir.join("src/spec.sw"),
        "namespace P.Spec\n\nimport P (Grid)\n\n\
         def Grid.probe (grid: Grid): Nat := grid.width + 1\n\n\
         def Grid.other (grid: Grid): Nat := grid.width\n",
    )
    .unwrap();
    std::fs::write(dir.join("src/q.sw"), q).unwrap();
    dir
}

#[test]
fn an_extension_not_imported_gets_a_named_import_line() {
    let dir = extension_project(
        "named-new",
        "namespace Q\n\nimport P (Grid)\n\ndef use (grid: Grid): Nat := grid.probe\n",
    );
    let out = stitchwort(&dir, &["check", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let fixed = std::fs::read_to_string(dir.join("src/q.sw")).unwrap();
    assert!(
        fixed.contains("import P (Grid)\nimport P.Spec (Grid.probe)\n"),
        "{fixed}\n{stdout}"
    );
    assert_eq!(out.status.code(), Some(0), "{stdout}");
}

#[test]
fn an_extension_not_imported_joins_the_names_already_imported_from_its_namespace() {
    let dir = extension_project(
        "named-join",
        "namespace Q\n\nimport P (Grid)\nimport P.Spec (Grid.other)\n\n\
         def use (grid: Grid): Nat := grid.probe\n",
    );
    let out = stitchwort(&dir, &["check", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let fixed = std::fs::read_to_string(dir.join("src/q.sw")).unwrap();
    assert!(
        fixed.contains("import P.Spec (Grid.other, Grid.probe)\n"),
        "{fixed}\n{stdout}"
    );
    assert_eq!(fixed.matches("import P.Spec").count(), 1, "{fixed}");
    assert_eq!(out.status.code(), Some(0), "{stdout}");
}
