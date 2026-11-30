//! `stitchwort rename` end to end (SW-2630, docs/proposals/refactoring.md):
//! the exit status, the files written and the JSON.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const SHOP: &str = "\
namespace Shop

def limit: Nat := 100

def cap (n: Nat): Nat := n + limit

def step (count: Nat): Nat :=
  let next := count + 1
  next * 2

def size (xs: List Nat): Nat := xs.length
";

const REPORT: &str = "\
namespace Shop.Report

import Shop (cap, step)

def report: Nat := cap (step 3)

test \"report\" := report == 108
";

/// Named arguments, a punned field and a doc link.
const EXTRA: &str = "\
namespace Shop.Extra

import Shop (step)

type Item = { name: Text, price: Nat }

def label (name: Text) (price: Nat): Item := { name, price }

def span (start: Nat) (stop: Nat := start + 1): Nat := stop

def gap: Nat := span 1 (stop := 5)

--| Like [`step`], but for lists.
def steps: Nat := step 1
";

/// A definition into `Prop` and functions, to rename into the other case.
const CASES: &str = "\
namespace Shop.Cases

def positive (n: Nat): Prop := n > 0

def both (n: Nat): Prop := positive n ∧ n < 10

def double (n: Nat): Nat := n * 2

def quad (n: Nat): Nat := double (double n)
";

fn project(test: &str) -> PathBuf {
    let base =
        std::env::temp_dir().join(format!("stitchwort-rename-{}-{test}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/shop.sw"), SHOP).unwrap();
    std::fs::write(dir.join("src/report.sw"), REPORT).unwrap();
    if test.starts_with("cases") {
        std::fs::write(dir.join("src/cases.sw"), CASES).unwrap();
    }
    if test.starts_with("broken") {
        std::fs::write(
            dir.join("src/broken.sw"),
            "namespace Shop.Broken\n\ndef x: Nat := )\n",
        )
        .unwrap();
    }
    if test.starts_with("extra") {
        std::fs::write(dir.join("src/extra.sw"), EXTRA).unwrap();
    }
    dir
}

fn rename(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("rename")
        .args(args)
        .arg("--no-cache")
        .current_dir(dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort")
}

fn out(output: &Output) -> &str {
    std::str::from_utf8(&output.stdout).unwrap()
}

fn read(dir: &Path, file: &str) -> String {
    std::fs::read_to_string(dir.join(file)).unwrap()
}

#[test]
fn a_function_used_in_two_files_is_renamed() {
    let dir = project("clean");
    let output = rename(&dir, &["Shop.step", "advance"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert!(
        out(&output).contains("renamed `step` to `advance`: 3 places in 2 files"),
        "{}",
        out(&output)
    );
    assert!(read(&dir, "src/shop.sw").contains("def advance (count: Nat)"));
    let report = read(&dir, "src/report.sw");
    assert!(report.contains("import Shop (cap, advance)"), "{report}");
    assert!(report.contains("cap (advance 3)"), "{report}");
}

/// `n` in `cap`, renamed to the global `limit`, would turn `n + limit` into
/// `limit + limit`.
const CAPTURE: &str = "src/shop.sw:5:10";

#[test]
fn a_rename_that_captures_a_global_is_refused_with_the_declaration() {
    let dir = project("capture");
    let output = rename(&dir, &[CAPTURE, "limit"]);
    assert_eq!(output.status.code(), Some(1), "{}", out(&output));
    assert!(
        out(&output).contains("would change what `cap` means"),
        "{}",
        out(&output)
    );
    assert!(out(&output).contains("nothing was written"));
    assert_eq!(read(&dir, "src/shop.sw"), SHOP);
}

#[test]
fn anyway_applies_it_and_reports_what_is_left() {
    let dir = project("anyway");
    let output = rename(&dir, &[CAPTURE, "limit", "--anyway"]);
    assert_eq!(output.status.code(), Some(3), "{}", out(&output));
    assert!(out(&output).contains("would change what `cap` means"));
    assert!(read(&dir, "src/shop.sw").contains("def cap (limit: Nat): Nat := limit + limit"));
}

#[test]
fn a_standard_library_name_is_refused_even_with_anyway() {
    let dir = project("std");
    let output = rename(&dir, &["Std.List.length", "count", "--anyway"]);
    assert_eq!(output.status.code(), Some(2));
    let err = String::from_utf8_lossy(&output.stderr);
    assert!(err.contains("standard library"), "{err}");
    assert_eq!(read(&dir, "src/shop.sw"), SHOP);
}

#[test]
fn a_type_or_a_bad_name_is_refused() {
    let dir = project("bad");
    let output = rename(&dir, &["Shop.step", "def"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("keyword"));
}

#[test]
fn json_lists_the_edits_and_the_problems() {
    let dir = project("json");
    let output = rename(&dir, &[CAPTURE, "limit", "--json"]);
    assert_eq!(output.status.code(), Some(1));
    let json: serde_json::Value = serde_json::from_str(out(&output)).unwrap();
    assert_eq!(json["status"], "not-applied");
    assert_eq!(json["applied"], false);
    assert_eq!(json["edits"].as_array().unwrap().len(), 2);
    assert_eq!(json["edits"][0]["file"], "src/shop.sw");
    assert_eq!(json["edits"][0]["line"], 5);
    let problem = &json["problems"][0];
    assert_eq!(problem["kind"], "changed-meaning");
    assert_eq!(problem["declaration"], "cap");
    assert_eq!(problem["file"], "src/shop.sw");
    assert_eq!(problem["line"], 5);
    assert_eq!(json["refusals"].as_array().unwrap().len(), 0);

    let output = rename(&dir, &["Std.List.length", "count", "--json"]);
    assert_eq!(output.status.code(), Some(2));
    let json: serde_json::Value = serde_json::from_str(out(&output)).unwrap();
    assert_eq!(json["status"], "refused");
    assert!(
        json["refusals"][0]["message"]
            .as_str()
            .unwrap()
            .contains("standard library")
    );
}

#[test]
fn dry_run_writes_nothing() {
    let dir = project("dry");
    let output = rename(&dir, &["Shop.step", "advance", "--dry-run"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert!(out(&output).contains("would rename `step` to `advance`"));
    assert!(
        out(&output).contains("src/report.sw:3:19"),
        "{}",
        out(&output)
    );
    assert_eq!(read(&dir, "src/shop.sw"), SHOP);
    assert_eq!(read(&dir, "src/report.sw"), REPORT);
}

#[test]
fn a_named_argument_follows_the_parameter() {
    let dir = project("extra-named");
    // `stop`, the second parameter of `span`.
    let output = rename(&dir, &["src/extra.sw:9:25", "end"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let extra = read(&dir, "src/extra.sw");
    assert!(
        extra.contains("(end: Nat := start + 1): Nat := end"),
        "{extra}"
    );
    assert!(extra.contains("span 1 (end := 5)"), "{extra}");
}

#[test]
fn a_doc_link_follows_the_rename() {
    let dir = project("extra-doc");
    let output = rename(&dir, &["Shop.step", "advance"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let extra = read(&dir, "src/extra.sw");
    assert!(extra.contains("[`advance`]"), "{extra}");
    assert!(extra.contains("def steps: Nat := advance 1"), "{extra}");
}

#[test]
fn a_punned_field_is_written_out() {
    let dir = project("extra-pun");
    // The parameter `name` of `label`.
    let output = rename(&dir, &["src/extra.sw:7:12", "title"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let extra = read(&dir, "src/extra.sw");
    assert!(
        extra.contains("(title: Text) (price: Nat): Item := { name = title, price }"),
        "{extra}"
    );
}

#[test]
fn a_field_is_refused() {
    let dir = project("extra-field");
    let output = rename(&dir, &["Shop.Extra.Item.name", "title"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("field"));
}

/// With the project's check cache, `rename` fills it with several workers
/// before checking, as `check` does (SW-5302): what it says and does is
/// the same with one job as with four, for a clean rename and for one whose
/// new name clashes in a namespace that uses it.
#[test]
fn a_rename_says_the_same_with_one_job_or_four() {
    let run = |args: &[&str], jobs: &str| {
        let dir = project(&format!("extra-jobs-{jobs}-{}", args[1]));
        // Enough namespaces using `Shop` for the workers to start (six).
        for k in 0..6 {
            let text = format!(
                "namespace Shop.Use{k}\n\nimport Shop (step)\n\ndef use{k}: Nat := step {k}\n"
            );
            std::fs::write(dir.join(format!("src/use{k}.sw")), text).unwrap();
        }
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .arg("rename")
            .args(args)
            .args(["--json", "--dry-run"])
            .env("STITCHWORT_JOBS", jobs)
            .current_dir(&dir)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        (output.status.code(), out(&output).to_string())
    };
    for args in [["Shop.step", "advance"], ["Shop.step", "report"]] {
        let one = run(&args, "1");
        let four = run(&args, "4");
        assert_eq!(one, four);
        let clean = args[1] == "advance";
        assert_eq!(one.0, Some(if clean { 0 } else { 1 }), "{}", one.1);
    }
}

#[test]
fn a_definition_into_prop_takes_an_uppercase_name() {
    let dir = project("cases-prop");
    let output = rename(&dir, &["Shop.Cases.positive", "Positive"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let cases = read(&dir, "src/cases.sw");
    assert!(cases.contains("def Positive (n: Nat): Prop"), "{cases}");
    assert!(
        cases.contains("∧ n < 10") && cases.contains("Positive n ∧"),
        "{cases}"
    );
}

#[test]
fn a_function_takes_an_uppercase_name_and_back() {
    let dir = project("cases-function");
    let output = rename(&dir, &["Shop.Cases.double", "Double"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert!(read(&dir, "src/cases.sw").contains("Double (Double n)"));
    let output = rename(&dir, &["Shop.Cases.Double", "double"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert_eq!(read(&dir, "src/cases.sw"), CASES);
}

/// `n` in `double`.
const LOCAL: &str = "src/cases.sw:7:13";

#[test]
fn a_local_named_like_a_constructor_is_refused_unless_anyway() {
    let dir = project("cases-local");
    let output = rename(&dir, &[LOCAL, "Count"]);
    assert_eq!(output.status.code(), Some(2), "{}", out(&output));
    let err = String::from_utf8_lossy(&output.stderr);
    assert!(
        err.contains("constructor") && err.contains("--anyway"),
        "{err}"
    );
    assert_eq!(read(&dir, "src/cases.sw"), CASES);

    let output = rename(&dir, &[LOCAL, "Count", "--anyway"]);
    assert_eq!(output.status.code(), Some(3), "{}", out(&output));
    assert!(out(&output).contains("uppercase"), "{}", out(&output));
    assert!(read(&dir, "src/cases.sw").contains("def double (Count: Nat): Nat := Count * 2"));
}

#[test]
fn anyway_renames_in_a_project_that_does_not_parse() {
    let dir = project("broken");
    let output = rename(&dir, &["Shop.step", "advance"]);
    assert_eq!(output.status.code(), Some(2), "{}", out(&output));
    assert_eq!(read(&dir, "src/shop.sw"), SHOP);

    let output = rename(&dir, &["Shop.step", "advance", "--anyway"]);
    assert_eq!(output.status.code(), Some(3), "{}", out(&output));
    assert!(out(&output).contains("doesn't parse"), "{}", out(&output));
    assert!(read(&dir, "src/shop.sw").contains("def advance (count: Nat)"));
}

#[test]
fn a_name_that_is_not_one_identifier_is_refused_even_with_anyway() {
    let dir = project("cases-bad");
    for bad in ["two words", "a.b", "def", "(x)"] {
        let output = rename(&dir, &["Shop.Cases.double", bad, "--anyway"]);
        assert_eq!(output.status.code(), Some(2), "{bad}");
        assert_eq!(read(&dir, "src/cases.sw"), CASES);
    }
}
