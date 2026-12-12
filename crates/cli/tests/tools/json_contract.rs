//! The `--json` contract (SW-1952): a run given `--json` prints exactly one
//! JSON object on standard output, and `ok` in it is true only when the exit
//! status is 0, whatever way the run fails: a name that isn't there, a
//! project with errors, several files, an argument clap refuses.

use std::path::PathBuf;
use std::process::{Command, Stdio};

use serde_json::Value;

fn project(name: &str, source: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "stitchwort-json-contract-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/a.sw"), source).unwrap();
    dir
}

/// Runs the command in `dir` and checks the contract: standard output is
/// one JSON object, and its `ok`, if it has one, is the exit status. Returns
/// the object and whether the run succeeded.
fn run(dir: &PathBuf, args: &[&str]) -> (Value, bool) {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let out = String::from_utf8(output.stdout).unwrap();
    let value: Value = serde_json::from_str(&out)
        .unwrap_or_else(|e| panic!("`{}`: not one JSON object ({e}): {out:?}", args.join(" ")));
    assert!(value.is_object(), "{args:?}: {out}");
    let success = output.status.success();
    if let Some(ok) = value.get("ok") {
        assert_eq!(ok, &Value::Bool(success), "{args:?}: {out}");
    }
    (value, success)
}

const GOOD: &str = "namespace A\n\ndef one: Nat := 1\n\ntest \"one\" := one == 1\n";
const FAILING: &str = "namespace A\n\ndef one: Nat := 1\n\ntest \"one\" := one == 2\n";
const BROKEN: &str = "namespace A\n\ndef one: Nat := true\n";

#[test]
fn a_test_target_that_is_not_there_is_one_object() {
    let dir = project("test-target", GOOD);
    let (value, success) = run(&dir, &["test", "--json", "--no-cache", "Nope"]);
    assert!(!success);
    assert_eq!(value["ok"], false);
}

#[test]
fn test_in_a_project_with_an_error_is_one_object() {
    let dir = project("test-error", BROKEN);
    let (_, success) = run(&dir, &["test", "--json", "--no-cache", "A"]);
    assert!(!success);
}

#[test]
fn several_files_are_one_object_with_every_test() {
    let dir = project("test-files", GOOD);
    std::fs::write(dir.join("good.sw"), GOOD).unwrap();
    std::fs::write(dir.join("fail.sw"), FAILING).unwrap();
    let (value, success) = run(
        &dir,
        &["test", "--json", "--no-cache", "good.sw", "fail.sw"],
    );
    assert!(!success);
    assert_eq!(value["tests"].as_array().unwrap().len(), 2);
}

#[test]
fn a_file_that_is_not_there_among_several_is_not_ok() {
    let dir = project("test-missing-file", GOOD);
    std::fs::write(dir.join("good.sw"), GOOD).unwrap();
    let (value, success) = run(
        &dir,
        &["test", "--json", "--no-cache", "good.sw", "missing.sw"],
    );
    assert!(!success);
    assert_eq!(value["ok"], false);
}

#[test]
fn verify_cache_keeps_its_summary_off_standard_output() {
    let dir = project("verify-cache", GOOD);
    run(&dir, &["test", "--json", "A"]);
    run(&dir, &["test", "--json", "--verify-cache", "A"]);
}

#[test]
fn audit_of_a_name_that_is_not_there_is_one_object() {
    let dir = project("audit-name", GOOD);
    let (value, success) = run(&dir, &["audit", "--json", "--no-cache", "Nope"]);
    assert!(!success);
    assert_eq!(value["ok"], false);
}

#[test]
fn uses_of_an_unknown_name_is_one_object() {
    let dir = project("uses-name", GOOD);
    let (value, success) = run(&dir, &["uses", "--json", "--no-cache", "Nope"]);
    assert!(!success);
    assert_eq!(value["ok"], false);
}

#[test]
fn uses_and_hash_in_a_project_with_an_error_are_one_object() {
    let dir = project("broken", BROKEN);
    assert!(!run(&dir, &["uses", "--json", "--no-cache", "A.one"]).1);
    assert!(!run(&dir, &["hash", "--json", "--no-cache"]).1);
    assert!(!run(&dir, &["goal", "--json", "--no-cache"]).1);
}

#[test]
fn an_argument_clap_refuses_is_one_object() {
    let dir = project("clap", GOOD);
    let (value, success) = run(&dir, &["rename", "--json"]);
    assert!(!success);
    assert_eq!(value["ok"], false);
    assert!(value["error"].as_str().unwrap().contains("required"));
}

#[test]
fn lint_json_without_fix_is_one_object() {
    let dir = project("lint", GOOD);
    let (value, success) = run(&dir, &["lint", "--json"]);
    assert!(!success);
    assert_eq!(value["ok"], false);
}
