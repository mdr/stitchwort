//! `stitchwort dev term NAME`: a declaration's elaborated kernel term,
//! from a std library file, a project, or a file given first.

use std::path::PathBuf;
use std::process::{Command, Output};

fn run(dir: &std::path::Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .current_dir(dir)
        .env("STITCHWORT_JOBS", "2")
        .args(["dev", "term"])
        .args(args)
        .output()
        .expect("run stitchwort")
}

fn project() -> PathBuf {
    let dir = std::env::temp_dir().join(format!("stitchwort-dev-term-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    std::fs::create_dir_all(dir.join("src")).expect("create src");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").expect("write config");
    std::fs::write(
        dir.join("src/main.sw"),
        "namespace Demo\n\ndef double (n: Nat): Nat := n + n\n\ndef halve (n: Nat): Nat\n    decreasing n\n:=\n  if n < 2 then 0 else 1 + halve (n / 2) [decreasing := arithmetic]\n",
    )
    .expect("write source");
    dir
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn prints_a_library_definitions_type_and_value() {
    let out = run(&std::env::temp_dir(), &["--std", "--type", "List.length"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.starts_with("type: "), "{stdout}");
    assert!(stdout.contains("\nvalue: "), "{stdout}");
}

#[test]
fn prints_a_project_definition() {
    let out = run(&project(), &["Demo.double"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.starts_with("value: "), "{stdout}");
    assert!(!stdout.contains("type: "), "{stdout}");
}

/// A file can be given first, and then the declaration in it: the file is
/// checked on its own, as `check FILE` does, so no project is needed.
#[test]
fn prints_a_declaration_from_a_file_with_no_project() {
    let dir = std::env::temp_dir().join(format!("stitchwort-dev-term-file-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    std::fs::write(
        dir.join("probe.sw"),
        "namespace Probe\n\ndef double (n: Nat): Nat := n + n\n",
    )
    .expect("write source");
    let out = run(&dir, &["probe.sw", "Probe.double"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert_eq!(stdout, "value: n => n + n\n");
    assert!(!dir.join("stitchwort.yaml").exists());
}

#[test]
fn prints_a_derived_time_declaration() {
    let out = run(&project(), &["--type", "Demo.double.time"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.contains("value: "), "{stdout}");
}

#[test]
fn prints_a_derived_step_declaration() {
    let out = run(&project(), &["Demo.halve.%step"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.contains("value: n rec => "), "{stdout}");
}

#[test]
fn an_unknown_name_fails() {
    let out = run(&project(), &["Demo.nothing"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out.stderr).contains("there's no declaration `Demo.nothing`"));
    let out = run(&std::env::temp_dir(), &["--std", "List.nothing"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out.stderr).contains("there's no declaration `List.nothing`"));
}
