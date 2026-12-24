//! `stitchwort check --index` and `std-source`, end to end with the built
//! command (docs/proposals/code-navigation.md).

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn project(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let base = std::env::temp_dir().join(format!("stitchwort-nav-{}-{test}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    std::fs::create_dir_all(&dir).unwrap();
    for (path, text) in files {
        let full = dir.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    dir
}

/// `args`, with `--no-cache` for a command that checks: tests don't use the
/// check cache (docs/proposals/check-cache.md, D286) unless they say so.
fn without_caches<'a>(args: &[&'a str]) -> Vec<&'a str> {
    let mut args = args.to_vec();
    let checks = matches!(
        args.first(),
        Some(&("check" | "test" | "run" | "eval" | "build"))
    );
    if checks && !args.contains(&"--no-cache") {
        args.push("--no-cache");
    }
    args
}

fn stitchwort(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(without_caches(args))
        .current_dir(cwd)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort")
}

fn out(output: &Output) -> &str {
    std::str::from_utf8(&output.stdout).unwrap()
}

const FILES: &[(&str, &str)] = &[
    ("stitchwort.yaml", "sources: [src]\n"),
    (
        "src/Lib/Lib.sw",
        "namespace Lib\n\ntype Range = { lo: Nat, hi: Nat }\n\ndef Range.size (r: Range): Nat := r.hi + r.lo\n",
    ),
    (
        "src/Day/Day.sw",
        "namespace Day\n\nimport Lib (Range)\n\ndef width (r: Range): Nat := r.hi\n\ndef total (xs: List Nat): Nat := Lib.Range.size { lo = 0, hi = xs.length }\n",
    ),
];

#[test]
fn a_project_to_standard_output() {
    let dir = project("stdout", FILES);
    let output = stitchwort(&dir, &["check", "--index", "-"]);
    assert!(output.status.success());
    let json = out(&output);
    assert!(json.starts_with(r#"{"version":4,"errors":false,"files":["#));
    // Paths are within the project.
    assert!(json.contains(r#"{"path":"src/Day/Day.sw"}"#), "{json}");
    assert!(json.contains(r#"{"path":"src/Lib/Lib.sw"}"#), "{json}");
    // The import, a qualified name, a field and a library function.
    assert!(json.contains(r#""name":"Lib.Range","kind":"record","file":"#));
    assert!(json.contains(r#""name":"Lib.Range.size","kind":"def""#));
    assert!(json.contains(r#""name":"Lib.Range.hi","kind":"field""#));
    assert!(json.contains(r#""name":"Std.List.length","kind":"def""#));
    assert!(json.contains(r#""std":"core/Data.sw""#));
}

#[test]
fn a_file_to_a_file() {
    let dir = project(
        "file",
        &[("one.sw", "def f (xs: List Nat): Nat := xs.length\n")],
    );
    let output = stitchwort(&dir, &["check", "--index", "out.json", "one.sw"]);
    assert!(output.status.success());
    assert!(out(&output).is_empty());
    let json = std::fs::read_to_string(dir.join("out.json")).unwrap();
    assert!(json.contains(r#"{"path":"one.sw"}"#), "{json}");
    assert!(json.contains(r#""binder":{"name":"xs","file":0,"range":[0,7,0,9]}"#));
}

/// What `@[json]` generates for a type isn't in the source, so it isn't in
/// the index: an outline or a symbol search lists the type alone.
#[test]
fn what_a_mark_generates_stays_out_of_the_index() {
    let dir = project(
        "mark",
        &[(
            "one.sw",
            "import Std (Json, Text)\n\n@[json]\ntype Parcel = { postcode: Text }\n\ndef sample: Text := Json.encodeText ({ postcode = \"EH1\" }: Parcel)\n",
        )],
    );
    let output = stitchwort(&dir, &["check", "--index", "out.json", "one.sw"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let json = std::fs::read_to_string(dir.join("out.json")).unwrap();
    assert!(json.contains(r#""name":"Main.Parcel""#), "{json}");
    assert!(
        !json.contains("%json") && !json.contains("%instJson"),
        "{json}"
    );
}

/// A name written twice in an arm's patterns compares the two
/// (docs/proposals/equality-patterns.md): the later occurrence is a use of
/// the first binder, so go to definition and rename reach the first.
#[test]
fn a_repeated_pattern_name_refers_to_the_first() {
    let dir = project(
        "repeat",
        &[(
            "one.sw",
            "def same: (Nat, Nat) → Bool\n  | (a, a) => True\n  | _ => False\n",
        )],
    );
    let output = stitchwort(&dir, &["check", "--index", "out.json", "one.sw"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let json = std::fs::read_to_string(dir.join("out.json")).unwrap();
    let first = r#""binder":{"name":"a","file":0,"range":[1,5,1,6]}"#;
    assert!(
        json.contains(&format!(
            r#"{{"file":0,"range":[1,5,1,6],{first},"type":"Nat"}}"#
        )),
        "{json}"
    );
    assert!(
        json.contains(&format!(r#"{{"file":0,"range":[1,8,1,9],{first}"#)),
        "{json}"
    );
}

#[test]
fn errors_still_write_the_index_and_fail() {
    let files = [
        ("stitchwort.yaml", "sources: [src]\n"),
        (
            "src/Day/Day.sw",
            "namespace Day\n\ndef ok (xs: List Nat): Nat := xs.length\n\ndef bad: Nat := missing\n",
        ),
    ];
    let dir = project("errors", &files);
    let output = stitchwort(&dir, &["check", "--index", "-"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(out(&output).starts_with(r#"{"version":4,"errors":true,"#));
    assert!(
        out(&output).contains(r#""diagnostics":[{"severity":"error","code":"E-UNKNOWN-NAME""#),
        "{}",
        out(&output)
    );
    assert!(out(&output).contains(r#""name":"Std.List.length""#));
}

/// `check: open-goals: warn` softens the warning `check` prints, but the
/// index still records each open goal as a goal (code-navigation.md), so
/// navigation and the editor's goal list keep it.
#[test]
fn goals_in_the_index_stay_goals_under_open_goals_warn() {
    let files = [
        (
            "stitchwort.yaml",
            "sources: [src]\ncheck:\n  open-goals: warn\n",
        ),
        (
            "src/Demo.sw",
            "namespace Demo\n\ntheorem unfinished (n: Nat): n = n := ?\n",
        ),
    ];
    let dir = project("warn-goal", &files);
    let output = stitchwort(&dir, &["check", "--index", "-"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    assert!(
        stderr.contains("[GOAL] Warning: in `unfinished`"),
        "{stderr}"
    );
    let index: serde_json::Value = serde_json::from_str(out(&output)).unwrap();
    let goals: Vec<&serde_json::Value> = index["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|d| d["code"] == "GOAL")
        .collect();
    assert_eq!(goals.len(), 1, "{index}");
    assert_eq!(goals[0]["severity"], "goal", "{index}");
}

#[test]
fn std_source_prints_embedded_files() {
    let dir = project("std", &[]);
    let output = stitchwort(&dir, &["std-source", "core/Data.sw"]);
    assert!(output.status.success());
    assert!(out(&output).contains("type List"));
    let output = stitchwort(&dir, &["std-source", "List/Toolkit.sw"]);
    assert!(output.status.success());
    assert!(out(&output).contains("def List.map"));
    let output = stitchwort(&dir, &["std-source", "nope.sw"]);
    assert_eq!(output.status.code(), Some(1));
}

/// A name bound by the pattern of a handler clause's argument
/// (docs/proposals/handler-clause-patterns.md) has its type at the binder,
/// and its uses lead there; the name the elaborator gives the whole argument
/// isn't in the index.
#[test]
fn a_name_in_a_handler_clause_s_pattern_is_a_binder() {
    let dir = project(
        "clause-pattern",
        &[(
            "one.sw",
            "ability Ask where\n  ask: (Text, Nat) → {Ask} Nat\n\ndef run (prog: () → {Ask} Nat): Nat := handle prog() with\n  | return x => x\n  | ask (_, n), k => k n\n",
        )],
    );
    let output = stitchwort(&dir, &["check", "--index", "out.json", "one.sw"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let json = std::fs::read_to_string(dir.join("out.json")).unwrap();
    let binder = r#""binder":{"name":"n","file":0,"range":[5,12,5,13]}"#;
    for range in ["[5,12,5,13]", "[5,23,5,24]"] {
        assert!(
            json.contains(&format!(
                r#"{{"file":0,"range":{range},{binder},"type":"Nat"}}"#
            )),
            "{range} in {json}"
        );
    }
    assert!(!json.contains("%arg"), "{json}");
}
