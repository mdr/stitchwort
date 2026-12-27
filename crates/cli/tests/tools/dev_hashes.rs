//! `stitchwort dev hashes`: the hash snapshots' lines without the test binary
//! that pins them (SW-8743). Both make the lines in
//! `stitchwort_driver::hash_snapshot`; what is tested here is where the
//! command finds a snapshot, and what it says and writes.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const SNAPSHOTS: &str = "crates/driver/tests/library/snapshots";

/// A folder laid out as a checkout, with one example of each kind.
fn checkout(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!(
        "stitchwort-dev-hashes-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    let project = root.join("examples/projects/accept/two");
    for folder in ["examples/accept", "examples/extract", SNAPSHOTS] {
        std::fs::create_dir_all(root.join(folder)).unwrap();
    }
    std::fs::create_dir_all(project.join("src")).unwrap();
    std::fs::write(root.join("examples/accept/unit.sw"), "def a: Nat := 1\n").unwrap();
    std::fs::write(root.join("examples/extract/unit.sw"), "def b: Nat := 2\n").unwrap();
    std::fs::write(root.join("loose.sw"), "def a: Nat := 1\n").unwrap();
    std::fs::write(project.join("stitchwort.yaml"), "").unwrap();
    std::fs::write(
        project.join("src/two.sw"),
        "namespace Two\nimport Std (Nat)\ndef c: Nat := 3\n",
    )
    .unwrap();
    root
}

fn hashes(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["dev", "hashes", "--cache-dir"])
        .arg(Path::new(env!("CARGO_TARGET_TMPDIR")).join("dev-hashes-cache"))
        .args(args)
        .current_dir(root)
        .output()
        .expect("run stitchwort")
}

fn said(output: &Output) -> String {
    let both = [&output.stdout[..], &output.stderr[..]].concat();
    String::from_utf8(both).unwrap()
}

#[test]
fn prints_what_a_snapshot_holds_and_records_and_compares_it() {
    let root = checkout("all");
    let one = hashes(&root, &["examples/accept/unit.sw"]);
    assert!(one.status.success(), "{one:?}");
    let line = said(&one);
    let hash = line.strip_prefix("Main.a ").expect(&line).trim_end();
    assert_eq!(hash.len(), 64, "{line}");
    // A file that is no example has lines, and no snapshot.
    assert_eq!(said(&hashes(&root, &["loose.sw"])), line);
    let loose = hashes(&root, &["--write", "loose.sw"]);
    assert_eq!(loose.status.code(), Some(1), "{loose:?}");
    assert!(
        said(&loose).contains("it has no hash snapshot"),
        "{loose:?}"
    );

    let all = [
        "examples/accept/unit.sw",
        "examples/extract/unit.sw",
        "examples/projects/accept/two",
    ];
    let with = |flag: &str| hashes(&root, &[&[flag], &all[..]].concat());
    let missing = with("--compare");
    assert_eq!(missing.status.code(), Some(1), "{missing:?}");
    assert_eq!(said(&missing).matches(": no snapshot ").count(), 3);
    let wrote = with("--write");
    assert!(wrote.status.success(), "{wrote:?}");
    let snapshot =
        |name: &str| root.join(format!("{SNAPSHOTS}/library__hash_stability__{name}.snap"));
    assert_eq!(
        std::fs::read_to_string(snapshot("unit")).unwrap(),
        format!(
            "---\nsource: crates/driver/tests/library/hash_stability.rs\n\
             expression: lines\n---\n{line}"
        )
    );
    assert!(snapshot("extract-unit").is_file());
    assert!(snapshot("project-two").is_file());
    let same = with("--compare");
    assert!(same.status.success(), "{same:?}");
    assert_eq!(said(&same).matches(": as recorded\n").count(), 3);

    // What moved is named, and the head of a snapshot stays as it was.
    let old = std::fs::read_to_string(snapshot("unit")).unwrap();
    let headed = old.replace("expression: lines", "expression: other");
    std::fs::write(snapshot("unit"), &headed).unwrap();
    std::fs::write(root.join("examples/accept/unit.sw"), "def a: Nat := 4\n").unwrap();
    let moved = with("--compare");
    assert_eq!(moved.status.code(), Some(1), "{moved:?}");
    let text = said(&moved);
    assert!(
        text.starts_with(&format!(
            "examples/accept/unit.sw: not as recorded\n  - Main.a {hash}\n  + Main.a "
        )),
        "{text}"
    );
    assert!(with("--write").status.success());
    let new = std::fs::read_to_string(snapshot("unit")).unwrap();
    assert!(new.contains("expression: other") && new != headed, "{new}");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn a_program_that_does_not_check_has_no_lines() {
    let root = checkout("wrong");
    let file = "examples/accept/unit.sw";
    std::fs::write(root.join(file), "def a: Nat := missing\n").unwrap();
    let output = hashes(&root, &["--write", file, "examples/extract/unit.sw"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let text = said(&output);
    assert!(
        text.contains("error: examples/accept/unit.sw: it doesn't check: [E-"),
        "{text}"
    );
    // The others are still recorded.
    assert!(text.contains("extract/unit.sw: recorded "), "{text}");
    let _ = std::fs::remove_dir_all(&root);
}
