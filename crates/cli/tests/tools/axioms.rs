//! `stitchwort axioms` (docs/proposals/map-equality.md §10, D864 and D925;
//! test A9), end to end with the built command.

use std::path::Path;
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh as _};

fn stitchwort(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .arg(FRESH)
        .current_dir(cwd)
        .fresh_output()
}

fn example() -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/accept/quot-axioms.sw")
        .display()
        .to_string()
}

/// What `axioms` prints for `name` in the example, after checking it
/// succeeded.
fn report(name: &str) -> String {
    let output = stitchwort(Path::new("."), &["axioms", &example(), name]);
    assert!(
        output.status.success(),
        "{name}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

/// A9: `Quot.sound` is reported for a `def` with the node inline, and for
/// one that reaches it only through a theorem's proof (directly, or through
/// another `def`).
#[test]
fn a9_quot_sound_is_reported_wherever_it_is_reached() {
    for name in ["inline", "viaTheorem", "viaDef", "same"] {
        assert_eq!(report(name), "Quot.sound\n", "{name}");
    }
}

/// A9: nothing is reported for a definition using neither, including one
/// that uses `Quot.ind` and `Quot.lift`, which are rules, not axioms.
#[test]
fn a9_nothing_is_reported_without_quot_sound() {
    for name in ["plain", "usesLift", "usesInd"] {
        assert_eq!(report(name), "no axioms are used\n", "{name}");
    }
}

/// Several names in a file are each reported under a heading, in the order
/// given.
#[test]
fn several_names_in_a_file_are_reported_each_under_a_heading() {
    let output = stitchwort(
        Path::new("."),
        &["axioms", &example(), "inline", "plain", "viaDef"],
    );
    assert!(output.status.success());
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "inline:\n  Quot.sound\nplain:\n  no axioms are used\nviaDef:\n  Quot.sound\n"
    );
}

/// One unknown name among several fails before anything is printed.
#[test]
fn one_unknown_name_among_several_prints_nothing() {
    let output = stitchwort(Path::new("."), &["axioms", &example(), "plain", "nope"]);
    assert!(!output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout), "");
    assert!(String::from_utf8_lossy(&output.stderr).contains("there's no definition `nope`"));
}

/// A file with no names is told to name some.
#[test]
fn a_file_without_names_asks_for_them() {
    let output = stitchwort(Path::new("."), &["axioms", &example()]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("name the definitions"));
}

#[test]
fn an_unknown_name_is_an_error() {
    let output = stitchwort(Path::new("."), &["axioms", &example(), "nope"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("there's no definition `nope`"));
}

/// In a project the name is given in full, as for `run`.
#[test]
fn a_project_name_is_given_in_full() {
    let base = std::env::temp_dir().join(format!("stitchwort-axioms-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "").unwrap();
    std::fs::write(
        dir.join("src/a.sw"),
        "namespace Proof\n\ndef AllTrue (x: Bool) (y: Bool): Prop := Unit\ndef Q: Type := Quot Bool AllTrue\n\ntheorem same: (Quot.mk False: Q) = Quot.mk True := Quot.sound Trivial\n\ndef plain: Nat := 1\n",
    )
    .unwrap();
    let same = stitchwort(&dir, &["axioms", "Proof.same"]);
    let plain = stitchwort(&dir, &["axioms", "Proof.plain"]);
    let both = stitchwort(&dir, &["axioms", "Proof.same", "Proof.plain"]);
    let _ = std::fs::remove_dir_all(&base);
    assert_eq!(
        String::from_utf8_lossy(&same.stderr),
        "",
        "stdout: {}",
        String::from_utf8_lossy(&same.stdout)
    );
    assert_eq!(String::from_utf8_lossy(&same.stdout), "Quot.sound\n");
    assert_eq!(
        String::from_utf8_lossy(&plain.stdout),
        "no axioms are used\n"
    );
    assert_eq!(
        String::from_utf8_lossy(&both.stdout),
        "Proof.same:\n  Quot.sound\nProof.plain:\n  no axioms are used\n"
    );
}

/// In a project, only the namespaces of the names and what they import are
/// checked: another namespace's error is not printed and doesn't fail the
/// run (SW-4966); an error in the namespace itself, or one it imports, is.
#[test]
fn a_project_report_ignores_other_namespaces_errors() {
    let base = std::env::temp_dir().join(format!("stitchwort-axioms-scope-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "").unwrap();
    let files = [
        ("Good", "def plain: Nat := 1\n"),
        ("Bad", "def broken: Nat := True\n"),
        ("Lib", "def x: Nat := True\n"),
        ("Dep", "import Lib (x)\n\ndef y: Nat := 3\n"),
    ];
    for (name, body) in files {
        std::fs::write(
            dir.join(format!("src/{name}.sw")),
            format!("namespace {name}\n\n{body}"),
        )
        .unwrap();
    }
    let good = stitchwort(&dir, &["axioms", "Good.plain"]);
    let dep = stitchwort(&dir, &["axioms", "Dep.y"]);
    let _ = std::fs::remove_dir_all(&base);
    assert_eq!(String::from_utf8_lossy(&good.stderr), "");
    assert_eq!(
        String::from_utf8_lossy(&good.stdout),
        "no axioms are used\n"
    );
    assert!(good.status.success());
    assert!(!dep.status.success());
    assert!(String::from_utf8_lossy(&dep.stderr).contains("Lib.sw"));
}

/// A library definition is found from outside any project, named in full or
/// without `Std.`, and from inside one, beside the project's own names.
#[test]
fn a_library_name_is_found_with_and_without_a_project() {
    let dir = std::env::temp_dir().join(format!("stitchwort-axioms-std-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let run = |args: &[&str]| {
        let output = stitchwort(&dir, args);
        (
            String::from_utf8_lossy(&output.stdout).into_owned(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    let ext = ("Quot.sound\n".to_string(), String::new());
    assert_eq!(run(&["axioms", "Std.Stream.ext"]), ext);
    assert_eq!(run(&["axioms", "Stream.ext"]), ext);
    let (_, err) = run(&["axioms", "nope"]);
    assert!(err.contains("there's no stitchwort.yaml"), "{err}");

    std::fs::write(dir.join("stitchwort.yaml"), "").unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("src/Mine.sw"),
        "namespace Mine\n\ntheorem ext: 1 = 1 := byComputing\n",
    )
    .unwrap();
    assert_eq!(run(&["axioms", "Std.Stream.ext"]), ext);
    assert_eq!(
        run(&["axioms", "Mine.ext"]),
        ("no axioms are used\n".to_string(), String::new())
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// The end of one definition's full name is told that name; what several or
/// none end in is not.
#[test]
fn the_end_of_a_full_name_is_told_the_name() {
    let dir = std::env::temp_dir().join(format!("stitchwort-axioms-end-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("prog.sw"),
        "namespace Prog\n\ndef slowConstant: Nat := 5\n\ndef A.size: Nat := 1\n\n\
         def B.size: Nat := 2\n",
    )
    .unwrap();
    let asked = |name: &str| {
        let output = stitchwort(&dir, &["axioms", "prog.sw", name]);
        assert!(!output.status.success());
        String::from_utf8_lossy(&output.stderr).into_owned()
    };
    assert_eq!(
        asked("slowConstant"),
        "error: there's no definition `slowConstant`\n  note: did you mean `Prog.slowConstant`?\n"
    );
    for name in ["size", "Constant"] {
        assert_eq!(
            asked(name),
            format!("error: there's no definition `{name}`\n")
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}
