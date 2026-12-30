//! `stitchwort test FILE` for a file of a project: the file is tested in its
//! project, and only the tests it declares run (SW-3390).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh as _};

/// A fresh folder for one test.
fn work_dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("test-files")
        .join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make the test's folder");
    dir
}

/// A project with a library, and two files of one namespace each declaring
/// a test: the file named on the command line imports the library, so it
/// can only be tested in the project.
fn project(name: &str) -> PathBuf {
    let dir = work_dir(name).join("proj");
    std::fs::create_dir_all(dir.join("src/Tests")).expect("make the project");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").expect("write");
    std::fs::write(
        dir.join("src/Lib.sw"),
        "namespace Lib\n\ndef answer: Nat := 42\n",
    )
    .expect("write");
    std::fs::write(
        dir.join("src/Tests/First.sw"),
        "namespace Tests\n\nimport Lib (answer)\n\ntest \"first\" := answer == 42\n",
    )
    .expect("write");
    std::fs::write(
        dir.join("src/Tests/Second.sw"),
        "namespace Tests\n\ntest \"second\" := True\n",
    )
    .expect("write");
    dir
}

/// Runs `stitchwort test ARGS` in `cwd`, its files checked and tests run
/// afresh, and gives its output.
fn test(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["test", FRESH])
        .args(args)
        .current_dir(cwd)
        .fresh_output()
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn a_project_files_tests_run_in_the_project() {
    let dir = project("file-in-project");
    let output = test(&dir, &["src/Tests/First.sw"]);
    let stderr = text(&output.stderr);
    let stdout = text(&output.stdout);
    assert!(output.status.success(), "{stderr}");
    assert!(stdout.contains("first"), "{stdout}");
    assert!(
        !stdout.contains("second"),
        "only the tests of the file named run:\n{stdout}"
    );
}

#[test]
fn a_project_files_tests_run_with_the_project_flag() {
    let dir = project("file-with-project");
    let output = test(
        dir.parent().unwrap(),
        &["--project", "proj", "proj/src/Tests/First.sw"],
    );
    let stderr = text(&output.stderr);
    let stdout = text(&output.stdout);
    assert!(output.status.success(), "{stderr}");
    assert!(stdout.contains("first"), "{stdout}");
    assert!(
        !stdout.contains("second"),
        "only the tests of the file named run:\n{stdout}"
    );
}

#[test]
fn a_file_outside_a_project_stays_file_mode() {
    let dir = work_dir("file-alone");
    let path = dir.join("alone.sw");
    std::fs::write(&path, "namespace Alone\n\ntest \"alone\" := True\n").expect("write");
    let output = test(&dir, &["alone.sw"]);
    let stderr = text(&output.stderr);
    let stdout = text(&output.stdout);
    assert!(output.status.success(), "{stderr}");
    assert!(stdout.contains("alone"), "{stdout}");
}

/// A test that keeps an array while changing it copies it every time; the
/// run says so on standard error, naming the test and the definition whose
/// `set` copied (SW-5907).
#[test]
fn a_test_that_copies_an_array_says_which_definition_did() {
    let dir = work_dir("array-copies");
    let path = dir.join("shared.sw");
    std::fs::write(
        &path,
        "namespace Shared\n\nimport Std (Array)\n\n\
         def sharing: (n: Nat) → (array: Array Nat) → Nat → Nat\n  \
         | Zero, array, acc => acc\n  \
         | Succ k, array, acc =>\n    \
         let changed := array.set k 1\n    \
         sharing k array (acc + changed.getOr k 0)\n\n\
         test \"keeps the old array\" := sharing 50 (Array.replicate (count := 1000) 0) 0 == 50\n",
    )
    .expect("write");
    let output = test(&dir, &["shared.sw"]);
    let stderr = text(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(
        stderr.contains(
            "test \"keeps the old array\": note: an array was copied 50 times (50000 elements"
        ),
        "{stderr}"
    );
    assert!(
        stderr.contains("`Shared.sharing` (50 copies, 50000 elements)"),
        "{stderr}"
    );
    assert!(
        stderr.contains("; by native `Array.set` (50 copies, 50000 elements)"),
        "{stderr}"
    );
}

/// A failing test whose code calls a definition that hides an
/// `import … (..)` says so, as the error of a failing theorem does: the
/// definition below `twice` changes what it calls (SW-6387, SW-6327).
#[test]
fn a_failing_test_says_which_definition_hid_an_import() {
    let dir = work_dir("hidden-import");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").expect("write");
    std::fs::create_dir_all(dir.join("src")).expect("make the project");
    std::fs::write(
        dir.join("src/lib.sw"),
        "namespace Lib\n\ndef helper (n: Nat): Nat := n + n\n",
    )
    .expect("write");
    std::fs::write(
        dir.join("src/app.sw"),
        "namespace App\n\nimport Lib (..)\n\n\
         def twice (n: Nat): Nat := helper n\n\n\
         test \"twice\" := twice 2 == 4\n\n\
         def helper (n: Nat): Nat := 0\n",
    )
    .expect("write");
    let output = test(&dir, &[]);
    let stdout = text(&output.stdout);
    assert!(!output.status.success(), "{stdout}");
    assert!(
        stdout.contains(
            "note: `twice` uses `helper`: `helper` here means `App.helper`, \
             which hides `Lib.helper` (from an `import … (..)`); \
             write the full name for the other"
        ),
        "{stdout}"
    );
    assert!(stdout.contains("right: 4"), "{stdout}");
}

/// A file whose namespace line can't be read stops its project from loading:
/// an error in it is told as another file's, after those of the file named
/// (SW-9181).
#[test]
fn another_files_error_is_told_as_another_files() {
    let dir = project("file-beside-a-broken-one");
    std::fs::write(
        dir.join("src/Broken.sw"),
        "namespace Tests..Broken\n\ndef one: Nat := 1\n",
    )
    .expect("write");
    let healthy = test(&dir, &["src/Tests/First.sw"]);
    let stderr = text(&healthy.stderr);
    assert!(!healthy.status.success());
    let (said, error) = (
        "`proj/src/Tests/First.sw` can't be tested yet: an error in another file of its project",
        "proj/src/Broken.sw:1:",
    );
    let (said, error) = (stderr.find(said), stderr.find(error));
    assert!(said.is_some() && said < error, "{stderr}");

    // The broken file's own error isn't another's.
    let broken = text(&test(&dir, &["src/Broken.sw"]).stderr);
    assert!(broken.contains("proj/src/Broken.sw:1:"), "{broken}");
    assert!(!broken.contains("another file"), "{broken}");

    // Two of them, with the file named read last.
    std::fs::write(dir.join("src/Zlast.sw"), "namespace Z..Last\n").expect("write");
    let last = text(&test(&dir, &["src/Zlast.sw"]).stderr);
    let places = [
        "proj/src/Zlast.sw:1:",
        "an error in another file of the project, not in `proj/src/Zlast.sw`:",
        "proj/src/Broken.sw:1:",
    ]
    .map(|what| last.find(what));
    assert!(places.iter().all(Option::is_some), "{last}");
    assert!(places.is_sorted(), "{last}");
}

/// Where `stitchwort.yaml` can't be read, the file is tested on its own, and
/// that is said, with why (SW-9181).
#[test]
fn a_project_that_cant_be_read_is_said() {
    let dir = project("file-in-an-unreadable-project");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src\n  - x: : y\n").expect("write");
    let output = test(&dir, &["src/Tests/Second.sw"]);
    let stderr = text(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(text(&output.stdout).contains("second"));
    assert!(
        stderr.contains(
            "warning: `src/Tests/Second.sw` is tested on its own, without its project: \
             `proj/stitchwort.yaml`: "
        ),
        "{stderr}"
    );
}
