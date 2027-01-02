//! A missing standard library is a setup error the command reports, not a
//! panic (SW-1142).

use std::path::Path;
use std::process::{Command, Output, Stdio};

use crate::temp_folder::TempFolder;

/// Runs `stitchwort` with `STITCHWORT_STD_DIR` naming `dir`.
fn stitchwort_with_std_dir(dir: &str, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .env("STITCHWORT_STD_DIR", dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort")
}

/// `STITCHWORT_STD_DIR` naming a directory that doesn't exist: one clear
/// error saying what was looked for and how to point at a copy, exit 2, and
/// no panic text or backtrace note.
#[test]
fn a_missing_std_dir_is_a_clean_error() {
    let missing = "/nonexistent/stitchwort-std-for-test";
    let example = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept/abort.sw");
    let output = stitchwort_with_std_dir(
        missing,
        &["check", &example.display().to_string(), "--no-cache"],
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "stderr:\n{stderr}");
    assert!(
        stderr.contains("the standard library at"),
        "stderr:\n{stderr}"
    );
    assert!(stderr.contains(missing), "stderr:\n{stderr}");
    assert!(stderr.contains("--std-dir"), "stderr:\n{stderr}");
    assert!(stderr.contains("STITCHWORT_STD_DIR"), "stderr:\n{stderr}");
    assert!(!stderr.contains("panicked"), "stderr:\n{stderr}");
    assert!(!stderr.contains("RUST_BACKTRACE"), "stderr:\n{stderr}");
}

/// A library from another version than the binary, here one without a
/// declaration the compiler needs: an error naming the declaration, the
/// directory read and what to do about it, not an internal error.
#[test]
fn a_std_from_another_version_says_where_it_was_read_and_what_to_do() {
    let scratch = scratch_dir("std-mismatch");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    std::fs::write(
        std.join("core/Function.sw"),
        "def Function.uncurry (f: a → b → c) (pair: (a, b)): c := f pair.fst pair.snd\n",
    )
    .unwrap();
    std::fs::write(scratch.join("hi.sw"), "def two: Nat := 2\n").unwrap();
    let dir = std.display().to_string();
    let by_variable = stitchwort_with_std_dir(
        &dir,
        &["check", &scratch.join("hi.sw").display().to_string()],
    );
    let by_flag = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["--std-dir", &dir, "check"])
        .arg(scratch.join("hi.sw"))
        .env_remove("STITCHWORT_STD_DIR")
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    for (output, remedy) in [
        (by_variable, "unset STITCHWORT_STD_DIR"),
        (by_flag, "leave out `--std-dir`"),
    ] {
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "stderr:\n{stderr}");
        for wanted in [
            "E-STD-BROKEN",
            "doesn't match this `stitchwort`",
            "`Function.compose`",
            &dir,
            remedy,
        ] {
            assert!(stderr.contains(wanted), "{wanted}:\n{stderr}");
        }
        assert!(!stderr.contains("E-INTERNAL"), "stderr:\n{stderr}");
    }
}

/// `check --std --counterexamples` searches the theorems of the files named,
/// and of those alone: not of a library file they import. A path to a file in
/// a library folder says `--std` by itself (SW-9113).
#[test]
fn counterexamples_are_searched_for_in_the_library_files_named() {
    let scratch = scratch_dir("std-counterexamples");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    std::fs::create_dir_all(std.join("Probe")).unwrap();
    std::fs::write(
        std.join("Probe/Probe.sw"),
        "theorem Probe.holds ∀ (n: Nat): n ≤ n + 1 := arithmetic\n",
    )
    .unwrap();
    let cache = scratch.join("cache").display().to_string();
    let std = std.display().to_string();
    let path = format!("{std}/Probe/Probe.sw");
    let commands: [&[&str]; 2] = [
        &["--std", "--counterexamples", "Probe/Probe.sw"],
        &["--counterexamples", &path],
    ];
    let outputs = commands.map(|command| {
        let mut args = vec!["check", "--cache-dir", &cache];
        args.extend(command);
        stitchwort_with_std_dir(&std, &args)
    });
    for output in outputs {
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(0), "stderr:\n{stderr}");
        let searched = "searched 1 theorem for counterexamples: 0 false";
        assert!(stderr.contains(searched), "stderr:\n{stderr}");
    }
}

/// An edited definition that has a native runs as written, and whoever
/// edited it is told by the check of the file and by a run (SW-8785). The
/// library as it is says nothing.
#[test]
fn an_edited_definition_that_loses_its_native_is_named() {
    let scratch = scratch_dir("std-native-off");
    // Where an executable in `scratch/bin` has its library installed.
    let std = scratch.join("share/stitchwort/std");
    std::fs::create_dir_all(std.parent().unwrap()).unwrap();
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let program = scratch.join("xor.sw");
    std::fs::write(
        &program,
        "import Std (Bytes, Crypto, IO)\n\n\
         def main (): {IO} () := IO.print (Crypto.hex (Crypto.xor \"a\".utf8 \"b\".utf8))\n",
    )
    .unwrap();
    let cache = scratch.join("cache").display().to_string();
    let program = program.display().to_string();
    let run = |args: &[&str]| {
        let mut args = args.to_vec();
        args.extend(["--cache-dir", &cache]);
        let output = stitchwort_with_std_dir(&std.display().to_string(), &args);
        let stderr = String::from_utf8_lossy(&output.stderr).to_string();
        assert!(output.status.success(), "{args:?}:\n{stderr}");
        stderr
    };
    let commands: [&[&str]; 2] = [
        &["check", "--std", "Crypto/Crypto.sw"],
        &["run", "--machine", &program],
    ];
    let off = stitchwort_driver::natives_off::NATIVES_OFF;
    for command in commands {
        let stderr = run(command);
        assert!(!stderr.contains(off), "{command:?}:\n{stderr}");
    }

    // The same function by another term.
    let file = std.join("Crypto/Crypto.sw");
    let source = std::fs::read_to_string(&file).unwrap();
    let body = "Bytes.fromNats (List.zipWith a.toNats b.toNats Nat.xor)";
    assert_eq!(source.matches(body).count(), 1, "`Crypto.xor` has changed");
    let same = "Bytes.fromNats (List.zipWith a.toNats b.toNats (x y => Nat.xor y x))";
    std::fs::write(&file, source.replace(body, same)).unwrap();
    for command in commands {
        let stderr = run(command);
        assert_eq!(stderr.matches(off).count(), 1, "{command:?}:\n{stderr}");
        for wanted in ["  Crypto.xor, now ", "docs/natives.md"] {
            assert!(stderr.contains(wanted), "{command:?}, {wanted}:\n{stderr}");
        }
        assert!(!stderr.contains("Crypto.sha256"), "{command:?}:\n{stderr}");
    }
    std::fs::write(&file, &source).unwrap();

    // By an edit of another file that it uses, checked alone (SW-8803): what
    // `Crypto.xor` computes with is in `Nat/Bits.sw`.
    let check = ["check", "--std", "Nat/Bits.sw"];
    let stderr = run(&check);
    assert!(!stderr.contains(off), "{stderr}");
    let file = std.join("Nat/Bits.sw");
    let source = std::fs::read_to_string(&file).unwrap();
    let body = "then 0 else (m + n) % 2 + Nat.xor (m / 2) (n / 2) * 2\n";
    assert_eq!(source.matches(body).count(), 1, "`Nat.xor` has changed");
    let same = body.replace('\n', " + 0\n");
    std::fs::write(&file, source.replace(body, &same)).unwrap();
    let stderr = run(&check);
    assert_eq!(stderr.matches(off).count(), 1, "{stderr}");
    assert!(stderr.contains("  Crypto.xor, now "), "{stderr}");
    std::fs::write(&file, &source).unwrap();

    // Nobody who uses an installed `stitchwort` is told, whatever its state.
    let installed = scratch.join("bin/stitchwort");
    std::fs::create_dir_all(installed.parent().unwrap()).unwrap();
    std::fs::copy(env!("CARGO_BIN_EXE_stitchwort"), &installed).unwrap();
    let output = Command::new(&installed)
        .args(["run", "--machine", &program, "--cache-dir", &cache])
        .env_remove("STITCHWORT_STD_DIR")
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    assert!(!stderr.contains(off), "{stderr}");
}

/// A library without a lemma that `arithmetic`'s proofs apply is refused as
/// the run starts, once and with the lemma named, where a program's
/// `arithmetic` was blamed with E-ARITHMETIC-INTERNAL (SW-8390). With the
/// lemma in a file that doesn't parse, that file's own error is shown.
#[test]
fn a_std_without_a_lemma_of_arithmetic_is_refused_at_the_start() {
    let scratch = scratch_dir("std-lacks-lemma");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let program = scratch.join("small.sw");
    std::fs::write(
        &program,
        "import Std (Nat)\n\ntheorem small ∀ (a b: Nat) (less: a < b): a + 1 <= b := arithmetic\n",
    )
    .unwrap();
    let check = || {
        let output = stitchwort_with_std_dir(
            &std.display().to_string(),
            &["check", &program.display().to_string(), "--no-cache"],
        );
        let stderr = String::from_utf8_lossy(&output.stderr).to_string();
        assert_eq!(output.status.code(), Some(1), "stderr:\n{stderr}");
        assert!(!stderr.contains("INTERNAL"), "stderr:\n{stderr}");
        assert!(!stderr.contains("small.sw"), "stderr:\n{stderr}");
        stderr
    };
    let file = std.join("Nat/Arith.sw");
    let source = std::fs::read_to_string(&file).unwrap();
    let lemma = "theorem Nat.divFuelZero ";
    assert!(source.contains(lemma), "the lemma is in another file now");

    // Renamed there and nowhere else.
    std::fs::write(&file, source.replace(lemma, "theorem Nat.divFuelNone ")).unwrap();
    let lacks = check();
    assert_eq!(lacks.matches("Error:").count(), 1, "stderr:\n{lacks}");
    for wanted in [
        "doesn't match this `stitchwort`",
        "`Std.Nat.divFuelZero`",
        "unset STITCHWORT_STD_DIR",
    ] {
        assert!(lacks.contains(wanted), "{wanted}:\n{lacks}");
    }

    // Renamed, with a use of the old name left: the library's own error.
    let used = "\ntheorem Nat.zeroTwice ∀ (n: Nat): Nat.divFuel n n 0 = 0 := Nat.divFuelZero n n\n";
    let renamed = source.replace(lemma, "theorem Nat.divFuelNone ") + used;
    std::fs::write(&file, renamed).unwrap();
    let unfinished = check();
    for wanted in ["E-UNKNOWN-FIELD", "std/Nat/Arith.sw", "divFuelZero"] {
        assert!(unfinished.contains(wanted), "{wanted}:\n{unfinished}");
    }

    std::fs::write(&file, source.replace(lemma, "theorem ) Nat.divFuelZero ")).unwrap();
    let unparsed = check();
    assert!(unparsed.contains("doesn't parse"), "stderr:\n{unparsed}");
    assert!(unparsed.contains("std/Nat/Arith.sw"), "stderr:\n{unparsed}");
}

/// A library file that doesn't parse has lost the declaration with the
/// error, so nothing loads it for that name, and a program that uses it was
/// only told that a `List` has no `slice` (SW-8432). The file's syntax error
/// is shown, once however many namespaces use the name, and a program that
/// doesn't use it checks as before.
#[test]
fn a_library_file_that_does_not_parse_is_named_to_the_program_that_uses_it() {
    let scratch = scratch_dir("std-unparsed");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let source = scratch.join("shop/src");
    std::fs::create_dir_all(&source).unwrap();
    std::fs::write(scratch.join("shop/stitchwort.yaml"), "sources: [src]\n").unwrap();
    let cache = scratch.join("cache").display().to_string();
    let write = |namespace: &str, body: &str| {
        let text = format!("namespace Shop.{namespace}\n\nimport Std (List, Nat)\n\n{body}\n");
        std::fs::write(source.join(format!("{namespace}.sw")), text).unwrap();
    };
    let check = || {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["check", "--cache-dir", &cache])
            .current_dir(scratch.join("shop"))
            .env("STITCHWORT_STD_DIR", &std)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&output.stderr).to_string();
        (output.status.code(), stderr)
    };
    let file = std.join("List/Slice.sw");
    let whole = std::fs::read_to_string(&file).unwrap();
    let header = "def List.slice (xs: List a) ";
    assert!(
        whole.contains(header),
        "the function is in another file now"
    );

    // An error in its header, and one the parser doesn't take for a
    // declaration.
    for broken in [
        "def List.slice (xs: List a) ) ",
        "dfe List.slice (xs: List a) ",
    ] {
        std::fs::write(&file, whole.replace(header, broken)).unwrap();
        write("Dot", "def some: List Nat := [1, 2, 3].slice 0 2");
        write("Name", "def some: List Nat := List.slice [1, 2, 3] 0 2");
        let (status, used) = check();
        assert_eq!(status, Some(1), "{broken}:\n{used}");
        assert_eq!(
            used.matches("std/List/Slice.sw:").count(),
            1,
            "{broken}:\n{used}"
        );
        assert!(used.contains(broken.trim_end()), "{broken}:\n{used}");

        // A program that doesn't use it, right and then with a mistake.
        write("Dot", "def some: List Nat := [1, 2, 3].take 2");
        write("Name", "def some: Nat := 2");
        let (status, unused) = check();
        assert_eq!(status, Some(0), "{broken}:\n{unused}");
        write("Name", "def some: Nat := \"two\"");
        let (status, mistaken) = check();
        assert_eq!(status, Some(1), "{broken}:\n{mistaken}");
        assert!(!mistaken.contains("Slice.sw"), "{broken}:\n{mistaken}");
    }
}

/// A program that needs a library file that doesn't parse is told its own
/// mistakes beside the file's syntax error, which is told once, but not what
/// only follows from the file's: `five` and what uses it (SW-8447).
#[test]
fn a_program_s_own_mistakes_are_told_beside_a_library_file_that_does_not_parse() {
    let scratch = scratch_dir("std-unparsed-beside");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let file = std.join("List/Slice.sw");
    let whole = std::fs::read_to_string(&file).unwrap();
    let header = "def List.slice (xs: List a) ";
    assert!(
        whole.contains(header),
        "the function is in another file now"
    );
    std::fs::write(&file, whole.replace(header, &format!("{header}) "))).unwrap();
    let program = scratch.join("program.sw");
    std::fs::write(
        &program,
        "import Std (List, Nat)

def one: Nat := \"text\"
def three: Nat := unknownName
theorem five ∀ (xs: List Nat): (xs.slice 0 2).length ≤ 2 := List.lengthSliceMin xs 0 2
theorem after ∀ (xs: List Nat): (xs.slice 0 2).length ≤ 2 := five xs
theorem six ∀ (n: Nat): n < n := arithmetic
",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--cache-dir"])
        .arg(scratch.join("cache"))
        .arg(&program)
        .env("STITCHWORT_STD_DIR", &std)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let told = String::from_utf8_lossy(&output.stderr).to_string();
    assert_eq!(output.status.code(), Some(1), "{told}");
    assert_eq!(told.matches("[E-PARSE]").count(), 1, "{told}");
    for own in ["program.sw:3:", "program.sw:4:", "program.sw:7:"] {
        assert!(told.contains(own), "{own}\n{told}");
    }
    for follows in ["program.sw:5:", "program.sw:6:"] {
        assert!(!told.contains(follows), "{follows}\n{told}");
    }
    // What in the library waits for it is not the program's to mend (SW-9168).
    assert!(!told.contains("lengthSliceMin needs"), "{told}");
    assert!(!told.contains("can't be checked until"), "{told}");
}

/// A library file with errors is told of by every check of something that
/// builds on it (SW-8827): of a file that imports a name from it and doesn't
/// use it, for which nothing loads the library file, alone or in a project
/// (SW-8897), and of a namespace that was checked before beside another one,
/// which had the errors. What doesn't
/// import from the file checks as before.
#[test]
fn a_library_file_with_errors_is_told_of_by_every_check_that_builds_on_it() {
    let scratch = scratch_dir("std-errors");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let file = std.join("Vec/Grid.sw");
    let whole = std::fs::read_to_string(&file).unwrap();
    assert!(
        whole.contains("def Vec.shiftRight ") && whole.contains("def Vec.shiftLeft"),
        "the functions are in another file now"
    );
    let hole = "\ntheorem Vec.unproved ∀ (n: Nat): n = n + 0 := ?\n";
    let source = scratch.join("shop/src");
    std::fs::create_dir_all(&source).unwrap();
    std::fs::write(scratch.join("shop/stitchwort.yaml"), "sources: [src]\n").unwrap();
    for (namespace, shift) in [("A", "shiftRight"), ("B", "shiftLeft")] {
        let text = format!(
            "namespace Shop.{namespace}\n\nimport Std (Vec)\n\n\
             def moved (row: Vec Nat 3): Vec Nat 3 := row.{shift} 0\n"
        );
        std::fs::write(source.join(format!("{namespace}.sw")), text).unwrap();
    }
    let unused = "import Std.Vec (shiftRight)\n\ndef three: Nat := 3\n";
    std::fs::write(scratch.join("unused.sw"), unused).unwrap();
    let idle = scratch.join("idle/src");
    std::fs::create_dir_all(&idle).unwrap();
    std::fs::write(scratch.join("idle/stitchwort.yaml"), "sources: [src]\n").unwrap();
    // An import that ends at the left margin, and one of a sound file.
    let text = "namespace Idle.A\n\nimport Std.Vec (\n  shiftRight\n)\n\ndef three: Nat := 3\n";
    std::fs::write(idle.join("A.sw"), text).unwrap();
    let text = "namespace Idle.B\n\nimport Std (Vec)\n\ndef four: Nat := 4\n";
    std::fs::write(idle.join("B.sw"), text).unwrap();
    let other = "import Std (Vec)\n\ndef rows (row: Vec Nat 3): List Nat := row.toList\n";
    std::fs::write(scratch.join("other.sw"), other).unwrap();
    let cache = scratch.join("cache").display().to_string();
    let check = |folder: &str, target: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["check", "--cache-dir", &cache])
            .args(target)
            .current_dir(scratch.join(folder))
            .env("STITCHWORT_STD_DIR", &std)
            .env("STITCHWORT_JOBS", "1")
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&output.stderr).to_string();
        (output.status.code(), stderr)
    };

    std::fs::write(&file, format!("{whole}{hole}")).unwrap();
    let broken: [(&str, &[&str]); 8] = [
        (".", &["unused.sw"]),
        // Again, with the cache the first one left.
        (".", &["unused.sw"]),
        ("shop", &[]),
        ("shop", &["Shop.B"]),
        ("shop", &["Shop.A"]),
        ("idle", &[]),
        // Again, with the namespace's own entry there.
        ("idle", &[]),
        ("idle", &["Idle.A"]),
    ];
    for (folder, target) in broken {
        let (status, stderr) = check(folder, target);
        assert_eq!(status, Some(1), "{target:?}:\n{stderr}");
        for wanted in ["std/Vec/Grid.sw", "Vec.unproved"] {
            assert!(stderr.contains(wanted), "{target:?}, {wanted}:\n{stderr}");
        }
        assert!(!stderr.contains("checked "), "{target:?}:\n{stderr}");
        // Once in a run, however many of its namespaces need the file.
        let told = stderr.matches("[ std/Vec/Grid.sw:").count();
        assert_eq!(told, 1, "{target:?}:\n{stderr}");
    }
    for (folder, target) in [(".", "other.sw"), ("idle", "Idle.B")] {
        let (status, stderr) = check(folder, &[target]);
        assert_eq!(status, Some(0), "{target}:\n{stderr}");
    }

    std::fs::write(&file, &whole).unwrap();
    let sound: [(&str, &[&str]); 3] = [(".", &["unused.sw"]), ("shop", &[]), ("idle", &[])];
    for (folder, target) in sound {
        let (status, stderr) = check(folder, target);
        assert_eq!(status, Some(0), "{target:?}:\n{stderr}");
    }
}

/// `test --std Nat/Iterate.sw` runs the tests declared in that file and no
/// others, and a target that names no library file fails.
#[test]
fn test_std_runs_one_library_namespace_s_tests() {
    let run = |args: &[&str]| {
        let mut all = vec!["test", "--std"];
        all.extend_from_slice(args);
        Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(all)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort")
    };
    let output = run(&["Nat/Iterate.sw"]);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "stdout:\n{stdout}");
    assert!(stdout.contains("Nat.iterate dot"), "stdout:\n{stdout}");
    assert!(stdout.contains("2 test(s): 2 passed"), "stdout:\n{stdout}");
    assert!(!stdout.contains("divSuccStep"), "stdout:\n{stdout}");

    let output = run(&["Nope"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "stderr:\n{stderr}");
    assert!(stderr.contains("E-STD-TARGET"), "stderr:\n{stderr}");
}

/// `test --std` takes `--machine` and `--native` (SW-7993): a library
/// file's tests, handlers included, run on each with the outcomes the
/// reference evaluator gives, and a failing test fails the command with
/// status 1 on each. The failing test is added to a copy of the library.
#[test]
fn test_std_runs_on_the_machine_and_as_native_code() {
    let scratch = scratch_dir("std-runners");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let dir = std.display().to_string();
    // What each runner made of the file's tests: the exit status, and each
    // test's name and outcome.
    let outcomes = |runner: Option<&str>| {
        let mut args = vec!["--std-dir", &dir, "test", "--std", "Fail/Fail.sw", "--json"];
        args.extend(runner);
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(args)
            .env_remove("STITCHWORT_STD_DIR")
            .env("STITCHWORT_JOBS", "2")
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&output.stderr);
        let json: serde_json::Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|e| panic!("{runner:?}: {e}; stderr:\n{stderr}"));
        let tests: Vec<(String, String)> = json["tests"]
            .as_array()
            .unwrap_or_else(|| panic!("{runner:?}: no tests in {json}"))
            .iter()
            .map(|t| {
                (
                    t["name"].as_str().unwrap_or_default().to_string(),
                    t["outcome"].as_str().unwrap_or_default().to_string(),
                )
            })
            .collect();
        (output.status.code(), json["ok"].as_bool(), tests)
    };
    // Native code is in every test build (docs/testing.md, "Features").
    let runners = [None, Some("--machine"), Some("--native")];

    let passing = runners.map(outcomes);
    let (code, ok, tests) = &passing[0];
    assert_eq!((*code, *ok), (Some(0), Some(true)), "{tests:?}");
    assert!(tests.len() > 3, "{tests:?}");
    assert!(tests.iter().all(|(_, outcome)| outcome == "passed"));
    assert_eq!(passing[1], passing[0], "--machine");
    assert_eq!(passing[2], passing[0], "--native");

    let file = std.join("Fail/Fail.sw");
    let mut source = std::fs::read_to_string(&file).unwrap();
    source.push_str(
        "\ntest \"SW-7993 fails\" := Fail.toOption (() => (Fail.fail \"x\": Nat)) == Some 1\n",
    );
    std::fs::write(&file, source).unwrap();
    let failing = runners.map(outcomes);
    let (code, ok, tests) = &failing[0];
    assert_eq!((*code, *ok), (Some(1), Some(false)), "{tests:?}");
    assert_eq!(tests.len(), passing[0].2.len() + 1);
    let failed: Vec<&str> = (tests.iter())
        .filter(|(_, outcome)| outcome == "failed")
        .map(|(name, _)| name.as_str())
        .collect();
    assert_eq!(failed, ["SW-7993 fails"]);
    assert_eq!(failing[1], failing[0], "--machine");
    assert_eq!(failing[2], failing[0], "--native");
}

/// `check --std NonEmptyList/Time.sw` loads a time analysis that asks about
/// the array natives while `Array`'s file hasn't loaded: a debug build
/// asserted that compiler code used a library built-in too early (SW-6195).
#[test]
fn check_std_of_a_file_that_loads_no_array_does_not_assert() {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "--std", "NonEmptyList/Time.sw"])
        .env("STITCHWORT_JOBS", "2")
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success() && !stderr.contains("panicked"),
        "stderr:\n{stderr}"
    );
}

/// `check FILE` of a file inside the standard library, named by its path,
/// checks it as `--std` would, saying so: as a user file the library's own
/// names are unknown (SW-6021). Relative paths and symlinks resolve to the
/// library file; a file outside the library stays a user file.
#[test]
fn check_of_a_library_file_path_uses_std() {
    let scratch = scratch_dir("std-path");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    // Uses another library file's name without importing it, as the library's
    // files may: a user-file check reports the name as unknown.
    std::fs::create_dir_all(std.join("Probe")).unwrap();
    let probe = std.join("Probe/Probe.sw");
    std::fs::write(
        &probe,
        "def probe (xs: NonEmptyList Nat): Nat := xs.length\n",
    )
    .unwrap();
    let run = |cwd: &Path, std_dir: &Path, target: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .arg("--std-dir")
            .arg(std_dir)
            .args(["check", target, "--no-cache"])
            .env("STITCHWORT_JOBS", "2")
            .current_dir(cwd)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let text = String::from_utf8_lossy(&output.stdout).to_string()
            + &String::from_utf8_lossy(&output.stderr);
        (output.status.success(), text)
    };
    let mut cases = vec![
        (scratch.clone(), std.clone(), probe.display().to_string()),
        (
            scratch.clone(),
            std::path::PathBuf::from("std"),
            "std/Probe/Probe.sw".to_string(),
        ),
    ];
    #[cfg(unix)]
    let _symlink_scratch = {
        let link_scratch = scratch_dir("std-path-symlink");
        let link = link_scratch.join("Probe.sw");
        std::os::unix::fs::symlink(&probe, &link).unwrap();
        cases.push((
            link_scratch.clone(),
            std.clone(),
            link.display().to_string(),
        ));
        link_scratch
    };
    for (cwd, std_dir, target) in cases {
        let (ok, text) = run(&cwd, &std_dir, &target);
        assert!(ok, "{target}:\n{text}");
        assert!(!text.contains("E-UNKNOWN-NAME"), "{target}:\n{text}");
        assert!(
            text.contains("note: Probe/Probe.sw is in the standard library; checking it as --std"),
            "{target}:\n{text}"
        );
        assert!(
            text.contains("checked 1 standard library file"),
            "{target}:\n{text}"
        );
    }

    let user = scratch.join("probe.sw");
    std::fs::write(&user, "def one: Nat := 1\n").unwrap();
    let (ok, text) = run(&scratch, &std, &user.display().to_string());
    assert!(ok, "{text}");
    assert!(!text.contains("in the standard library"), "{text}");
}

/// `range`'s hint on a library file suggests `a ..< b` only where the file
/// already loads `Int/Range.sw`: a file that doesn't would make every program
/// importing it load that file, or sit below it (SW-6934, after the sweep
/// that rewrote `List/Toolkit.sw`'s `List.range` lemmas).
#[test]
fn the_range_hint_stays_quiet_in_a_library_file_that_does_not_load_ranges() {
    let scratch = scratch_dir("range-hint");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    std::fs::create_dir_all(std.join("Probe")).unwrap();
    std::fs::write(
        std.join("Probe/Quiet.sw"),
        "def quiet (n: Nat): List Nat := List.range 0 n\n",
    )
    .unwrap();
    // The same call beside a written range: the file loads `Int/Range.sw`.
    std::fs::write(
        std.join("Probe/Loud.sw"),
        "def loud (n: Nat): List Nat := List.range 0 n\n\ndef other (n: Nat): List Nat := 1 ..< n\n",
    )
    .unwrap();
    let lint = |target: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .arg("--std-dir")
            .arg(&std)
            .args(["lint", "--std", target, "--no-cache"])
            .env("STITCHWORT_JOBS", "2")
            .current_dir(&scratch)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        String::from_utf8_lossy(&output.stdout).to_string()
            + &String::from_utf8_lossy(&output.stderr)
    };
    let quiet = lint("Probe/Quiet.sw");
    assert!(!quiet.contains("L-RANGE"), "{quiet}");
    let loud = lint("Probe/Loud.sw");
    assert!(loud.contains("L-RANGE"), "{loud}");
}

/// `Std` is the whole library, also in a folder that has one of that name, or
/// `std` where the file system ignores case (SW-9096): the target is read
/// before the lint's name, which is refused here to end the run early.
#[test]
fn std_is_the_library_where_the_folder_has_one_of_that_name() {
    let scratch = scratch_dir("std-beside");
    std::fs::create_dir_all(scratch.join("Std")).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["lint", "--std", "Std", "--fix=no-such-lint"])
        .current_dir(&scratch)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(said.contains("no-such-lint"), "{said}");
    assert!(!said.contains("standard library folder"), "{said}");
}

/// A `new` type in a library file has an order: no `T.ext` is generated
/// there for the usual one to be stated with, so it gets a record's
/// (SW-7679; it was an internal error deriving `Ord`).
#[test]
fn a_new_type_in_a_library_file_has_an_order() {
    let scratch = scratch_dir("new-type-order");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    std::fs::create_dir_all(std.join("Probe")).unwrap();
    std::fs::write(
        std.join("Probe/Ticket.sw"),
        "--| A probe.\ntype Ticket = new Nat\n\n\
         test \"tickets are ordered\" := Ticket 1 < Ticket 2 && Ticket 2 == Ticket 2\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("--std-dir")
        .arg(&std)
        .args(["test", "--std", "Probe/Ticket.sw", "--no-cache"])
        .env("STITCHWORT_JOBS", "2")
        .current_dir(&scratch)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let text = String::from_utf8_lossy(&output.stdout).to_string()
        + &String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{text}");
    assert!(text.contains("1 passed, 0 failed"), "{text}");
}

/// In the library, where an abstract type's home is its own namespace, a
/// `type` declared in the home reads the representation in its parameters,
/// indices and fields, as a `def`'s signature there does (SW-6858). Another
/// namespace uses such a type as it does such a `def`, and neither its
/// theorems nor its own types may read the representation.
#[test]
fn a_type_in_an_abstract_type_s_home_reads_its_representation() {
    let scratch = scratch_dir("type-in-abstract-home");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    std::fs::create_dir_all(std.join("Probe")).unwrap();
    let write = |file: &str, text: &str| std::fs::write(std.join("Probe").join(file), text);
    write(
        "Dial.sw",
        "--| A number out of sight.\nabstract type Dial = { turns: Nat }\n\n\
         --| The same turns, as a definition.\n\
         def Dial.alike (a b: Dial) (same: a.turns = b.turns): Nat := 0\n\n\
         --| The same turns, as a record.\n\
         type Dial.Alike (a b: Dial): Prop = { same: a.turns = b.turns, again: b.turns = a.turns }\n\n\
         --| A parameter that reads the turns.\n\
         type Dial.Tagged (a b: Dial) (same: a.turns = b.turns) = { tag: Nat }\n\n\
         --| An index and a constructor's field that read them.\n\
         type Dial.Still: (a: Dial) → (none: a.turns = 0) → Prop =\n  \
         | Still (a: Dial) (none: a.turns = 0): Dial.Still a none\n",
    )
    .unwrap();
    write(
        "Reader.sw",
        "--| Outside, the record's field is what the definition asks for.\n\
         def Reader.use (a b: Dial) (alike: Dial.Alike a b): Nat := Dial.alike a b alike.same\n",
    )
    .unwrap();
    let check = |file: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .arg("--std-dir")
            .arg(&std)
            .args(["check", "--std", file, "--no-cache"])
            .env("STITCHWORT_JOBS", "2")
            .current_dir(&scratch)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let text = String::from_utf8_lossy(&output.stdout).to_string()
            + &String::from_utf8_lossy(&output.stderr);
        (output.status.success(), text)
    };
    for file in ["Probe/Dial.sw", "Probe/Reader.sw"] {
        let (ok, text) = check(file);
        assert!(ok, "{file}: {text}");
    }
    let outside = [
        "type Reader.Alike (a b: Dial): Prop = { same: a.turns = b.turns }",
        "type Reader.Tagged (a: Dial) (none: a.turns = 0) = { tag: Nat }",
        "type Reader.Still: (a: Dial) → (none: a.turns = 0) → Prop = | Never (no: Void)",
        "def Reader.alike (a b: Dial) (same: a.turns = b.turns): Nat := 0",
        "theorem Reader.same ∀ (a b: Dial) (alike: Dial.Alike a b): a.turns = b.turns := alike.same",
    ];
    for declaration in outside {
        write("Reader.sw", &format!("--| Outside.\n{declaration}\n")).unwrap();
        let (ok, text) = check("Probe/Reader.sw");
        assert!(!ok, "{declaration}: {text}");
        assert!(
            text.contains(
                "[E-ABSTRACT] Error: `Dial` is abstract: its field `turns` can't be read"
            ),
            "{declaration}: {text}"
        );
    }
}

/// Copies the directory `from` to `to`, recursively.
pub(crate) fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap().flatten() {
        let (source, target) = (entry.path(), to.join(entry.file_name()));
        if source.is_dir() {
            copy_tree(&source, &target);
        } else {
            std::fs::copy(&source, &target).unwrap();
        }
    }
}

/// The library's name index is read from the cache directory only for the
/// library it was made from (SW-4812): a name added to a file of a
/// `--std-dir` copy resolves on the next check, and is gone again once the
/// edit is undone, which finds the first index again.
#[test]
fn editing_a_std_dir_file_misses_the_cached_name_index() {
    let scratch = TempFolder::new("stitchwort-index-std-dir");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let program = scratch.join("probe.sw");
    std::fs::write(
        &program,
        "import Std (Nat)\ndef probe: Nat := Nat.indexCacheProbe 3\n",
    )
    .unwrap();
    let cache = scratch.join("cache");
    let check = || {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["--std-dir", &std.display().to_string(), "check"])
            .arg(&program)
            .arg("--cache-dir")
            .arg(&cache)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let text = String::from_utf8_lossy(&output.stdout).to_string()
            + &String::from_utf8_lossy(&output.stderr);
        (output.status.success(), text)
    };
    let indexes = || std::fs::read_dir(cache.join("std-index")).map_or(0, |d| d.count());

    let file = std.join("Nat/Iterate.sw");
    let original = std::fs::read_to_string(&file).unwrap();
    let (ok, text) = check();
    assert!(!ok, "no such name yet:\n{text}");
    assert!(text.contains("indexCacheProbe"), "{text}");
    assert_eq!(indexes(), 1, "the index is written");

    std::fs::write(
        &file,
        format!("{original}\ndef Nat.indexCacheProbe (n: Nat): Nat := n\n"),
    )
    .unwrap();
    let (ok, text) = check();
    assert!(ok, "the added name resolves:\n{text}");
    assert_eq!(indexes(), 2, "the edited library has an index of its own");

    std::fs::write(&file, &original).unwrap();
    let (ok, text) = check();
    assert!(!ok, "the name is gone again:\n{text}");
    assert_eq!(indexes(), 2, "the first index is found again");
}

/// A scratch folder for one test.
fn scratch_dir(name: &str) -> TempFolder {
    TempFolder::new(&format!("stitchwort-{name}"))
}

/// Runs `stitchwort` in `cwd` with `args`; whether it succeeded and what it
/// said.
fn stitchwort_in(cwd: &Path, args: &[&str]) -> (bool, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let text = String::from_utf8_lossy(&output.stdout).to_string()
        + &String::from_utf8_lossy(&output.stderr);
    (output.status.success(), text)
}

/// How many library indexes the cache folder `cache` holds.
fn indexes_in(cache: &Path) -> usize {
    std::fs::read_dir(cache.join("std-index")).map_or(0, |d| d.count())
}

/// `run` and `test` of a file read and write the library's name index in
/// `--cache-dir` as `check` does (SW-4821), and write none with `--no-cache`.
#[test]
fn run_and_test_of_a_file_use_the_name_index_cache() {
    let scratch = scratch_dir("index-run-test");
    let file = scratch.join("probe.sw");
    std::fs::write(
        &file,
        "def main(): {IO} () := IO.print \"hi\"\ntest \"one\" := 1 + 1 = 2\n",
    )
    .unwrap();
    let file = file.display().to_string();
    for command in ["run", "test"] {
        let cache = scratch.join(format!("cache-{command}"));
        let cache_arg = cache.display().to_string();
        let (ok, text) = stitchwort_in(&scratch, &[command, &file, "--cache-dir", &cache_arg]);
        assert!(ok, "{command}:\n{text}");
        assert_eq!(indexes_in(&cache), 1, "{command} writes the index");
        let (ok, text) = stitchwort_in(&scratch, &[command, &file, "--cache-dir", &cache_arg]);
        assert!(ok, "{command} again:\n{text}");
        assert_eq!(indexes_in(&cache), 1, "{command} finds it again");

        let off = scratch.join(format!("off-{command}"));
        let off_arg = off.display().to_string();
        let (ok, text) = stitchwort_in(&scratch, &[command, &file, "--no-cache"]);
        assert!(ok, "{command} --no-cache:\n{text}");
        assert!(
            !scratch.join(".stitchwort").exists() && !off.exists(),
            "{command} --no-cache leaves no cache ({off_arg})"
        );
    }
}

/// `run` and `test` of a project use the project's `.stitchwort/cache`.
#[test]
fn run_and_test_of_a_project_use_the_name_index_cache() {
    let scratch = scratch_dir("index-project");
    std::fs::write(scratch.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::create_dir_all(scratch.join("src/Probe")).unwrap();
    std::fs::write(
        scratch.join("src/Probe/Main.sw"),
        "namespace Probe.Main\n\ndef main(): {IO} () := IO.print \"hi\"\n\ntest \"one\" := 1 + 1 = 2\n",
    )
    .unwrap();
    let cache = scratch.join(".stitchwort/cache");
    let (ok, text) = stitchwort_in(&scratch, &["run", "Probe.Main.main"]);
    assert!(ok, "run:\n{text}");
    assert_eq!(indexes_in(&cache), 1, "run writes the index");
    std::fs::remove_dir_all(cache.join("std-index")).unwrap();
    let (ok, text) = stitchwort_in(&scratch, &["test", "Probe.Main"]);
    assert!(ok, "test:\n{text}");
    assert_eq!(indexes_in(&cache), 1, "test writes the index");
}

/// `search` in a project starts its session from the project's cache, as
/// `check` does (SW-4935): it writes the library's name index there before
/// it reads the project. The project's namespaces clash, so the search
/// stops at that error, without loading the library.
#[test]
fn search_in_a_project_uses_the_name_index_cache() {
    let scratch = scratch_dir("index-search");
    std::fs::write(scratch.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::create_dir_all(scratch.join("src/P")).unwrap();
    std::fs::write(scratch.join("src/P.sw"), "namespace P\n\ndef Q: Nat := 1\n").unwrap();
    std::fs::write(
        scratch.join("src/P/Q.sw"),
        "namespace P.Q\n\ndef x: Nat := 1\n",
    )
    .unwrap();
    let (ok, text) = stitchwort_in(&scratch, &["search", "Nat"]);
    assert!(!ok && text.contains("E-NAMESPACE-CLASH"), "search:\n{text}");
    assert_eq!(
        indexes_in(&scratch.join(".stitchwort/cache")),
        1,
        "search writes the index"
    );
}

/// An edited `--std-dir` copy gets an index of its own under `run`, as under
/// `check`: the cache is keyed by the library's text.
#[test]
fn run_with_an_edited_std_dir_gets_its_own_index() {
    let scratch = scratch_dir("index-run-std-dir");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let program = scratch.join("probe.sw");
    std::fs::write(
        &program,
        "import Std (Nat)\ndef main(): {IO} () := IO.print \"hi\"\ndef probe: Nat := Nat.indexCacheProbe 3\n",
    )
    .unwrap();
    let (cache, std_arg, program_arg) = (
        scratch.join("cache"),
        std.display().to_string(),
        program.display().to_string(),
    );
    let cache_arg = cache.display().to_string();
    let run = || {
        stitchwort_in(
            &scratch,
            &[
                "--std-dir",
                &std_arg,
                "run",
                &program_arg,
                "--cache-dir",
                &cache_arg,
            ],
        )
    };
    let (ok, text) = run();
    assert!(
        !ok && text.contains("indexCacheProbe"),
        "no such name yet:\n{text}"
    );
    assert_eq!(indexes_in(&cache), 1);
    let file = std.join("Nat/Iterate.sw");
    let original = std::fs::read_to_string(&file).unwrap();
    std::fs::write(
        &file,
        format!("{original}\ndef Nat.indexCacheProbe (n: Nat): Nat := n\n"),
    )
    .unwrap();
    let (ok, text) = run();
    assert!(ok, "the added name resolves:\n{text}");
    assert_eq!(
        indexes_in(&cache),
        2,
        "the edited library has its own index"
    );
}

/// Sends `message` to a language server's input, framed.
fn lsp_send(input: &mut impl std::io::Write, message: &serde_json::Value) {
    let body = message.to_string();
    write!(input, "Content-Length: {}\r\n\r\n{body}", body.len()).unwrap();
    input.flush().unwrap();
}

/// The language server reads the library's name index from the first
/// workspace folder's cache folder when it has one (SW-4821), and doesn't
/// make a cache folder where there is none.
#[test]
fn the_language_server_uses_the_name_index_cache_of_its_workspace() {
    use serde_json::json;
    let scratch = scratch_dir("index-lsp");
    let cache = scratch.join(".stitchwort/cache");
    std::fs::create_dir_all(&cache).unwrap();
    let file = scratch.join("probe.sw");
    let text = "def one: Nat := 1\n";
    std::fs::write(&file, text).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("lsp")
        .current_dir(std::env::temp_dir())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("start the server");
    let mut input = child.stdin.take().unwrap();
    let root = format!("file://{}", scratch.display());
    lsp_send(
        &mut input,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "capabilities": {}, "workspaceFolders": [{"uri": root, "name": "probe"}]}}),
    );
    lsp_send(
        &mut input,
        &json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
    );
    lsp_send(
        &mut input,
        &json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": format!("{root}/probe.sw"), "languageId": "stitchwort", "version": 1, "text": text}}}),
    );
    // The first answers to the file are its diagnostics, which need a
    // session; the index is made by then.
    let mut output = std::io::BufReader::new(child.stdout.take().unwrap());
    let mut seen = String::new();
    loop {
        use std::io::{BufRead, Read};
        let mut length = None;
        loop {
            let mut line = String::new();
            if output.read_line(&mut line).unwrap() == 0 {
                panic!("the server stopped early:\n{seen}");
            }
            if line.trim().is_empty() {
                break;
            }
            if let Some(n) = line.trim().strip_prefix("Content-Length: ") {
                length = n.parse::<usize>().ok();
            }
        }
        let mut body = vec![0; length.expect("a length")];
        output.read_exact(&mut body).unwrap();
        let body = String::from_utf8_lossy(&body).to_string();
        seen.push_str(&body);
        if body.contains("publishDiagnostics") {
            break;
        }
    }
    lsp_send(
        &mut input,
        &json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown"}),
    );
    lsp_send(&mut input, &json!({"jsonrpc": "2.0", "method": "exit"}));
    drop(input);
    let _ = child.wait();
    assert_eq!(indexes_in(&cache), 1, "the server wrote the index");
}

/// `stitchwort version` names the library `--std-dir` gave, and fingerprints
/// its files, so two copies with different contents are told apart. The
/// `--version` flag still prints one line (SW-5150).
#[test]
fn version_reports_the_std_dir_and_fingerprint() {
    let first = scratch_dir("version-std-a");
    let second = scratch_dir("version-std-b");
    let (a, b) = (first.join("std"), second.join("std"));
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
    copy_tree(&checkout, &a);
    copy_tree(&checkout, &b);
    let changed = b.join("Nat/Iterate.sw");
    let text = std::fs::read_to_string(&changed).unwrap();
    std::fs::write(&changed, format!("{text}\n-- a different library\n")).unwrap();

    let version = |std: &Path| {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["--std-dir", &std.display().to_string(), "version"])
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let stdout = String::from_utf8_lossy(&output.stdout).to_string();
        assert!(
            output.status.success(),
            "version {}:\n{stdout}\n{}",
            std.display(),
            String::from_utf8_lossy(&output.stderr)
        );
        stdout
    };
    let fingerprint = |out: &str| {
        let line = out
            .lines()
            .find(|line| line.starts_with("std fingerprint: "))
            .unwrap_or_else(|| panic!("no fingerprint:\n{out}"));
        let hex = line.strip_prefix("std fingerprint: ").unwrap();
        assert_eq!(hex.len(), 16, "{out}");
        assert!(hex.chars().all(|c| c.is_ascii_hexdigit()), "{out}");
        hex.to_string()
    };
    let a_out = version(&a);
    let b_out = version(&b);
    assert!(
        a_out.contains(&format!("std: {} (--std-dir)", a.display())),
        "{a_out}"
    );
    assert!(
        b_out.contains(&format!("std: {} (--std-dir)", b.display())),
        "{b_out}"
    );
    assert_ne!(fingerprint(&a_out), fingerprint(&b_out), "contents differ");

    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["--std-dir", &a.display().to_string(), "version", "--json"])
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{stdout}");
    let json: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(json["version"], 1);
    assert_eq!(json["std"]["path"], a.display().to_string());
    assert_eq!(json["std"]["found_by"], "--std-dir");
    assert_eq!(json["std"]["fingerprint"], fingerprint(&a_out));
    // A build in a checkout says what it is of (SW-8417).
    let commit = json["commit"].as_str().unwrap();
    if Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../.git")
        .exists()
    {
        assert_ne!(commit, "unknown");
    }
    assert_eq!(json["built"].is_string(), commit.ends_with("-dirty"));
    assert!(a_out.contains(&format!("({commit}")), "{a_out}");

    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("--version")
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{stdout}");
    assert_eq!(stdout.lines().count(), 1, "{stdout}");
    assert!(stdout.starts_with("stitchwort "), "{stdout}");
}

/// A fault case: its name, the `(file, text)` appended to the library, the
/// arguments of the run, and the strings its output must contain.
type FaultCase = (
    &'static str,
    &'static [(&'static str, &'static str)],
    &'static [&'static str],
    &'static [&'static str],
);

/// A fault in the library's own source (SW-3859, SW-2074, SW-3261, SW-5104)
/// is an ordinary error with a code that points at the library file, for
/// whoever edits the library: never a panic or `E-INTERNAL`. Each case adds
/// `append` to the library file `file` of a copy, then checks `target`
/// (`--std FILE`, or the program `ok.sw`) against the copy.
#[test]
fn a_fault_in_the_std_source_is_an_ordinary_error() {
    let cases: [FaultCase; 5] = [
        (
            // The same theorem twice.
            "duplicate",
            &[(
                "List/Index.sw",
                "\ntheorem List.getOrExample: List.getOr [7, 8] 1 0 = 8 := byComputing\n",
            )],
            &["--std", "List/Index.sw"],
            &["E-DUPLICATE", "std/List/Index.sw", "declared twice"],
        ),
        (
            // A false theorem in the core.
            "core",
            &[(
                "core/Division.sw",
                "\ntheorem Nat.brokenCore: Nat.add 1 1 = 3 := byComputing\n",
            )],
            &["ok.sw"],
            &["E-STD-BROKEN", "std/core/Division.sw:", "E-REFL"],
        ),
        (
            // `arithmetic` in the core, before its lemmas are checked.
            "core-arithmetic",
            &[(
                "core/Division.sw",
                "\ntheorem Nat.tooEarly (n m: Nat) (h: n < m): n <= m := arithmetic\n",
            )],
            &["ok.sw"],
            &[
                "std/core/Division.sw:",
                "[E-ARITHMETIC] Error: `arithmetic` can't be used in the library's core",
            ],
        ),
        (
            // A header naming something that doesn't exist.
            "header",
            &[(
                "List/Index.sw",
                "\ntheorem List.badHeader ∀ (xs: List a): List.noSuchThing xs = xs := byComputing\n",
            )],
            &["--std", "List/Index.sw"],
            &["E-STD-BROKEN", "std/List/Index.sw:", "E-UNKNOWN-FIELD"],
        ),
        (
            // Two files that use each other.
            "cycle",
            &[
                (
                    "List/Filter.sw",
                    "\ntheorem List.cycA (xs: List Nat): List.length (List.sort xs) = List.length xs := List.sortLength xs\n",
                ),
                (
                    "List/SortLemmas.sw",
                    "\ntheorem List.cycB (v: a) (xs: List a) (h: List.Distinct xs): List.count xs (== v) = Bool.toNat (List.contains xs v) := List.countEqDistinct v xs h\n",
                ),
            ],
            &["--std", "List/Filter.sw"],
            &[
                "E-NAMESPACE-CYCLE",
                "std/List/Filter.sw",
                "std/List/SortLemmas.sw",
            ],
        ),
    ];
    for (name, appends, target, expected) in cases {
        let scratch = scratch_dir(&format!("broken-std-{name}"));
        let std = scratch.join("std");
        copy_tree(
            &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
            &std,
        );
        for (file, text) in appends {
            use std::io::Write;
            std::fs::OpenOptions::new()
                .append(true)
                .open(std.join(file))
                .unwrap()
                .write_all(text.as_bytes())
                .unwrap();
        }
        std::fs::write(scratch.join("ok.sw"), "theorem t: 1 = 1 := byComputing\n").unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args([
                "--std-dir",
                &std.display().to_string(),
                "check",
                "--no-cache",
            ])
            .args(target)
            .env("STITCHWORT_JOBS", "2")
            .current_dir(&scratch)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{name}: {stderr}");
        for want in expected {
            assert!(stderr.contains(want), "{name}: want {want}:\n{stderr}");
        }
        for unwanted in ["panicked", "INTERNAL", "internal error"] {
            assert!(
                !stderr.contains(unwanted),
                "{name}: found {unwanted}:\n{stderr}"
            );
        }
    }
}

/// A copy of the library under a fresh scratch folder, with `text` appended
/// to its file `file`, and a program `ok.sw`: the folder and the copy.
fn broken_std_copy(name: &str, file: &str, text: &str) -> (TempFolder, std::path::PathBuf) {
    use std::io::Write;
    let scratch = scratch_dir(name);
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    std::fs::OpenOptions::new()
        .append(true)
        .open(std.join(file))
        .unwrap()
        .write_all(text.as_bytes())
        .unwrap();
    std::fs::write(scratch.join("ok.sw"), "theorem t: 1 = 1 := byComputing\n").unwrap();
    (scratch, std)
}

/// A session that can't start because the library's source is broken gives
/// `--json` its diagnostics as structured data, not a panic's text: the
/// first diagnostic is the `error`, each has its code, severity and
/// message, and one that points at a library file has its file and line
/// (SW-5112).
#[test]
fn a_broken_std_is_structured_diagnostics_under_json() {
    let cases: [(&str, &str, &str, &str); 2] = [
        (
            "core",
            "core/Division.sw",
            "\ntheorem Nat.brokenCore: Nat.add 1 1 = 3 := byComputing\n",
            "E-STD-BROKEN",
        ),
        (
            "duplicate",
            "List/Index.sw",
            "\ntheorem List.getOrExample: List.getOr [7, 8] 1 0 = 8 := byComputing\n",
            "E-DUPLICATE",
        ),
    ];
    for (name, file, text, code) in cases {
        let (scratch, std) = broken_std_copy(&format!("json-std-{name}"), file, text);
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["--std-dir", &std.display().to_string()])
            .args(["test", "--json", "ok.sw"])
            .current_dir(&scratch)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{name}: {stdout}\n{stderr}");
        let json: serde_json::Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("{name}: not one JSON object ({e}):\n{stdout}"));
        assert_eq!(json["ok"], false, "{name}: {stdout}");
        assert_eq!(json["error"]["code"], code, "{name}: {stdout}");
        let diagnostics = json["diagnostics"].as_array().expect("diagnostics");
        assert_eq!(diagnostics[0]["code"], code, "{name}: {stdout}");
        assert_eq!(diagnostics[0]["severity"], "error", "{name}: {stdout}");
        if name == "core" {
            // The diagnostics after the header say where the core fails.
            assert!(
                diagnostics.iter().any(|d| d["code"] == "E-REFL"
                    && d["file"]
                        .as_str()
                        .is_some_and(|f| f.ends_with("core/Division.sw"))
                    && d["line"].as_u64().is_some()),
                "{name}: {stdout}"
            );
        } else {
            assert!(
                diagnostics[0]["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("declared twice")),
                "{name}: {stdout}"
            );
        }
        for unwanted in ["panicked", "E-INTERNAL"] {
            assert!(!stderr.contains(unwanted), "{name}: {stderr}");
        }
    }
}

/// The language server doesn't crash on a broken library: it shows the
/// fault as the open file's diagnostic and as an error message, and keeps
/// answering (SW-5112).
#[test]
fn the_language_server_reports_a_broken_std_instead_of_crashing() {
    use serde_json::json;
    use std::io::{BufRead, Read};
    let (scratch, std) = broken_std_copy(
        "lsp-broken-std",
        "List/Index.sw",
        "\ntheorem List.getOrExample: List.getOr [7, 8] 1 0 = 8 := byComputing\n",
    );
    let text = "def one: Nat := 1\n";
    std::fs::write(scratch.join("probe.sw"), text).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["--std-dir", &std.display().to_string(), "lsp"])
        .current_dir(&scratch)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("start the server");
    let mut input = child.stdin.take().unwrap();
    let root = format!("file://{}", scratch.display());
    lsp_send(
        &mut input,
        &json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {
            "capabilities": {}, "workspaceFolders": [{"uri": root, "name": "probe"}]}}),
    );
    lsp_send(
        &mut input,
        &json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
    );
    lsp_send(
        &mut input,
        &json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": format!("{root}/probe.sw"), "languageId": "stitchwort", "version": 1, "text": text}}}),
    );
    let mut output = std::io::BufReader::new(child.stdout.take().unwrap());
    let (mut shown, mut published) = (None, None);
    while shown.is_none() || published.is_none() {
        let mut length = None;
        loop {
            let mut line = String::new();
            if output.read_line(&mut line).unwrap() == 0 {
                panic!("the server stopped early: {shown:?} {published:?}");
            }
            if line.trim().is_empty() {
                break;
            }
            if let Some(n) = line.trim().strip_prefix("Content-Length: ") {
                length = n.parse::<usize>().ok();
            }
        }
        let mut body = vec![0; length.expect("a length")];
        output.read_exact(&mut body).unwrap();
        let message: serde_json::Value = serde_json::from_slice(&body).unwrap();
        match message["method"].as_str() {
            Some("window/showMessage") => shown = Some(message["params"].clone()),
            Some("textDocument/publishDiagnostics")
                if message["params"]["uri"]
                    .as_str()
                    .is_some_and(|u| u.ends_with("probe.sw")) =>
            {
                published = Some(message["params"]["diagnostics"].clone());
            }
            _ => {}
        }
    }
    let (shown, published) = (shown.unwrap(), published.unwrap());
    assert_eq!(shown["type"], 1, "an error message: {shown}");
    assert!(shown["message"].as_str().unwrap().contains("E-DUPLICATE"));
    let diagnostic = &published[0];
    assert_eq!(diagnostic["severity"], 1, "{published}");
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("E-DUPLICATE"),
        "{published}"
    );
    // Still running: it answers a shutdown.
    lsp_send(
        &mut input,
        &json!({"jsonrpc": "2.0", "id": 2, "method": "shutdown"}),
    );
    lsp_send(&mut input, &json!({"jsonrpc": "2.0", "method": "exit"}));
    drop(input);
    let _ = child.wait();
}

/// A broken doc link in a library file or the core is a warning for the
/// library's author (`check --std` says so), not a fault that stops every
/// program from loading (SW-6346).
#[test]
fn a_broken_doc_link_in_the_std_source_is_only_a_warning() {
    for (name, file) in [("file", "List/Index.sw"), ("core", "core/Division.sw")] {
        let scratch = scratch_dir(&format!("doc-link-std-{name}"));
        let std = scratch.join("std");
        copy_tree(
            &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
            &std,
        );
        {
            use std::io::Write;
            std::fs::OpenOptions::new()
                .append(true)
                .open(std.join(file))
                .unwrap()
                .write_all(
                    b"\n--| See [`List.noSuchLinkTarget`].\ntheorem linkProbe: 1 = 1 := byComputing\n",
                )
                .unwrap();
        }
        std::fs::write(
            scratch.join("ok.sw"),
            "def y: Nat := [1, 2].getOr 5 0\ndef z: Nat := [1, 2].getOr 5 1\n",
        )
        .unwrap();
        let dir = std.display().to_string();
        let (ok, text) = stitchwort_in(
            &scratch,
            &["--std-dir", &dir, "check", "--no-cache", "ok.sw"],
        );
        assert!(ok, "{name}: {text}");
        assert!(!text.contains("E-STD-BROKEN"), "{name}: {text}");
        let (ok, text) = stitchwort_in(
            &scratch,
            &[
                "--std-dir",
                &dir,
                "check",
                "--no-cache",
                "--std",
                "List/Index.sw",
            ],
        );
        assert!(ok, "{name}: {text}");
        assert!(text.contains("[W-DOC-LINK]"), "{name}: {text}");
        assert!(text.contains("List.noSuchLinkTarget"), "{name}: {text}");
    }
}

/// A lint in a library file (`L-RECEIVER-FIRST`: the `Meter` isn't the first
/// parameter) is a warning for its author, which `check --std` prints: the
/// file's tests run, and a program that uses it checks (SW-8509).
#[test]
fn a_lint_in_the_std_source_is_only_a_warning() {
    let scratch = scratch_dir("lint-std");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    std::fs::create_dir_all(std.join("Probe")).unwrap();
    std::fs::write(
        std.join("Probe/Meter.sw"),
        "--| A meter.\ntype Meter = { v: Nat }\n\n\
         --| Scales it.\ndef Meter.scale (k: Nat) (m: Meter): Meter := { v = k * m.v }\n\n\
         test \"scales\" := (Meter.scale 2 { v = 3 }).v == 6\n",
    )
    .unwrap();
    std::fs::write(
        scratch.join("uses.sw"),
        "import Std (Meter)\n\ndef six: Nat := (Meter.scale 2 { v = 3 }).v\n",
    )
    .unwrap();
    let dir = std.display().to_string();
    let run = |args: &[&str]| {
        let (ok, text) = stitchwort_in(&scratch, &[&["--std-dir", &dir], args].concat());
        assert!(ok, "{args:?}: {text}");
        assert!(!text.contains("E-STD-BROKEN"), "{args:?}: {text}");
        text
    };
    let tested = run(&["test", "--std", "Probe/Meter.sw"]);
    assert!(tested.contains("1 passed, 0 failed"), "{tested}");
    let checked = run(&["check", "--std", "Probe/Meter.sw"]);
    assert!(checked.contains("[L-RECEIVER-FIRST] Warning:"), "{checked}");
    run(&["check", "uses.sw"]);
}

/// SW-3851: a passing `check --std` prints the named files' warnings and
/// lint-hint count as `check FILE` does, before the summary line.
#[test]
fn check_std_prints_warnings_and_lint_hints_on_success() {
    let scratch = scratch_dir("check-std-warnings");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    {
        use std::io::Write;
        std::fs::OpenOptions::new()
            .append(true)
            .open(std.join("Nat/Arith.sw"))
            .unwrap()
            .write_all(b"\ndef Nat.zzProbe (b: Bool): Bool := if b then True else False\n")
            .unwrap();
    }
    let tokens = std.join("Parse/Tokens.sw");
    let text = std::fs::read_to_string(&tokens).unwrap();
    let edited = text.replacen(
        "| [token, .._] => token.offset",
        "| [token, ..more] => token.offset",
        1,
    );
    assert_ne!(edited, text);
    std::fs::write(&tokens, edited).unwrap();
    let dir = std.display().to_string();
    let (ok, text) = stitchwort_in(
        &scratch,
        &[
            "--std-dir",
            &dir,
            "check",
            "--std",
            "--no-cache",
            "Nat/Arith.sw",
            "Parse/Tokens.sw",
        ],
    );
    assert!(ok, "{text}");
    assert!(text.contains("[L-BOOL-COMPARE] Warning:"), "{text}");
    assert!(
        text.contains("1 lint hint, not shown: `stitchwort lint` lists them"),
        "{text}"
    );
    assert!(!text.contains("[L-UNUSED-PATTERN]"), "{text}");
    let warning = text.find("[L-BOOL-COMPARE]").unwrap();
    let hint = text.find("1 lint hint").unwrap();
    let summary = text
        .find("checked 2 standard library files")
        .unwrap_or_else(|| panic!("no summary:\n{text}"));
    assert!(warning < summary && hint < summary, "{text}");
}

/// SW-7977: `check --std` checks the tests of the files it names, so a file
/// it passes has tests `test --std` can run: a test body with a type error
/// fails the check, on every run (the check cache keeps a file without its
/// tests, so it mustn't answer for one). A file that only needs the file
/// with the bad test still checks, as a program that uses it does: the
/// tests checked are the named files'.
#[test]
fn check_std_checks_the_tests_of_the_files_it_names() {
    let (scratch, std) = broken_std_copy(
        "check-std-tests",
        "Option/Option.sw",
        "\ntest \"Option: a test that doesn't type-check\" := Option.isSome (Some 1) == \"no\"\n",
    );
    let dir = std.display().to_string();
    let check = |target: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["--std-dir", &dir, "check", "--std", target])
            .env("STITCHWORT_JOBS", "2")
            .current_dir(&scratch)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        (
            output.status.code(),
            String::from_utf8_lossy(&output.stderr).to_string(),
        )
    };
    // Twice: the second run has the first one's cache.
    for run in ["first", "second"] {
        let (code, stderr) = check("Option/Option.sw");
        assert_eq!(code, Some(1), "{run}: {stderr}");
        assert!(stderr.contains("[E-STD-BROKEN]"), "{run}: {stderr}");
        assert!(stderr.contains("[E-TYPE-MISMATCH]"), "{run}: {stderr}");
        // The library's tests are checked, not linted: the file's other
        // tests compare with `True` and `False`.
        assert!(!stderr.contains("[L-BOOL-COMPARE]"), "{run}: {stderr}");
    }
    let (code, stderr) = check("Option/Lemmas.sw");
    assert_eq!(code, Some(0), "{stderr}");
    let (ok, text) = stitchwort_in(&scratch, &["--std-dir", &dir, "check", "ok.sw"]);
    assert!(ok, "{text}");
}

/// SW-3851: a passing `check --std` on a core file prints its warning before
/// the core summary, without an empty standard-library summary.
#[test]
fn check_std_of_a_core_file_prints_its_warning() {
    let scratch = scratch_dir("check-std-core-warning");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    {
        use std::io::Write;
        std::fs::OpenOptions::new()
            .append(true)
            .open(std.join("core/Equality.sw"))
            .unwrap()
            .write_all(b"\ndef zzCoreProbe (b: Bool): Bool := if b then True else False\n")
            .unwrap();
    }
    let dir = std.display().to_string();
    let (ok, text) = stitchwort_in(
        &scratch,
        &[
            "--std-dir",
            &dir,
            "check",
            "--std",
            "--no-cache",
            "core/Equality.sw",
        ],
    );
    assert!(ok, "{text}");
    assert!(text.contains("[L-BOOL-COMPARE] Warning:"), "{text}");
    assert!(!text.contains("checked 0 standard library"), "{text}");
    let warning = text.find("[L-BOOL-COMPARE]").unwrap();
    let summary = text
        .find("checked 1 core file")
        .unwrap_or_else(|| panic!("no core summary:\n{text}"));
    assert!(warning < summary, "{text}");
}

/// A recursive library definition whose result is a `Delay` is tied with
/// `Effect.pfix`; written before the core declares `pfix`, it used to be
/// dropped without an error and only failed at a use, as "isn't finished"
/// (SW-6941). Now the definition itself gets an error saying why.
#[test]
fn a_recursive_delay_definition_before_pfix_is_an_error_at_the_definition() {
    let scratch = scratch_dir("delay-before-pfix");
    let std = scratch.join("std");
    copy_tree(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std"),
        &std,
    );
    let effect = std.join("core/Effect.sw");
    let source = std::fs::read_to_string(&effect).unwrap();
    let marker = "\n--| Moves a computation along a mapping";
    let at = source
        .find(marker)
        .expect("the marker is in core/Effect.sw");
    let probe = "\ndef Effect.probeD [op: Type] [res: op → Type] [a: Type] (n: Nat) (x: a): \
                 Delay op res a :=\n  match n with\n    | Zero => now x\n    | Succ k => \
                 bindD (Effect.probeD k x) (y => now y)\n";
    std::fs::write(
        &effect,
        format!("{}{probe}{}", &source[..at], &source[at..]),
    )
    .unwrap();
    std::fs::write(scratch.join("ok.sw"), "theorem t: 1 = 1 := byComputing\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args([
            "--std-dir",
            &std.display().to_string(),
            "check",
            "--no-cache",
            "ok.sw",
        ])
        .env("STITCHWORT_JOBS", "2")
        .current_dir(&scratch)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "stderr:\n{stderr}");
    for want in [
        "E-STD-BROKEN",
        "E-BUILTIN",
        "returns a `Delay`",
        "Effect.pfix",
        "std/core/Effect.sw:",
    ] {
        assert!(stderr.contains(want), "want {want}:\n{stderr}");
    }
}

/// `--std` names a library file by its name under the library folder, and
/// also by a path that exists on disk inside that folder, absolute or
/// relative to the current directory; a path outside the folder is an error
/// naming the folder (SW-7358).
#[test]
fn std_targets_may_be_paths_inside_the_library_folder() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo = manifest.join("../..");
    let src = manifest.join("../elab/src");
    let absolute = std::fs::canonicalize(src.join("std/Nat/Iterate.sw"))
        .unwrap()
        .display()
        .to_string();
    let cases = [
        (repo.as_path(), "crates/elab/src/std/Nat/Iterate.sw"),
        (src.as_path(), "std/Nat/Iterate.sw"),
        (repo.as_path(), absolute.as_str()),
        (repo.as_path(), "Nat/Iterate.sw"),
    ];
    for (cwd, target) in cases {
        let (ok, text) = stitchwort_in(cwd, &["test", "--std", target]);
        assert!(ok, "{target} from {}:\n{text}", cwd.display());
        assert!(text.contains("2 test(s): 2 passed"), "{target}:\n{text}");
    }

    let scratch = scratch_dir("std-outside");
    let outside = scratch.join("Outside.sw");
    std::fs::write(&outside, "def x: Nat := 1\n").unwrap();
    let outside = outside.display().to_string();
    for command in ["check", "test", "lint"] {
        let (ok, text) = stitchwort_in(&repo, &[command, "--std", &outside]);
        assert!(!ok, "{command}:\n{text}");
        assert!(
            text.contains("is not in the standard library folder") && text.contains("src/std"),
            "{command}:\n{text}"
        );
    }
}
