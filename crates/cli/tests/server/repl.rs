//! The REPL's commands, end to end: what a line typed at the prompt prints.

use std::io::Write;
use std::process::{Command, Stdio};

use crate::temp_folder::TempFolder;

/// Runs `stitchwort repl` with `input` at the prompt, and returns what it
/// printed.
fn repl(input: &str) -> std::process::Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("repl")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start stitchwort repl");
    child
        .stdin
        .take()
        .expect("the REPL's input")
        .write_all(input.as_bytes())
        .expect("write to the REPL");
    child.wait_with_output().expect("run stitchwort repl")
}

#[test]
fn type_only_prints_the_expression_and_its_type() {
    let output = repl(":t 1 + 2\n");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stderr, b"");
    let printed = String::from_utf8(output.stdout).expect("output is UTF-8");
    assert!(
        printed.lines().any(|line| line == "1 + 2: Nat"),
        "expected `1 + 2: Nat` in:\n{printed}"
    );
}

/// A project file's imports of the project's other namespaces resolve, and
/// the file's own names are in scope.
#[test]
fn a_project_file_is_loaded_with_its_project() {
    let dir = TempFolder::new("sw-repl-project");
    std::fs::create_dir_all(dir.join("src")).expect("make the project folder");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").expect("write the config");
    std::fs::write(
        dir.join("src/Base.sw"),
        "namespace Demo.Base\n\ndef one: Nat := 1\n",
    )
    .expect("write Base.sw");
    std::fs::write(
        dir.join("src/Top.sw"),
        "namespace Demo.Top\nimport Demo.Base (one)\n\ndef two: Nat := one + one\n",
    )
    .expect("write Top.sw");
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(args)
            .current_dir(&dir)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort")
    };
    let evaluated = run(&["eval", "src/Top.sw", "two"]);
    assert!(
        evaluated.status.success(),
        "{}",
        String::from_utf8_lossy(&evaluated.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&evaluated.stdout).trim(), "2: Nat");
}

/// A project file's imports are in scope for the expressions `eval` takes,
/// as they are for the file's own declarations: the expression may name what
/// the file imports, not only the namespace's own names (SW-3735).
#[test]
fn a_project_files_imports_are_in_scope() {
    let dir = TempFolder::new("sw-repl-imports");
    std::fs::create_dir_all(dir.join("src")).expect("make the project folder");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").expect("write the config");
    std::fs::write(
        dir.join("src/Base.sw"),
        "namespace Demo.Base\n\ndef one: Nat := 1\n",
    )
    .expect("write Base.sw");
    std::fs::write(
        dir.join("src/Top.sw"),
        "namespace Demo.Top\nimport Demo.Base (one)\n\ndef two: Nat := one + one\n",
    )
    .expect("write Top.sw");
    let evaluated = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["eval", "src/Top.sw", "one"])
        .current_dir(&dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&evaluated.stderr);
    assert!(evaluated.status.success(), "{stderr}");
    assert_eq!(String::from_utf8_lossy(&evaluated.stdout).trim(), "1: Nat");
}

/// A project that allows open goals prints one line for them when a file
/// loads, not a box for each; errors in the project still print in full.
#[test]
fn open_goals_allowed_by_the_project_print_one_line() {
    let dir = TempFolder::new("sw-repl-goals");
    std::fs::create_dir_all(dir.join("src")).expect("make the project folder");
    std::fs::write(
        dir.join("stitchwort.yaml"),
        "sources: [src]\ncheck:\n  open-goals: warn\n",
    )
    .expect("write the config");
    std::fs::write(
        dir.join("src/Ex.sw"),
        "namespace Demo.Ex\n\ndef one: Nat := 1\n\ndef a: Nat := ?\n\ndef b: Nat := ?\n",
    )
    .expect("write Ex.sw");
    let evaluated = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["eval", "src/Ex.sw", "one"])
        .current_dir(&dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&evaluated.stderr);
    assert!(evaluated.status.success(), "{stderr}");
    assert_eq!(String::from_utf8_lossy(&evaluated.stdout).trim(), "1: Nat");
    assert_eq!(
        stderr.trim(),
        "2 goals open, reported as warnings (`--strict` or `check: open-goals: error` makes them \
         errors); `stitchwort goal` lists them"
    );
}

/// What a `decreasing` function gives is computed wherever it is in a value,
/// though the kernel leaves its calls folded: inside a list, a record, a map,
/// another call, and for the library's own. A function, a proposition and a
/// type are shown as written (SW-9385).
#[test]
fn eval_computes_every_part_of_a_value() {
    let dir = TempFolder::new("sw-eval-whole");
    std::fs::write(
        dir.join("t.sw"),
        "namespace Probe\n\nimport Std (List, Map, Nat, Option, Text)\n\n\
         def halvings (n: Nat): Nat\n    decreasing n\n:=\n  \
         if n < 2 then 0 else 1 + halvings (n / 2)\n\n\
         def steps (n: Nat): List Nat\n    decreasing n\n:=\n  \
         if n < 2 then [n] else [n, ..steps (n / 2)]\n\n\
         type Box = { size: Nat, name: Text }\n\n\
         def boxed (n: Nat): Box\n    decreasing n\n:=\n  \
         if n < 2 then { size = halvings 9, name = \"end\" } else boxed (n / 2)\n\n\
         opaque def secret: Nat := 42\n",
    )
    .expect("write t.sw");
    for (expression, value) in [
        ("halvings 1000", "9: Nat"),
        ("[halvings 1000, 2 + 2]", "[9, 4]: List Nat"),
        ("steps 20", "[20, 10, 5, 2, 1]: List Nat"),
        ("Some (halvings 9)", "Some 3: Option Nat"),
        ("(boxed 9).size", "3: Nat"),
        (
            "(Map.empty.insert 1 (halvings 9)).get 1",
            "Some 3: Option Nat",
        ),
        ("secret", "42: Nat"),
        ("Nat.gcd 12 18", "6: Nat"),
        ("halvings 4 = 2", "Probe.halvings 4 = 2: Prop"),
    ] {
        let evaluated = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["eval", "t.sw", expression])
            .current_dir(&dir)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&evaluated.stderr);
        assert_eq!(
            String::from_utf8_lossy(&evaluated.stdout).trim(),
            value,
            "{expression}: {stderr}"
        );
        assert!(!stderr.contains("isn't a whole value"), "{stderr}");
    }
}

/// The proofs in a value don't keep it from being shown: a map's, that its keys
/// are in order, doubles with each insert, and a long one in a record is `…`,
/// where a short one is written (SW-9396).
#[test]
fn eval_leaves_out_long_proofs() {
    let dir = TempFolder::new("sw-eval-proofs");
    std::fs::write(
        dir.join("t.sw"),
        "namespace Probe\n\nimport Std (Map, Nat, Set)\n\n\
         type Counts = { seen: Map Nat Nat, turns: Nat }\n\n\
         def count (turns: Nat) (counts: Counts): Counts := match turns with\n  \
         | Zero => counts\n  \
         | Succ fewer => count fewer { seen = counts.seen.insert 1 turns, turns = counts.turns + 1 }\n\n\
         def none: Counts := { seen = Map.empty, turns = 0 }\n\n\
         def parities (turns: Nat) (set: Set Nat): Set Nat := match turns with\n  \
         | Zero => set\n  \
         | Succ fewer => parities fewer (set.insert (turns % 2))\n\n\
         type Even = { half: Nat, whole: Nat, twice: half + half = whole }\n\n\
         def zero: Even := { half = 0, whole = 0, twice = byComputing }\n\n\
         def evens (turns: Nat) (even: Even): Even := match turns with\n  \
         | Zero => even\n  \
         | Succ fewer =>\n    evens fewer {\n      half = even.half + 1,\n      \
         whole = even.whole + 2,\n      \
         twice = rewrite <- even.twice then arithmetic\n    }\n",
    )
    .expect("write t.sw");
    for (expression, value) in [
        (
            "count 20 none",
            "{ seen = Map.fromList [(1, 1)], turns = 20 }: Probe.Counts",
        ),
        (
            "[(count 20 none).seen]",
            "[Map.fromList [(1, 1)]]: List (Map Nat Nat [ord := Nat.instOrd])",
        ),
        ("(parities 20 Set.empty).toList", "[0, 1]: List Nat"),
        (
            "parities 20 Set.empty",
            "Set.fromList [0, 1]: Set Nat [ord := Nat.instOrd]",
        ),
        (
            "zero",
            "{ half = 0, whole = 0, twice = byComputing }: Probe.Even",
        ),
        (
            "evens 200 zero",
            "{ half = 200, whole = 400, twice = … }: Probe.Even",
        ),
    ] {
        let evaluated = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["eval", "t.sw", expression])
            .current_dir(&dir)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let stderr = String::from_utf8_lossy(&evaluated.stderr);
        assert_eq!(
            String::from_utf8_lossy(&evaluated.stdout).trim(),
            value,
            "{expression}: {stderr}"
        );
        assert!(!stderr.contains("isn't a whole value"), "{stderr}");
    }
}

/// A `byComputing` that fails on maps too large to write out with their proofs
/// still says what the two are (SW-9396).
#[test]
fn a_false_equation_of_maps_with_long_proofs_is_told() {
    let dir = TempFolder::new("sw-false-maps");
    std::fs::write(
        dir.join("t.sw"),
        "namespace Probe\n\nimport Std (Map, Nat)\n\n\
         def count (turns: Nat) (seen: Map Nat Nat): Map Nat Nat := match turns with\n  \
         | Zero => seen\n  \
         | Succ fewer => count fewer (seen.insert 1 turns)\n\n\
         theorem wrong: count 20 Map.empty = Map.empty.insert 1 2 := byComputing\n",
    )
    .expect("write t.sw");
    let checked = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", "t.sw"])
        .current_dir(&dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&checked.stderr);
    assert!(stderr.contains("[E-REFL]"), "{stderr}");
    assert!(
        stderr.contains("gives `Map.fromList [(1, 1)]` and `Map.fromList [(1, 2)]`"),
        "{stderr}"
    );
    assert!(!stderr.contains("E-RESOURCE"), "{stderr}");
}

/// A value that an axiom keeps from being computed is shown as it is, and
/// `eval` says so (SW-9385).
#[test]
fn eval_says_what_it_could_not_compute() {
    let dir = TempFolder::new("sw-eval-stuck");
    std::fs::write(
        dir.join("t.sw"),
        "namespace Probe\n\nimport Std (Eq, Nat, Quot)\n\n\
         def f (n: Nat): Nat := n\n\n\
         def g: (n: Nat) → Nat\n  | 0 => 0\n  | Succ n => Succ (g n)\n\n\
         theorem same ∀ (n: Nat): f n = g n := match n with\n  \
         | 0 => byComputing\n  | Succ n => Eq.cong Succ (same n)\n\n\
         def moved: Nat := J (_ _ => Nat) 7 (Quot.funext Nat (_ => Nat) f g same)\n",
    )
    .expect("write t.sw");
    let evaluated = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["eval", "t.sw", "[moved]"])
        .current_dir(&dir)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    let stderr = String::from_utf8_lossy(&evaluated.stderr);
    assert!(evaluated.status.success(), "{stderr}");
    assert!(
        stderr.contains("note: this isn't a whole value: `J (_ _ => Nat) 7 (")
            && stderr.contains("can't be computed further"),
        "{stderr}"
    );
}

/// `:t` on a declaration whose body is still `?` prints its type (the
/// header is checked); evaluating it stops at the `?` (D3777).
#[test]
fn type_only_works_on_a_declaration_with_an_open_goal() {
    let dir = TempFolder::new("sw-repl-type-open");
    std::fs::create_dir_all(dir.join("src")).expect("make the project folder");
    std::fs::write(
        dir.join("stitchwort.yaml"),
        "sources: [src]\ncheck:\n  open-goals: warn\n",
    )
    .expect("write the config");
    std::fs::write(
        dir.join("src/Ex.sw"),
        "namespace Demo.Ex\n\ndef a (n: Nat): Nat := ?\n",
    )
    .expect("write Ex.sw");
    let mut child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["repl", "src/Ex.sw"])
        .current_dir(&dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start stitchwort repl");
    child
        .stdin
        .take()
        .expect("the REPL's input")
        .write_all(b":t a\na 1\n")
        .expect("write to the REPL");
    let output = child.wait_with_output().expect("run stitchwort repl");
    let printed = String::from_utf8_lossy(&output.stdout);
    let errors = String::from_utf8_lossy(&output.stderr);
    assert!(
        printed.lines().any(|l| l == "a: Nat → Nat"),
        "expected `a: Nat → Nat` in:\n{printed}\n{errors}"
    );
    assert!(
        errors.contains("E-UNREACHABLE") && errors.contains("`a` isn't written yet"),
        "{errors}"
    );
}

/// What the REPL printed on stdout and stderr, as text.
fn printed(input: &str) -> (String, String) {
    let output = repl(input);
    (
        String::from_utf8(output.stdout).expect("output is UTF-8"),
        String::from_utf8(output.stderr).expect("errors are UTF-8"),
    )
}

#[test]
fn a_definition_is_usable_in_the_next_line() {
    let (out, err) = printed("def double (n: Nat): Nat := n + n\ndouble 21\n");
    assert_eq!(err, "");
    let lines: Vec<&str> = out.lines().collect();
    assert!(lines.contains(&"double: Nat → Nat"), "{out}");
    assert!(lines.contains(&"42: Nat"), "{out}");
}

#[test]
fn a_definition_can_go_on_over_lines() {
    let (out, err) = printed("def triple (n: Nat): Nat :=\n  n + n + n\ntriple 14\n");
    assert_eq!(err, "");
    assert!(out.lines().any(|line| line == "42: Nat"), "{out}");
}

/// The new definition answers to the name from then on; one made from the
/// old one before keeps what it used.
#[test]
fn a_redefinition_replaces_the_name_but_not_what_used_it() {
    let (out, err) = printed(
        "def one: Nat := 1\n\
         def next: Nat := one + 1\n\
         def one: Nat := 10\n\
         one\n\
         next\n\
         def one: Nat := true\n\
         one\n",
    );
    let lines: Vec<&str> = out.lines().collect();
    assert!(lines.contains(&"10: Nat"), "{out}");
    assert!(lines.contains(&"2: Nat"), "{out}");
    // A redefinition that fails leaves the name as it was.
    assert_eq!(
        lines.iter().filter(|line| **line == "10: Nat").count(),
        2,
        "{out}\n{err}"
    );
    assert!(err.contains("E-UNKNOWN-NAME"), "{err}");
}

#[test]
fn a_theorem_with_an_open_goal_reports_the_goal() {
    let (out, err) = printed("theorem t (n: Nat): n = n := ?\n");
    assert!(err.contains("[GOAL]") && err.contains("⊢ n = n"), "{err}");
    assert!(out.contains("t: "), "{out}");
}

#[test]
fn a_one_line_error_is_a_caret_without_a_box() {
    let (_, err) = printed("foo\n");
    assert_eq!(
        err,
        "    ^^^ not in scope\nerror[E-UNKNOWN-NAME]: unknown name `foo`\n"
    );
}

/// A declaration sees the session's imports, and leaves them for what is typed
/// after it (SW-9373).
#[test]
fn declarations_and_what_follows_them_see_the_imports() {
    let (out, err) = printed(
        "import Std (BiMap, Map)\n\
         import Std.Map (size)\n\
         def n: Nat := 1\n\
         size (Map.empty [k := Nat] [v := Nat])\n\
         def a: BiMap Nat Text := BiMap.empty\n\
         def m: Map Nat Nat := Map.empty\n\
         def keys: List Nat := m.keys\n\
         def bad: Nat := True\n\
         import Std (Set)\n\
         def size: Nat := 7\n\
         size\n\
         def s: Set Nat := Set.empty\n",
    );
    let lines: Vec<&str> = out.lines().collect();
    for line in [
        "n: Nat",
        "0: Nat",
        "a: BiMap Nat Text [ordKey := Nat.instOrd] [ordValue := Text.instOrd]",
        "m: Map Nat Nat [ord := Nat.instOrd]",
        "keys: List Nat",
        "7: Nat",
        "s: Set Nat [ord := Nat.instOrd]",
    ] {
        assert!(lines.contains(&line), "no `{line}` in:\n{out}\n{err}");
    }
    assert_eq!(err.matches("error[").count(), 1, "{err}");
    // `def size` is meant to take the name over from the import.
    assert!(!format!("{out}{err}").contains("L-IMPORT-SHADOW"), "{err}");
}
