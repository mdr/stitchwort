//! `stitchwort trial-edits` and `stitchwort hash` (SW-2648, SW-2647): the
//! trial check for arbitrary edits, and for an edited copy of the library.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh as _};

use serde_json::Value;

fn stitchwort(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(dir)
        .fresh_output()
}

fn json(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "not JSON ({e}): {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("stitchwort-trial-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

const BEFORE: &str = "\
namespace Laws

import Std (Nat)

theorem addZ: ∀ (n: Nat) => n + 0 = n := Nat.addZero

def limit: Nat := 100
";

/// The same theorem moved to the header: another proof term. The edits are
/// the whole file.
const AFTER: &str = "\
namespace Laws

import Std (Nat)

theorem addZ (n: Nat): n + 0 = n := Nat.addZero n

def limit: Nat := 100
";

fn names(value: &Value, key: &str) -> Vec<String> {
    value[key]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["name"].as_str().unwrap().to_string())
        .collect()
}

#[test]
fn trial_edits_reports_by_promise_and_applies_only_when_asked() {
    let dir = scratch("project");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/laws.sw"), BEFORE).unwrap();
    let edits = serde_json::json!([{ "file": "src/laws.sw", "text": AFTER }]);
    std::fs::write(dir.join("edits.json"), edits.to_string()).unwrap();

    // The same meaning: the proof term moved, so the hash did.
    let output = stitchwort(&dir, &["trial-edits", "edits.json", "--json", FRESH]);
    assert_eq!(output.status.code(), Some(1));
    let result = json(&output);
    assert_eq!(result["version"], 1);
    assert_eq!(result["status"], "problems");
    assert_eq!(result["promise"], "same-meaning");
    assert_eq!(result["applied"], false);
    assert_eq!(names(&result, "changed"), ["addZ"]);

    // The same statement: accepted, and still not written.
    let args = [
        "trial-edits",
        "edits.json",
        "--same-statement",
        "--json",
        FRESH,
    ];
    let output = stitchwort(&dir, &args);
    assert_eq!(output.status.code(), Some(0));
    let result = json(&output);
    assert_eq!(result["status"], "clean");
    assert_eq!(result["proofsChanged"], serde_json::json!(["Laws.addZ"]));
    assert_eq!(
        std::fs::read_to_string(dir.join("src/laws.sw")).unwrap(),
        BEFORE
    );

    // Written on request; the hashes then are those the trial checked.
    let args = [
        "trial-edits",
        "edits.json",
        "--same-statement",
        "--apply",
        "--json",
        FRESH,
    ];
    let result = json(&stitchwort(&dir, &args));
    assert_eq!(result["applied"], true);
    assert_eq!(
        std::fs::read_to_string(dir.join("src/laws.sw")).unwrap(),
        AFTER
    );
    let hashes = json(&stitchwort(&dir, &["hash", "--json", "Laws.addZ", FRESH]));
    let decl = &hashes["declarations"][0];
    assert_eq!(decl["kind"], "theorem");
    assert_eq!(decl["hash"].as_str().unwrap().len(), 64);
    assert_eq!(decl["typeHash"].as_str().unwrap().len(), 64);

    // A namespace names what is in it, though it's no declaration itself
    // (SW-8633); a name that nothing goes by is still missing.
    let output = stitchwort(&dir, &["hash", "Laws", FRESH]);
    assert!(output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stdout).contains(" Laws.addZ\n"));
    assert_eq!(String::from_utf8_lossy(&output.stderr), "");
    let output = stitchwort(&dir, &["hash", "Laws", "Law", FRESH]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "error: no declaration or namespace `Law`\n"
    );

    // A definition's body is not allowed to change under either promise.
    let body = AFTER.replace("Nat := 100", "Nat := 101");
    let edits = serde_json::json!([{ "file": "src/laws.sw", "text": body }]);
    std::fs::write(dir.join("edits.json"), edits.to_string()).unwrap();
    for flags in [&["--json"][..], &["--same-statement", "--json"][..]] {
        let mut args = vec!["trial-edits", "edits.json", FRESH];
        args.extend(flags);
        let output = stitchwort(&dir, &args);
        assert_eq!(output.status.code(), Some(1));
        assert_eq!(names(&json(&output), "changed"), ["limit"]);
    }

    // Proofs only: refused because the body changed outside proofs, and
    // the JSON says where, as the human text does.
    let output = stitchwort(
        &dir,
        &[
            "trial-edits",
            "edits.json",
            "--proofs-only",
            "--json",
            FRESH,
        ],
    );
    assert_eq!(output.status.code(), Some(1));
    let result = json(&output);
    assert_eq!(names(&result, "changed"), ["limit"]);
    let difference = &result["changed"][0]["difference"];
    assert_eq!(difference["at"], "body");
    assert_eq!(difference["old"], "100");
    assert_eq!(difference["new"], "101");

    let output = stitchwort(&dir, &["trial-edits", "edits.json", "--proofs-only", FRESH]);
    assert_eq!(output.status.code(), Some(1));
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(
        text.contains("the first difference is at body (`100` → `101`)"),
        "{text}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// An edited copy of the library: one theorem given another proof of the
/// same statement. The original is the library this run reads.
#[test]
fn trial_edits_compares_an_edited_library_with_the_original() {
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
    let copy = scratch("std");
    copy_dir(&std, &copy);
    let file = copy.join("Bool/ToNat.sw");
    let text = std::fs::read_to_string(&file).unwrap();
    let before = "theorem Bool.toNatOdd ∀ (b: Bool): (b.toNat % 2 == 1) = b := match b with | False | True => byComputing";
    let after = "theorem Bool.toNatOdd ∀ (b: Bool): (b.toNat % 2 == 1) = b := match b with | False | True => Eq.flipped byComputing";
    assert!(text.contains(before));
    std::fs::write(&file, text.replace(before, after)).unwrap();

    let copy_arg = copy.display().to_string();
    let cwd = scratch("std-cwd");
    let output = stitchwort(&cwd, &["--std-dir", &copy_arg, "trial-edits", "--json"]);
    assert_eq!(output.status.code(), Some(1));
    let result = json(&output);
    assert_eq!(result["mode"], "std");
    assert_eq!(names(&result, "changed"), ["Std.Bool.toNatOdd"]);
    assert_eq!(result["changed"][0]["kind"], "theorem");

    let args = [
        "--std-dir",
        &copy_arg,
        "trial-edits",
        "--same-statement",
        "--json",
    ];
    let output = stitchwort(&cwd, &args);
    assert_eq!(output.status.code(), Some(0));
    let result = json(&output);
    assert_eq!(result["status"], "clean");
    assert_eq!(
        result["proofsChanged"],
        serde_json::json!(["Std.Bool.toNatOdd"])
    );
    let _ = std::fs::remove_dir_all(&copy);
    let _ = std::fs::remove_dir_all(&cwd);
}

/// `hash --json --uses` writes `uses` for every declaration, as an empty
/// list when it mentions no declaration (SW-4794), and `statementUses` for
/// what the statement alone mentions: a theorem that names a declaration
/// only in its proof has it in `uses` but not in `statementUses`
/// (SW-6336).
#[test]
fn hash_json_uses_separates_statement_mentions_from_the_proof_s() {
    let dir = scratch("hash-uses");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/id.sw"),
        "namespace Laws\n\
         \n\
         def id (a: Type) (x: a): a := x\n\
         \n\
         def same (a: Type) (x: a): x = x := byComputing\n\
         \n\
         theorem inStatement (a: Type) (x: a): id a x = x := byComputing\n\
         \n\
         theorem inProof (a: Type) (x: a): x = x := same a x\n",
    )
    .unwrap();

    let output = stitchwort(&dir, &["hash", "--json", "--uses", FRESH]);
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let hashes = json(&output);
    let declarations = hashes["declarations"].as_array().unwrap();
    let find = |name: &str| {
        declarations
            .iter()
            .find(|d| d["name"] == name)
            .unwrap_or_else(|| panic!("no `{name}` in {hashes}"))
    };
    assert_eq!(find("Laws.id")["uses"], serde_json::json!([]));
    assert_eq!(find("Laws.id")["statementUses"], serde_json::json!([]));
    // `id` is in the statement; `same` only in the proof.
    assert_eq!(
        find("Laws.inStatement")["uses"],
        serde_json::json!(["Laws.id"])
    );
    assert_eq!(
        find("Laws.inStatement")["statementUses"],
        serde_json::json!(["Laws.id"])
    );
    assert_eq!(
        find("Laws.inProof")["uses"],
        serde_json::json!(["Laws.same"])
    );
    assert_eq!(find("Laws.inProof")["statementUses"], serde_json::json!([]));
    let _ = std::fs::remove_dir_all(&dir);
}

/// `hash` on a project that doesn't check reports the errors on standard
/// error as `check` does, and fails with its status (SW-2727).
#[test]
fn hash_reports_the_errors_that_stop_a_project_checking() {
    let dir = scratch("hash-errors");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/bad.sw"),
        "namespace Other\n\ndef x: Nat := True\n",
    )
    .unwrap();

    let check = stitchwort(&dir, &["check", FRESH]);
    assert_eq!(
        check.status.code(),
        Some(1),
        "check:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    let errors = String::from_utf8_lossy(&check.stderr).to_string();
    assert!(errors.contains("[E-TYPE-MISMATCH]"), "{errors}");

    for args in [&["hash", FRESH][..], &["hash", FRESH, "--json"][..]] {
        let output = stitchwort(&dir, args);
        assert_eq!(
            output.status.code(),
            Some(1),
            "{args:?}:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        // Text prints nothing; `--json` prints the one failed object (SW-1952).
        let printed = String::from_utf8_lossy(&output.stdout);
        if args.contains(&"--json") {
            let value: serde_json::Value = serde_json::from_str(&printed).expect("one object");
            assert_eq!(value["ok"], false, "{args:?}: {printed}");
        } else {
            assert!(
                printed.is_empty(),
                "{args:?} printed to standard output:\n{printed}"
            );
        }
        assert_eq!(
            String::from_utf8_lossy(&output.stderr),
            errors,
            "{args:?} should report the check's errors"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

fn copy_dir(from: &Path, to: &Path) {
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            std::fs::create_dir_all(&target).unwrap();
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// Names are answered from their own namespaces and what those use: what
/// else the project holds may even be wrong. What is printed is the same as
/// from the whole project (SW-8640).
#[test]
fn hash_of_a_name_checks_only_its_namespace_and_what_that_uses() {
    let dir = scratch("one-namespace");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/laws.sw"), BEFORE).unwrap();
    let user = "\
namespace Laws.Users

import Laws (limit)
import Std (Nat)

type Size = | Small | Big (n: Nat)

def twice: Nat := limit + limit
";
    std::fs::write(dir.join("src/users.sw"), user).unwrap();
    let other = dir.join("src/other.sw");
    std::fs::write(
        &other,
        "namespace Other\n\nimport Std (Nat)\n\ndef n: Nat := 1\n",
    )
    .unwrap();
    let printed = |names: &[&str]| {
        let output = stitchwort(&dir, &[&["hash", FRESH], names].concat());
        assert!(output.status.success(), "{names:?}: {output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let whole = printed(&[]);
    let of = |name: &str| -> String {
        (whole.lines())
            .filter(|l| l.contains(&format!(" {name}")))
            .map(|l| format!("{l}\n"))
            .collect()
    };
    assert_eq!(whole.lines().filter(|l| l.contains(" Other.")).count(), 1);

    std::fs::write(&other, "namespace Other\n\ndef n: Nat := missing\n").unwrap();
    assert!(!stitchwort(&dir, &["hash", FRESH]).status.success());
    for name in ["Laws.Users", "Laws.Users.twice", "Laws.limit", "Laws"] {
        assert_eq!(printed(&[name]), of(name), "{name}");
        assert!(!of(name).is_empty(), "{name}");
    }
    let missing = stitchwort(&dir, &["hash", "Laws.limits", "Std.Nat", FRESH]);
    assert_eq!(missing.status.code(), Some(1), "{missing:?}");
    assert_eq!(String::from_utf8_lossy(&missing.stdout), "");
    assert_eq!(
        String::from_utf8_lossy(&missing.stderr),
        "error: no declaration or namespace `Laws.limits`\n\
         error: no declaration or namespace `Std.Nat`\n"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// `hash --std` takes a declaration, or a file as `check --std` does, and
/// loads what it needs of the library: a fault in another file is no
/// matter (SW-8640).
#[test]
fn hash_std_of_a_name_loads_only_the_files_it_needs() {
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
    let copy = scratch("std-names");
    copy_dir(&std, &copy);
    let broken = copy.join("Http/Serve.sw");
    let text = std::fs::read_to_string(&broken).unwrap();
    let text = format!("{text}\ndef Http.Serve.wrong: Nat := \"text\"\n");
    std::fs::write(&broken, text).unwrap();
    let copy_arg = copy.display().to_string();
    let cwd = scratch("std-names-cwd");
    let hash = |names: &[&str]| {
        let args = [&["--std-dir", &copy_arg, "hash", "--std"], names].concat();
        stitchwort(&cwd, &args)
    };
    let printed = |name: &str| {
        let output = hash(&[name]);
        assert!(output.status.success(), "{name}: {output:?}");
        String::from_utf8(output.stdout).unwrap()
    };
    let one = printed("Std.Bool.toNatOdd");
    let file = printed("Bool/ToNat.sw");
    let path = copy.join("Bool/ToNat.sw").display().to_string();
    assert_eq!(printed(&path), file);
    assert_eq!(printed("Std.Bool.ToNat"), file);
    assert!(one.lines().all(|l| file.contains(l)), "{one}\n{file}");
    let missing = hash(&["Std.Bool.noSuchThing"]);
    assert_eq!(missing.status.code(), Some(1), "{missing:?}");
    let _ = std::fs::remove_dir_all(&copy);
    let _ = std::fs::remove_dir_all(&cwd);
}
