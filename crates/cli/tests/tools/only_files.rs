//! `check --only THEOREM file.sw`: a file on its own is checked for some of
//! its theorems, with what `check --only` promises in a project
//! (`project.rs`).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh as _};

const PROOFS: &str = "\
def double (n: Nat): Nat := n + n

theorem helper : double 2 = 4 := byComputing

theorem Shop.usesHelper : double 2 = 4 := helper

theorem unrelated : double 3 = 6 := byComputing

theorem broken : double 3 = 7 := byComputing
";

/// A fresh temporary folder for `test` with `files` in it.
fn folder(test: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "stitchwort-only-files-{}-{test}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files {
        let full = dir.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    dir
}

fn stitchwort(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(cwd)
        .fresh_output()
}

/// Runs `check args` without the caches: whether it passed, and what it said.
fn check(cwd: &Path, args: &[&str]) -> (bool, String) {
    let mut all = vec!["check", FRESH];
    all.extend_from_slice(args);
    said(&stitchwort(cwd, &all))
}

fn said(output: &Output) -> (bool, String) {
    let err = String::from_utf8(output.stderr.clone()).unwrap();
    (output.status.success(), err)
}

/// The theorems named and what they use are checked, the last line says how
/// many weren't, and a wrong theorem that isn't named isn't noticed.
#[test]
fn only_checks_the_named_theorems_of_a_file() {
    let namespaced = format!("namespace Demo\n\n{PROOFS}");
    let dir = folder("named", &[("a.sw", PROOFS), ("ns.sw", &namespaced)]);

    for (names, file, checked) in [
        ("unrelated", "a.sw", "checked 1 of 4 theorems of a.sw: "),
        ("Shop.usesHelper", "a.sw", "checked 2 of 4 theorems of a.sw"),
        (
            "Demo.unrelated",
            "ns.sw",
            "checked 1 of 4 theorems of ns.sw",
        ),
    ] {
        let (ok, err) = check(&dir, &["--only", names, file]);
        assert!(ok, "{names}: {err}");
        assert!(err.contains(checked), "{names}: {err}");
        assert!(err.contains("were NOT checked"), "{names}: {err}");
        assert!(!err.contains(&format!("checked {file}")), "{names}: {err}");
    }

    let (ok, err) = check(&dir, &["--only", "broken", "a.sw"]);
    assert!(!ok && err.contains("[E-REFL]"), "{err}");
    assert!(!err.contains("NOT checked"), "{err}");
}

/// Everything that isn't a theorem is checked as usual, so its errors show.
#[test]
fn only_still_reports_a_definitions_error() {
    let text = format!("{PROOFS}\ndef bad: Nat := True\n");
    let dir = folder("bad-def", &[("a.sw", &text)]);
    let (ok, err) = check(&dir, &["--only", "unrelated", "a.sw"]);
    assert!(!ok && err.contains("[E-TYPE-MISMATCH]"), "{err}");
    assert!(!err.contains("[E-REFL]"), "{err}");
}

/// Several files are each checked for the names that are theirs, and a file
/// with no theorems is checked whole.
#[test]
fn only_with_several_files_finds_a_name_in_any() {
    let dir = folder(
        "several",
        &[
            ("a.sw", PROOFS),
            ("b.sw", "theorem other : 1 = 1 := byComputing\n"),
            ("c.sw", "def three: Nat := 3\n"),
        ],
    );
    let (ok, err) = check(&dir, &["--only", "unrelated,other", "a.sw", "b.sw", "c.sw"]);
    assert!(ok, "{err}");
    for line in [
        "checked 1 of 4 theorems of a.sw: the other 3 were NOT checked",
        "checked 1 of 1 theorems of b.sw: all of them were needed",
        "checked c.sw",
    ] {
        assert!(err.contains(line), "{line}: {err}");
    }
}

/// Each name that is no theorem is reported, with the full name it may have
/// meant, and then nothing is checked. A theorem that doesn't parse has its
/// syntax error instead.
#[test]
fn only_reports_each_unknown_name_of_a_file() {
    let unread = format!("{PROOFS}\ntheorem unread : double 3 = := byComputing\n");
    let dir = folder("unknown", &[("a.sw", PROOFS), ("unread.sw", &unread)]);

    let names = "unrelated,nope,double,usesHelper,Main.helper,Shop,unrelatde";
    let (ok, err) = check(&dir, &["--only", names, "a.sw"]);
    assert!(!ok, "{err}");
    for message in [
        "[E-UNKNOWN-THEOREM] Error: there's no theorem `nope` in `a.sw`\n",
        "none of the other theorems named was checked",
        "`double` is not a theorem",
        "there's no theorem `usesHelper` in `a.sw`; did you mean `Shop.usesHelper`?",
        // The name a trace gives it.
        "there's no theorem `Main.helper` in `a.sw`; did you mean `helper`?",
        "`--only` takes theorem names, such as `Shop.usesHelper`",
        "there's no theorem `unrelatde` in `a.sw`; did you mean `unrelated`?",
    ] {
        assert!(err.contains(message), "{message}: {err}");
    }
    assert!(!err.contains("checked 1"), "{err}");

    let (ok, err) = check(&dir, &["--only", "unread", "unread.sw"]);
    assert!(!ok && err.contains("[E-PARSE]"), "{err}");
    assert!(!err.contains("[E-UNKNOWN-THEOREM]"), "{err}");
}

const UNREAD: &str = "\
theorem fine : 1 + 1 = 2 := byComputing

theorem usesLater ∀ (n: Nat): later n = n := byComputing

theorem usesWrong : 1 = 2 := wrong

theorem wrong : 1 = 2 := byComputing

def later (n: Nat): Nat := n (

theorem after : 2 + 2 = 4 := byComputing
";

/// After an error that isn't in the theorem named, such as a syntax error
/// elsewhere in the file, a line says of each theorem named whether it was
/// checked and accepted; the error is reported once.
#[test]
fn only_says_what_it_found_of_each_theorem_after_a_syntax_error() {
    let dir = folder("verdicts", &[("a.sw", UNREAD)]);
    let accepted =
        |name: &str| format!("`{name}` is accepted: what is reported above isn't in it\n");
    let waits = "`usesLater` wasn't checked: it needs `later` (a.sw:9:31), which has an error\n";
    for (names, lines) in [
        ("fine", vec![accepted("fine")]),
        ("after", vec![accepted("after")]),
        (
            "fine,usesLater,wrong,after",
            vec![
                accepted("fine"),
                waits.to_string(),
                "`wrong` has an error, shown above\n".to_string(),
                accepted("after"),
            ],
        ),
    ] {
        let (ok, err) = check(&dir, &["--only", names, "a.sw"]);
        assert!(!ok, "{names}: {err}");
        assert_eq!(err.matches("[E-PARSE]").count(), 1, "{names}: {err}");
        assert!(err.ends_with(&lines.concat()), "{names}: {err}");
    }
    let (ok, err) = check(&dir, &["--only", "usesWrong", "a.sw"]);
    assert!(
        !ok && err.contains("`usesWrong` is accepted, assuming `wrong`, which has an error"),
        "{err}"
    );

    // One with an error that is the only thing asked for: the report says it.
    let (ok, err) = check(&dir, &["--only", "wrong", "a.sw"]);
    assert!(!ok && !err.contains("shown above"), "{err}");
    // Without `--only`, nothing is said.
    let (ok, err) = check(&dir, &["a.sw"]);
    assert!(!ok && !err.contains("is accepted"), "{err}");
}

/// A theorem named that doesn't parse doesn't keep the others named from
/// being checked, and a name that isn't found says where it may be hidden.
#[test]
fn only_checks_the_others_where_one_named_does_not_parse() {
    let text = format!("{PROOFS}\ntheorem unread : double 3 = := byComputing\n");
    let misspelt = "theorem fine : 1 = 1 := byComputing\n\ntheoerm lost : 1 = 1 := byComputing\n";
    let dir = folder("one-unread", &[("a.sw", &text), ("b.sw", misspelt)]);
    let (ok, err) = check(&dir, &["--only", "unrelated,unread", "a.sw"]);
    assert!(!ok, "{err}");
    assert_eq!(err.matches("[E-PARSE]").count(), 1, "{err}");
    assert!(err.contains("`unrelated` is accepted: "), "{err}");
    assert!(err.contains("`unread` has an error, shown above"), "{err}");

    let (ok, err) = check(&dir, &["--only", "lost", "b.sw"]);
    assert!(!ok, "{err}");
    assert!(err.contains("there's no theorem `lost` in `b.sw`"), "{err}");
    assert!(err.contains("this syntax error may hide it"), "{err}");
}

/// `--timings` calls a theorem what `--only` takes.
#[test]
fn timings_names_can_be_given_to_only() {
    let text =
        format!("{PROOFS}\ndef isZero: Nat -> Bool\n  | Zero => True\n  | Succ _ => False\n");
    let dir = folder("timings", &[("a.sw", &text)]);
    let (ok, err) = check(
        &dir,
        &["--timings=all", "--only", "Shop.usesHelper", "a.sw"],
    );
    assert!(ok, "{err}");
    for name in ["double ", "isZero (equations) ", "Shop.usesHelper "] {
        assert!(err.lines().any(|l| l.starts_with(name)), "{name}: {err}");
    }
    assert!(!err.contains("Main."), "{err}");
}

/// `--verify-cache` has nothing to compare for a file, and says so.
#[test]
fn verify_cache_with_a_file_says_it_did_nothing() {
    let dir = folder("verify", &[("a.sw", "def one: Nat := 1\n")]);
    let (ok, err) = said(&stitchwort(&dir, &["check", "--verify-cache", "a.sw"]));
    assert!(
        ok && err.contains("note: --verify-cache did nothing"),
        "{err}"
    );
}

/// With the caches on, a check of one theorem leaves nothing behind that a
/// full check, or a run, takes for a check of the file.
#[test]
fn only_never_counts_as_a_check_of_the_file() {
    let text = format!("{PROOFS}\ndef main (): Text := \"ran\"\n");
    let dir = folder("caches", &[("a.sw", &text)]);
    let cached = |args: &[&str]| {
        let mut all = args.to_vec();
        all.extend(["--cache-dir", "cache"]);
        said(&stitchwort(&dir, &all))
    };
    for _ in 0..2 {
        let (ok, err) = cached(&["check", "--only", "unrelated", "a.sw"]);
        assert!(ok, "{err}");
        assert!(err.contains("checked 1 of 4 theorems"), "{err}");
    }
    for command in ["check", "run"] {
        let (ok, err) = cached(&[command, "a.sw"]);
        assert!(!ok && err.contains("[E-REFL]"), "{command}: {err}");
    }
}

/// A project's source file is still refused, saying what to write; a file in
/// the project's folder that isn't one of its sources is on its own.
#[test]
fn only_with_a_projects_file_says_to_name_the_theorem() {
    let namespaced = format!("namespace P\n\n{PROOFS}");
    let dir = folder(
        "project",
        &[
            ("stitchwort.yaml", ""),
            ("src/a.sw", &namespaced),
            ("scratch.sw", PROOFS),
        ],
    );
    let (ok, err) = check(&dir, &["--only", "unrelated", "src/a.sw"]);
    assert!(!ok, "{err}");
    assert!(
        err.contains("error: --only names theorems of a project's namespaces, not of a file")
            && err.contains("`stitchwort check --only P.unrelated`"),
        "{err}"
    );

    let (ok, err) = check(&dir, &["--only", "unrelated", "scratch.sw", "P"]);
    assert!(
        !ok && err.contains("give either files or names in the project, not both"),
        "{err}"
    );

    let (ok, err) = check(&dir, &["--only", "unrelated", "scratch.sw"]);
    assert!(ok && err.contains("checked 1 of 4 theorems"), "{err}");
}
