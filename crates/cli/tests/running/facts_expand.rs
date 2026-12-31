//! `check --expand-facts` end to end: the terms it writes for every
//! `byFacts` of `examples/accept/facts-probes.sw`, `facts-forms.sw`,
//! `facts-cases-then.sw`, `facts-conclusion-parts.sw` and
//! `facts-long-test.sw`, and of a project's namespaces, check again (docs/syntax.md, "byFacts").

use std::path::Path;
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh as _};

use crate::common;

fn output(mut command: Command, dir: &Path) -> Output {
    command.current_dir(dir).fresh_output()
}

#[test]
fn facts_expansions_check_again() {
    // `facts-forms.sw`'s `someEqual` and `pairNested` use a constructor
    // equation's field, which has no written form, so two calls stay there;
    // `facts-cases-then.sw`'s is checked in two cases and finds a different
    // term in each, so it stays too. Each is listed.
    for (file, name, kept) in [
        ("facts-probes.sw", "facts_probes_expand", 0),
        ("facts-forms.sw", "facts_forms_expand", 2),
        ("facts-cases-then.sw", "facts_cases_then_expand", 1),
        ("facts-long-test.sw", "facts_long_test_expand", 0),
        // A part of a lemma applied, `(law n).backward have` (SW-9186).
        (
            "facts-conclusion-parts.sw",
            "facts_conclusion_parts_expand",
            0,
        ),
    ] {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("make the test's folder");
        let source = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../examples/accept")
            .join(file);
        std::fs::copy(&source, dir.join(file)).expect("copy the example");

        let expand = output(common::cli_with("check", &["--expand-facts", file]), &dir);
        let stderr = String::from_utf8_lossy(&expand.stderr);
        assert!(expand.status.success(), "--expand-facts failed:\n{stderr}");
        let expanded = std::fs::read_to_string(dir.join(file)).expect("read the expansion");
        let left = (expanded.lines())
            .filter(|l| !l.trim_start().starts_with("--") && l.contains("byFacts"))
            .count();
        assert_eq!(left, kept, "unexpected byFacts left:\n{expanded}");
        assert_eq!(
            stderr.matches("not expanded").count(),
            kept,
            "each call left is listed:\n{stderr}"
        );
        insta::assert_snapshot!(format!("{name}_text"), expanded);

        let check = output(common::cli_with("check", &[FRESH, file]), &dir);
        assert!(
            check.status.success(),
            "the expansion of {file} doesn't check:\n{}{}",
            String::from_utf8_lossy(&check.stdout),
            String::from_utf8_lossy(&check.stderr)
        );
    }
}

/// SW-5495: a fact that an equation has rewritten is a `rewrite` itself, and
/// needs brackets where another rewrites with it or in it.
#[test]
fn an_expansion_that_rewrites_a_rewritten_fact_checks_again() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("facts_rewritten_expand");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make the test's folder");
    let source = "theorem rule ∀ (a b: Bool) (h: a = b) (k: a = True) (l: b = False) (g: Nat → Prop): g 0 := byFacts

theorem target ∀ (a b c: Nat) (p q: Nat → Prop) (h: a = b) (k: b = c) (l: p a) (m: p c → q b): q c := byFacts
";
    std::fs::write(dir.join("facts.sw"), source).expect("write the file");

    let expand = output(
        common::cli_with("check", &["--expand-facts", "facts.sw"]),
        &dir,
    );
    let stderr = String::from_utf8_lossy(&expand.stderr);
    assert!(expand.status.success(), "--expand-facts failed:\n{stderr}");
    let expanded = std::fs::read_to_string(dir.join("facts.sw")).expect("read the expansion");
    for part in ["rewrite (rewrite l at h) at k", "at (rewrite <- k at m)"] {
        assert!(expanded.contains(part), "no `{part}` in:\n{expanded}");
    }

    let check = output(common::cli_with("check", &[FRESH, "facts.sw"]), &dir);
    assert!(
        check.status.success(),
        "the expansion doesn't check:\n{expanded}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
}

/// In a project, the expansion is written in each namespace's own file and
/// checks there: with an explicit import list, the names it writes (a std
/// lemma in full, `Witness`, a lemma imported from another namespace)
/// resolve (docs/reviews/SW-4488-byfacts-review.md §18).
#[test]
fn facts_expansions_check_again_in_a_project() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("facts_project_expand");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).expect("make the project's folder");
    let write = |path: &str, text: &str| {
        std::fs::write(dir.join(path), text).expect("write the project");
    };
    write("stitchwort.yaml", "# byFacts expanded across namespaces\n");
    write(
        "src/lib.sw",
        "namespace Lib

type Tag = | Red | Blue

opaque def Good (t: Tag): Prop := t = Red

theorem goodOf ∀ (t: Tag) (h: t = Red): Good t unfolding Good := h
",
    );
    write(
        "src/day.sw",
        "namespace Day

import Lib (Tag, Good, goodOf)

theorem both ∀ (a b: Bool) (x: a = True) (y: b = True): (a && b) = True := byFacts

theorem witnessed ∀ (p q: Nat → Prop) (h: ∃ (k: Nat) => p k ∧ q k): ∃ (k: Nat) => q k := byFacts

theorem viaLib ∀ (t: Tag) (h: t = Red ∧ True): Good t := byFacts [goodOf]
",
    );

    let expand = output(common::cli_with("check", &["--expand-facts"]), &dir);
    let stderr = String::from_utf8_lossy(&expand.stderr);
    assert!(expand.status.success(), "--expand-facts failed:\n{stderr}");
    let day = std::fs::read_to_string(dir.join("src/day.sw")).expect("read the expansion");
    for term in [
        ":= Std.Bool.andIntro x y",
        ":= match h with | Witness k kFact => Witness k kFact.right",
        ":= goodOf t h.left",
    ] {
        assert!(day.contains(term), "no `{term}` in the expansion:\n{day}");
    }
    assert!(!day.contains("byFacts"), "byFacts left:\n{day}");

    let check = output(common::cli_with("check", &[FRESH]), &dir);
    assert!(
        check.status.success(),
        "the project's expansion doesn't check:\n{}{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );
}

/// The `--expand` options write only the files asked for: a file one of them
/// uses is checked too, without the check cache, whether the project's or
/// the library's, and is left as it is (SW-8371).
#[test]
fn only_the_files_asked_for_are_expanded() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("expand_only_asked");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).expect("make the project's folder");
    let write = |path: &str, text: &str| {
        std::fs::write(dir.join(path), text).expect("write the project");
    };
    let read = |path: &str| std::fs::read_to_string(dir.join(path)).expect("read the project");
    write("stitchwort.yaml", "# only what is asked for is expanded\n");
    let lib = "namespace Lib

theorem both ∀ (a b: Bool) (x: a = True) (y: b = True): (a && b) = True := byFacts

theorem twice ∀ (a b: Nat) (h: a = b): a + a = b + b := rewrite repeatedly [h]
";
    // `Std.List.lengthAppend`'s file has calls of both.
    let day = "namespace Day

import Lib (both, twice)

theorem again ∀ (a b: Bool) (x: a = True) (y: b = True): (a && b) = True := byFacts

theorem twiceAgain ∀ (a b: Nat) (h: a = b): a + a = b + b := rewrite repeatedly [h]

theorem length ∀ (xs ys: List Nat): (xs ++ ys).length = xs.length + ys.length :=
  Std.List.lengthAppend xs ys
";
    for (option, call) in [
        ("--expand-facts", "byFacts"),
        ("--expand-repeatedly", "repeatedly"),
    ] {
        write("src/lib.sw", lib);
        write("src/day.sw", day);
        let expand = output(common::cli_with("check", &[option, "Day"]), &dir);
        let stderr = String::from_utf8_lossy(&expand.stderr);
        assert!(expand.status.success(), "{option} failed:\n{stderr}");
        assert_eq!(
            stderr.matches("expanded ").count(),
            1,
            "one file:\n{stderr}"
        );
        assert!(!read("src/day.sw").contains(call), "{call} left");
        assert_eq!(
            read("src/lib.sw"),
            lib,
            "{option} wrote a file not asked for"
        );
    }
}

/// `--dry-run` is `--fix`'s: with an `--expand` option, which would write
/// the files all the same, it is refused (SW-8371).
#[test]
fn a_dry_run_of_an_expansion_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("expand_dry_run");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make the test's folder");
    let text = "theorem twice ∀ (a b: Nat) (h: a = b): a + a = b + b := rewrite repeatedly [h]\n";
    std::fs::write(dir.join("a.sw"), text).expect("write the file");
    for (option, says) in [
        ("--expand-repeatedly", "always writes the files"),
        ("--expand-walk", "--stdout"),
        ("--expand-facts", "--stdout"),
    ] {
        let run = output(
            common::cli_with("check", &[option, "--dry-run", "a.sw"]),
            &dir,
        );
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert_eq!(run.status.code(), Some(2), "{stderr}");
        assert!(
            stderr.contains("--dry-run is only for --fix") && stderr.contains(says),
            "{stderr}"
        );
        let after = std::fs::read_to_string(dir.join("a.sw")).expect("read the file");
        assert_eq!(after, text, "{option} --dry-run wrote the file");
    }
}

/// A definition checked again with further searches (SW-8340) may find a
/// call's proof at another place than its first check did. Each call is
/// written as the check that stands found it, not left for having two terms.
#[test]
fn facts_expansions_are_the_second_checks() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("facts_second_check_expand");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("make the test's folder");
    let file = "pair.sw";
    std::fs::write(
        dir.join(file),
        "import Std (List)

type Loan = { book: Nat, reader: Nat }

type Pair (a b n: Nat) = { sums: a = b, small: n ≤ 6 }

def pair (x: Nat) (xs: List Nat) (n: Nat) (free: Nat → Bool) (saved: Loan → Prop) (b r: Nat)
    (rule: ∀ (new: Loan) => free new.book = True → saved new → x + xs.sum + 1 = [1, ..xs].sum + x)
    (low: ∀ (new: Loan) => free new.book = True → saved new → n ≤ 6)
    (out: free b = True) (done: saved { book = b, reader = r }):
    Pair ([x, ..xs].sum + 1) ([1, ..xs].sum + x) n :=
  { sums = rewrite List.sumCons, List.sumCons then byFacts, small = byFacts }
",
    )
    .expect("write the file");
    let expand = output(
        common::cli_with("check", &["--expand-facts", "--stdout", file]),
        &dir,
    );
    let (text, stderr) = (
        String::from_utf8_lossy(&expand.stdout),
        String::from_utf8_lossy(&expand.stderr),
    );
    assert!(expand.status.success(), "--expand-facts failed:\n{stderr}");
    let written = "{ sums = rewrite List.sumCons, List.sumCons then rule _ out done, small = low _ out done }";
    assert!(text.contains(written), "{text}\n{stderr}");
}

/// `check --std` writes nothing, so it refuses the `--expand` options rather
/// than leave them out without a word (SW-8375).
#[test]
fn an_expansion_of_the_library_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    for option in ["--expand-repeatedly", "--expand-walk", "--expand-facts"] {
        let args = ["--std", option, "List/Append.sw"];
        let run = output(common::cli_with("check", &args), dir);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert_eq!(run.status.code(), Some(2), "{stderr}");
        assert!(
            stderr.contains(&format!("{option} is for files")),
            "{stderr}"
        );
    }
}
