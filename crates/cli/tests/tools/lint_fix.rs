//! `stitchwort lint --fix` (docs/proposals/lint.md §3): `--dry-run` prints
//! the diff and writes nothing, `--json` reports each fix, and the fixed
//! file is what the formatters agree on. The trial per class is tested in
//! the driver (`crates/driver/tests/projects/lint_fix.rs`).

use std::cell::OnceCell;
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use serde_json::Value;

use crate::library::RunCache;

/// A test's own folder, removed when dropped, and the cache that its runs
/// share: the library's entries, from the cache that all these tests share,
/// and what the runs before it in this folder left.
struct Folder {
    dir: PathBuf,
    cache: OnceCell<RunCache>,
}

impl Deref for Folder {
    type Target = Path;
    fn deref(&self) -> &Path {
        &self.dir
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

fn stitchwort(folder: &Folder, args: &[&str]) -> Output {
    let mut command = command(folder, args);
    let (first, rest) = args.split_first().unwrap();
    if *first != "fmt" {
        let cache = folder.cache.get_or_init(|| {
            // Without a target, `lint` loads the whole library, not only the
            // files that the project uses.
            if *first == "lint" && rest.iter().all(|arg| arg.starts_with("--")) {
                RunCache::with_the_whole_library()
            } else {
                RunCache::new()
            }
        });
        command.args(cache.flags());
    }
    command.output().expect("run stitchwort")
}

/// A run on the library's own files, from the repository. Most are `lint
/// --std`, which has no use for a cache: a file that comes from an entry has
/// no lints to give, so it checks the files named, and those they need, from
/// source.
fn on_the_library(args: &[&str]) -> Output {
    (command(&repository(), args).output()).expect("run stitchwort")
}

fn command(dir: &Path, args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_stitchwort"));
    command
        .args(args)
        .current_dir(dir)
        .env("STITCHWORT_JOBS", "1")
        .stdin(Stdio::null());
    command
}

fn scratch(name: &str) -> Folder {
    let dir =
        std::env::temp_dir().join(format!("stitchwort-lint-fix-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    Folder {
        dir,
        cache: OnceCell::new(),
    }
}

/// The golden file both formatters are checked against
/// (`crates/fmt/tests/it/golden`; `task fmt:twin` compares the self-hosted
/// formatter on it).
fn golden() -> String {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../fmt/tests/it/golden/lint-fix-clause-lambdas.after.sw"
    );
    std::fs::read_to_string(path).expect("the golden file")
}

const HEADER: &str = "\
-- What `stitchwort lint --fix` makes of two clause-lambda lints (the test
-- lint_fix::the_fixed_file_is_the_golden_and_formats_as_both_formatters_do in
-- crates/cli/tests/tools): only the fixed declarations are formatted.
";

const LAMBDAS: &str = "\
namespace Fixes

import Std (List, Nat, Bool)

type Op = | Add | Multiply

def costs (operators: List Op): List Nat := operators.map (op =>
  match op with
    | Add => 1
    | Multiply => 2)

def adds (operators: List Op): List Op := operators.filter (op =>
  match op with
    | Add => True
    | _ => False)

def total (operators: List Op): Nat := (costs operators).sum
";

fn project(name: &str) -> (Folder, String, String) {
    let dir = scratch(name);
    std::fs::write(
        dir.join("stitchwort.yaml"),
        "sources: [src]\nlint:\n  exclude: [src/other.sw]\n",
    )
    .unwrap();
    let fixes = format!("{HEADER}{LAMBDAS}");
    let other = LAMBDAS.replace("namespace Fixes", "namespace Fixes.Other");
    std::fs::write(dir.join("src/fixes.sw"), &fixes).unwrap();
    std::fs::write(dir.join("src/other.sw"), &other).unwrap();
    (dir, fixes, other)
}

fn read(dir: &Path, path: &str) -> String {
    std::fs::read_to_string(dir.join(path)).unwrap()
}

#[test]
fn dry_run_prints_the_diff_and_writes_nothing() {
    let (dir, fixes, other) = project("dry-run");
    let out = stitchwort(&dir, &["lint", "--fix", "--dry-run"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.contains("--- src/fixes.sw\n+++ src/fixes.sw\n"),
        "{stdout}"
    );
    assert!(stdout.contains("+  operators.map (match\n"), "{stdout}");
    assert!(stdout.contains("-    | _ => False)\n"), "{stdout}");
    assert!(stdout.contains("2 fixes, 0 refused, 0 skipped, in 1 file: not written (--dry-run)"));
    assert_eq!(read(&dir, "src/fixes.sw"), fixes);
    assert_eq!(read(&dir, "src/other.sw"), other);

    let out = stitchwort(&dir, &["lint", "--fix=matches", "--dry-run", "--json"]);
    let report: Value = serde_json::from_slice(&out.stdout).expect("JSON");
    assert_eq!(report["status"], "dry-run");
    let applied: Vec<(&str, &str)> = (report["applied"].as_array().unwrap().iter())
        .map(|f| {
            (
                f["lint"].as_str().unwrap(),
                f["declaration"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(applied, [("matches", "adds")]);
    assert_eq!(report["applied"][0]["class"], "same term");
    assert_eq!(read(&dir, "src/fixes.sw"), fixes);
}

#[test]
fn the_fixed_file_is_the_golden_and_formats_as_both_formatters_do() {
    let (dir, _, other) = project("write");
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("in 1 file: written"), "{stdout}");
    // The golden test formats it to itself with the Rust formatter, and
    // `task fmt:twin` compares the self-hosted one on it. That one refuses
    // clause lambdas for now (outside its slices), which is agreement by
    // refusal: it never formats the file differently.
    assert_eq!(read(&dir, "src/fixes.sw"), golden());
    assert_eq!(
        read(&dir, "src/other.sw"),
        other,
        "an excluded file is left alone"
    );
    // A second run finds nothing to do.
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("0 fixes, 0 refused, 0 skipped, in 0 files: nothing to write"),
        "{stdout}"
    );
}

/// SW-6023: a lone file, with no `stitchwort.yaml` above it, is fixed as
/// `lint FILE` and `check FILE` read it, rather than refused for want of a
/// project.
#[test]
fn a_lone_file_is_fixed_without_a_project() {
    let dir = scratch("lone");
    let source = format!("{HEADER}{LAMBDAS}");
    std::fs::write(dir.join("lone.sw"), &source).unwrap();
    assert!(!dir.join("stitchwort.yaml").exists(), "no project");
    let out = stitchwort(&dir, &["lint", "--fix", "lone.sw"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("in 1 file: written"), "{stdout}");
    assert_eq!(read(&dir, "lone.sw"), golden());
}

/// SW-6023: a lone file need not declare a namespace, as `lint FILE`
/// allows; the project the fix is tried on gets one for it, and it is not
/// written back.
#[test]
fn a_lone_file_without_a_namespace_line_is_fixed() {
    let dir = scratch("lone-namespace");
    let source = LAMBDAS.replace("namespace Fixes\n\n", "");
    std::fs::write(dir.join("lone.sw"), &source).unwrap();
    let out = stitchwort(&dir, &["lint", "--fix", "lone.sw"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("in 1 file: written"), "{stdout}");
    let fixed = read(&dir, "lone.sw");
    assert!(!fixed.contains("namespace Alone"), "{fixed}");
    assert!(
        fixed.contains("operators.map (match\n    | Add => 1\n    | Multiply => 2)"),
        "{fixed}"
    );
}

#[test]
fn fix_names_a_lint_with_a_fix() {
    let (dir, fixes, _) = project("unknown");
    // With a target, so that the test's runs need no more than a few library
    // files.
    let out = stitchwort(&dir, &["lint", "--fix=match-sum", "Fixes"]);
    assert_eq!(out.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("`match-sum` isn't a lint: did you mean `match-some`?"),
        "{stderr}"
    );
    let out = stitchwort(&dir, &["lint", "--fix=allow-unused"]);
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(read(&dir, "src/fixes.sw"), fixes);
}

/// A theorem that loads `List.countRangeEq`'s library file.
const COUNTED: &str = "
theorem counted ∀ (n k: Nat): List.count (List.range 0 n) (== k) = Bool.toNat (k < n) :=
  List.countRangeEq n k
";

/// `Fixes` and, by `extra`'s name, other namespaces, without the excluded
/// file of [`project`].
fn project_with(name: &str, extra: &[(&str, String)]) -> Folder {
    let dir = scratch(name);
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/fixes.sw"), LAMBDAS).unwrap();
    for (file, text) in extra {
        std::fs::write(dir.join("src").join(file), text).unwrap();
    }
    dir
}

/// SW-5417: a fix in one namespace is checked against what can reach it,
/// so a namespace elsewhere that doesn't parse, or has an error, neither
/// refuses it nor is checked.
#[test]
fn a_failure_in_a_namespace_the_fix_cannot_reach_does_not_stop_it() {
    let dir = project_with(
        "elsewhere",
        &[
            ("broken.sw", "namespace Broken\n\ndef x: Nat := )\n".into()),
            ("wrong.sw", "namespace Wrong\n\ndef y: Nat := True\n".into()),
        ],
    );
    let out = stitchwort(&dir, &["lint", "--fix=match-lambda", "Fixes"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("in 1 file: written"), "{stdout}");
    assert_ne!(read(&dir, "src/fixes.sw"), LAMBDAS);
}

/// SW-5200: each kept round's files are written as soon as it is kept, with
/// a progress line on stderr, so a run that stops partway keeps its work.
/// SW-5217: a namespace named as the target fixes what its file named as
/// the target does.
#[test]
fn kept_files_are_written_as_the_run_goes_and_a_namespace_target_fixes_like_its_file() {
    let by_namespace = project_with("progress-ns", &[]);
    let out = stitchwort(&by_namespace, &["lint", "--fix=match-lambda", "Fixes"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(stderr.contains("kept ("), "{stderr}");
    assert!(stderr.contains("wrote src/fixes.sw"), "{stderr}");
    let by_file = project_with("progress-file", &[]);
    let out = stitchwort(&by_file, &["lint", "--fix=match-lambda", "src/fixes.sw"]);
    assert_eq!(out.status.code(), Some(0));
    assert_ne!(read(&by_namespace, "src/fixes.sw"), LAMBDAS);
    assert_eq!(
        read(&by_namespace, "src/fixes.sw"),
        read(&by_file, "src/fixes.sw")
    );
}

/// SW-5405: a library file named without `--std` is refused at once, saying
/// how to fix it, rather than read as a project's file and fixed nothing; and
/// a file outside the library given to `--std` is refused too.
#[test]
fn a_library_file_needs_std_and_a_project_file_cannot_have_it() {
    let out = on_the_library(&["lint", "--fix=range", "crates/elab/src/std/List/Append.sw"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains("lint --std --fix[=NAME] List/Append.sw"),
        "{stderr}"
    );
    let dir = project_with("std-outside", &[]);
    let outside = dir.join("src/fixes.sw");
    let out = on_the_library(&["lint", "--std", "--fix=range", outside.to_str().unwrap()]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains("is not in the standard library folder"),
        "{stderr}"
    );
}

/// SW-5417: a library file loads with the first namespace checked that
/// needs it. `Fixes.B` loads `countRangeEq`'s first; the fix's trial
/// checks `Fixes` and `Fixes.C`, which uses it, again before `Fixes.B`, so
/// `Fixes.C` loads it then. The library's declarations are not the
/// namespace's, and are not compared.
#[test]
fn a_library_file_loaded_by_another_namespace_is_not_a_change() {
    let header = "\nimport Std (Bool, List, Nat)\n";
    let dir = project_with(
        "library",
        &[
            ("b.sw", format!("namespace Fixes.B\n{header}{COUNTED}")),
            (
                "c.sw",
                format!(
                    "namespace Fixes.C\n\nimport Fixes (Op, costs)\n{header}\n\
                     def total (operators: List Op): Nat := (costs operators).sum\n{COUNTED}"
                ),
            ),
        ],
    );
    let out = stitchwort(&dir, &["lint", "--fix", "Fixes"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("in 1 file: written"), "{stdout}");
}

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// SW-5342: the library's lints are listed by `lint --std`, which `check`
/// never shows for it. A copy of `Parse.Tokens` has a pattern variable
/// nothing uses.
#[test]
fn lint_std_lists_a_hint_of_a_library_file() {
    let copy = std_copy("lists", &[UNUSED_PATTERN]);
    let dir = copy.to_str().unwrap();
    let out = on_the_library(&["--std-dir", dir, "lint", "--std", "Parse.Tokens"]);
    let table = String::from_utf8_lossy(&out.stdout);
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(
        table.contains("L-UNUSED-PATTERN\tstd/Parse/Tokens.sw\t"),
        "{table}\n{report}"
    );
    assert!(report.contains("library file"), "{report}");
    let found = on_the_library(&["--std-dir", dir, "check", "--std", "Parse.Tokens"]);
    let _ = std::fs::remove_dir_all(&copy);
    assert!(
        !String::from_utf8_lossy(&found.stderr).contains("L-UNUSED-PATTERN"),
        "check shows no library hint"
    );
}

/// SW-6440: the core is linted too: `lint --std core/Show.sw` lists a hint
/// in a core file, named as its own file, and `--fix` skips the site with a
/// reason, leaving the core alone.
#[test]
fn lint_std_lists_a_hint_of_a_core_file_and_fix_leaves_it() {
    let copy = std_copy("core", &[PLANTED_CORE_PATTERN]);
    let dir = copy.to_str().unwrap();
    let out = on_the_library(&["--std-dir", dir, "lint", "--std", "core/Show.sw"]);
    let table = String::from_utf8_lossy(&out.stdout);
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(
        table.contains("L-UNUSED-PATTERN\tstd/core/Show.sw\t"),
        "{table}\n{report}"
    );
    let fixed = on_the_library(&[
        "--std-dir",
        dir,
        "lint",
        "--std",
        "--fix=unused-pattern",
        "--dry-run",
        "--std-root",
        dir,
        "core/Show.sw",
    ]);
    let _ = std::fs::remove_dir_all(&copy);
    let text = String::from_utf8_lossy(&fixed.stdout);
    assert!(text.contains("core: fix by hand"), "{text}");
}

/// SW-6519: the core's `Imports.sw` brings the effect names into the core's
/// other files, which share its imports, so a name no core file uses is a
/// real unused import (the core's names are not re-exported to programs).
#[test]
fn lint_std_core_imports_has_no_unused_import() {
    let out = on_the_library(&["lint", "--std", "core/Imports.sw"]);
    let table = String::from_utf8_lossy(&out.stdout);
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(!table.contains("L-UNUSED-IMPORT"), "{table}\n{report}");
}

/// SW-6566: a library file's `test` declarations aren't elaborated, but the
/// names they write still use their imports: `Ring/Ring.sw` imports `MkEnv`
/// for its tests alone.
#[test]
fn lint_std_counts_an_import_only_a_library_test_uses() {
    let out = on_the_library(&["lint", "--std", "Ring/Ring.sw"]);
    let table = String::from_utf8_lossy(&out.stdout);
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(!table.contains("L-UNUSED-IMPORT"), "{table}\n{report}");
    assert!(report.contains("0 errors"), "{report}");
}

/// SW-5342, SW-5348: `--std --fix=NAME --dry-run` finds the library's fixes
/// and writes nothing. `Parse.readsInt`'s method sections move its hash
/// (convertible): the trial asks the kernel, which finds the new term
/// convertible with the old, so the fix is accepted.
#[test]
fn lint_std_fix_accepts_a_convertible_fix_that_moves_a_hash_and_writes_nothing() {
    let copy = std_copy("dry-run", &[METHOD_SECTIONS]);
    let dir = copy.to_str().unwrap();
    let path = copy.join("Parse/ReadsChars.sw");
    let before = std::fs::read_to_string(&path).unwrap();
    let out = on_the_library(&[
        "--std-dir",
        dir,
        "lint",
        "--std",
        "--fix=method-section",
        "--dry-run",
        "--std-root",
        dir,
        "Parse.ReadsChars",
    ]);
    let text = String::from_utf8_lossy(&out.stdout);
    let unchanged = std::fs::read_to_string(&path).unwrap() == before;
    let _ = std::fs::remove_dir_all(&copy);
    assert!(
        text.contains("fixed method-section (convertible): Parse/ReadsChars.sw:")
            && text.contains("3 fixes, 0 refused, 0 skipped"),
        "{text}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(unchanged, "--dry-run wrote the file");
}

/// SW-5348: the trial's two children. One reading the library as it was
/// writes the old terms of named declarations (`--terms-of`); one reading an
/// edited copy says for each whether it is convertible with its new
/// declaration (`--old-terms`). `Option.isSome` written as `Bool.not False`
/// for `True` is; `Option.merge` with a `Some` turned to `None` isn't; an
/// untouched `Option.getOr` is.
#[test]
fn lint_std_old_terms_are_judged_by_conversion() {
    let id = std::process::id();
    let std = repository().join("crates/elab/src/std");
    let edited = std_copy(
        "edited",
        &[
            (
                "Option/Option.sw",
                "| Some _ => True",
                "| Some _ => Bool.not False",
            ),
            (
                "Option/Option.sw",
                "| Some x, None, _ => Some x",
                "| Some x, None, _ => None",
            ),
        ],
    );
    let names = std::env::temp_dir().join(format!("stitchwort-lint-std-names-{id}.json"));
    let old = std::env::temp_dir().join(format!("stitchwort-lint-std-old-{id}.json"));
    std::fs::write(
        &names,
        r#"["Std.Option.isSome", "Std.Option.merge", "Std.Option.getOr"]"#,
    )
    .unwrap();
    let json = |dir: &Path, flag: &str, file: &Path| -> Value {
        let out = on_the_library(&[
            "--std-dir",
            dir.to_str().unwrap(),
            "lint",
            "--std",
            "--json",
            flag,
            file.to_str().unwrap(),
            "Option/Option.sw",
        ]);
        serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
            panic!("{e}: {}", String::from_utf8_lossy(&out.stderr));
        })
    };
    let dumped = json(&std, "--terms-of", &names);
    std::fs::write(&old, dumped["terms"].to_string()).unwrap();
    let judged = json(&edited, "--old-terms", &old);
    let _ = std::fs::remove_dir_all(&edited);
    let _ = std::fs::remove_file(&names);
    let _ = std::fs::remove_file(&old);
    assert_eq!(
        judged["convertible"],
        serde_json::json!({
            "Std.Option.isSome": true,
            "Std.Option.merge": false,
            "Std.Option.getOr": true,
        })
    );
}

/// SW-5342: `--std --fix=NAME` writes a fix its trial accepted into the
/// library's source folder (a copy here), with the hashes kept.
#[test]
fn lint_std_fix_writes_a_fix_that_keeps_every_hash() {
    let copy = std_copy("writes", &[UNUSED_PATTERN]);
    let out = on_the_library(&[
        "--std-dir",
        copy.to_str().unwrap(),
        "lint",
        "--std",
        "--fix=unused-pattern",
        "--std-root",
        copy.to_str().unwrap(),
        "Parse.Tokens",
    ]);
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    let after = std::fs::read_to_string(copy.join("Parse/Tokens.sw")).unwrap();
    let _ = std::fs::remove_dir_all(&copy);
    assert!(
        text.contains("fixed unused-pattern (convertible): Parse/Tokens.sw:"),
        "{text}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(after.contains("| [token, .._] => token.offset"), "{after}");
}

/// SW-6911: without `--dry-run`, `--std --fix=NAME` writes the fixed sites
/// into the library's source folder (`--std-root`), a copy here, and the
/// written copy checks. Three `option-map` hints are planted in
/// `Option/Option.sw`, each a `let`'s value, where the hint fires.
#[test]
fn lint_std_fix_without_dry_run_writes_the_fixed_file_and_it_checks() {
    let copy = std_copy("writes-option-map", &[PLANTED_OPTION_MAPS]);
    let dir = copy.to_str().unwrap();
    let path = copy.join("Option/Option.sw");
    let dry = on_the_library(&[
        "--std-dir",
        dir,
        "lint",
        "--std",
        "--fix=option-map",
        "--dry-run",
        "--std-root",
        dir,
        "Option/Option.sw",
    ]);
    let dry_text = String::from_utf8_lossy(&dry.stdout);
    assert!(
        dry_text.contains("3 fixes, 0 refused, 0 skipped")
            && dry_text.contains("not written (--dry-run)"),
        "{dry_text}\n{}",
        String::from_utf8_lossy(&dry.stderr)
    );
    assert!(
        std::fs::read_to_string(&path)
            .unwrap()
            .contains("| Some x => Some (f x)")
    );

    let out = on_the_library(&[
        "--std-dir",
        dir,
        "lint",
        "--std",
        "--fix=option-map",
        "--std-root",
        dir,
        "Option/Option.sw",
    ]);
    let text = String::from_utf8_lossy(&out.stdout);
    let report = String::from_utf8_lossy(&out.stderr);
    let after = std::fs::read_to_string(&path).unwrap();
    assert!(
        text.contains("3 fixes, 0 refused, 0 skipped") && text.contains("in 1 file: written"),
        "{text}\n{report}"
    );
    assert!(report.contains("wrote Option/Option.sw"), "{report}");
    assert!(!after.contains("| Some x => Some (f x)"), "{after}");
    assert!(after.contains("option.map (x => f x)"), "{after}");
    assert!(after.contains("option.map (x => x + 1)"), "{after}");
    assert!(after.contains("option.flatMap (x => f x)"), "{after}");

    let check = on_the_library(&["--std-dir", dir, "check", "--std", "Option/Option.sw"]);
    let checked = check.status.success();
    let errors = String::from_utf8_lossy(&check.stderr).to_string();
    let _ = std::fs::remove_dir_all(&copy);
    assert!(checked, "{errors}\n{after}");
}

/// SW-5356, SW-5424, SW-6848: one site the library's trial refuses (`Float.decEqFrom`'s method
/// section, its allow removed in the copy, which breaks what the kernel's natives were written for; the
/// `List.decMem` site this once used was fixed by SW-6443) is skipped and
/// listed, and a run still writes the other fixes; it says what each round is doing on stderr. A
/// copy plants a theorem with a `List.Mem` that is safe to fix, so the
/// "writes the rest" half doesn't rest on which sites the library has left;
/// the refused site is found by name, not line (SW-5200: the refusal moved to
/// its own run).
#[test]
fn lint_std_fix_skips_a_refused_site_and_writes_the_rest() {
    let copy = std_copy("refuse", &[PLANTED_MEMBERSHIP, PINNED_METHOD_SECTION]);
    let out = on_the_library(&[
        "lint",
        "--std",
        "--fix=membership",
        "--std-root",
        copy.to_str().unwrap(),
        "List.Toolkit",
    ]);
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    let progress = String::from_utf8_lossy(&out.stderr).to_string();
    let after = std::fs::read_to_string(copy.join("List/Toolkit.sw")).unwrap();
    // The refusal: `Float.decEqFrom`'s method section (its allow removed in
    // the copy) breaks what the kernel's natives were written for (dry run,
    // nothing written).
    let refused = on_the_library(&[
        "lint",
        "--std",
        "--fix=method-section",
        "--dry-run",
        "--std-root",
        copy.to_str().unwrap(),
        "Float/Float.sw",
    ]);
    let _ = std::fs::remove_dir_all(&copy);
    let refused_text = String::from_utf8_lossy(&refused.stdout).to_string();
    assert!(
        refused_text
            .lines()
            .any(|l| l.starts_with("refused method-section: Float/Float.sw:")
                && l.contains("(`Float.decEqFrom`)")),
        "{refused_text}"
    );
    assert!(
        text.lines().any(
            |l| l.starts_with("fixed membership (same term): List/Toolkit.sw:")
                && l.contains("(`List.plantedMembership`)")
        ),
        "{text}\n{progress}"
    );
    assert!(
        after.contains("theorem List.plantedMembership ∀ (x: a) (xs: List a) (h: x ∈ xs): x ∈ xs"),
        "{after}"
    );
    assert!(
        progress.contains("same term fixes, round 1: trying"),
        "{progress}"
    );
}

/// SW-6506: a library that stops loading at a declaration (`Float.decEq`)
/// that mentions the one fixed declaration (`Float.decEqFrom`) blames that
/// fix at once, without halving the batch: the two files take two rounds (the
/// refusal, then the other fixes), not one per halving.
#[test]
fn lint_std_fix_blames_the_fix_a_failing_declaration_mentions() {
    let copy = std_copy("blame-uses", &[METHOD_SECTIONS, PINNED_METHOD_SECTION]);
    let out = on_the_library(&[
        "lint",
        "--std",
        "--fix=method-section",
        "--dry-run",
        "--std-root",
        copy.to_str().unwrap(),
        "Float/Float.sw",
        "Parse/ReadsChars.sw",
    ]);
    let _ = std::fs::remove_dir_all(&copy);
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    let progress = String::from_utf8_lossy(&out.stderr).to_string();
    assert!(
        text.lines()
            .any(|l| l.starts_with("refused method-section: Float/Float.sw:")),
        "{text}\n{progress}"
    );
    assert!(
        text.lines()
            .any(|l| l.starts_with("fixed method-section (convertible): Parse/ReadsChars.sw:")),
        "{text}\n{progress}"
    );
    assert!(progress.contains("round 2: trying 3 fixes"), "{progress}");
    assert!(!progress.contains("round 3"), "{progress}");
}

/// SW-9078: a fix that takes the last mention of a library definition's
/// equations, which are made only where one is named, is kept: that they are
/// gone is no change of the library.
#[test]
fn lint_std_fix_may_drop_the_last_use_of_generated_equations() {
    let copy = std_copy("equations", &[PLANTED_EQUATION_USE]);
    let dir = copy.to_str().unwrap();
    let out = on_the_library(&[
        "--std-dir",
        dir,
        "lint",
        "--std",
        "--fix=arithmetic-redundant",
        "--dry-run",
        "--std-root",
        dir,
        "Nat/Iterate.sw",
    ]);
    let _ = std::fs::remove_dir_all(&copy);
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    let progress = String::from_utf8_lossy(&out.stderr).to_string();
    assert!(
        text.contains("1 fix, 0 refused, 0 skipped"),
        "{text}\n{progress}"
    );
    assert!(!progress.contains("round 2"), "{progress}");
}

/// SW-5483: a fix that makes its library file load another is refused, though
/// nothing it means changed and both files are loaded here; the fixes of the
/// other file, which stay within it, are made. No declaration fails, so
/// the report doesn't count the fixes behind one (SW-9075).
#[test]
fn lint_std_fix_refuses_a_fix_that_loads_another_library_file() {
    let copy = std_copy("loads", &[PLANTED_NEW_LOAD, PLANTED_OPTION_MAPS]);
    let out = on_the_library(&[
        "lint",
        "--std",
        "--fix=option-map",
        "--dry-run",
        "--std-root",
        copy.to_str().unwrap(),
        "Nat/Iterate.sw",
        "Option/Option.sw",
    ]);
    let _ = std::fs::remove_dir_all(&copy);
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    let progress = String::from_utf8_lossy(&out.stderr).to_string();
    assert!(
        text.lines()
            .any(|l| l.starts_with("refused option-map: Nat/Iterate.sw:")
                && l.ends_with("it would make Nat/Iterate.sw load Option/Option.sw too")),
        "{text}\n{progress}"
    );
    assert!(
        text.contains("3 fixes, 2 refused, 0 skipped"),
        "{text}\n{progress}"
    );
    assert!(!progress.contains("failing declarations"), "{progress}");
}

/// SW-5356: a clause lambda whose last arm ends in a bracketed argument keeps
/// the bracket, so the fixed text parses.
#[test]
fn a_clause_lambda_fix_keeps_the_bracket_its_last_arm_ends_in() {
    let dir = scratch("bracket-arm");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(
        dir.join("src/p.sw"),
        "namespace P

import Std (List, Bool)

type Op = | Add | Multiply

def flags (ops: List Op): List Bool := ops.map (h =>
  match h with
    | Add => True
    | Multiply => ops.any (k => k = Add))
",
    )
    .unwrap();
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let report = String::from_utf8_lossy(&out.stdout).to_string();
    let after = read(&dir, "src/p.sw");
    assert!(
        out.status.success(),
        "{report}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        after.contains(
            ":=\n  ops.map (match\n    | Add => True\n    | Multiply => ops.any (k => k = Add))"
        ),
        "{after}"
    );
    let check = stitchwort(&dir, &["check"]);
    assert!(
        check.status.success(),
        "{after}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
}

/// SW-5446: `unused-ability`'s fix drops the ability a body never performs,
/// and the row's braces when it was the last one. It is a hint of a proved
/// equal class, so only `--fix=unused-ability` applies it.
#[test]
fn an_unused_ability_is_dropped_from_the_row() {
    let dir = scratch("unused-ability");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    let source = "\
namespace Fixes

import Std (Fail, Nat, Text)

ability Log where
  say: Nat → {Log} ()

def pure (n: Nat): {Fail} Nat := n + 1

def firstOfTwo (n: Nat): {Fail, Log} Nat := n + 1

def returns (n: Nat): {Fail} (Nat → {Fail} Nat) := x => Fail.fail \"no\"

def plain (n: Nat): {Fail} (Nat → Nat) := x => x

def used (t: Text): {Fail} Nat := Text.toNatOrFail t
";
    std::fs::write(dir.join("src/fixes.sw"), source).unwrap();
    // A hint, and proved equal: a plain `--fix` leaves it alone.
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("nothing to write"), "{stdout}");
    assert_eq!(read(&dir, "src/fixes.sw"), source);

    let out = stitchwort(&dir, &["lint", "--fix=unused-ability"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let fixed = read(&dir, "src/fixes.sw");
    assert!(fixed.contains("def pure (n: Nat): Nat := n + 1"), "{fixed}");
    // Both of its abilities go, the second now the row's only one.
    assert!(
        fixed.contains("def firstOfTwo (n: Nat): Nat := n + 1"),
        "{fixed}"
    );
    // The row was the only thing outside the brackets, so they go too.
    assert!(
        fixed.contains("def returns (n: Nat): Nat → {Fail} Nat := x => Fail.fail \"no\""),
        "{fixed}"
    );
    assert!(
        fixed.contains("def plain (n: Nat): Nat → Nat := x => x"),
        "{fixed}"
    );
    assert!(
        fixed.contains("def used (t: Text): {Fail} Nat := Text.toNatOrFail t"),
        "{fixed}"
    );
    // The fixed file checks, and the lint finds nothing more.
    let out = stitchwort(&dir, &["lint", "Fixes"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!stdout.contains("L-UNUSED-ABILITY"), "{stdout}");
}

/// SW-5852: `unused-import`'s fix takes out the names nothing looks up,
/// and the whole `import` with its last one. It is a hint, so a plain
/// `--fix` leaves it alone; `--fix=unused-import` applies it. A project
/// namespace's `import` none of whose names is used is left: it is what
/// makes the file depend on that namespace.
#[test]
fn an_unused_import_is_taken_out_of_its_list() {
    let dir = scratch("unused-import");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::create_dir_all(dir.join("src/Fixes")).unwrap();
    std::fs::write(
        dir.join("src/Fixes/Types.sw"),
        "namespace Fixes.Types\n\nimport Std (Nat)\n\ndef two: Nat := 2\n",
    )
    .unwrap();
    let source = "\
namespace Fixes.Main

import Std (Bool, List, Nat, Set, Text)
import Std (Map)
import Fixes.Types (two)

def distinct (xs: List Nat): Nat := xs.toSet.size
";
    std::fs::write(dir.join("src/Fixes/Main.sw"), source).unwrap();
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("nothing to write"), "{stdout}");
    assert_eq!(read(&dir, "src/Fixes/Main.sw"), source);

    let out = stitchwort(&dir, &["lint", "--fix=unused-import"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let fixed = read(&dir, "src/Fixes/Main.sw");
    assert!(
        fixed.contains("\nimport Std (List, Nat)\nimport Fixes.Types (two)\n\ndef distinct"),
        "{fixed}"
    );
    let out = stitchwort(&dir, &["lint"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!stdout.contains("L-UNUSED-IMPORT"), "{stdout}");
}

/// SW-5431: `compose` writes a lambda `x => g (f x)` as `g ∘ f`, and the
/// deeper `x => h (g (f x))` as `h ∘ g ∘ f`. The two terms are convertible
/// but not written alike, so the fix is a proved-equal class one: a plain
/// `--fix` leaves it alone and `--fix=compose` applies it.
#[test]
fn a_lambda_that_is_a_composition_is_written_with_the_operator() {
    let dir = scratch("compose");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    let source = "\
namespace Fixes

import Std (List, Nat)

def double (n: Nat): Nat := n * 2

def inc (n: Nat): Nat := n + 1

def bumped (xs: List Nat): List Nat := xs.map (n => double (inc n))

def twice (xs: List Nat): List Nat := xs.map (n => double (double (inc n)))

def eta (xs: List Nat): List Nat := xs.map (n => double n)
";
    std::fs::write(dir.join("src/fixes.sw"), source).unwrap();
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout.contains("nothing to write"), "{stdout}");
    assert_eq!(read(&dir, "src/fixes.sw"), source);

    let out = stitchwort(&dir, &["lint", "--fix=compose"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.contains("fixed compose (proved equal): src/fixes.sw:")
            && stdout.contains("2 fixes, 0 refused, 0 skipped"),
        "{stdout}"
    );
    let fixed = read(&dir, "src/fixes.sw");
    assert!(
        fixed.contains("def bumped (xs: List Nat): List Nat := xs.map (double ∘ inc)"),
        "{fixed}"
    );
    assert!(
        fixed.contains("def twice (xs: List Nat): List Nat := xs.map (double ∘ double ∘ inc)"),
        "{fixed}"
    );
    // `x => double x` is eta, not a composition.
    assert!(
        fixed.contains("def eta (xs: List Nat): List Nat := xs.map (n => double n)"),
        "{fixed}"
    );
    // The fixed file checks, and the lint finds nothing more.
    let out = stitchwort(&dir, &["lint", "Fixes"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!stdout.contains("L-COMPOSE"), "{stdout}");
}

/// A text edit of a library file: the file, the text to find, its replacement.
type Edit = (&'static str, &'static str, &'static str);

/// A copy of the library's source with each `(file, from, to)` applied, so a
/// test plants the hint it needs rather than relying on the library's own
/// state (a lint sweep fixes the real ones). An anchor that isn't there is
/// an error, never a silent no-op.
fn std_copy(name: &str, edits: &[Edit]) -> PathBuf {
    let copy =
        std::env::temp_dir().join(format!("stitchwort-lint-std-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&copy);
    copy_dir(&repository().join("crates/elab/src/std"), &copy);
    for (file, from, to) in edits {
        let path = copy.join(file);
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(text.contains(from), "{file} has no `{from}`");
        std::fs::write(&path, text.replace(from, to)).unwrap();
    }
    copy
}

/// An `unused-pattern` hint in `Parse.Tokens`: a name `..more` nothing uses.
const UNUSED_PATTERN: Edit = (
    "Parse/Tokens.sw",
    "| [token, .._] => token.offset",
    "| [token, ..more] => token.offset",
);

/// An `unused-pattern` hint in the core's `Show.sw`.
const PLANTED_CORE_PATTERN: Edit = (
    "core/Show.sw",
    "| [next, .._] =>\n    if Nat.equal (Char.toNat char) 36",
    "| [next, ..more] =>\n    if Nat.equal (Char.toNat char) 36",
);

/// `method-section` hints in `Parse.ReadsChars`: lambdas that only call a
/// method of their argument.
const METHOD_SECTIONS: Edit = (
    "Parse/ReadsChars.sw",
    "Parse.nat (.toInt)",
    "Parse.nat (m => m.toInt)",
);

/// Removes the allow from `Float.decEqFrom`'s method section, so the hint
/// fires in the copy whatever std's own state: its fix is refused, because
/// the natives are pinned to the term of `Float.decEq`, which mentions it.
const PINNED_METHOD_SECTION: Edit = (
    "Float/Float.sw",
    "@[allow \"method-section\"] -- `Float.decEq` is pinned to this term\n",
    "",
);

/// A `membership` hint in `List.Toolkit` whose fix is accepted: `List.Mem`
/// written out in a theorem nothing else mentions.
const PLANTED_MEMBERSHIP: Edit = (
    "List/Toolkit.sw",
    "test \"List.decMem\" :=",
    "theorem List.plantedMembership ∀ (x: a) (xs: List a) (h: List.Mem x xs): List.Mem x xs := h\n\ntest \"List.decMem\" :=",
);

/// An `option-map` hint in `Nat/Iterate.sw`, which loads neither
/// `Option/Option.sw`, where `Option.map` is, nor a file that does.
const PLANTED_NEW_LOAD: Edit = (
    "Nat/Iterate.sw",
    "--| One more step is a step first.",
    "\
def Nat.plantedMap (option: Option Nat): Option Nat :=
  let mapped := match option with
    | Some x => Some (Succ x)
    | None => None
  mapped

def Nat.plantedMapTwice (option: Option Nat): Option Nat :=
  let mapped := match option with
    | Some x => Some (Succ (Succ x))
    | None => None
  mapped

--| One more step is a step first.",
);

/// An `arithmetic-redundant` hint in `Nat/Iterate.sw` on the only mention of
/// an equation of `Nat.plantedTwice`.
const PLANTED_EQUATION_USE: Edit = (
    "Nat/Iterate.sw",
    "--| One more step is a step first.",
    "\
def Nat.plantedTwice: Nat → Nat
  | Zero => Zero
  | Succ n => Succ (Succ (Nat.plantedTwice n))

theorem Nat.plantedLess ∀ (a b: Nat) (less: a < b): a ≤ b := arithmetic [Nat.plantedTwice.eq1]

--| One more step is a step first.",
);

/// `option-map` hints in `Option/Option.sw`: each `match` is the value of a
/// `let`, as the hint is quiet on a definition's whole body.
const PLANTED_OPTION_MAPS: Edit = (
    "Option/Option.sw",
    "theorem Option.toListExample: (Some 3).toList = [3] := byComputing",
    "\
def Option.plantedMap (option: Option Nat) (f: Nat → Nat): Option Nat :=
  let mapped := match option with
    | Some x => Some (f x)
    | None => None
  mapped

def Option.plantedAdd (option: Option Nat): Option Nat :=
  let bumped := match option with
    | Some x => Some (x + 1)
    | None => None
  bumped

def Option.plantedFlat (option: Option Nat) (f: Nat → Option Nat): Option Nat :=
  let flat := match option with
    | None => None
    | Some x => f x
  flat

theorem Option.toListExample: (Some 3).toList = [3] := byComputing",
);

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
}

/// SW-6507: a namespace with an error has no lints, so none of its fixes can
/// be found; `--fix` says so and fails, rather than report "0 fixes".
#[test]
fn a_project_that_does_not_check_reports_its_errors_and_fails() {
    let dir = project_with(
        "errors",
        &[(
            "missing.sw",
            "namespace Missing\n\nimport Std (List, Nat)\nimport Nowhere (thing)\n\n\
             def r: List Nat := List.range 2 7\n"
                .into(),
        )],
    );
    let out = stitchwort(&dir, &["lint", "--fix=range"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stdout}{stderr}");
    assert!(
        stderr.contains("[E-IMPORT-UNKNOWN] Error:") && stderr.contains("src/missing.sw:4"),
        "{stderr}"
    );
    assert!(stderr.contains("weren't found"), "{stderr}");
}

/// A project of one file `src/a.sw` and a `stitchwort.yaml`.
fn one_file(name: &str, text: &str) -> Folder {
    let dir = scratch(name);
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/a.sw"), text).unwrap();
    dir
}

/// SW-6527: the errors are printed as `check` prints them, with the source
/// line, not as one plain line.
#[test]
fn the_errors_of_a_project_are_printed_as_check_prints_them() {
    let dir = one_file(
        "rendered",
        "namespace A\n\nimport Std (List, Nat)\nimport Nowhere (thing)\n\n\
         def r: List Nat := List.range 2 7\n",
    );
    let out = stitchwort(&dir, &["lint", "--fix=range", "--dry-run"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("[E-IMPORT-UNKNOWN] Error:") && stderr.contains("import Nowhere (thing)"),
        "{stderr}"
    );
    assert!(!stderr.contains("error: src/a.sw:4:"), "{stderr}");
}

/// SW-6527: lints are found in each declaration that checks, so a fix is
/// offered beside an unresolved import, but not in a declaration that fails
/// itself (here `List` is not imported, so `List.range` is unknown).
#[test]
fn a_fix_is_found_in_a_declaration_that_checks_beside_an_error() {
    let dir = one_file(
        "beside",
        "namespace A\n\nimport Std (List, Nat)\nimport Nowhere (thing)\n\n\
         def r: List Nat := List.range 2 7\n",
    );
    let out = stitchwort(&dir, &["lint", "--fix=range", "--dry-run"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{stdout}");
    assert!(
        stdout.contains("fixed range (same term): src/a.sw:6"),
        "{stdout}"
    );
    assert!(stdout.contains("1 fix, 0 refused"), "{stdout}");

    let dir = one_file(
        "failing",
        "namespace A\n\nimport Nowhere (thing)\n\ndef r: List Nat := List.range 2 7\n",
    );
    let out = stitchwort(&dir, &["lint", "--fix=range", "--dry-run"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("0 fixes, 0 refused"), "{stdout}");
}

/// SW-6527: a bare `--fix` leaves hints alone, and says how many it found
/// and how to fix them, rather than only "nothing to write".
#[test]
fn a_bare_fix_says_which_hints_it_left() {
    let dir = one_file(
        "hints",
        "namespace A\n\nimport Std (List, Nat)\n\ndef r: List Nat := List.range 2 7\n",
    );
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}");
    assert!(
        stdout.contains("1 hint with fixes not fixed") && stdout.contains("--fix=range (1)"),
        "{stdout}"
    );
    assert!(stdout.contains("0 fixes, 0 refused, 0 skipped, in 0 files: nothing to write"));
    assert_eq!(read(&dir, "src/a.sw").matches("List.range").count(), 1);

    // Named, the hint is fixed and nothing is left to say.
    let out = stitchwort(&dir, &["lint", "--fix=range"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(!stdout.contains("not fixed"), "{stdout}");
    assert!(read(&dir, "src/a.sw").contains("2 ..< 7"));
}

/// SW-6529: a pattern with two unused variables is two fixes at one line,
/// and each report line says where its fix starts, to the column.
#[test]
fn two_fixes_at_one_line_are_reported_at_their_columns() {
    let dir = one_file(
        "twice",
        "namespace A\n\nimport Std (List, Nat)\n\n\
         def f (xs: List Nat): Nat := match xs with\n  | [] => 0\n  | [x, ..rest] => 1\n",
    );
    let out = stitchwort(&dir, &["lint", "--fix=unused-pattern", "--dry-run"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    for column in [6, 11] {
        let line = format!("fixed unused-pattern (convertible): src/a.sw:7:{column} (`f`)");
        assert_eq!(stdout.matches(&line).count(), 1, "{stdout}");
    }
    assert!(stdout.contains("2 fixes, 0 refused"), "{stdout}");
}

fn fix_unused_imports(name: &str, source: &str) -> (Folder, String) {
    let dir = scratch(name);
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/main.sw"), source).unwrap();
    let out = stitchwort(&dir, &["lint", "--fix=unused-import"]);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    (dir, stdout)
}

/// SW-6538: a fix that changes the imports leaves them as the formatter
/// writes them. Seventeen names are too many for a line, so this list is
/// formatted one name to a line; with most gone it fits one.
#[test]
fn a_name_taken_from_a_multi_line_import_leaves_the_formatters_form() {
    let source = "\
namespace Fixes.Main

import Std (
  Add,
  Bool,
  CommutativeRing,
  DecEq,
  Eq,
  Field,
  List,
  Map,
  Mul,
  Neg,
  Option,
  Result,
  Set,
  Sub,
  VectorSpace,
  Void
)

def f (xs: List Nat): Nat := xs.length
";
    let (dir, stdout) = fix_unused_imports("import-multi-line", source);
    let fixed = read(&dir, "src/main.sw");
    assert!(
        fixed.contains("\nimport Std (List)\n\ndef f"),
        "{stdout}{fixed}"
    );
    assert!(!stdout.contains("not formatted"), "{stdout}");
    let out = stitchwort(&dir, &["fmt", "--check", "src/main.sw"]);
    assert!(out.status.success(), "{fixed}");
}

/// SW-6538: taking out a whole `import` leaves neither a blank line pair
/// nor a blank line before the first declaration's second one.
#[test]
fn a_removed_import_line_leaves_no_blank_lines() {
    let source = "\
namespace Fixes.Main

import Std (List)
import Std (Map)

def f (xs: List Nat): Nat := xs.length
";
    let (dir, stdout) = fix_unused_imports("import-removed", source);
    assert_eq!(
        read(&dir, "src/main.sw"),
        "namespace Fixes.Main\n\nimport Std (List)\n\ndef f (xs: List Nat): Nat := xs.length\n",
        "{stdout}"
    );
    let out = stitchwort(&dir, &["fmt", "--check", "src/main.sw"]);
    assert!(out.status.success());
}

/// SW-6538: imports that were not formatted before the fix are left as
/// the fix wrote them (the diff is the fix's alone), and the run says so.
#[test]
fn imports_unformatted_before_the_fix_are_left_as_it_wrote_them() {
    let source = "\
namespace Fixes.Main

import   Std (List,   Map)
import Std (Set)

def f (xs: List Nat): Nat := xs.length
";
    let (dir, stdout) = fix_unused_imports("import-unformatted", source);
    assert_eq!(
        read(&dir, "src/main.sw"),
        "namespace Fixes.Main\n\nimport   Std (List)\n\ndef f (xs: List Nat): Nat := xs.length\n",
        "{stdout}"
    );
    assert!(
        stdout.contains("not formatted: src/main.sw: its imports weren't formatted before the fix"),
        "{stdout}"
    );
}

fn fix_match_lambda(name: &str, source: &str) -> (Folder, String) {
    let dir = scratch(name);
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/main.sw"), source).unwrap();
    let out = stitchwort(&dir, &["lint", "--fix=match-lambda"]);
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    (dir, stdout)
}

/// SW-6544: a declaration that was not formatted before its fix keeps the
/// rest of its layout (the diff is the fix's alone), and the run says so;
/// the one beside it, formatted before, is formatted after.
#[test]
fn a_declaration_unformatted_before_its_fix_is_left_as_the_fix_wrote_it() {
    let source = "\
namespace Demo

type Op = | Add | Multiply

def  costs (operators: List Op) : List Nat :=   operators.map (op =>
  match op with
    | Add => 1
    | Multiply => 2)

def weights (operators: List Op): List Nat := operators.map (op =>
  match op with
    | Add => 3
    | Multiply => 4)
";
    let (dir, stdout) = fix_match_lambda("unit-unformatted", source);
    let fixed = read(&dir, "src/main.sw");
    assert!(
        fixed.contains("def  costs (operators: List Op) : List Nat :=   operators.map"),
        "{stdout}{fixed}"
    );
    assert!(
        stdout.contains("not formatted: src/main.sw:5: `costs` wasn't formatted before the fix"),
        "{stdout}"
    );
    assert!(!stdout.contains("`weights` wasn't"), "{stdout}");
    assert!(
        fixed.contains("def weights (operators: List Op): List Nat :=\n  operators.map (match\n"),
        "{fixed}"
    );
}

/// SW-6544: a declaration that was formatted before its fix is formatted
/// after it, and nothing is reported.
#[test]
fn a_declaration_formatted_before_its_fix_is_formatted_after_it() {
    let source = "\
namespace Demo

type Op = | Add | Multiply

def weights (operators: List Op): List Nat := operators.map (op =>
  match op with
    | Add => 3
    | Multiply => 4)
";
    let (dir, stdout) = fix_match_lambda("unit-formatted", source);
    assert!(!stdout.contains("not formatted"), "{stdout}");
    let out = stitchwort(&dir, &["fmt", "--check", "src/main.sw"]);
    assert!(out.status.success(), "{}", read(&dir, "src/main.sw"));
}

/// SW-6833: `set-operator` stays quiet where the library's `∪`/`∩` instances
/// aren't declared yet: the laws in `Set/Operators.sw` that make them, and
/// `Set/Spec.sw`, which the instances build on. `List/Sort.sw` is no `range`
/// hint either (SW-6833; it now writes `x ..< y`, SW-6840).
#[test]
fn lint_std_is_quiet_before_the_set_operators_exist_and_on_range_from() {
    let out = on_the_library(&[
        "lint",
        "--std",
        "Set/Operators.sw",
        "Set/Spec.sw",
        "List/Sort.sw",
    ]);
    let table = String::from_utf8_lossy(&out.stdout);
    let report = String::from_utf8_lossy(&out.stderr);
    for code in ["L-SET-OPERATOR", "L-RANGE"] {
        assert!(!table.contains(code), "{code}:\n{table}\n{report}");
    }
}

/// SW-6833: a core file is a target of `check --std`: the core is checked
/// as the session starts, so it is counted, not refused as E-STD-TARGET.
#[test]
fn check_std_accepts_a_core_file() {
    let out = on_the_library(&["check", "--std", "core/Show.sw"]);
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{report}");
    assert!(report.contains("checked 1 core file"), "{report}");
    assert!(!report.contains("E-STD-TARGET"), "{report}");
}

/// SW-6839: a hint stays quiet where the library name it suggests is circular
/// or not defined yet in load order: the definition of `∘`, `.toSet`,
/// `.toMap`, `.getOr`, `insertNew`, `List.decMem` and `.foldLeft` themselves,
/// `Fail.need` (below `.orFail`), the core's folds, and `Effect`'s composition.
/// None of those files carries an `@[allow]` for it any more.
#[test]
fn lint_std_is_quiet_where_the_replacement_is_circular_or_not_yet_defined() {
    let out = on_the_library(&[
        "lint",
        "--std",
        "core/Effect.sw",
        "core/Function.sw",
        "core/Data.sw",
        "core/Helpers.sw",
        "Fail/Fail.sw",
        "Map/Map.sw",
        "Set/Set.sw",
        "Nat/Arith.sw",
        "Quot/Quot.sw",
    ]);
    let table = String::from_utf8_lossy(&out.stdout);
    let report = String::from_utf8_lossy(&out.stderr);
    for code in [
        "L-COMPOSE",
        "L-OR-FAIL",
        "L-TO-SET",
        "L-GET-OR",
        "L-INSERT-NEW",
        "L-FOLD",
        "L-LITERAL-ZERO-DIVISOR",
        "L-ALLOW-UNUSED",
    ] {
        assert!(!table.contains(code), "{code}:\n{table}\n{report}");
        assert!(!report.contains(code), "{code}:\n{table}\n{report}");
    }
}

/// SW-6860: `--std --fix=vec-brackets` on the library's own `Vec.sw` written
/// with the constructors: the hint in `Vec.append`'s definition (its `VCons`
/// tail is a `Vec.append`, which the literal would write as a spread, not
/// yet bound there) is not given, so it can't make the trial refuse the
/// fixes the real check accepts (`Vec.snoc`, `Vec.lengthToListAppend`).
#[test]
fn lint_std_fix_vec_brackets_is_not_refused_by_the_definition_of_append() {
    let copy = std_copy(
        "vec-brackets",
        &[
            (
                "Vec/Vec.sw",
                "  | [], v => v\n  | [x, ..xs], v => [x, ..Vec.append xs v]",
                "  | VNil, v => v\n  | VCons x xs, v => VCons x (Vec.append xs v)",
            ),
            (
                "Vec/Vec.sw",
                "Vec a (Succ n) := [..v, x]",
                "Vec a (Succ n) := Vec.append v (VCons x VNil)",
            ),
        ],
    );
    let dir = copy.to_str().unwrap();
    let out = on_the_library(&[
        "--std-dir",
        dir,
        "lint",
        "--std",
        "--fix=vec-brackets",
        "--dry-run",
        "--std-root",
        dir,
        "Vec/Vec.sw",
    ]);
    let _ = std::fs::remove_dir_all(&copy);
    let text = String::from_utf8_lossy(&out.stdout);
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(
        text.contains("0 refused") && text.contains("fixed vec-brackets (same term):"),
        "{text}\n{report}"
    );
    assert!(
        text.contains("+def Vec.snoc (v: Vec a n) (x: a): Vec a (Succ n) := [..v, x]"),
        "{text}"
    );
}

/// SW-5959: `guard-repeat`'s fix renames the dropped name where the arm
/// still uses it, and turns a `b = a` guard round; both are proved equal,
/// so a bare `--fix` leaves them. A use under a binder of the kept name
/// is not renamed, so that arm gets no hint.
#[test]
fn guard_repeat_renames_later_uses_and_flips_a_reversed_guard() {
    let dir = one_file(
        "guard-repeat",
        "namespace A\n\nimport Std (Nat, Pair)\n\n\
         def used (p: Pair Nat Nat): Nat := match p with\n  | (a, b) if a = b => a + b\n  | _ => 0\n\n\
         def reversed (p: Pair Nat Nat): Nat := match p with\n  | (a, b) if b = a && b > 1 => 1\n  | _ => 0\n\n\
         def captured (p: Pair Nat Nat): Nat := match p with\n  | (a, b) if a = b => ((a: Nat) => a + b) 1\n  | _ => 0\n",
    );
    let out = stitchwort(&dir, &["lint", "--fix"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("--fix=guard-repeat (2)"), "{stdout}");
    assert!(read(&dir, "src/a.sw").contains("| (a, b) if a = b => a + b"));

    let out = stitchwort(&dir, &["lint", "--fix=guard-repeat"]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        stdout.matches("fixed guard-repeat (proved equal)").count(),
        2,
        "{stdout}"
    );
    let text = read(&dir, "src/a.sw");
    assert!(text.contains("| (a, a) => a + a"), "{text}");
    assert!(text.contains("| (a, a) if a > 1 => 1"), "{text}");
    assert!(
        text.contains("| (a, b) if a = b => ((a: Nat) => a + b) 1"),
        "{text}"
    );
}
