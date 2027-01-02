//! Projects on the command line, end to end with the built command
//! (docs/proposals/multi-file.md §7, §12). Each test writes its own project
//! to a temporary folder.

use std::path::Path;
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh as _};
use crate::temp_folder::TempFolder;
use crate::temp_path::TempPath;

/// The repository's own folder isn't a project, so running `stitchwort`
/// anywhere in it, an example included, never finds an accidental one
/// (§4.3).
#[test]
fn the_repository_root_is_not_a_project() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stitchwort.yaml");
    assert!(!root.exists(), "{} must not exist", root.display());
}

/// A project folder named `proj` in a fresh temporary folder for `test`.
fn project(test: &str, files: &[(&str, &str)]) -> TempPath {
    let base = TempFolder::new(&format!("stitchwort-project-{test}"));
    let dir = base.join("proj");
    for (path, text) in files {
        let full = dir.join(path);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(full, text).unwrap();
    }
    TempPath::new(base, dir)
}

/// `args`, with [`FRESH`] for a command that checks: tests don't use the
/// check cache (docs/proposals/check-cache.md, D286) unless they say so.
fn without_caches<'a>(args: &[&'a str]) -> Vec<&'a str> {
    let mut args = args.to_vec();
    let checks = matches!(
        args.first(),
        Some(&("check" | "test" | "run" | "eval" | "build"))
    );
    if checks && !args.contains(&FRESH) {
        args.push(FRESH);
    }
    args
}

/// Runs `stitchwort args` in `cwd`, without the caches.
fn stitchwort(cwd: &Path, args: &[&str]) -> Output {
    with_caches(cwd, &without_caches(args))
}

/// Runs `stitchwort args` in `cwd`, with the caches if it checks.
fn with_caches(cwd: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(args)
        .current_dir(cwd)
        .fresh_output()
}

fn out(output: &Output) -> &str {
    std::str::from_utf8(&output.stdout).unwrap()
}

fn err(output: &Output) -> &str {
    std::str::from_utf8(&output.stderr).unwrap()
}

fn succeeds(cwd: &Path, args: &[&str]) -> String {
    let output = stitchwort(cwd, args);
    assert!(output.status.success(), "{args:?}:\n{}", err(&output));
    out(&output).to_string()
}

fn fails(cwd: &Path, args: &[&str], code: &str) -> String {
    let output = stitchwort(cwd, args);
    assert_eq!(output.status.code(), Some(1), "{args:?}:\n{}", err(&output));
    assert!(
        err(&output).contains(&format!("[{code}]")),
        "{args:?}: expected {code}:\n{}",
        err(&output)
    );
    err(&output).to_string()
}

const LIB: &str = "namespace Lib

def greet(): {IO} () := IO.print \"lib\"

def answer: Nat := 2

test \"lib\" := 1 + 1 == 2
";

const DAY: &str = "namespace Day

import Lib (greet)

def main(): {IO} () :=
  IO.print \"day\"
  greet()

def quiet(): () := ()

def maybe(): {Partial} () := ()

def bad(n: Nat): Nat := n

test \"day\" := Lib.answer == 2
";

const OTHER: &str = "namespace Other\n\ndef x: Nat := 1\n\ntest \"x\" := x == 1\n";
const BROKEN: &str = "namespace Other\n\ndef x: Nat := True\n";
const SOLO: &str =
    "namespace Solo\n\ndef main(): {IO} () := IO.print \"solo\"\n\ntest \"solo\" := True\n";

fn files<'a>(day: &'a str, other: &'a str) -> Vec<(&'a str, &'a str)> {
    vec![
        ("stitchwort.yaml", ""),
        ("src/lib.sw", LIB),
        ("src/day.sw", day),
        ("src/other.sw", other),
        ("src/solo.sw", SOLO),
    ]
}

fn standard(test: &str) -> TempPath {
    project(test, &files(DAY, OTHER))
}

#[test]
fn run_by_name() {
    let dir = standard("run_by_name");
    assert_eq!(succeeds(&dir, &["run", "Day.main"]), "day\nlib\n");
    // From a folder inside the project, and with the flag from outside.
    let sub = dir.join("src");
    assert_eq!(succeeds(&sub, &["run", "Day.main"]), "day\nlib\n");
    let outside = dir.parent().unwrap();
    assert_eq!(
        succeeds(outside, &["run", "Day.main", "--project", "proj"]),
        "day\nlib\n"
    );
}

#[test]
fn run_a_pure_function() {
    assert_eq!(succeeds(&standard("run_pure"), &["run", "Day.quiet"]), "");
}

#[test]
fn run_a_partial_function() {
    assert_eq!(
        succeeds(&standard("run_partial"), &["run", "Day.maybe"]),
        ""
    );
}

#[test]
fn run_the_wrong_type() {
    let message = fails(&standard("run_wrong"), &["run", "Day.bad"], "E-RUN-TYPE");
    assert!(message.contains("`Day.bad` can't be run"), "{message}");
    assert!(message.contains("IO, Fail and Partial"), "{message}");
}

#[test]
fn run_an_unknown_name() {
    let dir = standard("run_unknown");
    let message = fails(&dir, &["run", "Day.mian"], "E-RUN-UNKNOWN");
    assert!(message.contains("did you mean `Day.main`?"), "{message}");
    let message = fails(&dir, &["run", "Dya.main"], "E-RUN-UNKNOWN");
    assert!(message.contains("did you mean `Day.main`?"), "{message}");
    let message = fails(&dir, &["run", "Day"], "E-RUN-UNKNOWN");
    assert!(message.contains("`Day.main`"), "{message}");
}

/// A file checked by its path beside the file it imports, in no project:
/// the message says that a path is a file alone and how to make the project,
/// and what it says to do checks (SW-8698).
#[test]
fn a_file_beside_the_one_it_imports_is_file_mode() {
    const USES: &str = "import B (two)\n\ndef four: Nat := two + two\n";
    const TWO: &str = "def two: Nat := 2\n";
    let bare = project("beside", &[("src/A.sw", USES), ("src/B.sw", TWO)]);
    let message = fails(&bare, &["check", "src/A.sw"], "E-FILE-MODE");
    assert!(message.contains("in `src/B.sw`"), "{message}");
    assert!(message.contains("an empty `stitchwort.yaml`"), "{message}");
    let here = fails(&bare.join("src"), &["check", "A.sw"], "E-FILE-MODE");
    assert!(here.contains("`sources: [.]` in this folder"), "{here}");
    // The namespace is the file's own name (SW-8708).
    assert!(here.contains("(`namespace A`)"), "{here}");
    assert!(here.contains("`stitchwort check A`"), "{here}");

    let (uses, two) = (
        format!("namespace A\n\n{USES}"),
        format!("namespace B\n\n{TWO}"),
    );
    let made = project(
        "beside_made",
        &[
            ("stitchwort.yaml", ""),
            ("src/A.sw", &uses),
            ("src/B.sw", &two),
        ],
    );
    succeeds(&made, &["check", "A"]);
    let flat = project(
        "beside_flat",
        &[
            ("stitchwort.yaml", "sources: [.]\n"),
            ("A.sw", &uses),
            ("B.sw", &two),
        ],
    );
    succeeds(&flat, &["check", "A"]);

    // In a project whose files don't say their namespaces.
    let unnamed = project(
        "beside_unnamed",
        &[
            ("stitchwort.yaml", ""),
            ("src/A.sw", USES),
            ("src/B.sw", TWO),
        ],
    );
    let message = fails(&unnamed, &["check", "src/A.sw"], "E-FILE-MODE");
    assert!(
        message.contains("start each file with its namespace"),
        "{message}"
    );
}

#[test]
fn an_unrelated_broken_namespace_doesnt_stop_run() {
    let dir = project("unrelated_broken", &files(DAY, BROKEN));
    assert_eq!(succeeds(&dir, &["run", "Day.main"]), "day\nlib\n");
    fails(&dir, &["check"], "E-TYPE-MISMATCH");
}

#[test]
fn run_a_project_file_by_path() {
    let dir = standard("run_file");
    assert_eq!(succeeds(&dir, &["run", "src/solo.sw"]), "solo\n");
    assert_eq!(succeeds(&dir, &["run", "Solo.main"]), "solo\n");
}

#[test]
fn a_project_file_importing_the_project_is_file_mode() {
    let dir = standard("file_mode");
    let message = fails(&dir, &["run", "src/day.sw"], "E-FILE-MODE");
    assert!(message.contains("is run as a single file"), "{message}");
    assert!(message.contains("`stitchwort run Day.main`"), "{message}");
    let message = fails(&dir, &["check", "src/day.sw"], "E-FILE-MODE");
    assert!(message.contains("is checked as a single file"), "{message}");
    assert!(message.contains("`stitchwort check Day`"), "{message}");
}

/// So is one whose own namespace is inside the one it imports, which makes the
/// imported one a namespace here too, with none of its names. What it would have
/// brought is put down to the import, a type's function as well (SW-9399).
#[test]
fn a_file_of_a_namespace_inside_the_one_it_imports_is_file_mode() {
    let shop = "namespace Shop\n\ntype Till = { pence: Nat }\n\ndef Till.empty: Till := { pence = 0 }\n\ndef one: Nat := 1\n";
    let cli = "namespace Shop.Cli\n\nimport Std (IO)\nimport Shop (..)\n\ndef till: Till := Till.empty\n\ndef main(): {IO} () := IO.print \"${one}\"\n";
    let items = "namespace Shop.Items\n\nimport Shop (one, Till)\n\ndef two: Nat := one + one\n";
    let dir = project(
        "file_mode_inside",
        &[
            ("stitchwort.yaml", ""),
            ("src/Shop.sw", shop),
            ("src/Cli.sw", cli),
            ("src/Items.sw", items),
        ],
    );
    let message = fails(&dir, &["run", "src/Cli.sw"], "E-FILE-MODE");
    assert!(
        message.contains("`stitchwort run Shop.Cli.main`"),
        "{message}"
    );
    let message = fails(&dir, &["check", "src/Cli.sw"], "E-FILE-MODE");
    assert!(message.contains("`stitchwort check Shop.Cli`"), "{message}");
    assert!(!message.contains("E-IMPORT-UNKNOWN"), "{message}");
    assert!(!message.contains("E-UNKNOWN-NAME"), "{message}");
    let message = fails(&dir, &["check", "src/Items.sw"], "E-FILE-MODE");
    assert_eq!(message.matches("Error:").count(), 1, "{message}");
    let message = fails(&dir, &["run", "Shop.Cli"], "E-RUN-UNKNOWN");
    assert!(message.contains("as in `Shop.Cli.main`"), "{message}");
    assert_eq!(succeeds(&dir, &["run", "Shop.Cli.main"]), "1\n");
}

/// A project's file with no namespace is told the one its name gives, unless
/// the project has that already.
#[test]
fn a_project_file_without_a_namespace_is_told_its_own() {
    let uses = "import Lib (one)\n\ndef two: Nat := one + one\n";
    let dir = project(
        "file_mode_unnamed",
        &[
            ("stitchwort.yaml", ""),
            ("src/Lib.sw", "namespace Lib\n\ndef one: Nat := 1\n"),
            ("src/shop.sw", uses),
            ("src/old/Lib.sw", uses),
        ],
    );
    let message = fails(&dir, &["check", "src/shop.sw"], "E-FILE-MODE");
    assert!(message.contains("`namespace Shop`"), "{message}");
    assert!(message.contains("`stitchwort run Shop.main`"), "{message}");
    let message = fails(&dir, &["check", "src/old/Lib.sw"], "E-FILE-MODE");
    assert!(message.contains("`namespace Name`"), "{message}");
}

#[test]
fn check_the_whole_project() {
    let good = standard("check_all");
    succeeds(&good, &["check"]);
    let broken = project("check_all_broken", &files(DAY, BROKEN));
    fails(&broken, &["check"], "E-TYPE-MISMATCH");
}

#[test]
fn check_one_namespace() {
    let dir = project("check_one", &files(DAY, BROKEN));
    succeeds(&dir, &["check", "Day"]);
}

/// A project's warnings, and a file's, are always printed: `--warnings`,
/// which the library's own check needs, is taken and changes nothing.
#[test]
fn check_takes_warnings_and_prints_the_same() {
    let dir = project(
        "check_takes_warnings",
        &[
            ("stitchwort.yaml", ""),
            ("src/Shop.sw", "namespace Shop\n\ndef price: Nat := ?\n"),
        ],
    );
    for target in ["Shop", "src/Shop.sw"] {
        let plain = stitchwort(&dir, &["check", target]);
        let asked = stitchwort(&dir, &["check", "--warnings", target]);
        assert_eq!(asked.status.code(), plain.status.code(), "{}", err(&asked));
        assert_eq!(err(&asked), err(&plain));
        let shown = format!("{}{}", out(&asked), err(&asked));
        assert!(shown.contains("[GOAL]"), "{shown}");
    }
}

/// `check --exact A` checks `A` and what it imports, not the namespaces under
/// it: an error in `A.B` is left alone unless `A` imports it (SW-5592).
#[test]
fn check_exact_leaves_out_the_namespaces_under_a_target() {
    let a = "namespace A\n\ndef a: Nat := 1\n";
    let broken = "namespace A.B\n\ndef b: Nat := True\n";
    let a_uses_b = "namespace A\n\nimport A.B (b)\n\ndef a: Nat := b\n";
    let dir = project(
        "exact",
        &[
            ("stitchwort.yaml", ""),
            ("src/A.sw", a),
            ("src/A/B.sw", broken),
        ],
    );
    fails(&dir, &["check", "A"], "E-TYPE-MISMATCH");
    let checked = stitchwort(&dir, &["check", "--exact", "A"]);
    assert!(checked.status.success(), "{}", err(&checked));
    assert!(
        err(&checked).contains("checked 1 namespace of proj"),
        "{}",
        err(&checked)
    );
    let dir = project(
        "exact_imported",
        &[
            ("stitchwort.yaml", ""),
            ("src/A.sw", a_uses_b),
            ("src/A/B.sw", broken),
        ],
    );
    fails(&dir, &["check", "--exact", "A"], "E-TYPE-MISMATCH");
}

/// `A`, `A.B`, `A.B.C` and `AB`, each with one theorem and one lint warning
/// (`bool-compare`), none using another.
fn nested_namespaces(test: &str) -> TempPath {
    let namespace = |name: &str| {
        format!(
            "namespace {name}\n\ndef f (b: Bool): Bool := b == True\n\n\
             theorem t (n: Nat): n + 0 = n := arithmetic\n"
        )
    };
    let files: Vec<(String, String)> = [
        ("src/A.sw", "A"),
        ("src/A/B.sw", "A.B"),
        ("src/A/B/C.sw", "A.B.C"),
        ("src/AB.sw", "AB"),
    ]
    .iter()
    .map(|(path, name)| (path.to_string(), namespace(name)))
    .collect();
    let mut all: Vec<(&str, &str)> = vec![("stitchwort.yaml", "")];
    all.extend(files.iter().map(|(p, t)| (p.as_str(), t.as_str())));
    project(test, &all)
}

/// A namespace named to `check`, `lint` or `audit` means it and every
/// namespace under it, as for `test`, but not one that only starts with
/// its name (SW-5304).
#[test]
fn check_lint_and_audit_include_the_namespaces_under_a_target() {
    let dir = nested_namespaces("targets_children");
    let checked = stitchwort(&dir, &["check", "A"]);
    assert!(checked.status.success(), "{}", err(&checked));
    assert!(
        err(&checked).contains("checked 3 namespaces of proj"),
        "{}",
        err(&checked)
    );
    let checked = stitchwort(&dir, &["check", "A.B"]);
    assert!(
        err(&checked).contains("checked 2 namespaces of proj"),
        "{}",
        err(&checked)
    );
    let checked = stitchwort(&dir, &["check", "AB"]);
    assert!(
        err(&checked).contains("checked 1 namespace of proj"),
        "{}",
        err(&checked)
    );
    let linted = stitchwort(&dir, &["lint", "A", FRESH]);
    assert!(
        err(&linted).contains("lints: 0 errors, 3 warnings, 0 hints"),
        "{}",
        err(&linted)
    );
    let audited = stitchwort(&dir, &["audit", "A"]);
    assert!(
        out(&audited).contains("audited 3 theorems"),
        "{}",
        out(&audited)
    );
    let audited = stitchwort(&dir, &["audit", "A.B.t"]);
    assert!(
        out(&audited).contains("audited 1 theorem"),
        "{}",
        out(&audited)
    );
}

/// `goal` and `check --only` take a namespace with every namespace under it,
/// as `check` does, and not one that only starts with its name (SW-5310).
#[test]
fn goal_and_check_only_include_the_namespaces_under_a_target() {
    let namespace =
        |name: &str| format!("namespace {name}\n\ntheorem t (n: Nat): n + 0 = n := ?\n");
    let files: Vec<(String, String)> = [
        ("src/A.sw", "A"),
        ("src/A/B.sw", "A.B"),
        ("src/A/C.sw", "A.C"),
        ("src/AB.sw", "AB"),
    ]
    .iter()
    .map(|(path, name)| (path.to_string(), namespace(name)))
    .collect();
    let mut all: Vec<(&str, &str)> = vec![("stitchwort.yaml", "")];
    all.extend(files.iter().map(|(p, t)| (p.as_str(), t.as_str())));
    let dir = project("goal_only_children", &all);
    let goals = |target: &str| {
        let output = stitchwort(&dir, &["goal", target, "--json"]);
        let json: serde_json::Value =
            serde_json::from_slice(&output.stdout).expect("one JSON object");
        json["open"].as_u64().expect("a count")
    };
    assert_eq!(goals("A"), 3);
    assert_eq!(goals("A.B"), 1);
    assert_eq!(goals("AB"), 1);

    let checked = stitchwort(&dir, &["check", "A", "--only", "A.t"]);
    assert!(
        err(&checked).contains("checked 1 of 3 theorems"),
        "{}",
        err(&checked)
    );
    let checked = stitchwort(&dir, &["check", "A", "--only", "A.C.t"]);
    assert!(
        err(&checked).contains("checked 1 of 3 theorems"),
        "{}",
        err(&checked)
    );
}

#[test]
fn check_an_unknown_namespace() {
    let message = fails(
        &standard("check_unknown"),
        &["check", "Dya"],
        "E-NAMESPACE-UNKNOWN",
    );
    assert!(message.contains("did you mean `Day`?"), "{message}");
}

/// `lint --fix` of a namespace the project doesn't have refuses, as `check`
/// and `lint` do, rather than reporting "0 fixes" (SW-6834).
#[test]
fn lint_fix_an_unknown_namespace_is_refused() {
    let output = stitchwort(
        &standard("lint_fix_unknown"),
        &["lint", "--fix", "--dry-run", "Dya"],
    );
    assert_eq!(output.status.code(), Some(2), "{}", err(&output));
    let message = err(&output);
    assert!(message.contains("there's no namespace `Dya`"), "{message}");
    assert!(message.contains("did you mean `Day`?"), "{message}");
}

#[test]
fn check_mixed_targets() {
    let output = stitchwort(&standard("check_mixed"), &["check", "Day", "src/lib.sw"]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        err(&output),
        "error: give either files or names in the project, not both\n"
    );
}

#[test]
fn check_a_folder_target() {
    let dir = standard("check_folder");
    let output = stitchwort(&dir, &["check", "src/"]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        err(&output),
        "error: `src/` is a folder: name the `.sw` files to check, or a project's namespaces\n"
    );
    let outside = dir.parent().unwrap();
    let output = stitchwort(outside, &["check", "proj/"]);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(
        err(&output),
        "error: `proj/` is a project folder: to check the whole project, run \
         `stitchwort check --project proj/`\n"
    );
}

#[test]
fn no_project_found() {
    let empty = TempFolder::new("stitchwort-noproject");
    let output = stitchwort(&empty, &["check"]);
    assert_eq!(output.status.code(), Some(1));
    let message = err(&output);
    assert!(
        message.contains("error: there's no stitchwort.yaml in")
            && message.contains("or any folder above it"),
        "{message}"
    );
    assert!(
        message.contains(
            "note: to check a single file, pass its path, as in `stitchwort check hello.sw`"
        ),
        "{message}"
    );
    // Commands that take no file say what does its work for one (SW-9007).
    std::fs::write(empty.join("hello.sw"), "def three: Nat := 3\n").unwrap();
    let output = stitchwort(&empty, &["hash", "hello.sw"]);
    let message = err(&output);
    assert!(
        message.contains("`stitchwort dev hashes hello.sw`") && !message.contains("pass its path"),
        "{message}"
    );
    let output = stitchwort(&empty, &["dev", "hashes", "hello.sw"]);
    assert!(output.status.success(), "{}", err(&output));
    let output = stitchwort(&empty, &["rename", "three", "four"]);
    let message = err(&output);
    assert!(message.contains("`--project`") && !message.contains("pass its path"));
    let output = stitchwort(&empty, &["run", "Day.main", "--project", "nowhere"]);
    assert!(err(&output).contains("error: there's no stitchwort.yaml in nowhere"));
}

#[test]
fn the_project_flag() {
    let dir = standard("flag");
    let outside = dir.parent().unwrap();
    succeeds(outside, &["check", "--project", "proj"]);
    let output = stitchwort(outside, &["check"]);
    assert!(!output.status.success());
}

#[test]
fn test_a_namespace_runs_its_dependencies_tests_grouped() {
    let dir = standard("test_grouped");
    let stdout = succeeds(&dir, &["test", "Day", FRESH]);
    insta::assert_snapshot!("test_a_namespace_grouped", stdout);
}

#[test]
fn the_cache_is_in_the_project_folder() {
    let dir = standard("cache");
    let sub = dir.join("src");
    let output = with_caches(&sub, &["test"]);
    assert!(output.status.success(), "{}", err(&output));
    let cache = dir.join(".stitchwort/cache/tests");
    assert!(std::fs::read_dir(&cache).unwrap().count() > 0);
    // The check cache beside it (docs/proposals/check-cache.md, D281).
    assert!(dir.join(".stitchwort/cache/check/header").is_file());
    assert_eq!(
        std::fs::read_to_string(dir.join(".stitchwort/.gitignore")).unwrap(),
        "*\n"
    );
    assert!(!sub.join(".stitchwort").exists());
    let again = out(&with_caches(&sub, &["test"])).to_string();
    assert!(again.contains("(4 from the cache)"), "{again}");
    assert!(!again.contains(" ran"), "{again}");
}

#[test]
fn verify_cache_with_nothing_cached_fails_then_passes_after_a_test() {
    let dir = project(
        "verify_cache_empty",
        &[
            ("stitchwort.yaml", ""),
            (
                "src/main.sw",
                "namespace App\n\ntest \"one\" := 1 + 1 == 2\n\ntest \"two\" := 2 + 2 == 4\n",
            ),
        ],
    );
    // A fresh binary's cache has no results: verifying nothing must not pass.
    let empty = with_caches(&dir, &["test", "--verify-cache"]);
    assert_eq!(empty.status.code(), Some(1), "{}", err(&empty));
    assert!(
        out(&empty).contains("verified the cache: 0 compared, 2 had no cached result, 0 disagree"),
        "{}",
        out(&empty)
    );
    let message = err(&empty);
    assert!(
        message.contains("the cache was empty for this binary"),
        "{message}"
    );
    assert!(message.contains("run `stitchwort test` first"), "{message}");

    // A plain run fills the cache; verifying then compares both results.
    let filled = with_caches(&dir, &["test"]);
    assert!(filled.status.success(), "{}", err(&filled));
    let verified = with_caches(&dir, &["test", "--verify-cache"]);
    assert!(verified.status.success(), "{}", err(&verified));
    assert!(
        out(&verified)
            .contains("verified the cache: 2 compared, 0 had no cached result, 0 disagree"),
        "{}",
        out(&verified)
    );
}

const EXPORTS_LIB: &str = "namespace Lib

export def solve (n: Nat): Nat := n + 2

def greet(): {IO} () := IO.print \"lib\"
";

const EXPORTS_DAY: &str = "namespace Day

import Lib (greet)

export def solve (n: Nat): Nat := n + 1

def main(): {IO} () :=
  IO.print \"day\"
  greet()
";

fn exports_project(test: &str) -> TempPath {
    project(
        test,
        &[
            ("stitchwort.yaml", ""),
            ("src/lib.sw", EXPORTS_LIB),
            ("src/day.sw", EXPORTS_DAY),
        ],
    )
}

/// What `solve(1n)` prints from `{namespace}.js` in `out`, under Node.
fn solve_in(out_dir: &Path, namespace: &str) -> String {
    let script =
        format!("import {{ solve }} from './{namespace}.js'; console.log(solve(1n).toString())");
    let output = Command::new("node")
        .current_dir(out_dir)
        .args(["--input-type=module", "-e", &script])
        .output()
        .expect("run node (it's in the nix dev shell)");
    assert!(output.status.success(), "{}", err(&output));
    out(&output).to_string()
}

/// Two namespaces export `solve`: building one gives that one's, and the
/// other's doesn't clash with it.
#[test]
fn build_one_namespace() {
    let dir = exports_project("build_one");
    let built = succeeds(&dir, &["build", "--js", "Day", "-o", "out"]);
    assert!(
        built.contains("Day.js") && built.contains("Day.d.ts"),
        "{built}"
    );
    let declarations = std::fs::read_to_string(dir.join("out/Day.d.ts")).unwrap();
    assert_eq!(
        declarations.matches("function solve(").count(),
        1,
        "{declarations}"
    );
    assert_eq!(solve_in(&dir.join("out"), "Day"), "2\n");
    succeeds(&dir, &["build", "--js", "Lib", "-o", "out"]);
    assert_eq!(solve_in(&dir.join("out"), "Lib"), "3\n");
    fails(&dir, &["build", "--js", "Dya"], "E-NAMESPACE-UNKNOWN");
}

#[test]
fn run_js_across_namespaces() {
    let dir = exports_project("run_js");
    assert_eq!(succeeds(&dir, &["run", "--js", "Day.main"]), "day\nlib\n");
    assert_eq!(succeeds(&dir, &["run", "Day.main"]), "day\nlib\n");
}

#[test]
fn file_mode_reports_the_import_once() {
    let dir = standard("file_mode_once");
    let message = fails(&dir, &["check", "src/day.sw"], "E-FILE-MODE");
    assert!(!message.contains("E-UNKNOWN-NAME"), "{message}");
}

#[test]
fn a_typo_in_the_files_own_namespace_is_not_file_mode() {
    let typo = "namespace Day\n\ndef x: Nat := 1\n\ndef y: Nat := Day.xx\n";
    let dir = project(
        "own_namespace_typo",
        &[
            ("stitchwort.yaml", ""),
            ("src/lib.sw", LIB),
            ("src/day.sw", typo),
        ],
    );
    let message = fails(&dir, &["check", "src/day.sw"], "E-UNKNOWN-NAME");
    assert!(!message.contains("E-FILE-MODE"), "{message}");
}

#[test]
fn a_qualified_declaration_in_the_files_own_namespace_is_refused_in_a_single_file() {
    let dir = project(
        "own_namespace_declaration",
        &[("day.sw", "namespace Day\n\ndef Day.f: Nat := 1\n")],
    );
    fails(&dir, &["check", "day.sw"], "E-FOREIGN-NAMESPACE");
}

#[test]
fn main_is_not_a_namespace_name() {
    let dir = project(
        "main_reserved",
        &[
            ("stitchwort.yaml", ""),
            ("src/m.sw", "namespace Main\n\ndef x: Nat := 1\n"),
        ],
    );
    fails(&dir, &["check"], "E-NAMESPACE-RESERVED");
}

#[test]
fn a_project_file_importing_everything_from_the_project_is_file_mode() {
    let day = "namespace Day\n\nimport Lib (..)\n\ndef x(): Nat := 1\n";
    let dir = project(
        "file_mode_wildcard",
        &[
            ("stitchwort.yaml", ""),
            ("src/lib.sw", LIB),
            ("src/day.sw", day),
        ],
    );
    let message = fails(&dir, &["check", "src/day.sw"], "E-FILE-MODE");
    assert!(
        message.contains("`Lib` is a namespace of the project"),
        "{message}"
    );
    assert!(!message.contains("E-IMPORT"), "{message}");
}

/// `Alpha` reaches `Zed` only through `import Zed (..)`, which makes the
/// dependency: testing `Alpha` runs `Zed`'s tests too.
#[test]
fn a_wildcard_makes_the_dependency() {
    let dir = project(
        "wildcard_dependency",
        &[
            ("stitchwort.yaml", ""),
            (
                "src/zed.sw",
                include_str!("../../../../examples/projects/accept/wildcard-only-edge/src/zed.sw"),
            ),
            (
                "src/alpha.sw",
                include_str!(
                    "../../../../examples/projects/accept/wildcard-only-edge/src/alpha.sw"
                ),
            ),
        ],
    );
    let stdout = succeeds(&dir, &["test", "Alpha", FRESH]);
    assert!(stdout.contains("zed"), "{stdout}");
    assert!(stdout.contains("client"), "{stdout}");
}

#[test]
fn test_a_namespace_includes_the_namespaces_under_it() {
    let dir = project(
        "test_children",
        &[
            ("stitchwort.yaml", ""),
            ("src/Day.sw", "namespace Day\n\ndef x: Nat := 1\n"),
            (
                "src/Day/Tests.sw",
                "namespace Day.Tests\n\nimport Day (x)\n\ntest \"x\" := x == 1\n",
            ),
            (
                "src/Day/Proofs.sw",
                "namespace Day.Proofs\n\ntest \"p\" := True\n",
            ),
            ("src/Other.sw", "namespace Other\n\ntest \"o\" := True\n"),
        ],
    );
    let stdout = succeeds(&dir, &["test", "Day"]);
    assert!(
        stdout.contains("Day.Tests") && stdout.contains("Day.Proofs"),
        "{stdout}"
    );
    assert!(!stdout.contains("Other"), "{stdout}");
    assert!(stdout.contains("2 test(s): 2 passed"), "{stdout}");
    // A name prefix isn't a parent: `Da` matches nothing.
    let output = stitchwort(&dir, &["test", "Da"]);
    assert_eq!(output.status.code(), Some(1));
}

#[test]
fn test_warns_when_a_target_matches_no_tests() {
    let dir = project(
        "test_none",
        &[
            ("stitchwort.yaml", ""),
            ("src/Bare.sw", "namespace Bare\n\ndef x: Nat := 1\n"),
        ],
    );
    let output = stitchwort(&dir, &["test", "Bare"]);
    assert_eq!(output.status.code(), Some(1));
    assert!(
        err(&output).contains("warning: no tests matched 'Bare'"),
        "{}",
        err(&output)
    );
}

/// Whatever was to be tested: a file, a file of a project, one namespace of
/// several, all of a project, a library file (SW-9339). In JSON too.
#[test]
fn test_fails_for_each_target_without_tests() {
    let some = "namespace Some\n\ntest \"one\" := 1 == 1\n";
    let bare = "namespace Bare\n\ndef x: Nat := 1\n";
    let both = [
        ("stitchwort.yaml", "sources: [src]\n"),
        ("src/Bare.sw", bare),
        ("src/Some.sw", some),
        ("loose/none.sw", "def x: Nat := 1\n"),
    ];
    let dir = project("test_each", &both);
    let nothing = project("test_nothing", &both[..2]);
    for (dir, args, said) in [
        (&dir, &["loose/none.sw"][..], "no tests in 'loose/none.sw'"),
        (&dir, &["src/Bare.sw"], "no tests in 'src/Bare.sw'"),
        (
            &dir,
            &["src/Some.sw", "src/Bare.sw"],
            "no tests in 'src/Bare.sw'",
        ),
        (&dir, &["Some", "Bare"], "no tests matched 'Bare'"),
        (&nothing, &[], "no tests in the project"),
        (
            &dir,
            &["--std", "Nat/Arith.sw", "Bool/Time.sw"],
            "no tests in 'Bool/Time.sw'",
        ),
    ] {
        let output = stitchwort(dir, &[&["test"], args].concat());
        let err = err(&output);
        assert_eq!(output.status.code(), Some(1), "{args:?}: {err}");
        assert_eq!(err.matches("warning: no tests").count(), 1, "{err}");
        assert!(err.contains(said), "{args:?}: {err}");
        let output = stitchwort(dir, &[&["test", "--json"], args].concat());
        assert_eq!(output.status.code(), Some(1), "{args:?}");
        assert!(out(&output).contains("\"ok\":false"), "{}", out(&output));
    }
    let output = stitchwort(&dir, &["test"]);
    assert_eq!(output.status.code(), Some(0), "{}", err(&output));
}

/// The roguelike's proofs (games/rogue/), with seven holes in `match`
/// branches on `isStairs` and `isWall` added: the goals show the calls as
/// the proofs wrote them, `isStairs state.player = False`, not the dungeon
/// map those read (games/rogue/NOTES.md item 14). The goals were about
/// 20 KB of output before the fix, and are about 4 KB with it.
#[test]
fn rogue_goals_keep_the_dungeon_folded() {
    let rogue = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../games/rogue");
    let dir = project("rogue-goals", &[]);
    copy_tree(&rogue.join("src"), &dir.join("src"));
    std::fs::copy(rogue.join("stitchwort.yaml"), dir.join("stitchwort.yaml")).unwrap();
    std::fs::write(dir.join("src/Rogue/Proofs/Holes.sw"), ROGUE_HOLES).unwrap();
    let output = stitchwort(&dir, &["check", "Rogue.Proofs"]);
    let text = format!("{}{}", out(&output), err(&output));
    assert_eq!(text.matches("[GOAL]").count(), 7, "{text}");
    assert!(
        text.contains("stairs: isStairs state.level state.player = False"),
        "{text}"
    );
    assert!(
        text.contains("wall: isWall state.level (state.player.toward direction) = False"),
        "{text}"
    );
    assert!(!text.contains("['#'"), "the map is unfolded:\n{text}");
    assert!(text.len() < 6_000, "{} bytes of goals:\n{text}", text.len());
}

const ROGUE_HOLES: &str = "namespace Rogue.Proofs
import Rogue (..)
import Std (Nat)

theorem stairsHoles (dice: Dice) (state: State):
    (monstersTurn dice state).hitPoints ≤ maxHitPoints :=
  match stairs: isStairs state.level state.player with
    | True => ?
    | False => ?

theorem wallHoles (dice: Dice) (state: State) (direction: Direction):
    (playerMoves dice state direction).hitPoints ≤ maxHitPoints :=
  match found: monsterAt (state.player.toward direction) state.monsters with
    | Some monster => ?
    | None =>
      match wall: isWall state.level (state.player.toward direction) with
        | True => ?
        | False => ?

theorem clearHoles (dice: Dice) (state: State):
    Clear (monstersTurn dice state).player (monstersTurn dice state).monsters :=
  match stairs: isStairs state.level state.player with
    | True => ?
    | False => ?
";

const ONLY_PROOFS: &str = "namespace P.Proofs

def double (n: Nat): Nat := n + n

theorem helper : double 2 = 4 := byComputing

theorem usesHelper : double 2 + 0 = 4 := helper

theorem unrelated : double 3 = 6 := byComputing

theorem broken : double 3 = 7 := byComputing
";

/// `check --only` checks the theorems named and what they use, and says
/// how many it checked; an unnamed theorem that is wrong isn't noticed, and
/// a name that is no theorem is an error.
#[test]
fn check_only_named_theorems() {
    let dir = project(
        "check_only",
        &[("stitchwort.yaml", ""), ("src/proofs.sw", ONLY_PROOFS)],
    );
    let named = |names: &str| stitchwort(&dir, &["check", "--only", names]);

    let output = named("P.Proofs.unrelated");
    assert!(output.status.success(), "{}", err(&output));
    assert!(
        err(&output).contains("checked 1 of 4 theorems") && err(&output).contains("NOT checked"),
        "{}",
        err(&output)
    );

    // `helper` is needed by `usesHelper`, so it is checked too.
    let output = named("P.Proofs.usesHelper,P.Proofs.unrelated");
    assert!(output.status.success(), "{}", err(&output));
    assert!(
        err(&output).contains("checked 3 of 4 theorems"),
        "{}",
        err(&output)
    );

    // Named, the broken one is checked and fails.
    let output = named("P.Proofs.broken");
    assert!(!output.status.success(), "{}", err(&output));

    // The whole namespace still finds it.
    let output = stitchwort(&dir, &["check", "P.Proofs"]);
    assert!(!output.status.success(), "{}", err(&output));

    for (name, message) in [
        ("P.Proofs.nope", "there's no theorem `P.Proofs.nope`"),
        ("P.Proofs.double", "`P.Proofs.double` is not a theorem"),
    ] {
        let output = named(name);
        assert_eq!(output.status.code(), Some(1), "{name}: {}", err(&output));
        assert!(err(&output).contains(message), "{name}: {}", err(&output));
        assert!(!err(&output).contains("NOT checked"), "{}", err(&output));
    }
}

/// A second name after `--only A` is a namespace to check; where it may be a
/// theorem's, the error says how to name several (SW-9198).
#[test]
fn check_only_says_how_to_name_several_theorems() {
    let dir = project(
        "check_only_several",
        &[("stitchwort.yaml", ""), ("src/proofs.sw", ONLY_PROOFS)],
    );
    let second = |name: &str| {
        let arguments = ["check", "--only", "P.Proofs.unrelated", name];
        fails(&dir, &arguments, "E-NAMESPACE-UNKNOWN")
    };
    for name in ["P.Proofs.usesHelper", "usesHelper"] {
        let said = second(name);
        let several = format!("(`--only P.Proofs.unrelated,{name}`)");
        assert!(said.contains(&several), "{said}");
    }
    for name in ["Other", "proofs"] {
        let said = second(name);
        assert!(!said.contains("--only"), "{said}");
    }
}

/// A local definition of a theorem's proof is private to it (D3736), so
/// `check --only` on one is `E-PROOF-PRIVATE`, as naming it anywhere else
/// is, not "there's no theorem".
#[test]
fn check_only_a_proofs_local_definition_is_proof_private() {
    let dir = project(
        "check_only_proof_private",
        &[
            ("stitchwort.yaml", ""),
            (
                "src/t.sw",
                "namespace P\n\n\
                 theorem t ∀ (n: Nat): n = n :=\n  \
                 def go (m: Nat): Nat := m\n  \
                 let same: go n = n := byComputing\n  \
                 same\n",
            ),
        ],
    );
    let output = stitchwort(&dir, &["check", "--only", "P.t.go"]);
    assert_eq!(output.status.code(), Some(1), "{}", err(&output));
    assert!(
        err(&output).contains(
            "[E-PROOF-PRIVATE] Error: `P.t.go` is defined inside the proof of `P.t` and \
             can be used only there"
        ),
        "{}",
        err(&output)
    );
    assert!(
        !err(&output).contains("E-UNKNOWN-THEOREM"),
        "{}",
        err(&output)
    );
}

/// A theorem that doesn't parse has its file's syntax errors, as `check`
/// shows them, and a misspelt name the nearest theorem.
#[test]
fn check_only_shows_a_syntax_error_and_the_nearest_theorem() {
    let dir = project(
        "check_only_unread",
        &[
            ("stitchwort.yaml", ""),
            (
                "src/a.sw",
                "namespace P\n\ntheorem fine : 1 = 1 := byComputing\n\n\
                 theorem unread : 2 = := byComputing\n",
            ),
            ("src/b.sw", "namespace P\n\ndef other: Nat := := 1\n"),
        ],
    );
    let only = |name: &str| {
        let output = stitchwort(&dir, &["check", "--only", name]);
        assert_eq!(output.status.code(), Some(1), "{name}: {}", err(&output));
        err(&output).to_string()
    };
    let said = only("P.unread");
    assert!(
        said.contains("[E-PARSE]") && said.contains("a.sw:5"),
        "{said}"
    );
    assert!(!said.contains("b.sw"), "{said}");
    assert!(!said.contains("E-UNKNOWN-THEOREM"), "{said}");
    for (name, place) in [
        ("P.fien", "the namespaces being checked"),
        ("Q.fine", "the project"),
    ] {
        let said = only(name);
        let message = format!("there's no theorem `{name}` in {place}; did you mean `P.fine`?");
        assert!(said.contains(&message), "{said}");
    }
}

/// With a syntax error in one file, `--only` says of each theorem named
/// whether it is accepted, in that namespace and in one that uses it.
#[test]
fn check_only_says_what_it_found_after_a_syntax_error() {
    let dir = project(
        "check_only_verdicts",
        &[
            ("stitchwort.yaml", ""),
            (
                "src/a.sw",
                "namespace A\n\ndef two: Nat := 2\n\ntheorem fine : two = 2 := byComputing\n\n\
                 theorem unread : 2 = := byComputing\n",
            ),
            (
                "src/b.sw",
                "namespace B\n\nimport A (two)\n\ntheorem uses : two = 2 := byComputing\n\n\
                 theorem wrong : two = 3 := byComputing\n",
            ),
        ],
    );
    let output = stitchwort(&dir, &["check", "--only", "A.fine,A.unread,B.uses,B.wrong"]);
    assert_eq!(output.status.code(), Some(1), "{}", err(&output));
    let said = err(&output);
    assert_eq!(said.matches("[E-PARSE]").count(), 1, "{said}");
    for line in [
        "`A.fine` is accepted: ",
        "`A.unread` has an error, shown above",
        "`B.uses` is accepted: ",
        "`B.wrong` wasn't accepted, but its error may only come from the syntax error above",
    ] {
        assert!(said.contains(line), "{line}: {said}");
    }
}

/// Passing a namespace to `--only` is an error that says where the namespace
/// goes: it is a target, and `--only` takes theorem names.
#[test]
fn check_only_a_namespace_says_the_namespace_goes_as_a_target() {
    let dir = project(
        "check_only_namespace_hint",
        &[("stitchwort.yaml", ""), ("src/proofs.sw", ONLY_PROOFS)],
    );
    let output = stitchwort(&dir, &["check", "--only", "P.Proofs"]);
    assert_eq!(output.status.code(), Some(1), "{}", err(&output));
    assert!(
        err(&output).contains("[E-UNKNOWN-THEOREM]"),
        "{}",
        err(&output)
    );
    assert!(
        err(&output).contains(
            "`--only` takes theorem names; the namespace goes as a target, as in \
             `stitchwort check --only P.Proofs."
        ) && err(&output).contains(" P.Proofs`"),
        "{}",
        err(&output)
    );
}

/// A batch with several names that aren't theorems reports each of them,
/// and says that the theorems it did name weren't checked (SW-3596).
#[test]
fn check_only_reports_every_unknown_name_in_a_batch() {
    let dir = project(
        "check_only_batch",
        &[("stitchwort.yaml", ""), ("src/proofs.sw", ONLY_PROOFS)],
    );
    let output = stitchwort(
        &dir,
        &[
            "check",
            "--only",
            "P.Proofs.broken,P.Proofs.nope,P.Proofs.double,P.Proofs.nada",
        ],
    );
    assert_eq!(output.status.code(), Some(1), "{}", err(&output));
    for message in [
        "there's no theorem `P.Proofs.nope`",
        "there's no theorem `P.Proofs.nada`",
        "`P.Proofs.double` is not a theorem",
        "none of the other theorems named was checked",
    ] {
        assert!(
            err(&output).contains(message),
            "{message}: {}",
            err(&output)
        );
    }
}

/// A walk uses `@[walk]` lemmas that no declaration names, so `check
/// --only` keeps them for any kept theorem that walks (and only then).
#[test]
fn check_only_keeps_the_walk_lemmas_a_walk_uses() {
    let dir = project(
        "check_only_walk",
        &[
            ("stitchwort.yaml", "sources: [src]\n"),
            (
                "src/Look.sw",
                "namespace Look\n\nimport Std (Parse, Option, Nat)\n\n\
                 def look(): {Parse Nat} Option Nat := Parse.next (n => True)\n",
            ),
            (
                "src/User.sw",
                "namespace User\n\nimport Std (Parse, Option, Nat)\nimport Look (look)\n\n\
                 @[walk]\ntheorem givesLook: Parse.Gives Parse.Invariant.any (() => look()) \
                 ((v: Option Nat) => True) :=\n  Parse.readsWeaken (Parse.readsNext (n => True)) \
                 (read value proved => byComputing)\n\n\
                 def lookTwice(): {Parse Nat} Nat :=\n  let first := look()\n  \
                 let second := look()\n  0\n\n\
                 theorem givesLookTwice: Parse.Gives Parse.Invariant.any (() => lookTwice()) \
                 (n => n = 0) := byWalking []\n\n\
                 theorem unrelated : 1 = 1 := byComputing\n",
            ),
        ],
    );
    let output = stitchwort(&dir, &["check", "--only", "User.givesLookTwice"]);
    assert!(output.status.success(), "{}", err(&output));
    // The walk's lemma is checked with it; the unrelated theorem isn't.
    assert!(
        err(&output).contains("checked 2 of 3 theorems"),
        "{}",
        err(&output)
    );

    // Without a walk, a tagged lemma isn't needed.
    let output = stitchwort(&dir, &["check", "--only", "User.unrelated"]);
    assert!(output.status.success(), "{}", err(&output));
    assert!(
        err(&output).contains("checked 1 of 3 theorems"),
        "{}",
        err(&output)
    );
}

/// A name that isn't a theorem of the namespaces being checked, but is the
/// last part of one's qualified name, is told the qualified name(s).
#[test]
fn check_only_suggests_a_qualified_name() {
    let dir = project(
        "check_only_suggests",
        &[
            ("stitchwort.yaml", ""),
            (
                "src/walk.sw",
                "namespace Syntax.ParseWalk\n\ntheorem givesCommaListFrom : 1 = 1 := byComputing\n",
            ),
            (
                "src/other.sw",
                "namespace Syntax.Other\n\ntheorem unrelated : 1 = 1 := byComputing\n",
            ),
        ],
    );
    let expected = "there's no theorem `givesCommaListFrom` in the namespaces being \
                    checked; did you mean `Syntax.ParseWalk.givesCommaListFrom`?";

    // With the namespace named, and without one (the name finds it).
    for args in [
        &["check", "Syntax.ParseWalk", "--only", "givesCommaListFrom"][..],
        &["check", "--only", "givesCommaListFrom"][..],
    ] {
        let output = stitchwort(&dir, args);
        assert_eq!(output.status.code(), Some(1), "{args:?}: {}", err(&output));
        assert!(
            err(&output).contains(expected),
            "{args:?}: {}",
            err(&output)
        );
    }
}

/// A missing match arm on a type whose short name isn't in scope is
/// suggested by the type's full key (`Outer.Shape.Square`), and pasting that
/// alternative back with a body checks (SW-2903).
#[test]
fn a_missing_case_on_a_type_out_of_scope_is_suggested_by_its_full_key() {
    let example = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/projects/reject/missing-cases-full-key");
    let dir = project("missing_case_full_key", &[]);
    copy_tree(&example, &dir);

    let output = stitchwort(&dir, &["check"]);
    assert_eq!(output.status.code(), Some(1), "{}", err(&output));
    let message = err(&output);
    assert!(message.contains("[E-NONEXHAUSTIVE]"), "{message}");
    assert!(
        message.contains("try: add `| Outer.Shape.Square s => ?`"),
        "{message}"
    );

    let day = dir.join("src/Day.sw");
    let source = std::fs::read_to_string(&day).unwrap();
    let pasted = source.replace(
        "    | Circle r => r * r\n",
        "    | Circle r => r * r\n    | Outer.Shape.Square s => s * s\n",
    );
    assert_ne!(pasted, source, "the missing alternative was pasted");
    std::fs::write(&day, pasted).unwrap();

    let output = stitchwort(&dir, &["check"]);
    assert!(output.status.success(), "{}", err(&output));
}

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// A project whose `Lib` has a lint hint (`L-MEMBERSHIP-LIST`) and whose
/// `Day` uses `Lib` and has none (SW-5151).
fn lint_project(test: &str) -> TempPath {
    let lib = format!("{LIB}\ndef has (xs: List Nat): Bool := xs.contains 1\n");
    let mut all = files(DAY, OTHER);
    all.retain(|(path, _)| *path != "src/lib.sw");
    all.push(("src/lib.sw", &lib));
    project(test, &all)
}

/// `stitchwort lint args` in `dir`, without the caches.
fn lint(dir: &Path, args: &[&str]) -> Output {
    let mut all = vec!["lint"];
    all.extend_from_slice(args);
    all.push(FRESH);
    with_caches(dir, &all)
}

/// A definition-shaped `L-MATCHES` at level hint is hidden by `check` whole,
/// its `try:` line too: only the count is printed. `lint` shows both
/// (SW-5351).
#[test]
fn a_hidden_definition_lint_hint_prints_only_its_count_under_check() {
    let dir = project(
        "hidden_definition_hint",
        &[
            ("stitchwort.yaml", "lint:\n  levels:\n    matches: hint\n"),
            (
                "src/t.sw",
                "namespace T\n\ndef f: Nat → Bool\n  | 0 => True\n  | _ => False\n",
            ),
        ],
    );
    let checked = with_caches(&dir, &["check", "T", FRESH]);
    assert_eq!(checked.status.code(), Some(0), "{}", err(&checked));
    assert_eq!(
        err(&checked).trim_end(),
        "checked 1 namespace of proj\n1 lint hint, not shown: `stitchwort lint` lists them",
    );
    let linted = lint(&dir, &["T"]);
    let message = err(&linted);
    assert!(message.contains("[L-MATCHES]"), "{message}");
    assert!(message.contains("try: write `matches |`"), "{message}");
}

#[test]
fn lint_an_unknown_namespace_is_an_error_with_no_hint_count() {
    let dir = lint_project("lint_unknown");
    let output = lint(&dir, &["Dya"]);
    assert_eq!(output.status.code(), Some(1), "{}", err(&output));
    let message = err(&output);
    assert!(message.contains("[E-NAMESPACE-UNKNOWN]"), "{message}");
    assert!(message.contains("did you mean `Day`?"), "{message}");
    assert!(!message.contains("0 hints"), "{message}");
}

#[test]
fn an_unknown_namespace_names_the_ones_it_ends_like() {
    let mut all = files(DAY, LIB);
    all.push((
        "src/deep/inner.sw",
        "namespace Deep.Inner\n\ndef one: Nat := 1\n",
    ));
    let dir = project("unknown_suffix", &all);
    let message = fails(&dir, &["check", "Inner"], "E-NAMESPACE-UNKNOWN");
    assert!(message.contains("`Deep.Inner`"), "{message}");
}

/// A name that is a project file's stem, dotted path, or namespace and stem
/// rather than a namespace says which namespace the file declares
/// (SW-5186).
#[test]
fn an_unknown_namespace_naming_a_project_file_says_its_namespace() {
    let dir = project(
        "unknown_file_namespace",
        &[
            ("stitchwort.yaml", ""),
            (
                "src/deep/inner.sw",
                "namespace Deep.Inner\n\ndef x: Nat := 1\n",
            ),
            (
                "src/helpers/util.sw",
                "namespace Helpers\n\ndef y: Nat := 1\n",
            ),
        ],
    );
    for command in ["lint", "check"] {
        for (name, file, namespace) in [
            ("inner", "src/deep/inner.sw", "Deep.Inner"),
            ("src.deep.inner", "src/deep/inner.sw", "Deep.Inner"),
            ("Deep.Inner.inner", "src/deep/inner.sw", "Deep.Inner"),
            ("util", "src/helpers/util.sw", "Helpers"),
        ] {
            let message = fails(&dir, &[command, name], "E-NAMESPACE-UNKNOWN");
            assert!(
                message.contains(&format!(
                    "`{file}` declares the namespace `{namespace}`: name that instead"
                )),
                "{command} {name}: {message}"
            );
        }
    }
}

#[test]
fn lint_a_project_file_names_its_namespace_and_counts_no_hints() {
    let dir = lint_project("lint_file");
    let output = lint(&dir, &["src/day.sw"]);
    assert_eq!(output.status.code(), Some(1), "{}", err(&output));
    let message = err(&output);
    assert!(message.contains("[E-FILE-MODE]"), "{message}");
    assert!(message.contains("`stitchwort lint Day`"), "{message}");
    assert!(!message.contains("`stitchwort check Day`"), "{message}");
    assert!(!message.contains("0 hints"), "{message}");
}

/// The namespace `lint` names is the file's own, however deep it is
/// (SW-6255).
#[test]
fn lint_a_nested_project_file_names_the_namespace_to_lint() {
    let dir = project(
        "lint_nested_file",
        &[
            ("stitchwort.yaml", ""),
            ("src/helpers.sw", "namespace Helpers\n\ndef x: Nat := 1\n"),
            (
                "src/Deep/Inner.sw",
                "namespace Deep.Inner\n\nimport Helpers (x)\n\ndef y: Nat := x\n",
            ),
        ],
    );
    let output = lint(&dir, &["src/Deep/Inner.sw"]);
    assert_eq!(output.status.code(), Some(1), "{}", err(&output));
    let message = err(&output);
    assert!(
        message.contains("`stitchwort lint Deep.Inner`"),
        "{message}"
    );
}

#[test]
fn lint_leaves_out_the_hints_of_what_the_namespace_uses() {
    let dir = lint_project("lint_deps");
    let output = lint(&dir, &["Day"]);
    assert!(output.status.success(), "{}", err(&output));
    let message = err(&output);
    assert!(!message.contains("L-MEMBERSHIP-LIST"), "{message}");
    assert!(
        message.contains("lints: 0 errors, 0 warnings, 0 hints; 1 more lint in what they use"),
        "{message}"
    );
    let output = lint(&dir, &["Lib"]);
    let message = err(&output);
    assert!(message.contains("L-MEMBERSHIP-LIST"), "{message}");
    assert!(
        message.contains("lints: 0 errors, 0 warnings, 1 hint"),
        "{message}"
    );
    assert!(!message.contains("more lint"), "{message}");
}
