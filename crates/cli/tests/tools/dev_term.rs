//! `stitchwort dev term NAME...`: declarations' elaborated kernel terms,
//! from a std library file, a project, or a file given first.

use std::path::PathBuf;
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh, RunCache};
use crate::temp_folder::TempFolder;

fn run(dir: &std::path::Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .current_dir(dir)
        .env("STITCHWORT_JOBS", "2")
        .args(["dev", "term", FRESH])
        .args(args)
        .fresh_output()
}

fn project() -> TempFolder {
    let dir = TempFolder::new("stitchwort-dev-term");
    std::fs::create_dir_all(dir.join("src")).expect("create src");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").expect("write config");
    std::fs::write(
        dir.join("src/main.sw"),
        "namespace Demo\n\ndef double (n: Nat): Nat := n + n\n\ndef halve (n: Nat): Nat\n    decreasing n\n:=\n  if n < 2 then 0 else 1 + halve (n / 2) [decreasing := arithmetic]\n",
    )
    .expect("write source");
    dir
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn prints_a_library_definitions_type_and_value() {
    let out = run(&std::env::temp_dir(), &["--std", "--type", "List.length"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.starts_with("type: "), "{stdout}");
    assert!(stdout.contains("\nvalue: "), "{stdout}");
}

/// A library name is found without `--std`, with or without its `Std.`: in
/// a project, beside a file, and with neither.
#[test]
fn finds_a_library_name_as_it_is_printed() {
    let project = project();
    let nowhere = std::env::temp_dir();
    let file = project.join("src/main.sw");
    let file = file.to_str().expect("a UTF-8 path");
    let names = ["Bool.orOfNotTrue", "Std.Bool.orOfNotTrue"];
    for (dir, before) in [(&*project, None), (&nowhere, None), (&nowhere, Some(file))] {
        let args: Vec<&str> = before.into_iter().chain(names).collect();
        let out = run(dir, &args);
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert!(out.status.success(), "{args:?}: {stderr}");
        for name in names {
            let heading = format!("== {name}\nvalue: ");
            assert!(stdout.contains(&heading), "{args:?}: {stdout}");
        }
    }
}

/// With no project, an unknown name is what's wrong, not the missing
/// `stitchwort.yaml`; the names the library has still print.
#[test]
fn an_unknown_name_outside_a_project_is_said_to_be_unknown() {
    let out = run(&std::env::temp_dir(), &["Bool.nope", "Bool.orOfNotTrue"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stderr.starts_with("error: the library has no declaration `Bool.nope`\n"),
        "{stderr}"
    );
    assert!(stdout.contains("== Bool.orOfNotTrue\nvalue: "), "{stdout}");
}

/// A term read from the check cache prints as the one just made does, to the
/// node, the project's and the library's (SW-8493).
#[test]
fn a_term_from_the_cache_is_the_one_that_was_made() {
    let project = project();
    let cache = RunCache::new();
    let terms = |flags: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .current_dir(&*project)
            .args(["dev", "term", "--raw", "--type", "--run", "--helpers"])
            .args(flags)
            .args(["Demo.halve", "Demo.halve.%step", "Bool.orOfNotTrue"])
            .fresh_output();
        assert!(out.status.success(), "{}", text(&out.stderr));
        text(&out.stdout)
    };
    let made = terms(&cache.flags());
    let kept = std::fs::read_dir(cache.dir().join("check")).expect("the cache");
    let kept = kept.flatten().map(|e| e.file_name()).collect::<Vec<_>>();
    let demo = kept
        .iter()
        .any(|name| name.to_string_lossy().contains("-ns.Demo-"));
    assert!(demo, "no entry for the namespace: {kept:?}");
    assert_eq!(terms(&cache.flags()), made);
}

#[test]
fn prints_a_project_definition() {
    let out = run(&project(), &["Demo.double"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.starts_with("value: "), "{stdout}");
    assert!(!stdout.contains("type: "), "{stdout}");
}

/// Several names in one call are each printed under a `== NAME` heading.
#[test]
fn prints_several_names_in_one_call() {
    let out = run(&project(), &["Demo.double", "Demo.halve"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.contains("== Demo.double\nvalue: "), "{stdout}");
    assert!(stdout.contains("== Demo.halve\nvalue: "), "{stdout}");
    assert!(stdout.find("== Demo.double").unwrap() < stdout.find("== Demo.halve").unwrap());
}

/// An unknown name among known ones is reported, and the others still print;
/// the command exits 1.
#[test]
fn an_unknown_name_among_known_ones_still_prints_the_rest() {
    let out = run(&project(), &["Demo.nothing", "Demo.double"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert_eq!(out.status.code(), Some(1));
    assert!(stdout.contains("== Demo.double\nvalue: "), "{stdout}");
    assert!(
        stderr.contains("there's no declaration `Demo.nothing`"),
        "{stderr}"
    );
}

/// A file can be given first, and then the declaration in it: the file is
/// checked on its own, as `check FILE` does, so no project is needed.
#[test]
fn prints_a_declaration_from_a_file_with_no_project() {
    let dir = TempFolder::new("stitchwort-dev-term-file");
    std::fs::write(
        dir.join("probe.sw"),
        "namespace Probe\n\ndef double (n: Nat): Nat := n + n\n",
    )
    .expect("write source");
    let out = run(&dir, &["probe.sw", "Probe.double"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert_eq!(stdout, "value: n => n + n\n");
    assert!(!dir.join("stitchwort.yaml").exists());
}

/// A name of the file given first is taken as it is written there, if just one
/// of its declarations ends so; the file's own comes before the library's.
#[test]
fn a_file_s_declaration_is_found_by_its_short_name() {
    let dir = TempFolder::new("stitchwort-dev-term-short");
    std::fs::write(
        dir.join("probe.sw"),
        "def small (n: Nat): Nat := n + 1\n\n\
         def byDecision (n: Nat): Nat := n + 2\n\n\
         def One.twin (n: Nat): Nat := n + 3\n\n\
         def Two.twin (n: Nat): Nat := n + 4\n",
    )
    .expect("write source");
    for (name, value) in [("small", "n + 1"), ("byDecision", "n + 2")] {
        let out = run(&dir, &["probe.sw", name]);
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert!(out.status.success(), "{stderr}");
        assert_eq!(stdout, format!("value: n => {value}\n"));
    }
    let out = run(&dir, &["probe.sw", "small.time"]);
    assert!(out.status.success(), "{}", text(&out.stderr));
    let out = run(&dir, &["probe.sw", "twin", "One.twin"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(
        stderr,
        "error: `twin` is more than one declaration of the file: `Main.One.twin`, `Main.Two.twin`\n"
    );
    assert_eq!(stdout, "== One.twin\nvalue: n => n + 3\n");
}

/// `==` on an operand stuck on a variable puts the operand in place
/// (SW-7027); a closed one, a constant, or one on a `let`'s variable stays
/// bound, so the kernel doesn't compute it (SW-412).
#[test]
fn an_open_equality_operand_is_put_in_place() {
    let dir = TempFolder::new("stitchwort-dev-term-eq");
    std::fs::write(
        dir.join("probe.sw"),
        "namespace Probe\n\n\
         def isOdd (n: Nat): Bool := n % 2 == 1\n\n\
         def total (xs: List Nat): Nat := xs.sum\n\n\
         def closed: Bool := total [1, 2, 3, 4] == 10\n\n\
         def viaLet: Bool :=\n  let x := total [1, 2, 3, 4]\n  x == 10\n\n\
         def part1: Nat := total [1, 2, 3, 4]\n\n\
         def constant: Bool := part1 == 10\n\n\
         def wrapped: Bool := Some part1 == Some 10\n\n\
         def cheapLet (n: Nat): Bool :=\n  let xs := [n, 2]\n  xs.length == 2\n",
    )
    .expect("write source");
    let out = run(
        &dir,
        &[
            "probe.sw",
            "Probe.isOdd",
            "Probe.closed",
            "Probe.viaLet",
            "Probe.constant",
            "Probe.wrapped",
            "Probe.cheapLet",
        ],
    );
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(
        stdout.contains("value: n => ((n % 2).decEq 1).holds\n"),
        "{stdout}"
    );
    assert!(
        stdout.contains("value: (x => (x.decEq 10).holds) (Probe.total [1, 2, 3, 4])\n"),
        "{stdout}"
    );
    assert!(stdout.contains("(x1 => (x1.decEq 10).holds) x"), "{stdout}");
    // A constant, alone or under a constructor, is computed by the kernel;
    // so is a `let`'s value, however cheap.
    assert!(
        stdout.contains("value: (x => (x.decEq 10).holds) Probe.part1\n"),
        "{stdout}"
    );
    assert!(stdout.contains(".holds) (Some Probe.part1)\n"), "{stdout}");
    assert!(
        stdout.contains("(x => (x.decEq 2).holds) xs.length\n"),
        "{stdout}"
    );
}

/// A `let` of a call with a spec is sequenced with `bindAlways`, handing the
/// spec's fact on, only where a later line uses the fact; where none does it
/// is the plain `bind` a call without a spec gives, so the term (and hash)
/// is what it was before specs (SW-6926).
#[test]
fn a_let_with_a_spec_binds_its_fact_only_when_used() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept");
    let out = run(
        &dir,
        &["--core", "let-spec-facts.sw", "Main.unused", "Main.viaDot"],
    );
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(
        stdout.contains(
            "== Main.unused\nvalue: xs => Effect.bind (Option.orFail (List.head xs) (MkText \"empty\")) (first => Done (Nat.add first 1))\n"
        ),
        "{stdout}"
    );
    assert!(
        stdout.contains(
            "== Main.viaDot\nvalue: xs => Effect.bindAlways (Option.orFail (List.head xs) (MkText \"empty\")) (Option.orFailSpec (List.head xs) (MkText \"empty\")) (first x => Done (headOf xs first))\n"
        ),
        "{stdout}"
    );
}

/// A call whose argument performs (`clamp (ask())`) runs the argument first,
/// so the line is `bind (ask()) (x => call x)`; the fact bind goes inside the
/// continuation, around the call, where a later line uses the fact, and
/// where none does the line is the plain `bind` of a bind it was before
/// (SW-6945).
#[test]
fn a_call_with_a_performing_argument_binds_its_fact_inside_the_argument() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept");
    let names = [
        "Main.viaPerformingArgument",
        "Main.viaTwoArguments",
        "Main.unusedPerformingArgument",
    ];
    let out = run(
        &dir,
        &[&["--core", "let-spec-facts.sw"][..], &names].concat(),
    );
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    let value = |name: &str| {
        let start = stdout.find(&format!("== {name}\nvalue: ")).expect(name);
        stdout[start..]
            .lines()
            .nth(1)
            .unwrap_or_default()
            .to_string()
    };
    let one = value("Main.viaPerformingArgument");
    assert!(
        one.starts_with("value: Effect.bind (Call ")
            && one.contains("(x => Effect.bindAlways (Effect.translate ")
            && one.contains("(clampSpec x)")
            && one.ends_with("(x x1 => Done (small x)))"),
        "{one}"
    );
    let two = value("Main.viaTwoArguments");
    assert_eq!(two.matches("Effect.bindAlways").count(), 2, "{two}");
    let unused = value("Main.unusedPerformingArgument");
    assert!(
        unused.starts_with("value: Effect.bind (Effect.bind (Call ")
            && unused.ends_with("(x => Done (Nat.add x 1))")
            && !unused.contains("lways"),
        "{unused}"
    );
}

/// A `{Fail}` call's fact reaches the lines below it wherever the call runs
/// (SW-6947): moved into `{IO, Fail}` (`alwaysTranslate`), into `{Fail | e}`
/// (`bindAlwaysDv` and `alwaysWidenIn`), or in a partial definition
/// (`bindAlwaysD`, of the call `lift` would wrap); where nothing uses it the
/// line is still the plain `bind`.
#[test]
fn a_moved_call_binds_its_fact_with_the_rows_twin() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples/accept");
    let names = [
        "Main.withIo",
        "Main.anyRow",
        "Main.partial",
        "Main.unusedWithIo",
    ];
    let out = run(
        &dir,
        &[&["--core", "let-spec-facts-lifted.sw"][..], &names].concat(),
    );
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    let value = |name: &str| {
        let start = stdout.find(&format!("== {name}\nvalue: ")).expect(name);
        stdout[start..]
            .lines()
            .nth(1)
            .unwrap_or_default()
            .to_string()
    };
    let with_io = value("Main.withIo");
    assert!(
        with_io.starts_with("value: xs => Effect.bindAlways (Effect.translate ")
            && with_io.contains("(Effect.alwaysTranslate (x => List.head xs = Some x) "),
        "{with_io}"
    );
    let any_row = value("Main.anyRow");
    assert!(
        any_row.starts_with("value: [e: _] [div: _] xs => Effect.bindAlwaysDv div ")
            && any_row.contains("(Effect.alwaysWidenIn "),
        "{any_row}"
    );
    assert_eq!(
        value("Main.partial"),
        "value: xs => Effect.bindAlwaysD (Option.orFail (List.head xs) (MkText \"empty\")) (Option.orFailSpec (List.head xs) (MkText \"empty\")) (first x => Effect.now (headOf xs first))"
    );
    let unused = value("Main.unusedWithIo");
    assert!(
        unused.starts_with("value: xs => Effect.bind (Effect.translate ")
            && !unused.contains("lways"),
        "{unused}"
    );
}

/// `--raw` prints the kernel's own tree, Rust's Debug form, so node names
/// the readable form hides (`Lam(`, `App(`) are there: for explaining a hash
/// move.
#[test]
fn raw_prints_every_node_of_a_term() {
    let out = run(&project(), &["Demo.double"]);
    let plain = text(&out.stdout);
    assert!(out.status.success(), "{}", text(&out.stderr));
    assert_eq!(plain, "value: n => n + n\n");
    assert!(
        !plain.contains("Lam(") && !plain.contains("App("),
        "{plain}"
    );
    let out = run(&project(), &["--raw", "Demo.double"]);
    let raw = text(&out.stdout);
    assert!(out.status.success(), "{}", text(&out.stderr));
    assert!(raw.starts_with("value: Lam(\n"), "{raw}");
    for node in ["App(", "Def(", "Var(", "NotProof"] {
        assert!(raw.contains(node), "no `{node}` in {raw}");
    }
}

/// A value made a computation is printed as the value, without the `doneIn`
/// wrapper the compiler put around it, unless `--raw` shows the node
/// (SW-6878: a hash move its wrapper caused had no visible cause).
#[test]
fn raw_shows_the_wrapper_the_readable_form_hides() {
    let dir = TempFolder::new("stitchwort-dev-term-raw");
    std::fs::write(
        dir.join("probe.sw"),
        "namespace Probe\n\nimport Std (Effect)\n\ndef pure (n: Nat) [e: Effect.Effects]: {e} Nat := n\n",
    )
    .expect("write source");
    let out = run(&dir, &["probe.sw", "Probe.pure"]);
    let plain = text(&out.stdout);
    assert!(out.status.success(), "{}", text(&out.stderr));
    assert_eq!(plain, "value: n [e: _] => n\n");
    let out = run(&dir, &["--raw", "probe.sw", "Probe.pure"]);
    let raw = text(&out.stdout);
    assert!(out.status.success(), "{}", text(&out.stderr));
    assert!(raw.contains("Def(") && raw.contains("App("), "{raw}");
}

/// `--core` tells apart terms whose ordinary form is the same: a computation
/// that is run from a plain value that is bound, and a value made a
/// computation from the value. It names the lifted match and the handler's
/// fold, which the ordinary form writes as `match` and `handle` (SW-8116).
#[test]
fn core_writes_out_what_the_readable_form_folds() {
    let dir = TempFolder::new("stitchwort-dev-term-core");
    std::fs::write(
        dir.join("probe.sw"),
        "namespace Probe\n\n\
         import Std (Fail, Nat, Option, Text)\n\n\
         def ran (f: Nat → {Fail} Nat) (n: Nat): {Fail} Nat :=\n  let x := f n\n  0\n\n\
         def bound (f: Nat → Nat) (n: Nat): Nat :=\n  let x := f n\n  0\n\n\
         def matched (o: Option Nat): Nat :=\n  1 + (match o with\n    | Some n => n\n    | None => 0)\n\n\
         def handled (f: Nat → {Fail} Nat): Result Nat Text :=\n  handle f 2 with\n    | return x => Ok x\n    | Fail.stop msg, k => Err msg\n",
    )
    .expect("write source");
    let names = ["Probe.ran", "Probe.bound", "Probe.matched", "Probe.handled"];
    let values = |options: &[&str]| -> Vec<String> {
        let out = run(&dir, &[options, &["probe.sw"], &names].concat());
        assert!(out.status.success(), "{}", text(&out.stderr));
        text(&out.stdout)
            .lines()
            .filter_map(|line| line.strip_prefix("value: "))
            .map(str::to_string)
            .collect()
    };
    let plain = values(&[]);
    assert_eq!(plain[0], "f n => let x := f n; 0");
    assert_eq!(plain[0], plain[1]);
    let core = values(&["--core"]);
    assert_eq!(core.len(), names.len(), "one line each: {core:?}");
    assert_eq!(core[0], "f n => Effect.bind (f n) (x => Done 0)");
    assert_eq!(core[1], "f n => let x := f n; 0");
    assert!(core[2].contains("Probe.matched.%match1 o"), "{}", core[2]);
    assert!(
        core[3].contains("foldComp") && !core[3].contains("handle "),
        "{}",
        core[3]
    );
    // With `--full`, what `--core` leaves out: the types.
    let full = values(&["--core", "--full"]);
    assert_eq!(full[1], "f n => let x: Nat := f n; 0");
}

/// `--helpers` lists the helpers the elaborator lifted out of a declaration,
/// each with its hash.
#[test]
fn helpers_lists_lifted_helpers_with_hashes() {
    let dir = TempFolder::new("stitchwort-dev-term-helpers");
    std::fs::write(
        dir.join("probe.sw"),
        "namespace Probe\n\nimport Std (Bool, Nat)\n\ndef sum (a b: Bool): Nat :=\n  (match a with\n    | True => 1\n    | False => 0) + (match b with\n    | True => 2\n    | False => 3)\n",
    )
    .expect("write source");
    let out = run(&dir, &["--helpers", "probe.sw", "Probe.sum"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    for helper in ["Probe.sum.%match1", "Probe.sum.%match2"] {
        let prefix = format!("helper: {helper} ");
        let line = stdout
            .lines()
            .find(|l| l.starts_with(&prefix))
            .unwrap_or_else(|| panic!("no `{helper}` in {stdout}"));
        let hash = line.rsplit(' ').next().unwrap();
        assert_eq!(hash.len(), 64, "{line}");
        assert!(hash.chars().all(|c| c.is_ascii_hexdigit()), "{line}");
    }
}

/// A later helper whose body lifts to the same hash as an earlier one is
/// marked, which is what the flag is for spotting. Here the two are real:
/// each `rem a c` gets its own proof of `c ≠ 0` from the outer condition,
/// and both are called from `nested`'s term (SW-6907).
#[test]
fn helpers_marks_a_helper_that_repeats_an_earlier_one() {
    let dir = TempFolder::new("stitchwort-dev-term-same");
    std::fs::write(
        dir.join("probe.sw"),
        "namespace Probe\n\nimport Std (Nat)\n\ndef rem (a b: Nat) [auto ok: b ≠ 0]: Nat := a % b\n\ndef nested (a b c d: Nat): Nat :=\n  if b ≠ 0 ∧ c ≠ 0 then if d ≠ 0 ∧ a > b then rem (rem a b) d + rem a c else rem a c else 0\n",
    )
    .expect("write source");
    let out = run(&dir, &["--helpers", "probe.sw", "Probe.nested"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    let later = stdout
        .lines()
        .find(|l| l.starts_with("helper: Probe.nested.%proof4 "))
        .unwrap_or_else(|| panic!("no `Probe.nested.%proof4` in {stdout}"));
    assert!(
        later.ends_with(" (same as Probe.nested.%proof3)"),
        "{later}"
    );
}

#[test]
fn prints_a_derived_time_declaration() {
    let out = run(&project(), &["--type", "Demo.double.time"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.contains("value: "), "{stdout}");
}

#[test]
fn prints_a_derived_step_declaration() {
    let out = run(&project(), &["Demo.halve.%step"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.contains("value: n rec => "), "{stdout}");
}

/// `--run` prints the run body: `counted`'s calls `lookup` through its
/// run twin (SW-6607), passing the `let`, which `double` has none of.
#[test]
fn prints_a_run_body() {
    let dir = TempFolder::new("stitchwort-dev-term-run");
    std::fs::create_dir_all(dir.join("src")).expect("create src");
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").expect("write config");
    std::fs::write(
        dir.join("src/main.sw"),
        "namespace Demo\n\nimport Std (List, Nat)\n\ndef double (n: Nat): Nat := n + n\n\ndef counted (n: Nat): Nat :=\n  let table := (0 ..< n).map (i => i * i)\n  def lookup (i: Nat): Nat := table.getOr i 0\n  lookup 1 + lookup 2\n",
    )
    .expect("write source");
    let out = run(&dir, &["--run", "Demo.counted"]);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert!(out.status.success(), "{stderr}");
    assert!(stdout.starts_with("value: "), "{stdout}");
    assert!(
        stdout.contains("\nrun: ") && stdout.contains("Demo.counted.lookup%run n table 1"),
        "{stdout}"
    );
    let out = run(&dir, &["--run", "Demo.double"]);
    let stdout = text(&out.stdout);
    assert!(stdout.ends_with("\nrun: (the value)\n"), "{stdout}");
}

#[test]
fn an_unknown_name_fails() {
    let out = run(&project(), &["Demo.nothing"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out.stderr).contains("there's no declaration `Demo.nothing`"));
    assert!(!text(&out.stderr).contains("did you mean"));
    let out = run(&std::env::temp_dir(), &["--std", "List.nothing"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(text(&out.stderr).contains("there's no declaration `List.nothing`"));
}
