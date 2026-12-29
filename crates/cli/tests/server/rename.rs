//! `stitchwort rename` end to end (SW-2630, docs/proposals/refactoring.md):
//! the exit status, the files written and the JSON.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use crate::library::{FRESH, Fresh as _};

const SHOP: &str = "\
namespace Shop

def limit: Nat := 100

def cap (n: Nat): Nat := n + limit

def step (count: Nat): Nat :=
  let next := count + 1
  next * 2

def size (xs: List Nat): Nat := xs.length
";

const REPORT: &str = "\
namespace Shop.Report

import Shop (cap, step)

def report: Nat := cap (step 3)

test \"report\" := report == 108
";

/// Named arguments, a punned field and a doc link.
const EXTRA: &str = "\
namespace Shop.Extra

import Shop (step)

type Item = { name: Text, price: Nat }

def label (name: Text) (price: Nat): Item := { name, price }

def span (start: Nat) (stop: Nat := start + 1): Nat := stop

def gap: Nat := span 1 (stop := 5)

--| Like [`step`], but for lists.
def steps: Nat := step 1
";

/// A definition into `Prop` and functions, to rename into the other case.
const CASES: &str = "\
namespace Shop.Cases

def positive (n: Nat): Prop := n > 0

def both (n: Nat): Prop := positive n ∧ n < 10

def double (n: Nat): Nat := n * 2

def quad (n: Nat): Nat := double (double n)
";

/// Data types, a record, a `new` type and an ability (SW-5349).
const SHAPES: &str = "\
namespace Shop.Shapes

type Shape =
  | Circle (radius: Nat)
  | Square (side: Nat)

type Pt = { x: Nat, y: Nat }

type GuardId = new Nat

def Pt.sum (p: Pt): Nat := p.x + p.y

def area: Shape -> Nat
  | Circle r => 3 * r * r
  | Square s => s * s

def first: GuardId := GuardId 10

ability Ask where
  ask: () -> {Ask} Nat

def twice(): {Ask} Nat := ask() + ask()
";

const DRAWING: &str = "\
namespace Shop.Drawing

import Shop.Shapes (Shape, Circle, Pt, Ask, area, twice)

def unit: Nat := area (Circle 1)

def mk (x: Nat): Pt := { x, y = 2 }

def total (p: Pt): Nat := Pt.sum p

def run: Nat := handle twice() with
  | ask (), k => k 3
  | return n => n
";

/// Two namespaces that load `List.countRangeEq`'s library file:
/// `Shop.Count`, which uses `Shop` and comes first, and `Shop.Using`, which
/// uses `Shop.Aux`.
const LIBRARY: [(&str, &str); 3] = [
    (
        "aux.sw",
        "namespace Shop.Aux\n\ndef tick (n: Nat): Nat := n + 1\n",
    ),
    (
        "count.sw",
        "namespace Shop.Count\n\nimport Shop (limit)\nimport Std (Bool, List, Nat)\n\n\
         def more: Nat := limit + 1\n\n\
         theorem counted ∀ (n k: Nat): List.count (List.range 0 n) (== k) = Bool.toNat (k < n) :=\n  \
         List.countRangeEq n k\n",
    ),
    (
        "using.sw",
        "namespace Shop.Using\n\nimport Shop.Aux (tick)\nimport Std (Bool, List, Nat)\n\n\
         def two: Nat := tick 1\n\n\
         theorem counted ∀ (n k: Nat): List.count (List.range 0 n) (== k) = Bool.toNat (k < n) :=\n  \
         List.countRangeEq n k\n",
    ),
];

fn project(test: &str) -> PathBuf {
    let base =
        std::env::temp_dir().join(format!("stitchwort-rename-{}-{test}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    std::fs::write(dir.join("src/shop.sw"), SHOP).unwrap();
    std::fs::write(dir.join("src/report.sw"), REPORT).unwrap();
    if test.starts_with("cases") {
        std::fs::write(dir.join("src/cases.sw"), CASES).unwrap();
    }
    if test.starts_with("broken") {
        std::fs::write(
            dir.join("src/broken.sw"),
            "namespace Shop.Broken\n\nimport Shop (step)\n\ndef x: Nat := )\n",
        )
        .unwrap();
    }
    if test.starts_with("elsewhere") {
        std::fs::write(
            dir.join("src/other.sw"),
            "namespace Other\n\ndef x: Nat := )\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("src/wrong.sw"),
            "namespace Other.Wrong\n\ndef y: Nat := True\n",
        )
        .unwrap();
    }
    if test.starts_with("library") {
        for (file, text) in LIBRARY {
            std::fs::write(dir.join("src").join(file), text).unwrap();
        }
    }
    if test.starts_with("types") {
        std::fs::write(dir.join("src/shapes.sw"), SHAPES).unwrap();
        std::fs::write(dir.join("src/drawing.sw"), DRAWING).unwrap();
    }
    if test.starts_with("extra") {
        std::fs::write(dir.join("src/extra.sw"), EXTRA).unwrap();
    }
    dir
}

fn rename(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("rename")
        .args(args)
        .arg(FRESH)
        .current_dir(dir)
        .fresh_output()
}

fn out(output: &Output) -> &str {
    std::str::from_utf8(&output.stdout).unwrap()
}

fn read(dir: &Path, file: &str) -> String {
    std::fs::read_to_string(dir.join(file)).unwrap()
}

#[test]
fn a_function_used_in_two_files_is_renamed() {
    let dir = project("clean");
    let output = rename(&dir, &["Shop.step", "advance"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert!(
        out(&output).contains("renamed `step` to `advance`: 3 places in 2 files"),
        "{}",
        out(&output)
    );
    assert!(read(&dir, "src/shop.sw").contains("def advance (count: Nat)"));
    let report = read(&dir, "src/report.sw");
    assert!(report.contains("import Shop (cap, advance)"), "{report}");
    assert!(report.contains("cap (advance 3)"), "{report}");
}

/// `n` in `cap`, renamed to the global `limit`, would turn `n + limit` into
/// `limit + limit`.
const CAPTURE: &str = "src/shop.sw:5:10";

#[test]
fn a_rename_that_captures_a_global_is_refused_with_the_declaration() {
    let dir = project("capture");
    let output = rename(&dir, &[CAPTURE, "limit"]);
    assert_eq!(output.status.code(), Some(1), "{}", out(&output));
    assert!(
        out(&output).contains("would change what `cap` means"),
        "{}",
        out(&output)
    );
    assert!(out(&output).contains("nothing was written"));
    assert_eq!(read(&dir, "src/shop.sw"), SHOP);
}

#[test]
fn anyway_applies_it_and_reports_what_is_left() {
    let dir = project("anyway");
    let output = rename(&dir, &[CAPTURE, "limit", "--anyway"]);
    assert_eq!(output.status.code(), Some(3), "{}", out(&output));
    assert!(out(&output).contains("would change what `cap` means"));
    assert!(read(&dir, "src/shop.sw").contains("def cap (limit: Nat): Nat := limit + limit"));
}

#[test]
fn a_standard_library_name_is_refused_even_with_anyway() {
    let dir = project("std");
    let output = rename(&dir, &["Std.List.length", "count", "--anyway"]);
    assert_eq!(output.status.code(), Some(2));
    let err = String::from_utf8_lossy(&output.stderr);
    assert!(err.contains("standard library"), "{err}");
    assert_eq!(read(&dir, "src/shop.sw"), SHOP);
}

#[test]
fn a_type_or_a_bad_name_is_refused() {
    let dir = project("bad");
    let output = rename(&dir, &["Shop.step", "def"]);
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("keyword"));
}

/// What `@[json]` generated for a type is the type's, in the JSON as in the
/// text, and each problem has its own message (SW-8094).
#[test]
fn json_names_a_marked_type_and_not_what_its_mark_generated() {
    let dir = project("json-mark");
    std::fs::write(
        dir.join("src/parcel.sw"),
        "\
namespace Shop.Parcels

import Std (Json)

@[json]
type Parcel = { postcode: Text, weight: Text }

def sample: Text := Json.encodeText ({ postcode = \"EH1\", weight = \"2\" }: Parcel)

def twice: Text := sample ++ sample
",
    )
    .unwrap();
    let output = rename(&dir, &["Shop.Parcels.Parcel.postcode", "code", "--json"]);
    assert_eq!(output.status.code(), Some(1), "{}", out(&output));
    let json: serde_json::Value = serde_json::from_str(out(&output)).unwrap();
    assert!(!out(&output).contains('%'), "{}", out(&output));
    let problems: Vec<(&str, Option<&str>)> = (json["problems"].as_array().unwrap().iter())
        .map(|p| (p["declaration"].as_str().unwrap(), p["uses"].as_str()))
        .collect();
    assert_eq!(
        problems,
        [
            ("Parcel", None),
            ("sample", Some("Parcel")),
            ("twice", Some("sample"))
        ]
    );
    for problem in json["problems"].as_array().unwrap() {
        let message = problem["message"].as_str().unwrap();
        let name = problem["declaration"].as_str().unwrap();
        assert!(message.contains(&format!("`{name}`")), "{problem}");
    }
}

#[test]
fn json_lists_the_edits_and_the_problems() {
    let dir = project("json");
    let output = rename(&dir, &[CAPTURE, "limit", "--json"]);
    assert_eq!(output.status.code(), Some(1));
    let json: serde_json::Value = serde_json::from_str(out(&output)).unwrap();
    assert_eq!(json["status"], "not-applied");
    assert_eq!(json["applied"], false);
    assert_eq!(json["edits"].as_array().unwrap().len(), 2);
    assert_eq!(json["edits"][0]["file"], "src/shop.sw");
    assert_eq!(json["edits"][0]["line"], 5);
    let problem = &json["problems"][0];
    assert_eq!(problem["kind"], "changed-meaning");
    assert_eq!(problem["declaration"], "cap");
    assert_eq!(problem["file"], "src/shop.sw");
    assert_eq!(problem["line"], 5);
    assert_eq!(json["refusals"].as_array().unwrap().len(), 0);

    let output = rename(&dir, &["Std.List.length", "count", "--json"]);
    assert_eq!(output.status.code(), Some(2));
    let json: serde_json::Value = serde_json::from_str(out(&output)).unwrap();
    assert_eq!(json["status"], "refused");
    assert!(
        json["refusals"][0]["message"]
            .as_str()
            .unwrap()
            .contains("standard library")
    );
}

#[test]
fn dry_run_writes_nothing() {
    let dir = project("dry");
    let output = rename(&dir, &["Shop.step", "advance", "--dry-run"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert!(out(&output).contains("would rename `step` to `advance`"));
    assert!(
        out(&output).contains("src/report.sw:3:19"),
        "{}",
        out(&output)
    );
    assert_eq!(read(&dir, "src/shop.sw"), SHOP);
    assert_eq!(read(&dir, "src/report.sw"), REPORT);
}

#[test]
fn a_named_argument_follows_the_parameter() {
    let dir = project("extra-named");
    // `stop`, the second parameter of `span`.
    let output = rename(&dir, &["src/extra.sw:9:25", "end"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let extra = read(&dir, "src/extra.sw");
    assert!(
        extra.contains("(end: Nat := start + 1): Nat := end"),
        "{extra}"
    );
    assert!(extra.contains("span 1 (end := 5)"), "{extra}");
}

#[test]
fn a_doc_link_follows_the_rename() {
    let dir = project("extra-doc");
    let output = rename(&dir, &["Shop.step", "advance"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let extra = read(&dir, "src/extra.sw");
    assert!(extra.contains("[`advance`]"), "{extra}");
    assert!(extra.contains("def steps: Nat := advance 1"), "{extra}");
}

#[test]
fn a_punned_field_is_written_out() {
    let dir = project("extra-pun");
    // The parameter `name` of `label`.
    let output = rename(&dir, &["src/extra.sw:7:12", "title"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let extra = read(&dir, "src/extra.sw");
    assert!(
        extra.contains("(title: Text) (price: Nat): Item := { name = title, price }"),
        "{extra}"
    );
}

/// A field's pun, `{ name, price }`, is written out with the field renamed.
#[test]
fn a_field_is_renamed_and_its_pun_written_out() {
    let dir = project("extra-field");
    let output = rename(&dir, &["Shop.Extra.Item.name", "title"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let extra = read(&dir, "src/extra.sw");
    assert!(
        extra.contains("type Item = { title: Text, price: Nat }"),
        "{extra}"
    );
    assert!(extra.contains("{ title = name, price }"), "{extra}");
}

/// A data type, a constructor, a field, an ability's operation and a `new`
/// type: each renamed with every hash kept, through the names put back
/// while hashing (SW-5349).
#[test]
fn types_constructors_fields_and_operations_are_renamed_keeping_every_hash() {
    /// The target, the new name, and texts each file must then contain.
    type Case<'a> = (&'a str, &'a str, &'a [(&'a str, &'a str)]);
    let cases: [Case; 5] = [
        (
            "Shop.Shapes.Shape",
            "Form",
            &[
                ("src/shapes.sw", "def area: Form -> Nat"),
                ("src/drawing.sw", "import Shop.Shapes (Form, Circle"),
            ],
        ),
        (
            "Shop.Shapes.Shape.Circle",
            "Disc",
            &[
                ("src/shapes.sw", "  | Disc r => 3 * r * r"),
                ("src/drawing.sw", "def unit: Nat := area (Disc 1)"),
            ],
        ),
        (
            "Shop.Shapes.Pt.x",
            "across",
            &[
                ("src/shapes.sw", "p.across + p.y"),
                ("src/drawing.sw", "{ across = x, y = 2 }"),
            ],
        ),
        (
            "Shop.Shapes.Ask.ask",
            "query",
            &[
                ("src/shapes.sw", "query() + query()"),
                ("src/drawing.sw", "  | query (), k => k 3"),
            ],
        ),
        (
            "Shop.Shapes.GuardId",
            "Guard",
            &[("src/shapes.sw", "def first: Guard := Guard 10")],
        ),
    ];
    for (i, (target, new, wanted)) in cases.iter().enumerate() {
        let dir = project(&format!("types-{i}"));
        let output = rename(&dir, &[target, new]);
        assert_eq!(output.status.code(), Some(0), "{target}: {}", out(&output));
        for (file, text) in *wanted {
            let now = read(&dir, file);
            assert!(now.contains(text), "{target}: {now}");
        }
    }
}

#[test]
fn a_constructor_rename_says_what_show_prints() {
    let dir = project("types-show");
    let output = rename(&dir, &["Shop.Shapes.Shape.Circle", "Disc", "--json"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let json: serde_json::Value = serde_json::from_str(out(&output)).unwrap();
    assert_eq!(
        json["notes"],
        serde_json::json!(["a derived `Show` prints `Disc` where it printed `Circle`"])
    );
}

/// A constructor given the name of another is refused, and written with
/// `--anyway`.
#[test]
fn a_constructor_clash_is_refused_unless_anyway() {
    let dir = project("types-clash");
    let output = rename(&dir, &["Shop.Shapes.Shape.Circle", "Square"]);
    assert_eq!(output.status.code(), Some(1), "{}", out(&output));
    assert!(
        out(&output).contains("`Square` is already defined"),
        "{}",
        out(&output)
    );
    assert!(read(&dir, "src/shapes.sw").contains("| Circle (radius: Nat)"));
    let output = rename(&dir, &["Shop.Shapes.Shape.Circle", "Square", "--anyway"]);
    assert_eq!(output.status.code(), Some(3), "{}", out(&output));
    assert!(read(&dir, "src/shapes.sw").contains("| Square (radius: Nat)"));
}

/// The parser wants a field's name in lower case and a constructor's or a
/// type's in upper case: the other case is refused, and written anyway.
#[test]
fn a_name_in_the_wrong_case_for_its_kind_is_refused_unless_anyway() {
    for (target, new, rule) in [
        (
            "Shop.Shapes.Pt.x",
            "Across",
            "a field's name starts with a lowercase one",
        ),
        (
            "Shop.Shapes.Shape.Circle",
            "disc",
            "a constructor's name starts with an uppercase one",
        ),
        (
            "Shop.Shapes.Ask",
            "ask",
            "an ability's name starts with an uppercase one",
        ),
    ] {
        let dir = project("types-case");
        let output = rename(&dir, &[target, new]);
        assert_eq!(output.status.code(), Some(2), "{}", out(&output));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(rule), "{stderr}");
        assert!(stderr.contains("add `--anyway`"), "{stderr}");
        let output = rename(&dir, &[target, new, "--anyway"]);
        assert_eq!(output.status.code(), Some(3), "{}", out(&output));
    }
}

/// `src/Shop/Tools.sw`, named after its namespace `Shop.Tools`.
const TOOLS: &str = "\
namespace Shop.Tools

import Shop (cap)

def tool: Nat := cap 1
";

/// A namespace is renamed in its `namespace` line, the `import` lines and
/// qualified names, and a file named after it moves with it; renamed back,
/// every file is as it was.
#[test]
fn a_namespace_rename_moves_the_file_named_after_it_and_back() {
    let dir = project("namespace");
    std::fs::create_dir_all(dir.join("src/Shop")).unwrap();
    std::fs::write(dir.join("src/Shop/Tools.sw"), TOOLS).unwrap();
    std::fs::write(
        dir.join("src/user.sw"),
        "namespace Shop.User

import Shop.Tools (tool)

def twice: Nat := tool + Shop.Tools.tool
",
    )
    .unwrap();
    let output = rename(&dir, &["Shop.Tools", "Kit"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert!(
        out(&output).contains("moved src/Shop/Tools.sw to src/Shop/Kit.sw"),
        "{}",
        out(&output)
    );
    assert!(read(&dir, "src/Shop/Kit.sw").starts_with("namespace Shop.Kit\n"));
    let user = read(&dir, "src/user.sw");
    assert!(user.contains("import Shop.Kit (tool)"), "{user}");
    assert!(user.contains("tool + Shop.Kit.tool"), "{user}");
    let output = rename(&dir, &["Shop.Kit", "Tools"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert_eq!(read(&dir, "src/Shop/Tools.sw"), TOOLS);
    assert!(!dir.join("src/Shop/Kit.sw").exists());
    assert!(read(&dir, "src/user.sw").contains("Shop.Tools.tool"));
}

/// Copies folder `from` into `to`.
fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// Every file of a folder, by its path within it.
fn files_of(dir: &Path) -> std::collections::BTreeMap<PathBuf, String> {
    let mut out = std::collections::BTreeMap::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            if path.file_name().is_some_and(|n| n == ".stitchwort") {
                continue;
            }
            for (p, text) in files_of(&path) {
                out.insert(path.strip_prefix(dir).unwrap().join(p), text);
            }
        } else {
            let name = path.strip_prefix(dir).unwrap().to_path_buf();
            out.insert(name, std::fs::read_to_string(&path).unwrap());
        }
    }
    out
}

/// An example project renamed and renamed back is as it was, byte for
/// byte: an interface (whose instance parameter a call names,
/// `[area := linear]`), a constructor and a namespace.
#[test]
fn an_example_project_renamed_and_back_is_unchanged() {
    let example = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/projects/accept/instance-owners");
    let base = std::env::temp_dir().join(format!(
        "stitchwort-rename-{}-round-trip",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&base);
    let dir = base.join("proj");
    copy_dir(&example, &dir);
    let before = files_of(&dir);
    for (there, new, back, old) in [
        ("Geometry.Area", "Region", "Geometry.Region", "Area"),
        ("Shapes.Shape.Rect", "Box", "Shapes.Shape.Box", "Rect"),
        ("Geometry", "Geo", "Geo", "Geometry"),
    ] {
        let output = rename(&dir, &[there, new]);
        assert_eq!(output.status.code(), Some(0), "{there}: {}", out(&output));
        assert_ne!(files_of(&dir), before, "{there}");
        let output = rename(&dir, &[back, old]);
        assert_eq!(output.status.code(), Some(0), "{back}: {}", out(&output));
        assert_eq!(files_of(&dir), before, "{there} and back");
    }
}

/// With the project's check cache, `rename` fills it with several workers
/// before checking, as `check` does (SW-5302): what it says and does is
/// the same with one job as with four, for a clean rename and for one whose
/// new name clashes in a namespace that uses it.
#[test]
fn a_rename_says_the_same_with_one_job_or_four() {
    let run = |args: &[&str], jobs: &str| {
        let dir = project(&format!("extra-jobs-{jobs}-{}", args[1]));
        // Enough namespaces using `Shop` for the workers to start (six).
        for k in 0..6 {
            let text = format!(
                "namespace Shop.Use{k}\n\nimport Shop (step)\n\ndef use{k}: Nat := step {k}\n"
            );
            std::fs::write(dir.join(format!("src/use{k}.sw")), text).unwrap();
        }
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .arg("rename")
            .args(args)
            .args(["--json", "--dry-run"])
            .env("STITCHWORT_JOBS", jobs)
            .current_dir(&dir)
            .fresh_output();
        (output.status.code(), out(&output).to_string())
    };
    for args in [["Shop.step", "advance"], ["Shop.step", "report"]] {
        let one = run(&args, "1");
        let four = run(&args, "4");
        assert_eq!(one, four);
        let clean = args[1] == "advance";
        assert_eq!(one.0, Some(if clean { 0 } else { 1 }), "{}", one.1);
    }
}

#[test]
fn a_definition_into_prop_takes_an_uppercase_name() {
    let dir = project("cases-prop");
    let output = rename(&dir, &["Shop.Cases.positive", "Positive"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let cases = read(&dir, "src/cases.sw");
    assert!(cases.contains("def Positive (n: Nat): Prop"), "{cases}");
    assert!(
        cases.contains("∧ n < 10") && cases.contains("Positive n ∧"),
        "{cases}"
    );
}

#[test]
fn a_function_takes_an_uppercase_name_and_back() {
    let dir = project("cases-function");
    let output = rename(&dir, &["Shop.Cases.double", "Double"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert!(read(&dir, "src/cases.sw").contains("Double (Double n)"));
    let output = rename(&dir, &["Shop.Cases.Double", "double"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    assert_eq!(read(&dir, "src/cases.sw"), CASES);
}

/// `n` in `double`.
const LOCAL: &str = "src/cases.sw:7:13";

#[test]
fn a_local_named_like_a_constructor_is_refused_unless_anyway() {
    let dir = project("cases-local");
    let output = rename(&dir, &[LOCAL, "Count"]);
    assert_eq!(output.status.code(), Some(2), "{}", out(&output));
    let err = String::from_utf8_lossy(&output.stderr);
    assert!(
        err.contains("constructor") && err.contains("--anyway"),
        "{err}"
    );
    assert_eq!(read(&dir, "src/cases.sw"), CASES);

    let output = rename(&dir, &[LOCAL, "Count", "--anyway"]);
    assert_eq!(output.status.code(), Some(3), "{}", out(&output));
    assert!(out(&output).contains("uppercase"), "{}", out(&output));
    assert!(read(&dir, "src/cases.sw").contains("def double (Count: Nat): Nat := Count * 2"));
}

#[test]
fn anyway_renames_in_a_project_that_does_not_parse() {
    let dir = project("broken");
    let output = rename(&dir, &["Shop.step", "advance"]);
    assert_eq!(output.status.code(), Some(2), "{}", out(&output));
    assert_eq!(read(&dir, "src/shop.sw"), SHOP);

    let output = rename(&dir, &["Shop.step", "advance", "--anyway"]);
    assert_eq!(output.status.code(), Some(3), "{}", out(&output));
    assert!(out(&output).contains("doesn't parse"), "{}", out(&output));
    assert!(read(&dir, "src/shop.sw").contains("def advance (count: Nat)"));
}

#[test]
fn a_name_that_is_not_one_identifier_is_refused_even_with_anyway() {
    let dir = project("cases-bad");
    for bad in ["two words", "a.b", "def", "(x)"] {
        let output = rename(&dir, &["Shop.Cases.double", bad, "--anyway"]);
        assert_eq!(output.status.code(), Some(2), "{bad}");
        assert_eq!(read(&dir, "src/cases.sw"), CASES);
    }
}

/// SW-5417: a namespace that can't reach the renamed declaration is not
/// checked, so it doesn't parse, or has an error, without refusing it.
#[test]
fn a_failure_in_a_namespace_the_rename_cannot_reach_does_not_stop_it() {
    let dir = project("elsewhere");
    let output = rename(&dir, &["Shop.step", "advance"]);
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}{}",
        out(&output),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(read(&dir, "src/shop.sw").contains("def advance (count: Nat)"));
}

/// SW-5417: a library file loads with the first namespace checked that
/// needs it, `Shop.Count` here. Checking the rename, `Shop.Aux` and
/// `Shop.Using`, which it changes, go first, so `Shop.Using` loads it. The
/// library's declarations are not the namespace's, and the rename keeps
/// their meaning: it is not refused over them.
#[test]
fn library_declarations_loaded_elsewhere_do_not_stop_a_rename() {
    let dir = project("library");
    let output = rename(&dir, &["Shop.Aux.tick", "tock"]);
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}{}",
        out(&output),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(read(&dir, "src/using.sw").contains("def two: Nat := tock 1"));
}

const MARKED: &str = "namespace Depot

import Std (Json)

@[json]
type Parcel = { tracking: Text, owner: Text }

def mine (p: Parcel): Bool := p.owner == \"me\"

test \"round trip\" := Json.decodeText (Json.encodeText ({ tracking = \"a\", owner = \"b\" }: Parcel)) = Ok ({ tracking = \"a\", owner = \"b\" }: Parcel)
";

/// The field's name is its JSON key, so the rename would change what the
/// program writes and reads. The refusal says that, in the user's words,
/// with the attribute that keeps the key, and names nothing `@[json]`
/// generated (SW-7881).
#[test]
fn a_marked_types_field_is_refused_as_a_change_of_its_json_key() {
    let dir = project("marked-key");
    std::fs::write(dir.join("src/depot.sw"), MARKED).unwrap();
    let output = rename(&dir, &["Depot.Parcel.owner", "holder"]);
    let text = out(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(
        text.contains(
            "renaming `owner` to `holder` would change what `@[json]` writes and reads for \
             `Parcel` (src/depot.sw, line 6): the key `owner` would become `holder`; to keep \
             it, write `@[json.name \"owner\"]` before the field first"
        ),
        "{text}"
    );
    assert!(
        text.contains("because it uses what `@[json]` writes and reads for `Parcel`"),
        "{text}"
    );
    assert!(!text.contains('%'), "{text}");
    assert_eq!(read(&dir, "src/depot.sw"), MARKED);
}

/// The key is in the style the type names, before and after.
#[test]
fn a_styled_types_field_is_refused_as_a_change_of_the_key_it_is_written_as() {
    let dir = project("marked-style");
    let styled = MARKED
        .replace("@[json]", "@[json, json.names \"snake_case\"]")
        .replace("owner", "sentBy");
    std::fs::write(dir.join("src/depot.sw"), styled).unwrap();
    let output = rename(&dir, &["Depot.Parcel.sentBy", "paidBy"]);
    let text = out(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(
        text.contains(
            "the key `sent_by` would become `paid_by`; to keep it, write \
             `@[json.name \"sent_by\"]` before the field first"
        ),
        "{text}"
    );
}

/// The value an attribute names is a use of it like any other.
#[test]
fn a_codec_that_a_field_names_is_renamed_there() {
    let dir = project("marked-codec");
    let named = MARKED.replace("owner: Text", "@[json.as shouted] owner: Text")
        + "\ndef shouted: Std.Json.Codec Text := Std.Json.Codec.via Text.toAsciiUpper Ok\n";
    std::fs::write(dir.join("src/depot.sw"), &named).unwrap();
    let output = rename(&dir, &["Depot.shouted", "loud"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let renamed = read(&dir, "src/depot.sw");
    assert!(renamed.contains("@[json.as loud] owner: Text"), "{renamed}");
}

/// With the key named, the rename changes nothing the program writes or
/// reads, and goes through.
#[test]
fn a_marked_types_field_with_its_key_named_is_renamed() {
    let dir = project("marked-named");
    let named = MARKED.replace("owner: Text", "@[json.name \"owner\"] owner: Text");
    std::fs::write(dir.join("src/depot.sw"), &named).unwrap();
    let output = rename(&dir, &["Depot.Parcel.owner", "holder"]);
    assert_eq!(output.status.code(), Some(0), "{}", out(&output));
    let renamed = read(&dir, "src/depot.sw");
    assert!(
        renamed.contains("@[json.name \"owner\"] holder: Text"),
        "{renamed}"
    );
    assert!(renamed.contains("p.holder == \"me\""), "{renamed}");
}
