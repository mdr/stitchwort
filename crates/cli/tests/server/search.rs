//! `stitchwort search` (SW-915, docs/proposals/search.md draft 3 §4, §8
//! S1b; docs/syntax.md, "Lemma search"), end to end with the built command:
//! a project's lemmas and the library's, theorems and definitions marked by
//! kind (D2089), hidden helpers, the file scope, rewrite mode with `Iff` and
//! conditional equations, exit codes and the JSON contract, version 1.
//!
//! The library loads through one check cache the tests share (the first
//! fills it; writes are atomic), so each search after that takes well under
//! a second.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde_json::Value;

use crate::library::RunCache;
use crate::temp_folder::TempFolder;

/// The deadline the `search --at` tests pass with `--time`: much longer than
/// the 10 s default, so a busy machine's slowness can't empty or truncate a
/// report. What these tests check is which answers a search finds, not how
/// fast it finds them (SW-1168).
const AT_TIME: &str = "120s";

/// Runs `stitchwort search ARGS` in `cwd`: (exit code, stdout, stderr).
fn search(cwd: &Path, args: &[&str]) -> (i32, String, String) {
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("search-cache");
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("search")
        .args(args)
        .arg("--cache-dir")
        .arg(&cache)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .output()
        .expect("run stitchwort");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8(output.stdout).unwrap(),
        String::from_utf8(output.stderr).unwrap(),
    )
}

/// [`search`] with `--json`: (exit code, the report).
fn json(cwd: &Path, args: &[&str]) -> (i32, Value) {
    let mut all = args.to_vec();
    all.push("--json");
    let (code, out, err) = search(cwd, &all);
    let report = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}\n{err}"));
    (code, report)
}

/// A fresh folder for one test.
fn folder(name: &str) -> TempFolder {
    TempFolder::new(&format!("stitchwort-search-{name}"))
}

/// A project with one namespace, `Shapes`.
fn project(name: &str) -> TempFolder {
    let dir = folder(name);
    std::fs::write(dir.join("stitchwort.yaml"), "# for the search tests\n").unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("src/shapes.sw"),
        "namespace Shapes\n\n\
         type Shape = | Circle (r: Nat) | Square (side: Nat)\n\n\
         @[noReceiver]\n\
         def Shape.scale: Nat → Shape → Shape\n  \
         | k, Circle r => Circle (k * r)\n  \
         | k, Square a => Square (k * a)\n\n\
         theorem Shape.scaleOne: (s: Shape) → Shape.scale 1 s = s\n  \
         | Circle r => byComputing\n  \
         | Square a => byComputing\n",
    )
    .unwrap();
    dir
}

/// A report's share of the library as placeholders: how many declarations
/// matched the goal, were tried and ran out of steps, in the budget and in the
/// warnings, how many of the first 50 candidates (a truncated list) closed,
/// applied to or rewrote it, and a library result's line and its rank among
/// them. Any of these may change when std gains a lemma, which says nothing
/// about the answers these snapshots are for.
fn without_library_size(report: &mut Value) {
    const SIZE: &str = "(the library's size)";
    for count in ["matched", "candidates", "checks", "tried", "outOfBudget"] {
        report["budget"][count] = SIZE.into();
    }
    if let Some(in_file) = report["budget"].get_mut("inFile") {
        in_file["checked"] = SIZE.into();
    }
    for count in ["closing", "applicable", "rewrites"] {
        report["total"][count] = SIZE.into();
    }
    for list in ["results", "rewrites"] {
        for hit in report[list].as_array_mut().into_iter().flatten() {
            if hit["file"].as_str().is_some_and(|f| f.starts_with("std/")) {
                hit["line"] = "(the library's line)".into();
                if let Some(rank) = hit.get_mut("searchRank") {
                    *rank = SIZE.into();
                }
            }
        }
    }
    if let Some(warnings) = report.get_mut("warnings").and_then(Value::as_array_mut) {
        warnings.retain(|w| !w.as_str().unwrap().contains(" ran out of steps (with "));
        for warning in warnings {
            let text = warning.as_str().unwrap();
            if let Some((_, rest)) = text.split_once(" declarations match") {
                *warning = format!("{SIZE} declarations match{rest}").into();
            }
        }
    }
}

/// The results' names, and a field of each.
fn names(report: &Value) -> Vec<&str> {
    (report["results"].as_array().unwrap().iter())
        .map(|r| r["name"].as_str().unwrap())
        .collect()
}

fn result<'a>(report: &'a Value, name: &str) -> &'a Value {
    (report["results"].as_array().unwrap().iter())
        .find(|r| r["name"] == name)
        .unwrap_or_else(|| panic!("no {name} in {report}"))
}

#[test]
fn a_project_search_finds_its_own_lemmas_and_the_librarys() {
    let dir = project("own");
    // The project's names are in scope as `import Shapes (..)` brings them,
    // and each result says what to import.
    let (code, report) = json(&dir, &["Shape.scale _ _ = _"]);
    assert_eq!(code, 0, "{report}");
    let own = result(&report, "Shapes.Shape.scaleOne");
    assert_eq!(own["kind"], "theorem");
    assert_eq!(own["relation"], "instance");
    assert_eq!(own["place"], "conclusion");
    assert_eq!(own["import"], "import Shapes (Shape)");
    assert_eq!(
        own["file"],
        format!(
            "{}/src/shapes.sw",
            dir.file_name().unwrap().to_str().unwrap()
        )
    );
    assert_eq!(own["line"], 10);
    // The library, from the project's folder.
    let (code, report) = json(&dir, &["Nat.min _ _ ≤ _"]);
    assert_eq!(code, 0, "{report}");
    assert_eq!(names(&report)[0], "Std.Nat.minLeLeft");
    assert_eq!(report["results"][0]["import"], "import Std (Nat)");
    // From elsewhere, with --project.
    let (code, report) = json(
        Path::new("/"),
        &["Shape.scale _ _ = _", "--project", dir.to_str().unwrap()],
    );
    assert_eq!(code, 0, "{report}");
    // The written lemma first, then `Shape.scale`'s generated equations.
    assert_eq!(
        names(&report),
        [
            "Shapes.Shape.scaleOne",
            "Shapes.Shape.scale.eq1",
            "Shapes.Shape.scale.eq2"
        ]
    );
}

#[test]
fn theorems_definitions_and_constructors_are_searched_and_marked() {
    let dir = project("kinds");
    let (code, report) = json(&dir, &["Nat → Shape → Shape"]);
    assert_eq!(code, 0, "{report}");
    let scale = result(&report, "Shapes.Shape.scale");
    assert_eq!(scale["kind"], "definition");
    assert_eq!(scale["place"], "whole");
    let (_, report) = json(&dir, &["Nat → Shape"]);
    assert_eq!(
        result(&report, "Shapes.Shape.Circle")["kind"],
        "constructor"
    );
    // Narrowed to theorems: no theorem has that type, and what the relaxed
    // pass finds is theorems with a premise of it (`f: Nat → a → b`).
    let (_, report) = json(&dir, &["Nat → Shape → Shape", "--theorems"]);
    assert_eq!(report["query"]["kinds"], serde_json::json!(["theorem"]));
    assert_eq!(report["searchTier"], "relaxed");
    for r in report["results"].as_array().unwrap() {
        assert_eq!(
            (&r["kind"], &r["place"]),
            (&"theorem".into(), &"premise".into()),
            "{r}"
        );
    }
    // An interface's law (a field whose type is a proposition) is a theorem.
    let (_, report) = json(&dir, &["Ord.compare ?x ?x = _", "--limit", "50"]);
    assert_eq!(result(&report, "Std.Ord.flip")["kind"], "theorem");
    // The human output names the kind of a result that isn't a definition.
    let (code, out, _) = search(&dir, &["Nat → Shape → Shape", "--definitions"]);
    assert_eq!(code, 0);
    assert!(
        out.contains(
            "\nscale : Nat → Shapes.Shape → Shapes.Shape  Shapes.Shape  src/shapes.sw:6\n"
        ),
        "{out}"
    );
    assert!(!out.contains("theorem"), "{out}");
}

/// SW-9296: a search that runs out of time answers with what it has, and says
/// that it stopped and how to narrow it.
#[test]
fn a_search_past_its_time_says_that_it_stopped() {
    let dir = project("time");
    let (_, report) = json(&dir, &["_ = _", "--time", "1ms"]);
    assert_eq!(report["budget"]["exhausted"], false, "{report}");
    let warning = report["warnings"][0].as_str().unwrap();
    assert!(
        warning.starts_with("the search stopped after 1ms, before"),
        "{warning}"
    );
    assert!(warning.contains("`--in Std.List`"), "{warning}");
    let (_, report) = json(&dir, &["Shape.scale _ _ = _", "--time", "120s"]);
    assert_eq!(report["budget"]["exhausted"], true, "{report}");
    assert_eq!(report["warnings"], serde_json::json!([]), "{report}");
}

/// What the compiler makes with a type (`T.iso`) follows everything written
/// about it, unless the query asks for its own type. A field's accessor is
/// made with the type too, and stays where it was (SW-8360).
#[test]
fn what_a_type_brings_ranks_after_what_is_written_of_it() {
    let dir = folder("made");
    std::fs::write(
        dir.join("a.sw"),
        "import Std (Nat, Pair)\n\n\
         type Point = { x: Nat, y: Nat }\n\n\
         def Point.scale (p: Point) (by: Nat) (more: Nat) (again: Nat): Point :=\n  \
         { x = p.x * by * more * again, y = p.y }\n",
    )
    .unwrap();
    let (code, report) = json(&dir, &["Point", "a.sw"]);
    assert_eq!(code, 0, "{report}");
    let found = names(&report);
    assert_eq!(found.last(), Some(&"Main.Point.iso"), "{found:?}");
    assert!(found.contains(&"Main.Point.x"), "{found:?}");
    let (code, report) = json(&dir, &["Iso Point _", "a.sw"]);
    assert_eq!(code, 0, "{report}");
    assert_eq!(names(&report)[0], "Main.Point.iso", "{report}");
}

/// The library's own tests match general patterns, and follow what is written
/// for use (SW-9390).
#[test]
fn the_librarys_test_namespaces_rank_after_the_rest() {
    let dir = folder("library-tests");
    let (code, report) = json(&dir, &["_ ++ \"\" = (_: Text)", "--limit", "1000"]);
    assert_eq!(code, 0, "{report}");
    let found = names(&report);
    let first_test = (found.iter())
        .position(|name| name.split('.').any(|part| part == "Tests"))
        .expect("an equation of a test matches");
    assert!(
        (found[first_test..].iter()).all(|name| name.split('.').any(|part| part == "Tests")),
        "{found:?}"
    );
    assert!(
        found[..first_test].contains(&"Std.Text.appendEmpty"),
        "{found:?}"
    );
}

#[test]
fn hidden_helpers_are_searched_only_with_all() {
    let dir = folder("hidden");
    let (code, report) = json(&dir, &[r#""%""#]);
    assert_eq!(code, 1, "{report}");
    let (code, report) = json(&dir, &[r#""%""#, "--all", "--limit", "1"]);
    assert_eq!(code, 0, "{report}");
    assert!(report["total"].as_u64().unwrap() > 100, "{report}");
}

#[test]
fn an_open_theorem_is_listed_marked_and_ranked_after_finished_ones() {
    let dir = project("open");
    // `scaleAbc` sorts before `scaleOne` and has the same statement, but its
    // proof is a `?`: found, marked, and after the finished theorem.
    let file = dir.join("src/shapes.sw");
    let mut text = std::fs::read_to_string(&file).unwrap();
    text.push_str("\ntheorem Shape.scaleAbc: (s: Shape) → Shape.scale 1 s = s := ?\n");
    std::fs::write(&file, text).unwrap();
    let (code, report) = json(&dir, &["Shape.scale _ _ = _"]);
    assert_eq!(code, 0, "{report}");
    let found = names(&report);
    let at = |n: &str| found.iter().position(|f| *f == n).unwrap();
    assert!(
        at("Shapes.Shape.scaleOne") < at("Shapes.Shape.scaleAbc"),
        "{found:?}"
    );
    assert_eq!(result(&report, "Shapes.Shape.scaleAbc")["open"], true);
    assert!(
        result(&report, "Shapes.Shape.scaleOne")
            .get("open")
            .is_none()
    );
    let (_, out, _) = search(&dir, &["Shape.scale _ _ = _"]);
    assert!(
        out.contains("\nscaleAbc : ")
            && out.contains("  open theorem  Shapes.Shape  src/shapes.sw:"),
        "{out}"
    );
}

/// A theorem concluding a record of proofs is found by one field, as by one
/// conjunct of an `∧`, and a late fact of a long chain on its own
/// (SW-5045, D3782).
#[test]
fn a_record_field_and_a_deep_conjunct_are_found_by_their_own_statement() {
    let dir = project("fields");
    let file = dir.join("src/shapes.sw");
    let mut text = std::fs::read_to_string(&file).unwrap();
    text.push_str(
        "\ntype Bounds (n: Nat): Prop = {\n  small: n < 100,\n  big: 5 ≤ n,\n  other: n ≠ 7\n}\n\n\
         theorem bounds (n: Nat) (a: n < 100) (b: 5 ≤ n) (c: n ≠ 7): Bounds n := { small = a, big = b, other = c }\n\n\
         theorem chain (n: Nat) (h: n < 3): n < 11 ∧ n < 12 ∧ n < 13 ∧ n < 14 ∧ n < 15 ∧ n < 16 :=\n  \
         Both arithmetic (Both arithmetic (Both arithmetic (Both arithmetic (Both arithmetic arithmetic))))\n",
    );
    std::fs::write(&file, text).unwrap();

    let (code, report) = json(&dir, &["--theorems", "--in", "Shapes", "_ < 100"]);
    assert_eq!(code, 0, "{report}");
    let field = (report["results"].as_array().unwrap().iter())
        .find(|r| r["name"] == "Shapes.bounds" && r["field"] == "small")
        .unwrap_or_else(|| panic!("no field result: {report}"));
    assert_eq!(field["conjunct"], "small");
    let (_, out, _) = search(&dir, &["--theorems", "--in", "Shapes", "_ < 100"]);
    assert!(out.contains("(its small field)"), "{out}");

    let (code, report) = json(&dir, &["--theorems", "--in", "Shapes", "_ < 16"]);
    assert_eq!(code, 0, "{report}");
    let late = (report["results"].as_array().unwrap().iter())
        .find(|r| r["name"] == "Shapes.chain" && r["conjunct"] == "right.right.right.right.right")
        .unwrap_or_else(|| panic!("no sixth fact: {report}"));
    assert!(late.get("field").is_none(), "{late}");
}

#[test]
fn a_theorem_with_an_error_is_not_offered() {
    let dir = project("error");
    // Its statement checks, so it stands in for what uses it, but its proof
    // is wrong, so search doesn't offer it as an open theorem would be.
    let file = dir.join("src/shapes.sw");
    let mut text = std::fs::read_to_string(&file).unwrap();
    text.push_str("\ntheorem Shape.scaleAbc: (s: Shape) → Shape.scale 1 s = s := byComputing\n");
    std::fs::write(&file, text).unwrap();
    let (_, report) = json(&dir, &["Shape.scale _ _ = _"]);
    let found = names(&report);
    assert!(found.contains(&"Shapes.Shape.scaleOne"), "{found:?}");
    assert!(!found.contains(&"Shapes.Shape.scaleAbc"), "{found:?}");
}

/// SW-8748: a theorem whose proof would take hours doesn't hold up a search:
/// it is left out, and named on stderr, and what is above and below it is
/// searched.
#[test]
fn a_search_leaves_out_a_theorem_that_takes_too_long() {
    let dir = project("slow");
    let file = dir.join("src/shapes.sw");
    let mut text = std::fs::read_to_string(&file).unwrap();
    text.push_str(
        "\ndef fib: Nat → Nat\n  \
           | 0 => 0\n  \
           | 1 => 1\n  \
           | Succ (Succ n) => fib (Succ n) + fib n\n\n\
         theorem slow: fib 60 = 0 := byComputing\n\n\
         theorem Shape.scaleTwice: (s: Shape) → Shape.scale 1 (Shape.scale 1 s) = s\n  \
           | Circle r => byComputing\n  \
           | Square a => byComputing\n",
    );
    std::fs::write(&file, text).unwrap();
    let (code, out, err) = search(&dir, &["Shape.scale _ _ = _"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(
        out.contains("scaleOne") && out.contains("scaleTwice"),
        "{out}"
    );
    assert!(
        err.contains("note: 1 theorem of the project left out") && err.contains("`Shapes.slow`"),
        "{err}"
    );
    assert!(!err.contains("doesn't check"), "{err}");
    let (code, out, _) = search(&dir, &["\"Shapes.slow\""]);
    assert_eq!(code, 1, "{out}");
}

#[test]
fn rewrite_mode_takes_iff_sides_and_conditional_equations() {
    let dir = folder("rewrite");
    let (code, report) = json(&dir, &["_ ∈ List.unique _", "--rewrite"]);
    assert_eq!(code, 0, "{report}");
    let unique = result(&report, "Std.List.memUnique");
    assert_eq!(unique["place"], "left");
    assert_eq!(unique["equation"], "iff");
    // `Nat.minLeft: m ≤ n → Nat.min m n = m`: its premise is left open,
    // and counted.
    let (_, report) = json(&dir, &["Nat.min ?a ?b", "--rewrite"]);
    let min = result(&report, "Std.Nat.minLeft");
    assert_eq!(min["equation"], "eq");
    assert_eq!(min["premises"], 1);
}

/// The text layout (SW-4936, D3763), piped: the count and the query, each
/// result's short name and type with its kind (unless a definition),
/// namespace and project-relative location after two spaces, its doc's first
/// sentence below, a blank line between results, the `--limit` note last; no
/// colour codes, and no import line.
#[test]
fn piped_output_is_one_entry_per_result_without_colour() {
    let dir = project("layout");
    let file = dir.join("src/shapes.sw");
    let mut text = std::fs::read_to_string(&file).unwrap();
    text = text.replace(
        "theorem Shape.scaleOne",
        "--| Scaling by one changes nothing. A second sentence.\ntheorem Shape.scaleOne",
    );
    std::fs::write(&file, text).unwrap();
    let (code, out, _) = search(&dir, &["Shape.scale", "--in", "Shapes", "--limit", "2"]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(
        out,
        "3 matches for  Shape.scale\n\n\
         scaleOne : ∀ (s: Shapes.Shape) => Shapes.Shape.scale 1 s = s  theorem  Shapes.Shape  src/shapes.sw:11\n    \
         Scaling by one changes nothing.\n\n\
         eq1 : ∀ (k r: Nat) => Shapes.Shape.scale k (Circle r) = Circle (k * r)  \
         generated theorem  Shapes.Shape.scale  src/shapes.sw:7\n\n\
         showing 2 (--limit N for more)\n"
    );
}

/// Colour comes only when asked for (`--color always`; otherwise stdout must
/// be a terminal and `NO_COLOR` unset): the same text with escape codes
/// around its parts.
#[test]
fn search_colours_its_text_only_when_forced_on() {
    let dir = project("colour");
    let plain = search(&dir, &["Shape.scale", "--in", "Shapes", "--limit", "1"]).1;
    let never = search(
        &dir,
        &[
            "Shape.scale",
            "--in",
            "Shapes",
            "--limit",
            "1",
            "--color",
            "never",
        ],
    )
    .1;
    assert_eq!(plain, never);
    assert!(!plain.contains('\x1b'), "{plain}");
    let coloured = search(
        &dir,
        &[
            "Shape.scale",
            "--in",
            "Shapes",
            "--limit",
            "1",
            "--color",
            "always",
            "--theme",
            "dark",
        ],
    )
    .1;
    assert!(
        coloured.contains("\x1b[1;38;2;180;190;254mscaleOne\x1b[0m"),
        "{coloured}"
    );
    let stripped = {
        let mut out = String::new();
        let mut in_escape = false;
        for c in coloured.chars() {
            match (in_escape, c) {
                (true, 'm') => in_escape = false,
                (true, _) => {}
                (false, '\x1b') => in_escape = true,
                (false, _) => out.push(c),
            }
        }
        out
    };
    assert_eq!(stripped, plain);
}

const FILE: &str = "\
import Std (List)

def twice (xs: List Nat): List Nat := List.append xs xs

theorem twiceLength (xs: List Nat): List.length (twice xs) = List.length xs + List.length xs :=
  List.lengthAppend xs xs

theorem broken (n: Nat): n = n + 1 := byComputing
";

#[test]
fn a_file_is_searched_with_its_own_names_even_if_it_doesnt_check() {
    let dir = folder("file");
    std::fs::write(dir.join("a.sw"), FILE).unwrap();
    let (code, out, err) = search(&dir, &["List.length (twice _) = _", "a.sw"]);
    assert_eq!(code, 0, "{out}{err}");
    // One line, with the first error, not the errors in full (SW-935).
    assert_eq!(
        err.trim_end(),
        "warning: the file doesn't check (1 error; the first at a.sw:8: [E-REFL] `byComputing` can't \
         prove this): only what checked is searched; `stitchwort check` shows the errors",
    );
    assert_eq!(
        out,
        "1 match for  List.length (twice _) = _\n\n\
         twiceLength : ∀ (xs: List Nat) => (twice xs).length = xs.length + xs.length  \
         theorem  Main  a.sw:5\n"
    );
}

#[test]
fn exit_codes_say_found_none_or_refused() {
    let dir = folder("exit");
    let (code, report) = json(&dir, &["Nat.min _ _ ≤ _"]);
    assert_eq!(code, 0, "{report}");
    let (code, report) = json(&dir, &[r#""noSuchNameAnywhere""#]);
    assert_eq!(code, 1, "{report}");
    assert_eq!(report["total"], 0);
    // A pattern that doesn't elaborate, or is a hole on its own.
    let (code, report) = json(&dir, &["List.nope _"]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(report["error"]["code"], "E-UNKNOWN-FIELD");
    let (code, report) = json(&dir, &["_"]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(report["error"]["code"], "E-SEARCH-PATTERN");
    assert!(
        (report["error"]["message"].as_str().unwrap()).contains("is a hole on its own"),
        "{report}"
    );
    // So is a sentence, which isn't an expression (SW-8790): the first doesn't
    // parse as one, and `add` in the second is an operation.
    for (sentence, why) in [
        (
            "numbers with decimals",
            "expected the end of the input, but found `with`",
        ),
        (
            "add days to a Date",
            "the operation `add` takes one argument",
        ),
    ] {
        let (code, report) = json(&dir, &[sentence]);
        assert_eq!(code, 0, "{report}");
        let warnings = report["warnings"].to_string();
        assert!(warnings.contains("was searched for as words"), "{report}");
        assert!(
            warnings.contains(&format!("as a pattern it is refused: {why}")),
            "{report}"
        );
    }
    // Nothing has all of `add days to a date`, so `to` and `a` are left out.
    let (_, report) = json(&dir, &["add days to a Date"]);
    assert_eq!(report["results"][0]["name"], "Std.Date.addDays", "{report}");
    // A word finds its other forms, after what has it as written (SW-8830).
    let (code, report) = json(&dir, &["--limit", "200", "carry"]);
    assert_eq!(code, 0, "{report}");
    let found = names(&report);
    let carries = (found.iter()).position(|name| *name == "Std.Http.Request.withKeyCarries");
    let carries = carries.unwrap_or_else(|| panic!("{found:?}"));
    let named = (found.iter()).rposition(|name| name.to_lowercase().contains("carry"));
    assert!(named.is_some_and(|named| named < carries), "{found:?}");
    // A slip in an expression keeps its error.
    let (code, report) = json(&dir, &["List Natt"]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(report["error"]["code"], "E-UNKNOWN-NAME");
    // Plain words would be holes too: they are looked for in names, and then
    // in docs (SW-8724).
    let (code, report) = json(&dir, &["header"]);
    assert_eq!(code, 0, "{report}");
    let first = report["results"][0]["name"].as_str().unwrap();
    assert!(first.to_lowercase().contains("header"), "{report}");
    assert!(
        (report["warnings"].to_string()).contains("was searched for as words"),
        "{report}"
    );
    let (code, report) = json(&dir, &["upsert"]);
    assert_eq!(code, 0, "{report}");
    assert_eq!(
        report["results"][0]["name"], "Std.Sql.Table.insertOrChange",
        "{report}"
    );
    let (code, report) = json(&dir, &["change or insert"]);
    assert_eq!(code, 0, "{report}");
    assert_eq!(
        report["results"][0]["name"], "Std.Sql.Table.insertOrChange",
        "{report}"
    );
    let (code, report) = json(&dir, &["nosuchword anywhere"]);
    assert_eq!(code, 1, "{report}");
    // A dotted name that no type mentions says how it was searched.
    let (code, report) = json(&dir, &["Http.serve"]);
    assert_eq!(code, 1, "{report}");
    assert!(
        (report["warnings"].to_string()).contains("was searched as a pattern"),
        "{report}"
    );
    // One that computes to a hole says so (SW-942): `List.drop _ 0` is `_`.
    let (code, report) = json(&dir, &["List.drop _ 0"]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(report["error"]["code"], "E-SEARCH-PATTERN");
    assert!(
        (report["error"]["message"].as_str().unwrap()).contains("computes to a hole on its own"),
        "{report}"
    );
}

/// The query log (S1d): with `--log FILE` each search appends one line of
/// JSON, an error too; the overloaded `++` is searched as lists, texts and bytes
/// (SW-927), and the log has every reading.
#[test]
fn the_query_log_gets_a_line_per_search() {
    let dir = folder("log");
    let log = dir.join("searches.jsonl");
    let log_arg = log.display().to_string();
    let (code, _, err) = search(&dir, &["_ ++ _ = _", "--limit", "3", "--log", &log_arg]);
    assert_eq!(code, 0, "{err}");
    let (code, _, _) = search(&dir, &["List.nope _", "--log", &log_arg]);
    assert_eq!(code, 2);
    let text = std::fs::read_to_string(&log).unwrap();
    let lines: Vec<Value> = text
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    assert_eq!(lines.len(), 2, "{text}");
    let first = &lines[0];
    assert_eq!(first["log"], 2);
    assert_eq!(first["event"], "search");
    // Nothing personal (SW-993): no folder the command ran in.
    assert!(first.get("cwd").is_none(), "{first}");
    assert!(!text.contains(&*dir.display().to_string()), "{text}");
    assert_eq!(first["query"], "_ ++ _ = _");
    assert_eq!(
        first["elaborated"],
        serde_json::json!([
            "List.append _ _ = _",
            "Text.append _ _ = _",
            "Bytes.append _ _ = _"
        ])
    );
    let results = first["results"].as_array().unwrap();
    assert_eq!(results.len(), 3, "{first}");
    assert_eq!(results[0]["rank"], 1);
    assert!(results[0]["name"].is_string() && first["ms"].is_u64());
    assert_eq!(lines[1]["error"]["code"], "E-UNKNOWN-FIELD");
}

/// The JSON contract, version 1 (draft 3 §4.1): a search of a file's own
/// lemma, in full but for the library's size.
#[test]
fn the_json_contract() {
    let dir = folder("json");
    std::fs::write(dir.join("a.sw"), FILE).unwrap();
    let (code, out, _) = search(&dir, &["List.length (twice _) = _", "a.sw", "--json"]);
    assert_eq!(code, 0, "{out}");
    let mut report: Value = serde_json::from_str(&out).unwrap();
    assert!(
        report["budget"]["candidates"].as_u64().unwrap() > 3000,
        "{report}"
    );
    report["budget"]["candidates"] = "(the library's size)".into();
    insta::assert_snapshot!(serde_json::to_string_pretty(&report).unwrap());
    // The instance double search: found both ways, listed once.
    let (_, report) = json(&dir, &["Ord.compare (?x: Nat) ?x = _", "--limit", "100"]);
    let generic = result(&report, "Std.Ord.compareSelf");
    assert_eq!(generic["via"], serde_json::json!(["generic"]));
    assert_eq!(
        result(&report, "Std.Nat.compareSelf")["via"],
        serde_json::json!(["resolved"])
    );
}

/// A pattern whose instance the elaborator unfolded (`Nat.decEq` for
/// `Nat.instDecEq`) finds a lemma that takes its dictionary as an argument
/// (`DecEq.refl`): the pattern is searched again with the dictionary a hole
/// (SW-1217).
#[test]
fn a_concrete_instance_matches_an_instance_argument() {
    let dir = folder("instance-argument");
    let (code, report) = json(&dir, &["((?a: Nat) == ?a) = True", "--limit", "100"]);
    assert_eq!(code, 0, "{report}");
    let refl = result(&report, "Std.DecEq.refl");
    assert_eq!(refl["relation"], "instance");
    assert_eq!(refl["via"], serde_json::json!(["generic"]));
}

/// A result's summary (docs/proposals/documentation.md §5.2): the first
/// sentence of its doc, on a line after the location in the text and as
/// `summary` in the JSON, `null` without a doc.
#[test]
fn a_result_shows_the_summary_of_its_doc() {
    let dir = folder("summary");
    let file = "\
-- Maintainer note.
--| Twice `n`, the zyxwv way. The rest of
--| the doc is not shown.
def doubleIt (n: Nat): Nat := n + n

--| Keeps the `Some` results,
--| in order. Then more.
def keepAll (n: Nat): Nat := n

-- A plain note is no doc, so no summary.
def noteOnly (n: Nat): Nat := n

def noDocHere (n: Nat): Nat := n
";
    std::fs::write(dir.join("a.sw"), file).unwrap();
    let (code, out, _) = search(&dir, &["\"doubleIt\"", "a.sw"]);
    assert_eq!(code, 0, "{out}");
    assert!(
        out.contains("doubleIt : Nat → Nat  Main  a.sw:4\n    Twice `n`, the zyxwv way.\n"),
        "{out}"
    );
    let (_, report) = json(&dir, &["\"keepAll\"", "a.sw"]);
    assert_eq!(
        result(&report, "Main.keepAll")["summary"],
        "Keeps the `Some` results, in order."
    );
    // No doc: no line in the text, and `null`.
    let (_, out, _) = search(&dir, &["\"noDocHere\"", "a.sw"]);
    assert!(
        out.trim_end()
            .ends_with("noDocHere : Nat → Nat  Main  a.sw:13"),
        "{out}"
    );
    let (_, report) = json(&dir, &["\"noDocHere\"", "a.sw"]);
    assert!(
        result(&report, "Main.noDocHere")["summary"].is_null(),
        "{report}"
    );
    let (_, report) = json(&dir, &["\"noteOnly\"", "a.sw"]);
    assert!(
        result(&report, "Main.noteOnly")["summary"].is_null(),
        "{report}"
    );
    // A library definition's summary is the doc above it.
    let (_, report) = json(&dir, &["\"filterMap\"", "--definitions"]);
    assert_eq!(
        result(&report, "Std.List.filterMap")["summary"],
        "Keeps the `Some` results, in order."
    );
}

/// SW-8748: a query of `"text"` alone finds what has it in its doc too, after
/// what has it in its name, and shows the sentence when the summary hasn't
/// it. The words of a text are looked for together; beside a pattern or a
/// name a text is still only the name's.
#[test]
fn quoted_words_are_found_in_docs_after_names() {
    let dir = folder("doc-words");
    let file = "\
--| Its summary. Then a qwxz
--| vbnm, e.g. this one. The end.
def inText (n: Nat): Nat := n

--| A Qwxz Vbnms summary.
def inSummary (n: Nat): Nat := n + 1

--| A vbnm, and a qwxz apart.
def apart (n: Nat): Nat := n + 2

def qwxzNamed (n: Nat): Nat := n + 3
";
    std::fs::write(dir.join("a.sw"), file).unwrap();
    let (code, report) = json(&dir, &["\"qwxz vbnm\"", "a.sw"]);
    assert_eq!(code, 0, "{report}");
    assert_eq!(names(&report), ["Main.inSummary", "Main.inText"]);
    assert!(
        result(&report, "Main.inSummary")
            .get("docSentence")
            .is_none(),
        "{report}"
    );
    assert_eq!(
        result(&report, "Main.inText")["docSentence"],
        "Then a qwxz vbnm, e.g. this one."
    );
    let (_, out, _) = search(&dir, &["\"qwxz vbnm\"", "a.sw"]);
    assert!(
        out.contains("    Its summary.\n    in its doc: Then a qwxz vbnm, e.g. this one.\n"),
        "{out}"
    );
    let (_, report) = json(&dir, &["\"qwxz\"", "a.sw"]);
    assert_eq!(names(&report)[0], "Main.qwxzNamed", "{report}");
    assert_eq!(report["total"], 4, "{report}");
    let (code, report) = json(&dir, &["\"qwxz vbnm\", Nat", "a.sw"]);
    assert_eq!(code, 1, "{report}");
    let (_, report) = json(&dir, &["\"next page\"", "--limit", "100"]);
    assert!(
        names(&report).contains(&"Std.Http.Client.linkedPages"),
        "{report}"
    );
}

/// D2154: with only `"text"` parts, the results whose name is the text rank
/// first (they ranked last: a theorem about `filterMap` has a smaller type);
/// within each half the order is the usual one.
#[test]
fn a_text_only_query_ranks_the_exact_name_first() {
    let dir = folder("exact");
    let (code, report) = json(&dir, &["\"filterMap\"", "--limit", "10000"]);
    assert_eq!(code, 0, "{report}");
    // Every `filterMap` comes before every name that only contains it. How
    // many there are, and which of them is first, is the library's.
    let found = names(&report);
    let exact = |name: &&&str| name.ends_with(".filterMap");
    let first = found.iter().take_while(exact).count();
    assert_eq!(first, found.iter().filter(exact).count(), "{found:?}");
    assert!(found[..first].contains(&"Std.List.filterMap"), "{found:?}");
    assert!(first < found.len(), "{found:?}");
    // A qualified text names the declaration too.
    let (_, report) = json(&dir, &["\"List.filterMap\""]);
    assert_eq!(names(&report)[0], "Std.List.filterMap");
    // A name part or a pattern beside it: the ranking is unchanged.
    let (_, report) = json(&dir, &["\"filterMap\", List.map"]);
    assert_ne!(names(&report)[0], "Std.List.filterMap", "{report}");
}

const GOALS: &str = "\
import Std (Nat)

theorem swap (m: Nat) (n: Nat): m + n = n + m := ?

theorem chain (a: Nat) (b: Nat) (c: Nat) (h1: a ≤ b) (h2: b ≤ c): a ≤ c := ?

theorem wrong (m: Nat): m + 1 = m := ?
";

/// `search --at` (stage 2): a goal by line or by index, exit codes, and the
/// JSON contract's snapshot.
#[test]
fn what_closes_a_goal() {
    let dir = folder("at");
    std::fs::write(dir.join("goals.sw"), GOALS).unwrap();
    let (code, out, err) = search(
        &dir,
        &[
            "--at",
            "goals.sw:3",
            "--limit",
            "2",
            "--lemmas",
            "--time",
            AT_TIME,
        ],
    );
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains(" 1. Nat.addComm m n  [exact]"), "{out}");
    let (code, report) = json(
        &dir,
        &[
            "--at", "goals.sw", "--goal", "2", "--limit", "1", "--lemmas", "--time", AT_TIME,
        ],
    );
    assert_eq!(code, 0, "{report}");
    assert_eq!(report["goal"]["line"], 5);
    assert_eq!(report["results"][0]["proof"], "Nat.leTrans a b c h1 h2");
    // The counts among the first 50 candidates drift with std (masked below);
    // something in the library still closes this goal.
    assert!(
        report["total"]["closing"].as_u64().unwrap() >= 1,
        "{report}"
    );
    let mut report = report;
    without_library_size(&mut report);
    insta::assert_snapshot!(serde_json::to_string_pretty(&report).unwrap());
    // Nothing closes a false goal: 1. No goal there, or a query too: 2.
    let (code, report) = json(&dir, &["--at", "goals.sw:7", "--time", AT_TIME]);
    assert_eq!(code, 1, "{report}");
    assert_eq!(report["total"]["closing"], 0);
    let (code, report) = json(&dir, &["--at", "goals.sw:4"]);
    assert_eq!(code, 2, "{report}");
    assert_eq!(report["error"]["code"], "E-SEARCH-AT");
    let (code, _, _) = search(&dir, &["_ = _", "--at", "goals.sw:3"]);
    assert_eq!(code, 2);
}

/// What a literal of the goal holds doesn't keep it out of a suggestion: `"why?"`
/// and `'?'` are written as they are, not as `_` (SW-9350).
#[test]
fn a_suggested_argument_is_written_whatever_its_literals_hold() {
    let dir = folder("at-literals");
    let goals = "import Std (Nat, Text)\n\n\
                 opaque def rank (t: Text) (c: Char) (n: Nat): Nat := t.length + n\n\n\
                 theorem asked ∀ (n: Nat): rank \"why?\" '?' n = rank \"why?\" '?' (n + 0) := ?\n";
    std::fs::write(dir.join("literals.sw"), goals).unwrap();
    let at = ["--at", "literals.sw:5", "--lemmas", "--limit", "5"];
    let (code, out, err) = search(&dir, &[&at[..], &["--time", AT_TIME]].concat());
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("Nat.addZero (rank \"why?\" '?' n)"), "{out}");
}

/// A project of three namespaces for `search --at` in a project's file:
/// `Shop.Spec` (a definition and a lemma), `Shop.Proofs` (the goal, which
/// imports `double` as `twice`), and `Shop.Main`, which uses `Shop.Proofs`.
/// `swappedAgain` (after the goal, and using it) and `Shop.Main`'s
/// `swappedHere` prove the goal's statement too; neither may be suggested.
/// The project is the folder `shop` of the one returned.
fn shop(name: &str) -> TempFolder {
    let outside = folder(name);
    let write = |path: &str, text: &str| {
        let file = outside.join("shop").join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "# for the search --at tests\n");
    write(
        "src/Shop/Spec/Spec.sw",
        "namespace Shop.Spec\n\
         import Std (Nat)\n\n\
         def double (n: Nat): Nat := n + n\n\n\
         theorem doubleSwap (m: Nat) (n: Nat): double (m + n) = double (n + m) :=\n  \
         rewrite Nat.addComm m n then byComputing\n",
    );
    write(
        "src/Shop/Proofs/Proofs.sw",
        "namespace Shop.Proofs\n\
         import Shop.Spec (double as twice)\n\
         import Std (Nat)\n\n\
         theorem twiceTwo (a: Nat): twice a = a + a := byComputing\n\n\
         theorem swapped (a: Nat) (b: Nat): twice (a + b) = twice (b + a) := ?\n\n\
         theorem swappedAgain (a: Nat) (b: Nat): twice (a + b) = twice (b + a) := swapped a b\n",
    );
    write(
        "src/Shop/Main/Main.sw",
        "namespace Shop.Main\n\
         import Shop.Proofs (..)\n\
         import Shop.Spec (..)\n\n\
         theorem swappedHere (a: Nat) (b: Nat): double (a + b) = double (b + a) := doubleSwap a b\n",
    );
    outside
}

/// `search --at` in a file of a project (D2100): the goal read with the
/// file's namespace and imports (`twice` for `double`), the project's
/// lemmas suggested by the names the file can write (the full name, with
/// the import that would shorten it; its own namespace's short), nothing
/// that uses the goal's declaration, and each suggestion checked in the
/// file. Run from the project folder and from elsewhere; JSON snapshot.
#[test]
fn what_closes_a_goal_in_a_project() {
    let elsewhere = shop("at-project");
    let dir = elsewhere.join("shop");
    let (code, out, err) = search(
        &dir,
        &[
            "--at",
            "src/Shop/Proofs/Proofs.sw:7",
            "--lemmas",
            "--time",
            AT_TIME,
        ],
    );
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("  ⊢ twice (a + b) = twice (b + a)"), "{out}");
    assert!(
        out.contains(
            " 1. Shop.Spec.doubleSwap a b  [exact]\n    Shop.Spec.doubleSwap  \
             shop/src/Shop/Spec/Spec.sw:6  (import Shop.Spec (doubleSwap))"
        ),
        "{out}"
    );
    assert!(out.contains("rewrite twiceTwo (a + b) then ?"), "{out}");
    assert!(
        !out.contains("swappedAgain") && !out.contains("swappedHere"),
        "{out}"
    );
    // From another folder: the project is found from the file's.
    let (code, report) = json(
        &elsewhere,
        &[
            "--at",
            "shop/src/Shop/Proofs/Proofs.sw",
            "--goal",
            "1",
            "--limit",
            "2",
            "--lemmas",
            "--time",
            AT_TIME,
        ],
    );
    assert_eq!(code, 0, "{report}");
    assert_eq!(report["results"][0]["proof"], "Shop.Spec.doubleSwap a b");
    assert_eq!(report["budget"]["inFile"]["rejected"], 0);
    // As in `what_closes_a_goal`, the counts among the first 50 candidates
    // drift with std; something still closes this goal.
    assert!(
        report["total"]["closing"].as_u64().unwrap() >= 1,
        "{report}"
    );
    let mut report = report;
    without_library_size(&mut report);
    insta::assert_snapshot!(serde_json::to_string_pretty(&report).unwrap());
    // `--project` naming another project than the file's is refused.
    let other = shop("at-project-other");
    let (code, report) = json(
        &elsewhere,
        &[
            "--at",
            "shop/src/Shop/Proofs/Proofs.sw:7",
            "--project",
            other.join("shop").to_str().unwrap(),
        ],
    );
    assert_eq!(code, 2, "{report}");
    assert_eq!(report["error"]["code"], "E-SEARCH-AT");
}

/// With `--simplest-first` (as the editor's "Search for a proof" runs it),
/// the failed ladder checks must not wipe the goal's variables: a project
/// lemma is still suggested with its arguments named (SW-3706).
#[test]
fn simplest_first_names_a_project_lemmas_arguments() {
    let dir = folder("at-simplest");
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "# for the search --at tests\n");
    write(
        "src/Shop/Spec/Spec.sw",
        "namespace Shop.Spec\n\
         import Std (List, Nat)\n\n\
         def total (xs: List Nat): Nat := xs.length\n\n\
         theorem totalAppend (xs: List Nat) (ys: List Nat):\n    \
         total (xs ++ ys) = total xs + total ys :=\n  List.lengthAppend xs ys\n",
    );
    write(
        "src/Shop/Proofs/Proofs.sw",
        "namespace Shop.Proofs\n\
         import Shop.Spec (total as count)\n\
         import Std (List, Nat)\n\n\
         theorem joined (xs: List Nat) (ys: List Nat): count (xs ++ ys) = count xs + count ys := ?\n",
    );
    let (code, report) = json(
        &dir,
        &[
            "--at",
            "src/Shop/Proofs/Proofs.sw:5",
            "--simplest-first",
            "--time",
            AT_TIME,
        ],
    );
    assert_eq!(code, 0, "{report}");
    let exact = result(&report, "Shop.Spec.totalAppend");
    assert_eq!(exact["proof"], "Shop.Spec.totalAppend xs ys", "{report}");
}

/// `search --at` on a goal a tactic closes (SW-952): the tactic leads, and
/// only a few closing lemmas of std or the goal's namespaces follow, none
/// from an unrelated namespace of the project, no applicable ones and no
/// rewrites. `--lemmas` lists them all, with std's before the unrelated
/// namespace's.
#[test]
fn a_closing_tactic_leads_and_unrelated_lemmas_follow() {
    let dir = folder("at-closer");
    let write = |path: &str, text: &str| {
        let file = dir.join(path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("stitchwort.yaml", "# for the search --at tests\n");
    write(
        "src/Zoo/Pen/Pen.sw",
        "namespace Zoo.Pen\n\
         import Std (Nat)\n\n\
         theorem plain (a: Nat) (b: Nat) (h: a ≤ b): a ≤ b := ?\n",
    );
    write(
        "src/Other/Far/Far.sw",
        "namespace Other.Far\n\
         import Std (Nat)\n\n\
         theorem farLe (a: Nat) (b: Nat) (h: a ≤ b): a ≤ b := h\n",
    );
    let file = "src/Zoo/Pen/Pen.sw:4";
    let (code, out, err) = search(&dir, &["--at", file, "--time", AT_TIME]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("arithmetic"), "{out}");
    assert!(out.contains("Nat.leLessSucc a b h"), "{out}");
    assert!(
        !out.contains("Other.Far")
            && !out.contains("applies, leaving goals")
            && !out.contains("rewrites:"),
        "{out}"
    );
    assert!(out.contains("--lemmas for all"), "{out}");
    let (code, out, err) = search(&dir, &["--at", file, "--lemmas", "--time", AT_TIME]);
    assert_eq!(code, 0, "{out}{err}");
    let std_at = out.find("Nat.leLessSucc a b h").expect(&out);
    let far_at = out.find("Other.Far.farLe a b h").expect(&out);
    assert!(std_at < far_at, "std's lemma comes first: {out}");
    assert!(out.contains("applies, leaving goals"), "{out}");
}

/// Lemmas stated about the goal's own types (`Nat`) come before ones in the
/// namespace of another std type (`Float.Theory.magUnitsLeReflect`, whose
/// conclusion is about `Nat` too), within a class (SW-7202).
#[test]
fn lemmas_about_the_goals_types_come_before_other_types() {
    let dir = folder("at-own-types");
    std::fs::write(dir.join("stitchwort.yaml"), "# for the search --at tests\n").unwrap();
    let file = dir.join("src/Zoo/Pen/Pen.sw");
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(
        &file,
        "namespace Zoo.Pen\n\
         import Std (Nat)\n\n\
         theorem plain (a: Nat) (b: Nat) (h: a ≤ b): a ≤ b := ?\n",
    )
    .unwrap();
    let (code, out, err) = search(
        &dir,
        &[
            "--at",
            "src/Zoo/Pen/Pen.sw:4",
            "--lemmas",
            "--time",
            AT_TIME,
        ],
    );
    assert_eq!(code, 0, "{out}{err}");
    let at = |needle: &str| {
        out.find(needle)
            .unwrap_or_else(|| panic!("{needle}: {out}"))
    };
    let float_applies = at("Std.Float.Theory.magUnitsLeReflect a b ?");
    assert!(at("Nat.leOfEq a b ?") < float_applies, "{out}");
    assert!(at("Nat.leqTotal b a ?") < float_applies, "{out}");
}

/// `search --at --lemmas` leaves out closing proofs that only detour through
/// a closer or a hypothesis that is the goal (SW-7201): not a lemma whose
/// premise `byComputing` proves beside the hypothesis `h`, nor one that ends
/// in a tactic which closes the goal alone.
#[test]
fn closing_lemmas_that_only_detour_through_a_closer_are_left_out() {
    let dir = folder("at-detour");
    std::fs::write(dir.join("stitchwort.yaml"), "# for the search --at tests\n").unwrap();
    let file = dir.join("src/Zoo/Pen/Pen.sw");
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(
        &file,
        "namespace Zoo.Pen\n\
         import Std (Nat)\n\n\
         theorem plain (a: Nat) (b: Nat) (h: a ≤ b): a ≤ b := ?\n",
    )
    .unwrap();
    let (code, out, err) = search(
        &dir,
        &[
            "--at",
            "src/Zoo/Pen/Pen.sw:4",
            "--lemmas",
            "--time",
            AT_TIME,
        ],
    );
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("Nat.leLessSucc a b h"), "{out}");
    assert!(!out.contains("Nat.leCongLeft"), "{out}");
    assert!(
        !out.contains("arithmetic  [afterObligations]")
            && !out.contains("cases  [afterObligations]"),
        "{out}"
    );
}

/// A query that can't be read is refused before the library is checked: with
/// an empty cache the note that it is being checked never comes (SW-8448).
#[test]
fn a_query_that_cant_be_read_is_refused_before_the_library_is_checked() {
    let dir = folder("early");
    for (query, code) in [
        ("(?xs.filter ?p)", "E-CANNOT-INFER"),
        ("List.filter (_ +", "E-PARSE"),
        ("List _, Nat → Nat", "E-SEARCH-QUERY"),
        ("List.filterr ?p ?xs = _", "E-UNKNOWN-FIELD"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(["search", query, "--json", "--cache-dir", "cache"])
            .current_dir(&dir)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        let err = String::from_utf8(output.stderr).unwrap();
        assert_eq!(output.status.code(), Some(2), "{query}: {err}");
        let report: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(report["error"]["code"], code, "{query}");
        assert!(!err.contains("checking the standard library"), "{err}");
        assert!(!dir.join("cache/check").exists(), "{query}");
    }
}

/// `search` in a project reads the files through the scan cache, as `check`
/// does (SW-4953), so a search leaves a scan entry behind.
#[test]
fn a_project_search_writes_the_scan_entry() {
    let dir = project("scan");
    // With the library's entries and no scan entry.
    let library = RunCache::new();
    let cache = PathBuf::from(library.flags()[1]);
    let empty = dir.join("empty");
    std::fs::create_dir_all(&empty).unwrap();
    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
            .args(args)
            .current_dir(&dir)
            .stdin(Stdio::null())
            .output()
            .expect("run stitchwort");
        // `cache-compare` exits 1 when the folders differ, as these do.
        String::from_utf8(output.stdout).unwrap()
    };
    run(&[
        "search",
        "Shape.scale _ _ = _",
        "--cache-dir",
        &cache.display().to_string(),
    ]);
    let out = run(&[
        "dev",
        "cache-compare",
        &cache.display().to_string(),
        &empty.display().to_string(),
    ]);
    let left_out = out
        .lines()
        .find(|l| l.starts_with("left out (build-specific): A "))
        .unwrap_or_default();
    assert!(left_out.contains(" 1 scan"), "{out}");
}

/// A project with a type, a `length` of its own, and a declaration that
/// doesn't check (so loading the project says so on stderr).
fn broken_project(name: &str) -> TempFolder {
    let dir = folder(name);
    std::fs::write(dir.join("stitchwort.yaml"), "# for the search tests\n").unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("src/probe.sw"),
        "namespace Probe\n\n\
         type Pair = | MkPair (n: Nat)\n\n\
         def length (p: Pair): Nat := p.n\n\n\
         def broken: Nat := true\n",
    )
    .unwrap();
    dir
}

#[test]
fn in_std_skips_the_project_when_the_query_names_nothing_it_declares() {
    let dir = broken_project("skip");
    // (A query naming `length` would load it: the project declares one.)
    let (code, report) = json(&dir, &["Nat → Nat → Nat", "--in", "Std"]);
    let (_, _, err) = search(&dir, &["Nat → Nat → Nat", "--in", "Std"]);
    assert_eq!(code, 0, "{err}");
    assert!(!names(&report).is_empty());
    // Not loaded, so its error isn't reported.
    assert!(!err.contains("doesn't check"), "{err}");
}

#[test]
fn in_std_loads_the_project_when_the_query_names_a_declaration_of_it() {
    let dir = broken_project("load");
    // A type of the project in the pattern, a lowercase name it declares
    // (the project's `length` is meant, not a hole), and a qualified one.
    for query in ["Pair → Nat", "length (_ ++ _)", "Probe.Pair → Nat"] {
        let (_, _, err) = search(&dir, &[query, "--in", "Std"]);
        assert!(err.contains("doesn't check"), "{query}: {err}");
    }
    // The lowercase name is the project's: not the hole it is without.
    let (code, report) = json(&dir, &["length (_ ++ _)", "--in", "Std"]);
    assert_eq!(code, 2, "{report}");
    // So is the type, which hides the library's `Pair` there (SW-4951):
    // the pattern elaborates rather than taking `Std.Pair`'s two arguments.
    let (_, report) = json(&dir, &["Pair → Nat", "--in", "Std"]);
    assert!(report.get("error").is_none(), "{report}");
}

#[test]
fn without_in_std_the_project_is_always_loaded() {
    let dir = broken_project("always");
    let (_, _, err) = search(
        &dir,
        &["List.length (_ ++ _)", "--in", "Std", "--in", "Probe"],
    );
    assert!(err.contains("doesn't check"), "{err}");
    let (_, _, err) = search(&dir, &["List.length (_ ++ _)"]);
    assert!(err.contains("doesn't check"), "{err}");
}

#[test]
fn duplicates_lists_the_theorems_a_library_lemma_already_states() {
    let dir = folder("duplicates");
    std::fs::write(dir.join("stitchwort.yaml"), "# for the search tests\n").unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("src/probe.sw"),
        "namespace Probe\n\nimport Std (Nat)\n\n\
         theorem myAddComm ∀ (a b: Nat): a + b = b + a := Nat.addComm a b\n\n\
         theorem mySum ∀ (a b c: Nat): a + b + c + 7 = 7 + c + b + a := arithmetic\n",
    )
    .unwrap();
    let (code, report) = json(&dir, &["--duplicates", "Probe"]);
    assert_eq!(code, 0, "{report}");
    assert_eq!(report["theorems"], 2, "{report}");
    let found = report["duplicates"].as_array().unwrap();
    assert_eq!(found.len(), 1, "{report}");
    assert_eq!(found[0]["theorem"], "Probe.myAddComm");
    assert!(found[0]["line"].as_u64().unwrap() > 0);
    let lemmas: Vec<&str> = (found[0]["lemmas"].as_array().unwrap().iter())
        .map(|l| l["name"].as_str().unwrap())
        .collect();
    assert!(lemmas.contains(&"Std.Nat.addComm"), "{lemmas:?}");
    // The text output names the theorem and the lemma, and exits 0.
    let (code, out, err) = search(&dir, &["--duplicates", "Probe"]);
    assert_eq!(code, 0, "{out}\n{err}");
    assert!(out.contains("Probe.myAddComm"), "{out}");
    assert!(out.contains("restates Std.Nat.addComm"), "{out}");
    assert!(!out.contains("mySum"), "{out}");
    assert!(out.contains("1 of 2 theorems in Probe restates"), "{out}");
}
