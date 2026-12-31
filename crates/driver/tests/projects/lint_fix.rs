//! `stitchwort lint --fix`'s engine (docs/proposals/lint.md §3): each
//! class's trial keeps exactly the hashes it promises, a fix its trial
//! refuses is left out and reported, `--fix=NAME` applies only that lint,
//! and an excluded file is never touched.
//!
//! The lints so far are all of the same-term class, so the other classes
//! are tried with fixes this file finds itself ([`lint_fix::fix_with`]),
//! each a textual rewrite with the class a lint of that kind would have.

use std::collections::BTreeMap;

use stitchwort_driver::declhash::DeclHash;
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::fixes;
use stitchwort_driver::lint_fix::{self, Candidate, Report, Selection};
use stitchwort_driver::live::{LiveProject, Progress};
use stitchwort_driver::live::{NewDiagnostic, Problems};
use stitchwort_elab::lint::{FixClass, Level};
use stitchwort_syntax::Severity;

const STACK: usize = 16 * 1024 * 1024;

fn project(files: &[(&str, &str)], config: &str) -> LiveProject {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let files: BTreeMap<String, String> = files
        .iter()
        .map(|(p, t)| (p.to_string(), t.to_string()))
        .collect();
    let mut live = LiveProject::new(session, "fixes", Some(config.to_string()), files);
    while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
    live
}

fn run<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    with_stack(STACK, f)
}

fn hashes(live: &LiveProject) -> BTreeMap<String, DeclHash> {
    (live.declaration_hashes().into_iter())
        .map(|d| (d.name.clone(), d))
        .collect()
}

/// The names whose content hash differs between `before` and `after`.
fn moved(before: &BTreeMap<String, DeclHash>, after: &BTreeMap<String, DeclHash>) -> Vec<String> {
    assert_eq!(
        before.keys().collect::<Vec<_>>(),
        after.keys().collect::<Vec<_>>()
    );
    (before.iter())
        .filter(|(name, d)| after[*name].hash != d.hash)
        .map(|(name, _)| name.clone())
        .collect()
}

/// A finder of one textual rewrite, `from` to `to` wherever `from` is in
/// the file `path`, as the lint `lint` of class `class`.
fn rewrite(
    lint: &'static str,
    class: FixClass,
    path: &'static str,
    from: &'static str,
    to: &'static str,
) -> impl Fn(&LiveProject) -> Vec<Candidate> {
    move |live: &LiveProject| {
        let Some(text) = live.text(path) else {
            return Vec::new();
        };
        (text.match_indices(from))
            .map(|(start, _)| {
                let line = text[..start].matches('\n').count() as u32;
                let column = (start - text[..start].rfind('\n').map_or(0, |i| i + 1)) as u32;
                Candidate {
                    lint,
                    class,
                    level: Level::Warning,
                    path: path.to_string(),
                    at: [line, column, line, column + from.len() as u32],
                    edits: vec![fixes::Edit {
                        range: [line, column, line, column + from.len() as u32],
                        new_text: to.to_string(),
                    }],
                }
            })
            .collect()
    }
}

fn applied(report: &Report) -> Vec<(&str, Option<&str>)> {
    (report.applied.iter())
        .map(|f| (f.lint, f.declaration.as_deref()))
        .collect()
}

const CONFIG: &str = "sources: [src]\n";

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

#[test]
fn a_same_term_fix_keeps_every_hash() {
    run(|| {
        // A declaration no fix touches keeps its layout, unformatted.
        let untidy = "def untidy:  Nat :=   1\n";
        let source = format!("{LAMBDAS}\n{untidy}");
        let mut live = project(&[("src/fixes.sw", &source)], CONFIG);
        let before = hashes(&live);
        let report = lint_fix::fix(&mut live, Selection::Unasked, &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(
            applied(&report),
            [("match-lambda", Some("costs")), ("matches", Some("adds"))]
        );
        let text = &report.after["src/fixes.sw"];
        assert!(
            text.contains(":=\n  operators.map (match\n    | Add => 1\n"),
            "{text}"
        );
        assert!(text.contains("operators.filter (matches | Add)"), "{text}");
        assert!(text.ends_with(untidy), "{text}");
        assert_eq!(moved(&before, &hashes(&live)), Vec::<String>::new());
    })
}

#[test]
fn fix_named_applies_only_that_lint() {
    run(|| {
        let mut live = project(&[("src/fixes.sw", LAMBDAS)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("matches"), &|_| true).expect("fixed");
        assert_eq!(applied(&report), [("matches", Some("adds"))]);
        let text = &report.after["src/fixes.sw"];
        assert!(text.contains("operators.map (op =>"), "{text}");
    })
}

#[test]
fn an_excluded_file_is_left_alone() {
    run(|| {
        let other = LAMBDAS.replace("namespace Fixes", "namespace Fixes.Other");
        let config = "sources: [src]\nlint:\n  exclude: [src/other.sw]\n";
        let mut live = project(
            &[("src/fixes.sw", LAMBDAS), ("src/other.sw", &other)],
            config,
        );
        let report = lint_fix::fix(&mut live, Selection::Unasked, &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(report.after.keys().collect::<Vec<_>>(), ["src/fixes.sw"]);
        assert_eq!(live.text("src/other.sw"), Some(other.as_str()));
        // A fix found there by other means is still never tried.
        let find = rewrite(
            "matches",
            FixClass::SameTerm,
            "src/other.sw",
            "(costs operators).sum",
            "(costs operators).sum + 0",
        );
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        assert!(
            report.applied.is_empty() && report.after.is_empty(),
            "{report:?}"
        );
    })
}

const NUMBERS: &str = "\
namespace Numbers

import Std (Nat, Eq)

def limit: Nat := 1 + 1

def double: Nat := limit * 2

def other: Nat := 7

theorem doubleIsFour: double = 4 := byComputing

theorem otherIsSeven: other = 7 := byComputing
";

/// SW-5356: a fix whose text wouldn't parse is skipped and reported, and the
/// run still writes the others.
#[test]
fn a_fix_whose_text_does_not_parse_is_skipped_and_the_rest_written() {
    run(|| {
        let mut live = project(&[("src/numbers.sw", NUMBERS)], CONFIG);
        let broken = rewrite(
            "test-same-term",
            FixClass::SameTerm,
            "src/numbers.sw",
            "1 + 1",
            "(1 +",
        );
        let good = rewrite(
            "test-same-term",
            FixClass::SameTerm,
            "src/numbers.sw",
            "other: Nat := 7",
            "other: Nat := (7)",
        );
        let find = move |live: &LiveProject| {
            let mut all = broken(live);
            all.extend(good(live));
            all
        };
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(applied(&report), [("test-same-term", Some("other"))]);
        let skipped: Vec<_> = (report.skipped.iter())
            .map(|f| (f.declaration.as_deref(), f.reason.as_str()))
            .collect();
        assert_eq!(skipped.len(), 1, "{skipped:?}");
        assert_eq!(skipped[0].0, Some("limit"));
        assert!(skipped[0].1.contains("doesn't parse"), "{skipped:?}");
    })
}

#[test]
fn a_same_statement_fix_moves_only_the_reproved_theorem() {
    run(|| {
        let flipped = "Eq.flipped (byComputing: 7 = other)";
        let source = NUMBERS.replace(
            "other = 7 := byComputing",
            &format!("other = 7 := {flipped}"),
        );
        let mut live = project(&[("src/numbers.sw", &source)], CONFIG);
        let before = hashes(&live);
        let find = rewrite(
            "test-proof",
            FixClass::SameStatement,
            "src/numbers.sw",
            "Eq.flipped (byComputing: 7 = other)",
            "byComputing",
        );
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(applied(&report), [("test-proof", Some("otherIsSeven"))]);
        let after = hashes(&live);
        assert_eq!(moved(&before, &after), ["Numbers.otherIsSeven"]);
        let name = "Numbers.otherIsSeven";
        assert_eq!(before[name].type_hash, after[name].type_hash);
    })
}

#[test]
fn a_convertible_fix_moves_only_the_edited_and_what_mentions_them() {
    run(|| {
        let mut live = project(&[("src/numbers.sw", NUMBERS)], CONFIG);
        let before = hashes(&live);
        let find = rewrite(
            "test-convertible",
            FixClass::Convertible,
            "src/numbers.sw",
            "1 + 1",
            "2",
        );
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(applied(&report), [("test-convertible", Some("limit"))]);
        let after = hashes(&live);
        assert_eq!(
            moved(&before, &after),
            ["Numbers.double", "Numbers.doubleIsFour", "Numbers.limit"]
        );
        for name in ["Numbers.limit", "Numbers.double"] {
            assert_eq!(before[name].type_hash, after[name].type_hash, "{name}");
        }
        // The fixed file is a golden both formatters keep as it is: the
        // Rust formatter's golden test, and `task fmt:twin` for the
        // self-hosted one (whose slices take this file).
        let golden = std::fs::read_to_string(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fmt/tests/it/golden/lint-fix-convertible.after.sw"
        ))
        .expect("the golden file");
        let golden: String = (golden.split_inclusive('\n'))
            .skip_while(|line| line.starts_with("--"))
            .collect();
        assert_eq!(report.after["src/numbers.sw"], golden);
    })
}

#[test]
fn a_fix_its_trial_refuses_is_left_out_and_reported() {
    run(|| {
        // Not convertible: without a theorem about it, the trial finds
        // `limit`'s meaning changed; with one, the theorem fails, and the
        // only fix tried is blamed.
        let unproved = NUMBERS.replace("theorem doubleIsFour: double = 4 := byComputing\n", "");
        for (source, reason) in [
            (
                unproved.as_str(),
                "its new term isn't convertible with the old",
            ),
            (
                NUMBERS,
                "fixing the convertible lints would cause an error in `doubleIsFour` \
                 (src/numbers.sw, line 11): `byComputing` can't prove this",
            ),
        ] {
            let mut live = project(&[("src/numbers.sw", source)], CONFIG);
            let before = hashes(&live);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/numbers.sw",
                "1 + 1",
                "3",
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            assert!(report.clean(), "{report:?}");
            assert!(
                report.applied.is_empty() && report.after.is_empty(),
                "{report:?}"
            );
            let refused: Vec<_> = (report.refused.iter())
                .map(|f| (f.lint, f.declaration.as_deref(), f.reason.as_str()))
                .collect();
            assert_eq!(refused, [("test-convertible", Some("limit"), reason)]);
            assert_eq!(live.text("src/numbers.sw"), Some(source));
            assert_eq!(moved(&before, &hashes(&live)), Vec::<String>::new());
        }
    })
}

/// SW-5264: lines reported are those of the file as the run found it, also
/// for a fix found, applied or refused in a text an earlier round changed.
#[test]
fn lines_are_reported_against_the_file_the_run_found() {
    run(|| {
        let mut live = project(&[("src/numbers.sw", NUMBERS)], CONFIG);
        // The same-term fix adds a line above everything else; the
        // convertible one, tried in a later round, changes `other`'s value
        // and is refused.
        let imports = rewrite(
            "test-same",
            FixClass::SameTerm,
            "src/numbers.sw",
            "import Std (Nat, Eq)",
            "import Std (Nat)\nimport Std (Eq)",
        );
        let value = rewrite(
            "test-convertible",
            FixClass::Convertible,
            "src/numbers.sw",
            ":= 7",
            ":= 8",
        );
        let find = move |live: &LiveProject| [imports(live), value(live)].concat();
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        let lines = |fixes: &[lint_fix::Fixed]| -> Vec<(&'static str, u32)> {
            fixes.iter().map(|f| (f.lint, f.line)).collect()
        };
        assert_eq!(lines(&report.applied), [("test-same", 3)], "{report:?}");
        assert_eq!(
            lines(&report.refused),
            [("test-convertible", 9)],
            "{report:?}"
        );
    })
}

#[test]
fn a_proved_equal_fix_is_applied_only_when_its_lint_is_named() {
    run(|| {
        let mut live = project(&[("src/numbers.sw", NUMBERS)], CONFIG);
        // `double` is `limit * 2` by a theorem about `*`, not by the
        // definition of `double`; as a proved-equal fix, the trial asks
        // only that nothing new is reported. A broken proof would be:
        // `limit * 3` makes `doubleIsFour` fail, and is refused.
        let good = rewrite(
            "test-proved",
            FixClass::ProvedEqual,
            "src/numbers.sw",
            "limit * 2",
            "2 * limit",
        );
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &good).expect("fixed");
        assert!(
            report.applied.is_empty() && report.after.is_empty(),
            "{report:?}"
        );
        let before = hashes(&live);
        let report =
            lint_fix::fix_with(&mut live, Selection::Named("test-proved"), &good).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(applied(&report), [("test-proved", Some("double"))]);
        assert_eq!(
            moved(&before, &hashes(&live)),
            ["Numbers.double", "Numbers.doubleIsFour"]
        );
        let bad = rewrite(
            "test-proved",
            FixClass::ProvedEqual,
            "src/numbers.sw",
            "2 * limit",
            "3 * limit",
        );
        let report =
            lint_fix::fix_with(&mut live, Selection::Named("test-proved"), &bad).expect("fixed");
        assert!(report.applied.is_empty(), "{report:?}");
        assert_eq!(report.refused.len(), 1, "{report:?}");
        assert_eq!(report.refused[0].declaration.as_deref(), Some("double"));
    })
}

#[test]
fn a_fix_in_a_theorem_statement_is_skipped() {
    run(|| {
        let mut live = project(&[("src/numbers.sw", NUMBERS)], CONFIG);
        let find = rewrite(
            "test-convertible",
            FixClass::Convertible,
            "src/numbers.sw",
            "double = 4",
            "double = 2 + 2",
        );
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        assert!(
            report.applied.is_empty() && report.after.is_empty(),
            "{report:?}"
        );
        assert_eq!(report.skipped.len(), 1, "{report:?}");
        assert_eq!(
            report.skipped[0].declaration.as_deref(),
            Some("doubleIsFour")
        );
    })
}

const VALUES: &str = "\
namespace Values

import Std (List, Nat, Bool, Set, Option)

def distinct (numbers: List Nat): Set Nat := Set.fromList numbers

def isDone (done: Bool): Bool := done == True

def noneLeft (items: List Nat): Bool := items.length == 0

def bump (found: Option Nat): Option Nat :=
  let held := found
  match held with
    | None => None
    | Some n => Some (n + 1)

def other: Nat := 7
";

/// What `lint --fix=NAME` (or, with none, `--fix`) does to `VALUES`: the
/// fixes it applies, the declarations whose hashes moved, and the text.
fn fix_values(selection: Selection) -> (Vec<String>, Vec<String>, Vec<String>, String) {
    let mut live = project(&[("src/values.sw", VALUES)], CONFIG);
    let before = hashes(&live);
    let report = lint_fix::fix(&mut live, selection, &|_| true).expect("fixed");
    assert!(report.clean(), "{report:?}");
    let applied = (report.applied.iter())
        .map(|f| format!("{} {}", f.lint, f.declaration.as_deref().unwrap_or("")))
        .collect();
    let refused = (report.refused.iter())
        .map(|f| {
            format!(
                "{} {}: {}",
                f.lint,
                f.declaration.as_deref().unwrap_or(""),
                f.reason
            )
        })
        .collect();
    let text = live.text("src/values.sw").expect("the file").to_string();
    (applied, refused, moved(&before, &hashes(&live)), text)
}

#[test]
fn to_set_is_a_convertible_fix_that_moves_only_its_declaration() {
    run(|| {
        // The one lint of these four that `--fix` applies unasked.
        let (applied, refused, moved, text) = fix_values(Selection::Unasked);
        assert_eq!(applied, ["to-set distinct"]);
        assert!(refused.is_empty(), "{refused:?}");
        assert_eq!(moved, ["Values.distinct"]);
        assert!(
            text.contains("def distinct (numbers: List Nat): Set Nat := numbers.toSet"),
            "{text}"
        );
        assert!(text.contains("done == True"), "{text}");
    })
}

#[test]
fn bool_compare_and_is_empty_are_proved_equal_fixes_applied_when_named() {
    run(|| {
        let (applied, refused, moved, text) = fix_values(Selection::Named("bool-compare"));
        assert_eq!(applied, ["bool-compare isDone"]);
        assert!(refused.is_empty(), "{refused:?}");
        assert_eq!(moved, ["Values.isDone"]);
        assert!(
            text.contains("def isDone (done: Bool): Bool := done\n"),
            "{text}"
        );
        let (applied, refused, moved, text) = fix_values(Selection::Named("is-empty"));
        assert_eq!(applied, ["is-empty noneLeft"]);
        assert!(refused.is_empty(), "{refused:?}");
        assert_eq!(moved, ["Values.noneLeft"]);
        assert!(text.contains("items.isEmpty"), "{text}");
    })
}

#[test]
fn option_map_is_a_convertible_fix_the_trial_decides_by_the_case_trees() {
    run(|| {
        // `found.map (n => n + 1)` is the `match` by unfolding `Option.map`;
        // the trial walks the `match`'s case tree and `Option.map`'s side by
        // side (SW-5248).
        // (Not `fix_values`: its `moved` needs the same declarations, and
        // `bump`'s equations go with its `match`.)
        let mut live = project(&[("src/values.sw", VALUES)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("option-map"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(report.applied.len(), 1, "{report:?}");
        let text = live.text("src/values.sw").expect("the file");
        assert!(text.contains("held.map (n => "), "{text}");
    })
}

const NUMBER_MATCH: &str = "\
namespace Numbers

import Std (Nat, Option)

type Registers = { a: Nat, b: Nat }

def combo (registers: Registers) (operand: Nat): Option Nat :=
  if operand ≤ 3 then Some operand
  else
    match operand with
      | 4 => Some registers.a
      | 5 => Some registers.b
      | _ => None
";

/// `match-some` on a `match` with number patterns (`4 => …`, whose case
/// tree is a `NumCase`) after an `if`: the trial finds the clause form
/// convertible, as it does for constructor patterns (SW-6869).
#[test]
fn match_some_on_number_patterns_is_a_convertible_fix() {
    run(|| {
        let mut live = project(&[("src/numbers.sw", NUMBER_MATCH)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("match-some"), &|_| true).expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(
            applied(&report),
            [("match-some", Some("combo"))],
            "{report:?}"
        );
        let text = live.text("src/numbers.sw").expect("the file");
        assert!(text.contains("|> match some"), "{text}");
    })
}

/// A rewrite of that `match` that gives another value for one number, or
/// drops one, is still refused (SW-6869).
#[test]
fn the_convertible_trial_refuses_a_wrong_rewrite_of_a_number_match() {
    run(|| {
        let from = "      | 5 => Some registers.b\n";
        let wrong = [
            "      | 5 => Some registers.a\n",
            "      | 6 => Some registers.b\n",
            "",
        ];
        let mut accepted = Vec::new();
        for to in wrong {
            let mut live = project(&[("src/numbers.sw", NUMBER_MATCH)], CONFIG);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/numbers.sw",
                from,
                to,
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            if !report.applied.is_empty() || live.text("src/numbers.sw") != Some(NUMBER_MATCH) {
                accepted.push(to);
            }
        }
        assert!(accepted.is_empty(), "{accepted:?}");
    })
}

const OPTION_SOME_RECORD: &str = "\
namespace Records

import Std (Nat, Option)

type Pair = { first: Nat, second: Nat }

def second (x y: Option Nat): Option Pair :=
  let one :=
    match x with
      | Some n => Some { first = n, second = 0 }
      | None => None
  let two :=
    match y with
      | Some m =>
        Some {
          first = 0,
          second = m
        }
      | None => None
  one.orElse two
";

/// `option-map` where the `Some` arm is `Some { … }`: the fix writes `.map`
/// with the record as the lambda's body (SW-6863).
#[test]
fn option_map_writes_map_for_a_some_with_a_record() {
    run(|| {
        let mut live = project(&[("src/records.sw", OPTION_SOME_RECORD)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("option-map"), &|_| true).expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(report.applied.len(), 2, "{report:?}");
        let text = live.text("src/records.sw").expect("the file");
        assert!(
            text.contains("x.map (n => { first = n, second = 0 })"),
            "{text}"
        );
        assert!(!text.contains("flatMap"), "{text}");
    })
}

const STEPS: &str = "\
namespace Steps

import Std (Bool, Nat, Option)

def next (n: Nat): Option Nat := match n with
  | 0 => None
  | Succ k => Some k

def small (n: Nat): Option Nat :=
  let base := n
  match next base with
    | Some k => if k == 3 then Some k else None
    | None => None

def wrongSmall (n: Nat): Option Nat :=
  let base := n
  match next base with
    | Some k => Some (k + 1)
    | None => None
";

/// Every option-map hint is fixed, refused or skipped, and a `match` whose
/// `Some` arm has its own `if` (a case tree under the `Some` arm) is
/// convertible with `Option.flatMap` (SW-5248).
#[test]
fn every_option_map_hint_is_accounted_for() {
    run(|| {
        let mut live = project(&[("src/steps.sw", STEPS)], CONFIG);
        let hints = live
            .lint_findings()
            .iter()
            .filter(|f| f.lint.name == "option-map")
            .count();
        assert_eq!(hints, 2);
        let report =
            lint_fix::fix(&mut live, Selection::Named("option-map"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        let text = report
            .after
            .get("src/steps.sw")
            .map_or(STEPS, |t| t.as_str());
        assert!(text.contains("(next base).flatMap"), "{text}");
        assert!(text.contains("(next base).map (k => "), "{text}");
        let accounted = report.applied.len() + report.skipped.len() + report.refused.len();
        assert_eq!(accounted, hints, "{report:?}");
        assert!(report.refused.is_empty(), "{report:?}");
        assert!(report.skipped.is_empty(), "{report:?}");
    })
}

/// Scrutinees are parameters here: a `match` on a call is lifted to a helper
/// whose name the rewrite keeps, which the trial doesn't tell apart yet
/// (SW-5263).
const WRONG_REWRITES: &str = "\
namespace Wrong

import Std (Bool, Nat, Option)

def bumped (o: Option Nat) (p: Option Nat): Option Nat :=
  match o with | None => None | Some k => Some (k + 1)

def small (o: Option Nat) (p: Option Nat): Option Nat :=
  match o with | Some k => if k == 3 then Some k else None | None => None
";

/// The convertible trial refuses a rewrite of a `match` whose case tree
/// differs from the `match`'s, and accepts the right one (SW-5248, F3): each
/// of these is what `conv_open_bodies` must tell apart.
#[test]
fn the_convertible_trial_refuses_a_rewrite_with_another_case_tree() {
    run(|| {
        let bumped = "match o with | None => None | Some k => Some (k + 1)";
        let small = "match o with | Some k => if k == 3 then Some k else None | None => None";
        let cases: [(&'static str, &'static str, bool); 6] = [
            (bumped, "o.map (k => k + 1)", true),
            (
                small,
                "o.flatMap (k => if k == 3 then Some k else None)",
                true,
            ),
            // The arms swapped.
            (
                bumped,
                "match o with | None => Some 0 | Some _ => None",
                false,
            ),
            // `Some (f x)` against `map g`.
            (bumped, "o.map (k => k + 2)", false),
            // Another scrutinee.
            (bumped, "p.map (k => k + 1)", false),
            // The leaf's own case tests another number.
            (
                small,
                "o.flatMap (k => if k == 4 then Some k else None)",
                false,
            ),
        ];
        for (from, to, ok) in cases {
            let mut live = project(&[("src/wrong.sw", WRONG_REWRITES)], CONFIG);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/wrong.sw",
                from,
                to,
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            if ok {
                assert_eq!(report.applied.len(), 1, "{to}: {report:?}");
                assert!(report.refused.is_empty(), "{to}: {report:?}");
            } else {
                assert!(report.applied.is_empty(), "{to}: {report:?}");
                assert_eq!(report.refused.len(), 1, "{to}: {report:?}");
                assert_eq!(
                    report.refused[0].reason, "its new term isn't convertible with the old",
                    "{to}"
                );
                assert_eq!(live.text("src/wrong.sw"), Some(WRONG_REWRITES));
            }
        }
    })
}

const FAILING: &str = "\
namespace Failing

import Std (Fail, List, Nat, Option)

def firstBig (xs: List Nat): {Fail} Nat :=
  let limit := 9
  match xs |> .find (n => n > limit) with
    | Some big => big
    | None => Fail.fail \"no big number\"

def headOfMap (xs: List Nat) (f: Nat -> Nat): {Fail} Nat :=
  let g := f
  match xs.map g |> .head with
    | Some n => n
    | None => Fail.fail \"empty\"

def bumped (xs: List Nat) (f: Nat -> Nat): {Fail} Option Nat :=
  let g := f
  match xs.map g |> .head with
    | None => None
    | Some n => Some (n + 1)
";

/// A definition with an ability row computes as `Done` of its result, and a
/// call of a library function open in its row (`List.find`) is bound before
/// the `match`: the trial reads both, so `or-fail` and `option-map` are
/// applied there, and a wrong rewrite of the same `match` is still refused
/// (SW-6039).
#[test]
fn the_convertible_trial_reads_a_match_on_a_library_call_in_a_fail_definition() {
    run(|| {
        for (lint, written) in [
            ("or-fail", ".orFail \"no big number\""),
            ("or-fail", ".orFail \"empty\""),
            ("option-map", ".map (n => n + 1)"),
        ] {
            let mut live = project(&[("src/failing.sw", FAILING)], CONFIG);
            let report =
                lint_fix::fix(&mut live, Selection::Named(lint), &|_| true).expect("fixed");
            assert!(report.refused.is_empty(), "{lint}: {report:?}");
            assert!(!report.applied.is_empty(), "{lint}: {report:?}");
            let text = live.text("src/failing.sw").expect("the file");
            assert!(text.contains(written), "{lint}: {text}");
        }
        for (from, to) in [
            (
                "Some big => big\n    | None => Fail.fail \"no big number\"",
                "Some big => big\n    | None => Fail.fail \"another\"",
            ),
            ("Some (n + 1)", "Some (n + 2)"),
            // A failing path removed.
            ("None => Fail.fail \"no big number\"", "None => 0"),
        ] {
            let mut live = project(&[("src/failing.sw", FAILING)], CONFIG);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/failing.sw",
                from,
                to,
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            assert!(report.applied.is_empty(), "{to}: {report:?}");
            assert_eq!(live.text("src/failing.sw"), Some(FAILING));
        }
    })
}

const HELPER_REWRITES: &str = "\
namespace Helpers

import Std (Bool, Nat, Option)

def pick (o: Option Nat) (k: Nat): Option Nat := if k == 0 then None else o

def overCall (o: Option Nat) (k: Nat): Option Nat :=
  match pick o k with | None => None | Some n => Some (n + 1)

def inHelper (o: Option Nat) (k: Nat): Option Nat :=
  if k == 3 then None else match pick o k with
    | Some n => match n with
      | 3 => None
      | _ => Some n
    | None => Some 0

def Score: Type := Nat

type Crate = { score: Score, found: Option Nat }

def Crate.bump (c: Crate): Option Nat :=
  match c.found with | None => None | Some k => Some (k + 2)
";

/// A wrong rewrite of a `match` that is lifted to a helper (a `match` on a
/// call, or one after an `if`) is refused: the trial reads the helper by
/// its old body and its new one, never by name (SW-5263).
#[test]
fn the_convertible_trial_checks_a_rewrite_inside_a_match_helper() {
    run(|| {
        let cases: [(&'static str, &'static str, bool); 3] = [
            // The arms swapped, in a `match` on a call.
            (
                "match pick o k with | None => None | Some n => Some (n + 1)",
                "match pick o k with | None => Some 0 | Some n => None",
                false,
            ),
            // The right rewrite of the same `match`.
            (
                "match pick o k with | None => None | Some n => Some (n + 1)",
                "(pick o k).map (n => n + 1)",
                true,
            ),
            // Another leaf, inside the helper of a `match` after an `if`.
            ("| 3 => None", "| 3 => Some 9", false),
        ];
        for (from, to, ok) in cases {
            let mut live = project(&[("src/helpers.sw", HELPER_REWRITES)], CONFIG);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/helpers.sw",
                from,
                to,
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            if ok {
                assert_eq!(report.applied.len(), 1, "{to}: {report:?}");
                assert!(report.refused.is_empty(), "{to}: {report:?}");
            } else {
                assert!(report.applied.is_empty(), "{to}: {report:?}");
                assert_eq!(report.refused.len(), 1, "{to}: {report:?}");
                assert_eq!(live.text("src/helpers.sw"), Some(HELPER_REWRITES));
            }
        }
    })
}

const LOCAL_FUNCTION: &str = "\
namespace Locals

import Std (Nat, Option)

def pick (o: Option Nat) (k: Nat): Option Nat := if k == 0 then None else o

def twice (k: Nat) (o: Option Nat): Option Nat :=
  def step (s: Option Nat): Option Nat :=
    match pick s k with | None => None | Some n => Some (n + k)
  step (step o)
";

/// A rewrite inside a local function (a `def` in a body, lifted to
/// `twice.step`, which holds a lifted `match` helper of its own) is judged
/// by terms like one in a top-level definition: the right one is accepted,
/// a wrong one refused (SW-5280).
#[test]
fn the_convertible_trial_checks_a_rewrite_inside_a_local_function() {
    run(|| {
        let cases: [(&'static str, &'static str, bool); 2] = [
            (
                "match pick s k with | None => None | Some n => Some (n + k)",
                "match pick s k with | None => Some 0 | Some n => None",
                false,
            ),
            (
                "match pick s k with | None => None | Some n => Some (n + k)",
                "(pick s k).map (n => n + k)",
                true,
            ),
        ];
        for (from, to, ok) in cases {
            let mut live = project(&[("src/locals.sw", LOCAL_FUNCTION)], CONFIG);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/locals.sw",
                from,
                to,
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            if ok {
                assert_eq!(report.applied.len(), 1, "{to}: {report:?}");
                assert!(report.refused.is_empty(), "{to}: {report:?}");
            } else {
                assert!(report.applied.is_empty(), "{to}: {report:?}");
                assert_eq!(report.refused.len(), 1, "{to}: {report:?}");
                assert_eq!(live.text("src/locals.sw"), Some(LOCAL_FUNCTION));
            }
        }
    })
}

const MATCH_SHAPES: &str = "\
namespace Shapes

import Std (Bool, List, Nat, Option)

def pick (o: Option Nat) (k: Nat): Option Nat := if k == 0 then None else o

def afterIf (xs: List Nat) (s: Option Nat) (k: Nat): Option Nat :=
  if xs.isEmpty then None else match pick s k with | Some v => Some (v + 1) | None => None

def inArgument (xs: List Nat) (s: Option Nat) (k: Nat): Option Nat :=
  def go (ys: List Nat) (o: Option Nat): Option Nat :=
    match ys with
      | [] => o
      | [_, ..rest] => go rest (match pick o k with | Some v => Some (v + k) | None => None)
  go xs s
";

/// Two shapes of `match` on a call that the trial compares: one after an
/// `if` on a call (`xs.isEmpty`, SW-5279), and one in an argument of a
/// call (`go (match …)` in a recursive local function, SW-6549). The right
/// rewrite of each is accepted and a wrong one refused.
#[test]
fn the_convertible_trial_reads_a_match_after_an_if_or_in_an_argument() {
    run(|| {
        let after_if = "match pick s k with | Some v => Some (v + 1) | None => None";
        let in_argument = "match pick o k with | Some v => Some (v + k) | None => None";
        let cases: [(&'static str, &'static str, bool); 9] = [
            (after_if, "(pick s k).map (v => v + 1)", true),
            (in_argument, "(pick o k).map (v => v + k)", true),
            // `Some (f v)` against `map g`.
            (after_if, "(pick s k).map (v => v + 2)", false),
            (in_argument, "(pick o k).map (v => v + 1)", false),
            // The results of the arms exchanged.
            (
                after_if,
                "match pick s k with | Some v => None | None => Some 1",
                false,
            ),
            (
                in_argument,
                "match pick o k with | Some v => None | None => Some k",
                false,
            ),
            // Another scrutinee.
            (after_if, "(pick s 1).map (v => v + 1)", false),
            (in_argument, "o.map (v => v + k)", false),
            // Another result of the `if`.
            (
                "if xs.isEmpty then None else match",
                "if xs.isEmpty then Some 0 else match",
                false,
            ),
        ];
        let mut wrong = Vec::new();
        for (from, to, ok) in cases {
            let mut live = project(&[("src/shapes.sw", MATCH_SHAPES)], CONFIG);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/shapes.sw",
                from,
                to,
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            let accepted = report.applied.len() == 1 && report.refused.is_empty();
            let refused = report.applied.is_empty()
                && report.refused.len() == 1
                && live.text("src/shapes.sw") == Some(MATCH_SHAPES);
            if (ok && !accepted) || (!ok && !refused) {
                wrong.push(format!("{to}: {report:?}"));
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    })
}

const RECURSIVE_GROUP: &str = "\
namespace Group

import Std (Bool, List, Nat)

def countDown (n: Nat) (xs: List Nat): Bool :=
  match n with
    | 0 => False
    | Succ k => xs.any (x => match x with | 0 => countDown k xs | _ => False)
";

/// A `match` in a definition of a recursive group, rewritten as a clause
/// lambda whose lifted helper calls back into the group: the trial opens
/// the helper's call once to compare its tree with the `match`'s, so the
/// `matches` fix is accepted, and a rewrite that changes what the
/// definition gives is still refused (SW-6550).
#[test]
fn the_convertible_trial_opens_a_helper_that_joins_a_recursive_group() {
    run(|| {
        let mut live = project(&[("src/group.sw", RECURSIVE_GROUP)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("matches"), &|_| true).expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(
            applied(&report),
            [("matches", Some("countDown"))],
            "{report:?}"
        );
        let text = live.text("src/group.sw").expect("the file");
        assert!(
            text.contains("xs.any (matches | 0 => countDown k xs)"),
            "{text}"
        );
        let from = "x => match x with | 0 => countDown k xs | _ => False";
        let mut wrong = Vec::new();
        for to in [
            // Another leaf, a recursive call, or another tree, each behind
            // the helper's call.
            "matches | 0 => !countDown k xs",
            "matches | 0 => countDown k []",
            "matches | 1 => countDown k xs",
        ] {
            let mut live = project(&[("src/group.sw", RECURSIVE_GROUP)], CONFIG);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/group.sw",
                from,
                to,
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            let refused = report.applied.is_empty()
                && report.refused.len() == 1
                && report.refused[0].reason == "its new term isn't convertible with the old"
                && live.text("src/group.sw") == Some(RECURSIVE_GROUP);
            if !refused {
                wrong.push(format!("{to}: {report:?}"));
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    })
}

/// A user-written declaration named under another (the method
/// `Crate.bump` under the type `Crate`) isn't generated from it: a wrong
/// rewrite of it is refused even when its owner is accepted in the same
/// trial, here because the type's hash moved with `Score`'s (SW-5263).
#[test]
fn the_convertible_trial_checks_a_declaration_named_under_an_accepted_one() {
    run(|| {
        let mut live = project(&[("src/helpers.sw", HELPER_REWRITES)], CONFIG);
        let right = rewrite(
            "test-convertible",
            FixClass::Convertible,
            "src/helpers.sw",
            "Type := Nat",
            "Type := ((t: Type) => t) Nat",
        );
        let wrong = rewrite(
            "test-convertible",
            FixClass::Convertible,
            "src/helpers.sw",
            "Some (k + 2)",
            "Some (k + 3)",
        );
        let find = |live: &LiveProject| {
            let mut out = right(live);
            out.extend(wrong(live));
            out
        };
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        let text = live.text("src/helpers.sw").expect("there");
        assert!(text.contains("Some (k + 2)"), "{report:?}");
        assert_eq!(report.refused.len(), 1, "{report:?}");
    })
}

#[test]
fn fix_takes_a_comma_list_and_names_an_unknown_one() {
    let lints = lint_fix::named_list("option-map, to-set,option-map").expect("a list");
    let names: Vec<_> = lints.iter().map(|lint| lint.name).collect();
    assert_eq!(names, ["option-map", "to-set"]);
    let error = lint_fix::named_list("option-map,no-such-lint").expect_err("unknown");
    assert!(error.contains("`no-such-lint` isn't a lint"), "{error}");
}

/// SW-8790: `lint` prints `[L-UNUSED-IMPORT]`, so that is a name a reader has.
#[test]
fn fix_takes_the_code_that_lint_prints() {
    let lints = lint_fix::named_list("L-UNUSED-IMPORT,unused-import").expect("a code");
    let names: Vec<_> = lints.iter().map(|lint| lint.name).collect();
    assert_eq!(names, ["unused-import"]);
    // Elsewhere a lint has its name only, and the code leads to it.
    assert_eq!(
        stitchwort_elab::lint::nearest("L-UNUSED-IMPORT"),
        Some("unused-import")
    );
}

const KEYS: &str = "\
namespace Keys

import Std (Bool, Int, List, Nat, Ord)

type Cube = { coordinates: List Int }

instance Cube.instOrd: Ord Cube := Ord.byKey (cube => cube.coordinates) (a b same => Cube.ext a b same)

def spin (n: Nat) (smaller: Bool): Bool := match n with
  | 0 => smaller
  | Succ k => spin k ({ coordinates = [1] } < { coordinates = [k.toInt] })

def answer: Bool := spin 1000000000 (smaller := False)
";

#[test]
fn a_convertible_fix_never_runs_what_uses_its_declaration() {
    run(|| {
        // `answer` uses the instance, so its hash moves with it, but its
        // term is the same: the trial once evaluated both bodies to compare
        // them, running a billion comparisons (SW-5203).
        let mut live = project(&[("src/keys.sw", KEYS)], CONFIG);
        let before = hashes(&live);
        let report =
            lint_fix::fix(&mut live, Selection::Named("method-section"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(applied(&report), [("method-section", Some("Cube.instOrd"))]);
        assert!(
            report.after["src/keys.sw"].contains("Ord.byKey (.coordinates)"),
            "{:?}",
            report.after
        );
        assert_eq!(
            moved(&before, &hashes(&live)),
            [
                "Keys.Cube.instOrd",
                "Keys.answer",
                "Keys.spin",
                "Keys.spin.eq1",
                "Keys.spin.eq2",
                "Keys.spin.induct"
            ]
        );
    })
}

const LONG: &str = "\
namespace Long

import Std (Nat)

def slow (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k => slow k + 1

def answer: Nat := slow 1000000000
";

#[test]
fn a_convertible_comparison_that_runs_out_of_steps_says_so() {
    run(|| {
        // The new body is `slow 999999999 + 1`: the same number, but only
        // by running a billion steps, which the comparison's limits cut
        // short (SW-5219). That is not "isn't convertible".
        let mut live = project(&[("src/long.sw", LONG)], CONFIG);
        let find = rewrite(
            "test-convertible",
            FixClass::Convertible,
            "src/long.sw",
            "slow 1000000000",
            "slow 999999999 + 1",
        );
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        assert!(report.applied.is_empty(), "{report:?}");
        let reasons: Vec<&str> = report.refused.iter().map(|f| f.reason.as_str()).collect();
        assert_eq!(reasons.len(), 1, "{report:?}");
        assert!(reasons[0].contains("ran out of steps"), "{reasons:?}");
        assert!(!reasons[0].contains("isn't convertible"), "{reasons:?}");
    })
}

const POCKET: &str = "\
namespace Pocket

import Std (Int, List, Nat, Ord, Set)

type Cube = { coordinates: List Int }

instance Cube.instOrd: Ord Cube := Ord.byKey (cube => cube.coordinates) (a b same => Cube.ext a b same)

type Pocket = { active: Set Cube }

type Grid = { cells: List Cube, size: Int }
";

#[test]
fn a_data_type_whose_hash_moved_with_the_instance_it_mentions_is_accepted() {
    run(|| {
        // `Pocket` holds a `Set Cube`, whose type argument is the instance,
        // so its hash moves with the edited instance while its terms stay
        // the same (SW-5218). `Grid` doesn't mention the instance.
        let mut live = project(&[("src/pocket.sw", POCKET)], CONFIG);
        let before = hashes(&live);
        let report =
            lint_fix::fix(&mut live, Selection::Named("method-section"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(applied(&report), [("method-section", Some("Cube.instOrd"))]);
        let moved = moved(&before, &hashes(&live));
        assert!(
            moved.contains(&"Pocket.Cube.instOrd".to_string()),
            "{moved:?}"
        );
        assert!(moved.contains(&"Pocket.Pocket".to_string()), "{moved:?}");
        assert!(!moved.contains(&"Pocket.Grid".to_string()), "{moved:?}");
    })
}

#[test]
fn a_data_type_whose_own_fields_change_is_still_refused() {
    run(|| {
        // A fix that edits a field's type changes what the data type means,
        // whatever else its hash moved with (SW-5218).
        let mut live = project(&[("src/pocket.sw", POCKET)], CONFIG);
        let before = hashes(&live);
        let find = rewrite(
            "test-convertible",
            FixClass::Convertible,
            "src/pocket.sw",
            "size: Int",
            "size: Nat",
        );
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        assert!(report.applied.is_empty(), "{report:?}");
        assert_eq!(report.refused.len(), 1, "{report:?}");
        assert_eq!(report.refused[0].declaration.as_deref(), Some("Grid"));
        assert_eq!(
            report.refused[0].reason,
            "its new term isn't convertible with the old"
        );
        assert_eq!(live.text("src/pocket.sw"), Some(POCKET));
        assert_eq!(moved(&before, &hashes(&live)), Vec::<String>::new());
    })
}

const CALLS: &str = "\
namespace Calls

import Std (List, Nat, Bool, Set)

def window (items: List Nat) (atLeast: Nat) (atMost: Nat) (loop: Bool): Nat :=
  if loop then items.length + atLeast else atMost

def read (items: List Nat): Nat := window items 1 3 False

def distinct (seen: Set Nat) (found: List Nat): List Nat -> List Nat
  | [] => found.reverse
  | [x, ..xs] =>
    if seen.contains x then distinct seen found xs
    else distinct (seen.insert x) [x, ..found] xs
";

#[test]
fn naming_arguments_keeps_every_hash() {
    run(|| {
        let mut live = project(&[("src/calls.sw", CALLS)], CONFIG);
        let before = hashes(&live);
        let report = lint_fix::fix(&mut live, Selection::Named("named-arguments"), &|_| true)
            .expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(applied(&report), [("named-arguments", Some("read"))]);
        let text = &report.after["src/calls.sw"];
        assert!(
            text.contains("window items (atLeast := 1) (atMost := 3) (loop := False)"),
            "{text}"
        );
        assert_eq!(moved(&before, &hashes(&live)), Vec::<String>::new());
    })
}

#[test]
fn insert_new_passes_its_trial_and_is_only_applied_when_named() {
    run(|| {
        let mut live = project(&[("src/calls.sw", CALLS)], CONFIG);
        // A hint's fix, proved equal: not applied by a plain `--fix`.
        let report = lint_fix::fix(&mut live, Selection::Unasked, &|_| true).expect("fixed");
        assert!(report.applied.is_empty(), "{report:?}");
        let before = hashes(&live);
        let report =
            lint_fix::fix(&mut live, Selection::Named("insert-new"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(applied(&report), [("insert-new", Some("distinct"))]);
        let text = &report.after["src/calls.sw"];
        assert!(text.contains("match seen.insertNew x with"), "{text}");
        assert!(
            text.contains("| Some seen => distinct seen [x, ..found] xs"),
            "{text}"
        );
        // The `match` makes helper declarations of its own, so the sets of
        // names differ: of those in both, only the edited one moved.
        let after = hashes(&live);
        let moved: Vec<&String> = (before.iter())
            .filter(|(name, d)| after.get(*name).is_some_and(|a| a.hash != d.hash))
            .map(|(name, _)| name)
            .collect();
        assert!(
            moved.iter().all(|n| n.starts_with("Calls.distinct")) && !moved.is_empty(),
            "{moved:?}"
        );
        assert!(
            !moved
                .iter()
                .any(|n| n.contains("read") || n.contains("window"))
        );
    })
}

const RANGES: &str = "\
namespace Ranges

import Std (List, Nat)

def widths (width: Nat): List Nat :=
  List.range 0 ((width + 1) / 5)
    |> .map (i => i)
";

#[test]
fn range_fix_brackets_an_operand_whose_span_starts_inside_brackets() {
    run(|| {
        // The end operand's span starts after its opening bracket but keeps
        // the closing one: taken as written it would lose a `(`, and
        // `0 ..< width + 1) / 5` doesn't parse, so the trial refused the fix.
        let mut live = project(&[("src/ranges.sw", RANGES)], CONFIG);
        let before = hashes(&live);
        let report = lint_fix::fix(&mut live, Selection::Named("range"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(applied(&report), [("range", Some("widths"))]);
        let text = &report.after["src/ranges.sw"];
        assert!(text.contains("0 ..< (width + 1) / 5"), "{text}");
        assert!(text.contains("|> .map (i => i)"), "{text}");
        assert_eq!(moved(&before, &hashes(&live)), Vec::<String>::new());
    })
}

const STATEMENTS: &str = "\
namespace Statements

import Std (Nat, Set, Eq, Bool)

def seen: Set Nat := Set.empty

theorem notSeen ∀ (key: Nat) (held: seen.contains key = True): seen.contains key = True := held

theorem addZero ∀ (m: Nat): m = m -> (n: Nat) -> n + 0 = n := same n => byComputing
";

/// The same-term fixes that respell a statement (`L-MEMBERSHIP`,
/// `L-FORALL-ARROW`) are applied; their trial proves every hash kept.
#[test]
fn same_term_fixes_in_a_theorem_statement_are_applied() {
    run(|| {
        let mut live = project(&[("src/statements.sw", STATEMENTS)], CONFIG);
        let before = hashes(&live);
        let report =
            lint_fix::fix(&mut live, Selection::Named("membership"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert!(report.skipped.is_empty(), "{report:?}");
        let text = &report.after["src/statements.sw"];
        assert!(text.contains("(held: key ∈ seen)"), "{text}");
        assert!(!text.contains("contains key = True"), "{text}");
        assert_eq!(moved(&before, &hashes(&live)), Vec::<String>::new());

        let report =
            lint_fix::fix(&mut live, Selection::Named("forall-arrow"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert!(report.skipped.is_empty(), "{report:?}");
        assert_eq!(applied(&report), [("forall-arrow", Some("addZero"))]);
        let text = &report.after["src/statements.sw"];
        assert!(text.contains("m = m -> ∀ (n: Nat) => n + 0 = n"), "{text}");
        assert_eq!(moved(&before, &hashes(&live)), Vec::<String>::new());
    })
}

const LEADING_ARROW: &str = "\
namespace Leading

import Std (Nat, Eq)

theorem addZero ∀ (m: Nat): (n: Nat) -> m + n + 0 = m + n := n => byComputing

theorem already: ∀ (n: Nat) => n + 0 = n := n => byComputing
";

/// SW-5228: written with a `∀`, a statement that starts with an arrow raises
/// `L-THEOREM-BINDERS`, whose own fix the same run makes, in that theorem
/// alone when only `forall-arrow` was asked for.
#[test]
fn an_arrow_that_starts_a_statement_becomes_a_binder_in_one_run() {
    run(|| {
        for (selection, theorem_already) in [
            (
                Selection::Named("forall-arrow"),
                "theorem already: ∀ (n: Nat) => n + 0 = n",
            ),
            (Selection::Unasked, "theorem already ∀ (n: Nat): n + 0 = n"),
        ] {
            let mut live = project(&[("src/leading.sw", LEADING_ARROW)], CONFIG);
            let report = lint_fix::fix(&mut live, selection, &|_| true).expect("fixed");
            assert!(report.clean(), "{report:?}");
            assert!(report.refused.is_empty(), "{report:?}");
            let named = applied(&report);
            assert!(
                named.contains(&("forall-arrow", Some("addZero"))),
                "{named:?}"
            );
            assert!(
                named.contains(&("theorem-binders", Some("addZero"))),
                "{named:?}"
            );
            let text = &report.after["src/leading.sw"];
            assert!(!text.contains("->"), "{text}");
            assert!(!text.contains("=> m + n + 0"), "{text}");
            assert!(text.contains(theorem_already), "{text}");
        }
    })
}

const FOLLOW_ON: &str = "\
namespace Follow

import Std (Bool, List, Nat, Text)

type Word = { text: Text, line: Nat }

def seenBefore (words: List Word) (earlier: List Text): Bool :=
  words.any (word => earlier.contains word.text)
";

/// A fix whose result raises a hint with a fix of its own is kept: the
/// membership fix writes `.text ∈ earlier` where the lambda `word => word.text
/// ∈ earlier` is a method-section site; the next fix of that lint takes it
/// (SW-6846).
#[test]
fn a_fix_that_raises_a_fixable_hint_is_kept_and_the_hint_fixed_next() {
    run(|| {
        let mut live = project(&[("src/follow.sw", FOLLOW_ON)], CONFIG);
        let report = lint_fix::fix(&mut live, Selection::Named("membership-list"), &|_| true)
            .expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(applied(&report), [("membership-list", Some("seenBefore"))]);
        let text = &report.after["src/follow.sw"];
        assert!(
            text.contains("words.any (word => word.text ∈ earlier)"),
            "{text}"
        );
        let report =
            lint_fix::fix(&mut live, Selection::Named("method-section"), &|_| true).expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        let text = &report.after["src/follow.sw"];
        assert!(text.contains("words.any (.text ∈ earlier)"), "{text}");
    })
}

const GUARDED: &str = "\
namespace Guarded

import Std (Bool, List, Nat)

def plain (c: Bool) (xs: List Nat) (n: Nat): List Nat := xs ++ (if c then [n] else [])

def leftOfAppend (c: Bool) (xs: List Nat) (n: Nat): List Nat :=
  ((xs ++ (if c then [n] else []))
    ++ [n + 1]).filter (m => m > 0)
";

/// `xs ++ (if c then [x] else [])` as `[..xs, if c => x]` is the same term,
/// but not where the list is the left side of another `++`: that fix is
/// convertible, and a proof that rewrites with the `++` form is refused
/// rather than broken (SW-6850).
#[test]
fn a_conditional_item_that_is_the_left_of_an_append_is_a_convertible_fix() {
    run(|| {
        let mut live = project(&[("src/guarded.sw", GUARDED)], CONFIG);
        let report = lint_fix::fix(&mut live, Selection::Named("conditional-item"), &|_| true)
            .expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        let classes: Vec<_> = report
            .applied
            .iter()
            .map(|f| (f.declaration.as_deref(), f.class))
            .collect();
        assert_eq!(
            classes,
            [
                (Some("plain"), FixClass::SameTerm),
                (Some("leftOfAppend"), FixClass::Convertible)
            ]
        );
    })
}

const SUBSET_CASES: &str = "\
namespace Subsets

import Std (Nat, List, Set, Map)

def grows (xs ys: List Nat): Prop := ∀ (x ∈ xs) => x ∈ ys

def asked (wanted allowed: Set Nat): Prop := ∀ (k ∈ wanted) => k ∈ allowed

def keys (m: Map Nat Nat) (s: Set Nat): Prop := ∀ (k ∈ m) => k ∈ s
";

/// `∀ (x ∈ a) => x ∈ b` is `a ⊆ b`, the same term (D3930), so the fix is
/// applied and its trial proves every hash kept.
#[test]
fn subset_fixes_are_applied_and_keep_every_hash() {
    run(|| {
        let mut live = project(&[("src/subsets.sw", SUBSET_CASES)], CONFIG);
        let before = hashes(&live);
        let hints = live
            .lint_findings()
            .iter()
            .filter(|f| f.lint.name == "subset")
            .count();
        assert_eq!(hints, 3);
        let report =
            lint_fix::fix(&mut live, Selection::Named("subset"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert!(report.refused.is_empty(), "{report:?}");
        assert!(report.skipped.is_empty(), "{report:?}");
        let text = report
            .after
            .get("src/subsets.sw")
            .map_or(SUBSET_CASES, |t| t.as_str());
        assert!(text.contains(":= xs ⊆ ys"), "{text}");
        assert!(text.contains(":= wanted ⊆ allowed"), "{text}");
        assert!(text.contains(":= m ⊆ s"), "{text}");
        assert_eq!(moved(&before, &hashes(&live)), Vec::<String>::new());
    })
}

const MEMBERSHIP_CASES: &str = "\
namespace MembershipCases

import Std (Nat, Set, Bag, List, Eq, Bool)

theorem nothingSeen ∀ (z: Nat): z = z :=
  let none: ∀ (y: Nat) => Set.contains Set.empty y = True → y ∈ [] := y contained => cases
  byComputing

theorem spread ∀ (xs: List Nat) (y: Nat)
    (held: List.Mem y (xs
      |> .map (n => n + 1)
      |> .map (n => n))): y = y := byComputing

theorem inProof ∀ (xs: List Nat) (y: Nat) (held: y ∈ xs): y ∈ xs :=
  let again: List.Mem y xs := held
  again

theorem bagged ∀ (b: Bag Nat) (y: Nat) (held: Bag.contains b y = True): y = y :=
  byComputing

def seenBag (b: Bag Nat) (y: Nat): Bool := b.contains y
";

/// Every membership hint the fix is asked for ends as applied, skipped or
/// refused, and none is rewritten to a text that doesn't check.
#[test]
fn every_membership_hint_is_accounted_for() {
    run(|| {
        let mut live = project(&[("src/cases.sw", MEMBERSHIP_CASES)], CONFIG);
        let hints = live
            .lint_findings()
            .iter()
            .filter(|f| f.lint.name == "membership")
            .count();
        let report =
            lint_fix::fix(&mut live, Selection::Named("membership"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        let text = report
            .after
            .get("src/cases.sw")
            .map_or(MEMBERSHIP_CASES, |t| t.as_str());
        assert!(text.contains("again: y ∈ xs"), "{text}");
        assert!(text.contains("held: y ∈ b"), "{text}");
        assert!(
            text.contains("def seenBag (b: Bag Nat) (y: Nat): Bool := y ∈ b"),
            "{text}"
        );
        // `nothingSeen`'s membership is the conclusion of a bounded
        // quantifier, `∀ (y: Nat) => y ∈ Set.empty → y ∈ []` once fixed,
        // which `L-BOUNDED-FORALL` wants written `∀ ((y: Nat) ∈ Set.empty) =>
        // y ∈ []`. That hint has a fix of its own, so the fix is kept and the
        // other lint's fix takes the statement next (SW-6846).
        assert!(
            text.contains("∀ (y: Nat) => y ∈ Set.empty → y ∈ []"),
            "{text}"
        );
        assert!(report.refused.is_empty(), "{report:?}");
        let accounted = report.applied.len() + report.skipped.len() + report.refused.len();
        assert_eq!(accounted, hints, "{report:?}");
        assert_eq!(
            applied(&report),
            [
                ("membership", Some("nothingSeen")),
                ("membership", Some("spread")),
                ("membership", Some("inProof")),
                ("membership", Some("bagged")),
                ("membership", Some("seenBag")),
            ]
        );
    })
}

const METHOD_SECTIONS: &str = "\
namespace MethodSections

import Std (List, Nat)

type Box = { value: Nat }

def Box.bump (box: Box) (by: Nat): Box := { value = box.value + by }

def endsInBracket (boxes: List Box): List Box :=
  boxes.map (box => box.bump (1 + 1))

def spansLines (boxes: List Box): List Box :=
  boxes.map (box =>
    box.bump (1 + 1))
";

/// Every method-section hint the fix is asked for ends as applied, skipped
/// or refused, including the lambda whose span stops short of a closing
/// bracket and the lambda written over several lines.
#[test]
fn every_method_section_hint_is_accounted_for() {
    run(|| {
        let mut live = project(&[("src/methods.sw", METHOD_SECTIONS)], CONFIG);
        let hints = live
            .lint_findings()
            .iter()
            .filter(|f| f.lint.name == "method-section")
            .count();
        assert_eq!(hints, 2);
        let report =
            lint_fix::fix(&mut live, Selection::Named("method-section"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        let text = report
            .after
            .get("src/methods.sw")
            .map_or(METHOD_SECTIONS, |t| t.as_str());
        assert!(!text.contains("box =>"), "{text}");
        assert_eq!(
            text.matches("boxes.map (.bump (1 + 1))").count(),
            2,
            "{text}"
        );
        let accounted = report.applied.len() + report.skipped.len() + report.refused.len();
        assert_eq!(accounted, hints, "{report:?}");
        assert!(report.skipped.is_empty(), "{report:?}");
        assert!(report.refused.is_empty(), "{report:?}");
    })
}

/// A definition's own arms are written `:= match some |` with every hash
/// kept; a definition whose body is a `match` on a parameter becomes
/// `x |> match some |`, which is another term (convertible, so tried as one).
#[test]
fn a_definitions_clause_lambda_fixes_are_same_term_and_convertible() {
    run(|| {
        let source = "\
namespace Clauses

import Std (Nat, Option)

type Event = | Begins (guard: Nat) | Sleeps

def Event.beginning: (event: Event) → Option Nat
  | Begins guard => Some guard
  | _ => None

def firstGuard (event: Event): Option Nat :=
  let held := event
  match held with
    | Begins guard => Some guard
    | _ => None
";
        let mut live = project(&[("src/clauses.sw", source)], CONFIG);
        let before = hashes(&live);
        let report = lint_fix::fix(&mut live, Selection::Unasked, &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        let classes: Vec<_> = (report.applied.iter())
            .map(|f| (f.declaration.as_deref(), f.class))
            .collect();
        assert_eq!(
            classes,
            [
                (Some("Event.beginning"), FixClass::SameTerm),
                (Some("firstGuard"), FixClass::Convertible)
            ],
            "{report:?}"
        );
        let after = &report.after["src/clauses.sw"];
        assert!(
            after.contains(
                "def Event.beginning: Event → Option Nat := match some | Begins guard => guard"
            ),
            "{after}"
        );
        assert!(
            !after.contains("match held with") && after.contains("held |> match some"),
            "{after}"
        );
        // The generated equations are named differently, so compare the
        // definitions themselves.
        let after = hashes(&live);
        let same = |name: &str| before[name].hash == after[name].hash;
        assert!(same("Clauses.Event.beginning"));
        assert!(!same("Clauses.firstGuard"));
    })
}

/// Printing a type for the editor (`xs`'s `List Nat`) looks its names up
/// through the file's imports, but that is no use of them: the project the
/// fixes run on, which has navigation on, finds the same unused imports as
/// `stitchwort lint` (SW-5857).
#[test]
fn an_import_only_a_printed_type_names_is_still_unused() {
    run(|| {
        let source = "\
namespace Unused

import Std (List, Nat)

def total (n: Nat): Nat :=
  let xs := [n, 1]
  xs.sum
";
        let mut live = project(&[("src/unused.sw", source)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("unused-import"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(applied(&report), [("unused-import", None)], "{report:?}");
        let text = &report.after["src/unused.sw"];
        assert!(text.contains("import Std (Nat)\n"), "{text}");
    })
}

/// The same for a constructor in a printed type: `t`'s `Tagged Low` looks
/// `Low` up through `import A (Level)`, which brings it, but that is no use
/// of `Level` (SW-6834: `lint` found two unused imports in
/// `Fmt.ElementsItems` that `lint --fix` didn't).
#[test]
fn an_import_only_a_printed_constructor_names_is_still_unused() {
    run(|| {
        let levels = "\
namespace A
import Std (Nat)

type Level = | Low | High

def Tagged (level: Level): Type := Nat

def lowTag: Tagged Low := 0
";
        let source = "\
namespace B
import Std (Nat)
import A (Level, lowTag)

def tag: Nat :=
  let t := lowTag
  t
";
        let mut live = project(&[("src/A.sw", levels), ("src/B.sw", source)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("unused-import"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(applied(&report), [("unused-import", None)], "{report:?}");
        let text = &report.after["src/B.sw"];
        assert!(text.contains("import A (lowTag)\n"), "{text}");
    })
}

/// A lemma reached through an imported type's namespace is a use of its
/// import, which the printing guard above must not hide: without
/// `import Std (Result)`, `Result.okInjective` in a proof's `let` (as in
/// tools/fmt's `Fmt.CommentsKeptProof`) is an unknown name, so
/// `lint --fix=unused-import` leaves it (SW-7056).
#[test]
fn an_import_reached_only_through_its_namespace_is_used() {
    run(|| {
        let source = "\
namespace Used
import Std (Nat, Result)

theorem same ∀ (x y: Nat) (h: (Ok x: Result Nat Nat) = Ok y): x = y :=
  let equal: x = y := Result.okInjective h
  equal
";
        let mut live = project(&[("src/used.sw", source)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("unused-import"), &|_| true).expect("fixed");
        assert!(report.clean(), "{report:?}");
        assert_eq!(applied(&report), [], "{report:?}");
    })
}

const UNUSED_ARMS: &str = "\
namespace Arms

import Std (List, Nat)

type Instruction = | SetMask (mask: Nat) | Write (address: Nat)

def startsWithMask: List Instruction → Nat
  | [SetMask mask, ..rest] => 1
  | _ => 0
";

#[test]
fn renaming_every_variable_of_an_arm_to_underscore_is_accepted() {
    run(|| {
        // Both `_`s used to take their equation's binders in the order
        // their levels were made (`rest`, `mask`), not as the arm's left
        // side reads (`mask`, `rest`), so `startsWithMask.eq1` changed
        // statement and the trial refused the fix (SW-6553).
        let mut live = project(&[("src/arms.sw", UNUSED_ARMS)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("unused-pattern"), &|_| true).expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        assert!(
            report.after["src/arms.sw"].contains("[SetMask _, .._] => 1"),
            "{report:?}"
        );
    })
}

const LET_BEFORE_MATCH: &str = "\
namespace Search

import Std (Nat)

def search (n: Nat) (found: Option Nat): Nat :=
  let candidate := n * 2
  match found with
    | Some x => x + candidate
    | None =>
      let (low, high) := (n, candidate)
      low
";

/// A `match` after a `let`, whose helper the trial reads as its old body
/// inlined under the `let` when a fix changes the helper: the `let`'s
/// value goes into the environment and the helper's tree is walked, so
/// renaming an unused part of a pair in an arm to `_` is accepted, and a
/// rewrite that changes what the definition gives is still refused
/// (SW-6560).
#[test]
fn the_convertible_trial_reads_a_match_helper_under_a_let() {
    run(|| {
        let mut live = project(&[("src/search.sw", LET_BEFORE_MATCH)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("unused-pattern"), &|_| true).expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(
            applied(&report),
            [("unused-pattern", Some("search"))],
            "{report:?}"
        );
        let text = live.text("src/search.sw").expect("the file");
        assert!(text.contains("let (low, _) := (n, candidate)"), "{text}");
        let mut wrong = Vec::new();
        for (from, to) in [
            // The other part of the pair, the `let`'s value, and an arm
            // that no longer reads the `let`.
            (
                "let (low, high) := (n, candidate)",
                "let (high, low) := (n, candidate)",
            ),
            ("let candidate := n * 2", "let candidate := n * 3"),
            ("| Some x => x + candidate", "| Some x => x + n"),
        ] {
            let mut live = project(&[("src/search.sw", LET_BEFORE_MATCH)], CONFIG);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/search.sw",
                from,
                to,
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            let refused = report.applied.is_empty()
                && report.refused.len() == 1
                && report.refused[0].reason == "its new term isn't convertible with the old"
                && live.text("src/search.sw") == Some(LET_BEFORE_MATCH);
            if !refused {
                wrong.push(format!("{to}: {report:?}"));
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    })
}

const NUM_MATCH: &str = "\
namespace Count

import Std (Nat)

def pick (n: Nat): Nat :=
  match n with
    | 0 => 0
    | 5 => 1
    | _ =>
      let (a, b) := (n, n + 1)
      a
";

/// A `match` on a `Nat` with number patterns is a `NumCase` in the
/// definition's tree, so renaming an unused part of a pair in an arm to `_`
/// is accepted, and a rewrite that changes what the definition gives is
/// still refused (SW-6602).
#[test]
fn the_convertible_trial_reads_a_match_on_number_patterns() {
    run(|| {
        let mut live = project(&[("src/count.sw", NUM_MATCH)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("unused-pattern"), &|_| true).expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(
            applied(&report),
            [("unused-pattern", Some("pick"))],
            "{report:?}"
        );
        let text = live.text("src/count.sw").expect("the file");
        assert!(text.contains("let (a, _) := (n, n + 1)"), "{text}");
        let mut wrong = Vec::new();
        for (from, to) in [
            ("let (a, b) := (n, n + 1)", "let (b, a) := (n, n + 1)"),
            ("| 5 => 1", "| 5 => 2"),
            ("| 0 => 0", "| 1 => 0"),
        ] {
            let mut live = project(&[("src/count.sw", NUM_MATCH)], CONFIG);
            let find = rewrite(
                "test-convertible",
                FixClass::Convertible,
                "src/count.sw",
                from,
                to,
            );
            let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
            let refused = report.applied.is_empty()
                && report.refused.len() == 1
                && report.refused[0].reason == "its new term isn't convertible with the old"
                && live.text("src/count.sw") == Some(NUM_MATCH);
            if !refused {
                wrong.push(format!("{to}: {report:?}"));
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    })
}

/// SW-6542: a refused batch is blamed through what the failing declaration
/// uses, as the library's is, not by halving the batch: here the theorem
/// `doubleIsFour` fails, only `limit`'s fix is upstream of it, so it is
/// refused in the first round and the other fix goes in the second.
#[test]
fn a_fix_found_through_what_a_failing_theorem_uses_is_refused_without_halving() {
    run(|| {
        let source = format!("{NUMBERS}\ndef spare: Nat := 3 + 4\n");
        let mut live = project(&[("src/numbers.sw", &source)], CONFIG);
        let one = rewrite(
            "test-convertible",
            FixClass::Convertible,
            "src/numbers.sw",
            "1 + 1",
            "3",
        );
        let two = rewrite(
            "test-convertible",
            FixClass::Convertible,
            "src/numbers.sw",
            "3 + 4",
            "7",
        );
        let find = move |live: &LiveProject| {
            let mut found = one(live);
            found.extend(two(live));
            found
        };
        let report = lint_fix::fix_with(&mut live, Selection::Unasked, &find).expect("fixed");
        assert!(report.clean(), "{report:?}");
        let refused: Vec<_> = (report.refused.iter())
            .map(|f| (f.lint, f.declaration.as_deref()))
            .collect();
        assert_eq!(refused, [("test-convertible", Some("limit"))]);
        assert_eq!(applied(&report), [("test-convertible", Some("spare"))]);
        assert_eq!(report.rounds, 2, "{report:?}");
        let text = live.text("src/numbers.sw").unwrap();
        assert!(text.contains("def limit: Nat := 1 + 1") && text.contains("def spare: Nat := 7"));
    })
}

const GET_OR: &str = "\
namespace Lookups

import Std (List, Map, Nat, Option)

type Cell = { row: Nat, column: Nat }

-- The `getOrElse` is in a lambda with a `match`, passed to a fold bound by a
-- `let`, after a `match` on a parameter: the `let` is a leaf with a `case`
-- inside it, which the trial compares by congruence (SW-6667).
def total (solved: Map Nat Nat) (xs: List Nat): Nat :=
  match xs with
    | [] => 0
    | [_, ..rest] =>
      let sum := xs.foldLeft 0 (acc y =>
        match solved.get y with
          | Some row => acc + row + (solved.get y).getOrElse 0
          | None => acc)
      sum + rest.length

-- A record key is written without brackets.
def solution (grid: Map Cell Nat) (row: Nat) (column: Nat): Nat :=
  grid.get { row, column } |> .getOrElse 0
";

/// `get-or` is a convertible fix whose trial must read a `let` around a
/// `case` on both sides, and whose text for a record key is `m.getOr { row,
/// column } 0`, which checks again.
#[test]
fn get_or_is_applied_beside_a_let_with_a_case_and_for_a_record_key() {
    run(|| {
        let mut live = project(&[("src/lookups.sw", GET_OR)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("get-or"), &|_| true).expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        assert_eq!(report.applied.len(), 2, "{report:?}");
        let text = live.text("src/lookups.sw").expect("the file");
        assert!(text.contains("acc + row + solved.getOr y 0"), "{text}");
        assert!(text.contains("grid.getOr { row, column } 0"), "{text}");
    })
}

/// A library whose error cascade names every declaration that depends on a
/// bad one, as `lint --std --fix` sees it: a declaration whose text holds
/// `bad`, or mentions one that does, is reported as an `E-STD` error.
struct Cascade {
    files: BTreeMap<String, String>,
    trials: usize,
    /// The library stops at the first bad declaration, as a load that fails
    /// reports one cluster (it and what uses it) at a time: the other bad
    /// ones show up in later trials.
    first_only: bool,
}

impl Cascade {
    fn broken(text: &str, first_only: bool) -> Vec<String> {
        let decls: Vec<(&str, &str)> = text
            .lines()
            .filter_map(|l| Some((l.strip_prefix("def ")?.split(':').next()?, l)))
            .collect();
        let bad: Vec<&str> = (decls.iter())
            .filter(|(_, l)| l.contains("bad"))
            .map(|(n, _)| *n)
            .take(if first_only { 1 } else { usize::MAX })
            .collect();
        (decls.iter())
            .filter(|(n, l)| {
                bad.contains(n)
                    || (l.split(":= ").nth(1).unwrap_or("").split_whitespace())
                        .any(|w| bad.contains(&w))
            })
            .map(|(n, _)| n.to_string())
            .collect()
    }
}

impl lint_fix::FixHost for Cascade {
    type Attempt = Vec<(String, String)>;

    fn text(&self, path: &str) -> Option<String> {
        self.files.get(path).cloned()
    }

    fn excluded(&self, _path: &str) -> bool {
        false
    }

    fn attempt(
        &mut self,
        files: &[(String, String)],
        _class: FixClass,
    ) -> Result<(Problems, Self::Attempt), lint_fix::FixError> {
        self.trials += 1;
        let mut before = Vec::new();
        let mut problems = Problems::default();
        for (path, new) in files {
            before.push((path.clone(), self.files[path].clone()));
            self.files.insert(path.clone(), new.clone());
            for name in Cascade::broken(new, self.first_only) {
                problems.diagnostics.push(NewDiagnostic {
                    path: path.clone(),
                    range: [0; 4],
                    severity: Severity::Error,
                    code: "E-STD",
                    message: format!("`{name}` doesn't load"),
                    declaration: Some(name),
                });
            }
        }
        Ok((problems, before))
    }

    fn keep(&mut self, _attempt: Self::Attempt) {}

    fn restore(&mut self, attempt: Self::Attempt) -> Result<(), lint_fix::FixError> {
        self.files.extend(attempt);
        Ok(())
    }
}

/// Fixes that are blamed together for one bad fix's cascade are halved to
/// find it: the others are applied, and only the bad one is refused
/// (SW-6874). `a` is bad, `b` and `c` use it, `d` is unrelated.
#[test]
fn fixes_blamed_together_for_a_library_cascade_are_halved_to_the_bad_one() {
    run(|| {
        let text =
            "def a: Nat := oldA\ndef b: Nat := a oldB\ndef c: Nat := a oldC\ndef d: Nat := oldD\n";
        let mut host = Cascade {
            files: BTreeMap::from([("std/m.sw".to_string(), text.to_string())]),
            trials: 0,
            first_only: false,
        };
        let find = |host: &Cascade| -> Vec<Candidate> {
            let text = &host.files["std/m.sw"];
            let mut out = Vec::new();
            for (line, l) in text.lines().enumerate() {
                for (from, to) in [
                    ("oldA", "bad"),
                    ("oldB", "ok"),
                    ("oldC", "ok"),
                    ("oldD", "ok"),
                ] {
                    if let Some(column) = l.find(from) {
                        let (line, column) = (line as u32, column as u32);
                        let range = [line, column, line, column + from.len() as u32];
                        out.push(Candidate {
                            lint: "test-cascade",
                            class: FixClass::SameTerm,
                            level: Level::Warning,
                            path: "std/m.sw".to_string(),
                            at: range,
                            edits: vec![fixes::Edit {
                                range,
                                new_text: to.to_string(),
                            }],
                        });
                    }
                }
            }
            out
        };
        let report = lint_fix::fix_host(&mut host, Selection::Unasked, &find).expect("fixed");
        let declarations = |fixed: &[lint_fix::Fixed]| -> Vec<String> {
            fixed.iter().filter_map(|f| f.declaration.clone()).collect()
        };
        assert_eq!(declarations(&report.refused), ["a"], "{report:?}");
        let mut done = declarations(&report.applied);
        done.sort();
        assert_eq!(done, ["b", "c", "d"], "{report:?}");
        assert!(host.trials <= 12, "{} trials", host.trials);
    })
}

/// When the halving budget (`bisect_budget`) runs out, the fixes blamed
/// together are all refused, the innocent ones with the bad (SW-6906). Forty
/// pairs `x<i>` (bad) and `d<i>` (uses it) in one file, and a library that
/// reports one cluster per trial: the budget for the first cluster's two
/// blamed fixes is spent on the later pairs, so some `d` is applied by the
/// halving and some is refused with its `x`. Every bad fix is refused either
/// way.
#[test]
fn halving_that_runs_out_of_budget_refuses_the_fixes_blamed_together() {
    run(|| {
        let pairs = 40;
        let text: String = (0..pairs)
            .map(|i| format!("def x{i}: Nat := oldX\ndef d{i}: Nat := x{i} oldD\n"))
            .collect();
        let mut host = Cascade {
            files: BTreeMap::from([("std/m.sw".to_string(), text)]),
            trials: 0,
            first_only: true,
        };
        let find = |host: &Cascade| -> Vec<Candidate> {
            let mut out = Vec::new();
            for (line, l) in host.files["std/m.sw"].lines().enumerate() {
                for (from, to) in [("oldX", "bad"), ("oldD", "ok")] {
                    if let Some(column) = l.find(from) {
                        let (line, column) = (line as u32, column as u32);
                        let range = [line, column, line, column + from.len() as u32];
                        out.push(Candidate {
                            lint: "test-cascade",
                            class: FixClass::SameTerm,
                            level: Level::Warning,
                            path: "std/m.sw".to_string(),
                            at: range,
                            edits: vec![fixes::Edit {
                                range,
                                new_text: to.to_string(),
                            }],
                        });
                    }
                }
            }
            out
        };
        let report = lint_fix::fix_host(&mut host, Selection::Unasked, &find).expect("fixed");
        let names = |fixed: &[lint_fix::Fixed]| -> Vec<String> {
            fixed.iter().filter_map(|f| f.declaration.clone()).collect()
        };
        let (applied, refused) = (names(&report.applied), names(&report.refused));
        assert!(
            applied.iter().all(|n| n.starts_with('d')),
            "a bad fix was applied: {applied:?}"
        );
        assert_eq!(
            refused.iter().filter(|n| n.starts_with('x')).count(),
            pairs,
            "{refused:?}"
        );
        let refused_innocent = refused.iter().filter(|n| n.starts_with('d')).count();
        assert!(
            !applied.is_empty() && refused_innocent > 0,
            "halving found {} of the {pairs} good fixes and refused {refused_innocent} with \
             the bad: {report:?}",
            applied.len()
        );
        assert_eq!(applied.len() + refused_innocent, pairs, "{report:?}");
    })
}

const SECTION_DEFS: &str = "\
def seconds (xss: List (NonEmptyList Nat)): List (Option Nat) := xss.map (.toList.get 1)

def sizes (xss: List (NonEmptyList Nat)): List Nat := xss.map .toList.length
";

const SECTIONS_IMPORT: &str = "import Std (List, Nat, NonEmptyList, Option)";

/// A method section, `(.toList.get 1)` or `.toList.length`, gets the fix
/// `xs.toList.get 1` gets (SW-6887).
#[test]
fn non_empty_method_fix_takes_a_section() {
    run(|| {
        let source = format!("namespace Fixes\n\n{SECTIONS_IMPORT}\n\n{SECTION_DEFS}");
        let mut live = project(&[("src/fixes.sw", &source)], CONFIG);
        let report = lint_fix::fix(&mut live, Selection::Named("non-empty-method"), &|_| true)
            .expect("fixed");
        assert!(report.skipped.is_empty(), "{report:?}");
        assert_eq!(
            applied(&report),
            [
                ("non-empty-method", Some("seconds")),
                ("non-empty-method", Some("sizes"))
            ]
        );
        let text = &report.after["src/fixes.sw"];
        assert!(text.contains("xss.map (.get 1)"), "{text}");
        assert!(text.contains("xss.map .length"), "{text}");
    })
}

/// `--fix=NAME,NAME` applies the fixes of each lint named, the overlapping
/// ones one after the other (SW-6887): here `matches` and
/// `non-empty-method`, and `match-lambda` stays alone.
#[test]
fn fix_listed_applies_each_lint_named() {
    run(|| {
        let source = format!(
            "{}\n{SECTION_DEFS}",
            LAMBDAS.replace(
                "import Std (List, Nat, Bool)",
                "import Std (List, Nat, Bool, NonEmptyList, Option)"
            )
        );
        let mut live = project(&[("src/fixes.sw", &source)], CONFIG);
        let report = lint_fix::fix(
            &mut live,
            Selection::Listed(&["matches", "non-empty-method"]),
            &|_| true,
        )
        .expect("fixed");
        assert!(report.clean(), "{report:?}");
        let mut lints: Vec<_> = applied(&report).into_iter().map(|(l, _)| l).collect();
        lints.sort();
        assert_eq!(
            lints,
            ["matches", "non-empty-method", "non-empty-method"],
            "{report:?}"
        );
        let text = &report.after["src/fixes.sw"];
        assert!(text.contains("operators.filter (matches | Add)"), "{text}");
        assert!(text.contains("xss.map (.get 1)"), "{text}");
        assert!(text.contains("operators.map (op =>"), "{text}");
    })
}

const CHAINS: &str = "\
namespace Chains

import Std (Eq, Iff, List, Nat)

theorem joined ∀ (a b c d: Nat) (ab: a = b) (cb: c = b) (cd: c = d): a = d := Eq.trans ab (Eq.trans cb.flipped cd)

theorem receiver ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d): a = d := (ab.trans bc).trans cd

theorem props ∀ (a b: Nat) (p q: Prop) (first: a = b ↔ p) (second: p ↔ b = a) (third: b = a ↔ q): a = b ↔ q :=
  Iff.trans first (Iff.trans second third)

theorem inside ∀ (f: Nat → Nat) (a b c: Nat): f (a + (b + c)) = f (c + b + a) :=
  Eq.cong f (Eq.trans (Nat.addComm a (b + c)) (Eq.trans (Eq.cong (n => n + a) (Nat.addComm b c)) byComputing))

theorem unsaid ∀ (a: Nat): a = a := Eq.trans byComputing (Eq.trans byComputing byComputing)

theorem commented ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d): a = d :=
  Eq.trans
    ab
    -- The rest is given.
    (Eq.trans bc cd)
";

/// `proof-chain` writes a nest of `trans` as a `calc`, whose terms are those
/// the checker found the proofs to go through (SW-3623). Where no proof says one
/// of them, or a comment would be lost, it has no fix.
#[test]
fn a_nest_of_trans_is_written_as_a_calc() {
    run(|| {
        let mut live = project(&[("src/chains.sw", CHAINS)], CONFIG);
        let report =
            lint_fix::fix(&mut live, Selection::Named("proof-chain"), &|_| true).expect("fixed");
        assert!(report.refused.is_empty(), "{report:?}");
        let mut fixed: Vec<_> = applied(&report).into_iter().map(|(_, d)| d).collect();
        fixed.sort();
        assert_eq!(
            fixed,
            ["inside", "joined", "props", "receiver"].map(Some),
            "{report:?}"
        );
        let text = &report.after["src/chains.sw"];
        for part in [
            "(cd: c = d): a = d := calc a\n  _ = b := ab\n  _ = c := cb.flipped\n  _ = d := cd\n",
            "(cd: c = d): a = d := calc a\n  _ = b := ab\n  _ = c := bc\n  _ = d := cd\n",
            "a = b ↔ q :=\n  calc (a = b)\n    _ ↔ p := first\n    _ ↔ (b = a) := second\n    _ ↔ q := third\n",
            "    (calc a + (b + c)\n      _ = b + c + a := Nat.addComm a (b + c)\n      _ = c + b + a := Eq.cong (n => n + a) (Nat.addComm b c)\n",
            "Eq.trans byComputing (Eq.trans byComputing byComputing)",
            "-- The rest is given.",
        ] {
            assert!(text.contains(part), "{part}\n{text}");
        }
    })
}
