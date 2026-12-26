//! A hover in a project writes names as the file's scope does, though the
//! index is made after the namespaces are left (SW-5559).

use std::collections::BTreeMap;

use stitchwort_driver::at;
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::live::{LiveProject, Place, Progress};
use stitchwort_syntax::Severity;

const STACK: usize = 64 * 1024 * 1024;

const DAY: &str = "namespace Demo.Day

import Std (List)

type Color = | Red | Blue

type Program = List Color

--| The distance.
def solvePart2: Program → Nat := List.length

--| The count.
def count (program: Program): Nat := program.length
";

const TESTS: &str = "namespace Demo.Day.Tests
import Demo.Day (..)

def use: Nat := solvePart2 []
";

fn hover(live: &mut LiveProject, path: &str, text: &str, needle: &str, shift: usize) -> String {
    let answers = live.answers();
    // A broken test source must not look like a missing hover (SW-5604).
    let errors: Vec<String> = (answers.values())
        .flat_map(|file| file.diagnostics.iter())
        .filter(|d| matches!(d.severity, Severity::Error))
        .map(|d| format!("{} at {:?}: {}", d.code, d.range, d.message))
        .collect();
    assert!(
        errors.is_empty(),
        "the source doesn't elaborate:\n{}",
        errors.join("\n")
    );
    let file = &answers[&Place::Program(path.to_string())];
    let (line, col) = at::position_at(text, text.find(needle).expect("in the text") + shift);
    at::hover_at(
        file,
        &Place::Program(path.to_string()),
        Some(text),
        line,
        col,
        None,
    )
    .expect("a hover")
    .markdown
}

#[test]
fn hover_in_a_project_writes_names_short_where_the_file_can() {
    with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        session.use_test_std_cache();
        let files = BTreeMap::from([
            ("src/Demo/Day/Day.sw".to_string(), DAY.to_string()),
            ("src/Demo/Day/Tests/Tests.sw".to_string(), TESTS.to_string()),
        ]);
        let mut live = LiveProject::new(session, "hover", Some("{}".to_string()), files);
        while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
        let at_def = hover(&mut live, "src/Demo/Day/Day.sw", DAY, "solvePart2", 1);
        assert!(at_def.contains("Program → Nat"), "{at_def}");
        assert!(at_def.contains("def `solvePart2`"), "{at_def}");
        assert!(!at_def.contains("Demo.Day"), "{at_def}");
        let with_header = hover(&mut live, "src/Demo/Day/Day.sw", DAY, "count (program", 1);
        assert!(
            with_header.contains("def count (program: Program): Nat"),
            "{with_header}"
        );
        let from_use = hover(
            &mut live,
            "src/Demo/Day/Tests/Tests.sw",
            TESTS,
            "solvePart2",
            1,
        );
        assert!(from_use.contains("Program → Nat"), "{from_use}");
        assert!(!from_use.contains("Demo.Day.Program"), "{from_use}");
    })
}

const BOUND: &str = "namespace Demo.Bound

import Std (Cost, Nat)
import Std.Cost (O)

def double (n: Nat): Nat := n + n

theorem doubleTime ∀ (n: Nat): double.time n ≤ 8 := byComputing

theorem doubleBound: double.time ∈ O (1) := Cost.ofLe _ _ 1 8 (n => arithmetic [doubleTime n])
";

/// Where library files are loaded on demand, as `check` does, an import is
/// read before the file it names is loaded, and a bound's `∈ O (…)` notes
/// no other use of `O`: hover still writes it as this file does, not in
/// full (SW-8580). (The language server loads the whole library first.)
#[test]
fn hover_on_an_import_whose_library_file_loads_later_writes_it_short() {
    with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        session.use_test_std_cache();
        let path = "src/Demo/Bound/Bound.sw";
        let files = BTreeMap::from([(path.to_string(), BOUND.to_string())]);
        let mut live =
            LiveProject::new_loading_on_demand(session, "bound", Some("{}".to_string()), files);
        while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
        let text = hover(&mut live, path, BOUND, "(O)", 1);
        assert!(text.contains("O [s: Type]"), "{text}");
        assert!(!text.contains("Std.Cost.O"), "{text}");
    })
}

/// The lemmas a `rewrite` names hover as any other use of them (SW-5557).
const RULES: &str = "namespace Demo.Rules

import Std (List, Nat)

theorem mine ∀ (xs: List Nat): xs ++ [] = xs := List.appendNil xs

theorem viaStd ∀ (a b: Nat): (a + b) * 1 = b + a := rewrite Nat.mulOne (a + b), Nat.addComm a b

theorem viaMine ∀ (xs: List Nat): (xs ++ []) ++ [] = xs := rewrite repeatedly [mine]
";

#[test]
fn hover_on_a_lemma_in_a_rewrite_in_a_project() {
    with_stack(STACK, || {
        let mut session = Session::navigable_for_stack(STACK);
        session.use_test_std_cache();
        let files = BTreeMap::from([("src/Demo/Rules/Rules.sw".to_string(), RULES.to_string())]);
        let mut live = LiveProject::new(session, "rules", Some("{}".to_string()), files);
        while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
        let path = "src/Demo/Rules/Rules.sw";
        for (needle, shift, shows) in [
            ("Nat.mulOne", 6, "theorem Nat.mulOne"),
            ("Nat.addComm a b", 6, "theorem Nat.addComm"),
            ("[mine]", 2, "theorem mine"),
        ] {
            let text = hover(&mut live, path, RULES, needle, shift);
            assert!(text.contains(shows), "{needle}: {text}");
        }
    })
}
