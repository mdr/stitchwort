//! Counterexample search, stage 1 (docs/proposals/counterexample-search.md
//! §10): what each acceptance example's search did, from the session's log;
//! the fast runtime and the reference evaluator agreeing on every
//! counterexample (acceptance test 11); and no search for a theorem that
//! checks (test 9). The notes themselves are in the examples' snapshots
//! (`examples/reject/counterexample-*.sw`, `examples/goals/counterexample-*.sw`).

use std::path::Path;

use stitchwort_driver::counterexample::Verdict;
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_elab::counterexample::{
    Budget, MAX_INPUTS, ON_AUDIT, ON_REQUEST, Phase, RANDOM_SIZE, Runner, SearchLog,
};

const STACK: usize = 16 * 1024 * 1024;

fn example(name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// Loads example `name` (it may fail), with the fast runtime or without:
/// the notes on its diagnostics, and the searches' log.
fn search(name: &str, fast: bool) -> (Vec<String>, Vec<SearchLog>) {
    search_source(name, example(name), fast)
}

/// As [`search`], for source `text` loaded as file `name`.
fn search_source(name: &str, text: String, fast: bool) -> (Vec<String>, Vec<SearchLog>) {
    let name = name.to_string();
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        session.elab.options.log_counterexamples = true;
        if !fast {
            session.elab.options.counterexample_runner = None;
        }
        let diagnostics = match session.load(&name, &text) {
            Ok(_) => session.warnings.clone(),
            Err(diagnostics) => diagnostics,
        };
        let notes = diagnostics
            .iter()
            .flat_map(|d| d.notes.iter())
            .filter(|n| n.contains("this statement is false") || n.contains("internal error"))
            .cloned()
            .collect();
        let log = session.elab.present.counterexample_log.borrow().clone();
        (notes, log)
    })
}

/// The only search of example `name`, run on the fast runtime.
fn only(name: &str) -> SearchLog {
    let (_, log) = search(name, true);
    assert_eq!(log.len(), 1, "{name}: {log:?}");
    log.into_iter().next().unwrap()
}

fn found(log: &SearchLog) -> Vec<&str> {
    log.found
        .as_ref()
        .unwrap_or_else(|| panic!("no counterexample: {log:?}"))
        .iter()
        .map(String::as_str)
        .collect()
}

#[test]
fn reverse_append_is_false_at_the_smallest_lists() {
    let log = only("reject/counterexample-reverse-append.sw");
    assert_eq!(log.runner, Some(Runner::Fast));
    assert_eq!(found(&log), ["xs = [0]", "ys = [1]"]);
}

#[test]
fn a_missing_hypothesis_is_found_and_adding_it_silences_the_search() {
    let (notes, log) = search("reject/counterexample-sub-add.sw", true);
    assert_eq!(log.len(), 2, "{log:?}");
    assert_eq!(found(&log[0]), ["a = 0", "b = 1"]);
    // With `b <= a`: inputs are discarded, and none is a counterexample.
    assert!(log[1].found.is_none(), "{:?}", log[1]);
    assert!(log[1].discarded > 0, "{:?}", log[1]);
    assert_eq!(log[1].tried, MAX_INPUTS, "{:?}", log[1]);
    assert_eq!(notes.len(), 1, "{notes:?}");
}

#[test]
fn a_true_statement_gets_no_note() {
    let log = only("reject/counterexample-true-statement.sw");
    assert!(log.found.is_none(), "{log:?}");
    assert_eq!(log.tried, MAX_INPUTS, "{log:?}");
    assert_eq!(log.discarded, 0, "{log:?}");
}

/// SW-900: random trees holding a `List` or a `Vec` of themselves, up to
/// the largest random size, are made without running out of memory (the
/// test tier's memory cap), and every one is drawn: none gives up at
/// `MAX_RANDOM_VALUES`.
#[test]
fn random_trees_share_their_size_among_their_children() {
    let (notes, log) = search("reject/counterexample-nested-trees.sw", true);
    assert!(notes.is_empty(), "{notes:?}");
    let searched: Vec<&str> = log.iter().map(|l| l.theorem.as_str()).collect();
    assert_eq!(searched, ["rose", "smaller", "pair", "grid"], "{log:?}");
    for l in &log {
        assert!(l.out_of_scope.is_none() && l.found.is_none(), "{l:?}");
        assert_eq!(l.tried, MAX_INPUTS, "{l:?}");
        assert!(l.random > 0, "{l:?}");
        assert_eq!(l.random_size, RANDOM_SIZE, "{l:?}");
    }
}

#[test]
fn a_data_type_is_enumerated_from_its_constructors() {
    let log = only("reject/counterexample-data-type.sw");
    assert_eq!(found(&log), ["shape = Square 1"]);
}

#[test]
fn a_record_is_shown_as_a_record() {
    let log = only("reject/counterexample-record.sw");
    assert_eq!(found(&log), ["point = { x = 0, y = 1 }"]);
}

#[test]
fn a_polymorphic_statement_is_tried_at_nat() {
    let (notes, log) = search("reject/counterexample-polymorphic.sw", true);
    assert_eq!(found(&log[0]), ["xs = [0]", "ys = [1]"]);
    assert!(notes[0].contains("(with a := Nat)"), "{notes:?}");
}

/// The types beside the first argument of an interface are those of the
/// instance found for it, not `Nat` (SW-8196).
#[test]
fn a_statement_about_an_interface_of_two_types_is_tried_where_it_has_an_instance() {
    let source = "\
import Std (Eq, Int, Nat)

interface Measured (a: Type) (b: Type) = { measure: a → b }

instance Measured.nat: Measured Nat Int := { measure = n => n.toInt }

theorem wrong ∀ [auto measured: Measured a b] [auto DecEq b] (x: a) (y: b):
    measured.measure x = y := byComputing
";
    let (notes, log) = search_source("two-types.sw", source.to_string(), true);
    assert_eq!(found(&log[0]), ["x = 0", "y = 1"], "{log:?}");
    assert!(notes[0].contains("(with a := Nat, b := Int)"), "{notes:?}");
}

/// One type that has an instance is taken where `Nat` has none (SW-9250): of
/// several, the first by name of those that have the statement's other
/// instances too, whatever order they are declared in. A type with no values
/// is none to try.
#[test]
fn a_statement_about_an_interface_without_nat_is_tried_at_a_type_that_has_it() {
    let source = "\
import Std (Nat, Void)

type Shade = | Light | Dark
type Azure = | Pale | Deep

interface Coloured (a: Type) = { colour: a → Nat }
interface Sized (a: Type) = { size: a → Nat }
interface Hollow (a: Type) = { hollow: a → Nat }

instance Shade.coloured: Coloured Shade := { colour = _ => 1 }
instance Azure.coloured: Coloured Azure := { colour = _ => 3 }
instance Shade.sized: Sized Shade := { size = _ => 5 }
instance Void.hollow: Hollow Void := { hollow = _ => 7 }

theorem one ∀ [auto coloured: Coloured a] (x: a): coloured.colour x = 4 := byComputing

theorem both ∀ [auto coloured: Coloured a] [auto sized: Sized a] (x: a):
    coloured.colour x = sized.size x := byComputing

theorem empty ∀ [auto hollow: Hollow a] (x: a): hollow.hollow x = 0 := byComputing
";
    let (notes, log) = search_source("no-nat.sw", source.to_string(), true);
    assert_eq!(found(&log[0]), ["x = Pale"], "{log:?}");
    assert!(notes[0].contains("(with a := Azure)"), "{notes:?}");
    assert_eq!(found(&log[1]), ["x = Light"], "{log:?}");
    assert!(notes[1].contains("(with a := Shade)"), "{notes:?}");
    assert!(log[2].out_of_scope.is_some(), "{log:?}");
}

/// A statement that is true at the first type with an instance is tried at the
/// next (SW-9253), and gets no note where it is true at each.
#[test]
fn a_statement_true_at_one_type_with_an_instance_is_tried_at_the_next() {
    let source = "\
import Std (Nat)

type Azure = | Pale | Deep
type Russet = | Fox | Brick
type Shade = | Light | Dark

interface Coloured (a: Type) = { colour: a → Nat }

instance Shade.coloured: Coloured Shade := { colour = match | Light => 3 | Dark => 2 }
instance Russet.coloured: Coloured Russet := { colour = _ => 3 }
instance Azure.coloured: Coloured Azure := { colour = _ => 3 }

theorem third ∀ [auto coloured: Coloured a] (x: a): coloured.colour x = 3 := byComputing

theorem small ∀ [auto coloured: Coloured a] (x: a): coloured.colour x <= 3 := byComputing
";
    let (notes, log) = search_source("next-type.sw", source.to_string(), true);
    assert_eq!(found(&log[0]), ["x = Dark"], "{log:?}");
    assert!(notes[0].contains("(with a := Shade)"), "{notes:?}");
    assert_eq!(notes.len(), 1, "{notes:?}");
    assert!(log[1].found.is_none() && log[1].tried > 0, "{log:?}");
}

#[test]
fn a_hypothesis_never_true_gives_up_silently() {
    let (notes, log) = search("reject/counterexample-gave-up.sw", true);
    assert!(notes.is_empty(), "{notes:?}");
    let log = &log[0];
    assert!(log.found.is_none(), "{log:?}");
    assert!(log.tried > 0 && log.discarded == log.tried, "{log:?}");
}

#[test]
fn out_of_scope_statements_are_not_searched() {
    let (notes, log) = search("reject/counterexample-out-of-scope.sw", true);
    assert!(notes.is_empty(), "{notes:?}");
    assert_eq!(log.len(), 2, "{log:?}");
    for entry in &log {
        assert!(entry.out_of_scope.is_some(), "{entry:?}");
        assert_eq!(entry.tried, 0, "{entry:?}");
    }
    assert!(
        log[0].out_of_scope.as_deref().unwrap().contains("function"),
        "{log:?}"
    );
    assert!(
        log[1]
            .out_of_scope
            .as_deref()
            .unwrap()
            .contains("nothing decides"),
        "{log:?}"
    );
}

#[test]
fn a_statement_with_a_huge_normal_form_is_not_searched() {
    let log = only("reject/lemma-on-large-normal-form.sw");
    let why = log.out_of_scope.as_deref().unwrap_or_default();
    assert!(why.contains("more than 100000 nodes"), "{log:?}");
    assert_eq!(log.tried, 0, "{log:?}");
}

#[test]
fn a_counterexample_at_a_goal() {
    let log = only("goals/counterexample-at-hole.sw");
    assert_eq!(found(&log), ["n = 1"]);
}

/// SW-1997: a one-field record is stored as its field, and the statement's
/// `cave.rows` is a projection (record eta), which the fast runtime lowered
/// at a level its closure's maker didn't have, and crashed.
#[test]
fn a_projection_of_a_one_field_record_is_searched() {
    let source = "type Cave = { rows: Nat }\n\n\
                  theorem probe (cave: Cave) (big: cave.rows = 0): cave.rows = 1 := ?\n";
    let (notes, log) = search_source("one-field.sw", source.into(), true);
    assert_eq!(log.len(), 1, "{log:?}");
    assert_eq!(log[0].runner, Some(Runner::Fast), "{log:?}");
    assert_eq!(found(&log[0]), ["cave = { rows = 0 }"]);
    assert!(
        notes.iter().all(|n| !n.contains("internal error")),
        "{notes:?}"
    );
}

#[test]
fn running_out_of_steps_on_every_input_says_nothing() {
    let (notes, log) = search("goals/counterexample-out-of-steps.sw", true);
    assert!(notes.is_empty(), "{notes:?}");
    let log = &log[0];
    assert!(log.found.is_none(), "{log:?}");
    assert!(
        log.out_of_steps > 0 && log.out_of_steps == log.tried,
        "{log:?}"
    );
}

/// What ends a long search is its steps, so it tries as many inputs on a busy
/// machine as on an idle one (SW-8191).
#[test]
fn a_long_search_ends_at_its_steps() {
    for fast in [true, false] {
        let name = "goals/counterexample-out-of-steps.sw";
        let [once, again] = [(); 2].map(|()| search(name, fast).1);
        assert!(once[0].cut_short && !once[0].by_clock, "{once:?}");
        assert_eq!(once[0].tried, again[0].tried, "{once:?} {again:?}");
        assert!(once[0].tried < 20, "{once:?}");
    }
}

// Stage 2 (§10): random inputs, shrinking, more types.

/// A counterexample needing a list of 12 elements is found by a random
/// list and shrunk to a smallest one.
#[test]
fn a_long_list_is_found_at_random_and_shrunk() {
    let log = only("reject/counterexample-long-list.sw");
    assert_eq!(found(&log), ["xs = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]"]);
    assert_eq!(log.found_by, Some(Phase::Random), "{log:?}");
    assert!(log.shrinks > 0, "{log:?}");
    // Every input up to a size was tried first.
    assert_eq!(log.tried - log.random, MAX_INPUTS / 2, "{log:?}");
}

/// A `Nat` bug at 2^64 is found: random numbers include a machine word's
/// edges.
#[test]
fn a_bug_at_a_machine_words_edge_is_found() {
    let log = only("reject/counterexample-word-edge.sw");
    assert_eq!(found(&log), ["n = 18446744073709551616"]);
    assert_eq!(log.found_by, Some(Phase::Random), "{log:?}");
}

/// SW-907: an edge number used as a count of doublings or as an exponent
/// makes huge numbers in few steps. Each operation on a big number costs a
/// step per word, on the fast runtime and on the reference evaluator alike,
/// so those inputs run out of steps and the test tier's memory cap is never
/// reached; before, either went past 4 GB in seconds. The time is a loose
/// backstop, many times the budget.
#[test]
fn big_numbers_count_toward_an_inputs_steps() {
    for (fast, runner) in [(true, Runner::Fast), (false, Runner::Reference)] {
        let (notes, log) = search("goals/counterexample-big-numbers.sw", fast);
        assert!(notes.is_empty(), "{notes:?}");
        let searched: Vec<&str> = log.iter().map(|l| l.theorem.as_str()).collect();
        assert_eq!(searched, ["doubleTimesHalved", "powTwoIsPow"], "{log:?}");
        for l in &log {
            assert_eq!(l.runner, Some(runner), "{l:?}");
            assert!(l.found.is_none() && l.random > 0, "{l:?}");
            assert!(l.out_of_steps > 0, "{l:?}");
            assert!(l.micros.is_none_or(|m| m < 10_000_000), "{l:?}");
        }
    }
}

/// A record with `(ok: lo <= hi)` never has `lo > hi`: the true statement
/// about it holds on every input, none discarded, and the false one's
/// counterexample is a range that exists.
#[test]
fn a_proof_field_is_kept_true() {
    let (notes, log) = search("reject/counterexample-proof-field.sw", true);
    assert_eq!(log.len(), 2, "{log:?}");
    assert!(log[0].found.is_none(), "{:?}", log[0]);
    assert_eq!(log[0].tried, MAX_INPUTS, "{:?}", log[0]);
    assert!(log[0].random > 0 && log[0].discarded == 0, "{:?}", log[0]);
    assert_eq!(found(&log[1]), ["r = { lo = 0, hi = 1, ok = byComputing }"]);
    assert_eq!(notes.len(), 1, "{notes:?}");
}

#[test]
fn text_and_characters_are_inputs() {
    let (_, log) = search("reject/counterexample-text.sw", true);
    assert_eq!(found(&log[0]), ["t = \"ab\""]);
    assert_eq!(log[0].found_by, Some(Phase::Enumerated));
    // Found at random, and shrunk to the smallest character past ASCII.
    assert_eq!(found(&log[1]), ["c = '\\u{80}'"]);
    assert_eq!(log[1].found_by, Some(Phase::Random));
}

#[test]
fn the_library_types_are_inputs() {
    let (_, log) = search("reject/counterexample-library-types.sw", true);
    let found: Vec<Vec<&str>> = log.iter().map(found).collect();
    assert_eq!(
        found,
        [
            vec!["x = Float.nan"],
            vec!["i = 4"],
            vec!["v = Vec.fromList [1, 0, 0]"],
            vec!["m = Map.fromList [(0, 0)]"],
            vec!["s = Set.fromList [0]"],
        ]
    );
}

/// The same statement gets the same random inputs every time (§5.1).
#[test]
fn the_random_inputs_are_the_same_every_time() {
    let a = only("reject/counterexample-long-list.sw");
    let b = only("reject/counterexample-long-list.sw");
    assert_eq!((a.tried, a.shrinks), (b.tried, b.shrinks));
}

/// `check --counterexamples` (D1159): every written theorem of the program
/// is searched, its proof checked or not, each with a verdict.
fn verdicts(name: &str) -> Vec<(String, bool, Verdict, String)> {
    let text = example(name);
    let name = name.to_string();
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        let _ = session.load(&name, &text);
        let budget = Budget {
            inputs: 2000,
            ..ON_AUDIT
        };
        session
            .search_theorems(budget, &|_| true)
            .into_iter()
            .map(|s| {
                let (verdict, line) = s.verdict();
                (s.name, s.checked, verdict, line)
            })
            .collect()
    })
}

#[test]
fn check_counterexamples_gives_every_theorem_a_verdict() {
    let found = verdicts("reject/counterexample-proof-field.sw");
    let rows: Vec<(&str, bool, Verdict)> = found
        .iter()
        .map(|(name, checked, verdict, _)| (name.as_str(), *checked, *verdict))
        .collect();
    assert_eq!(
        rows,
        [
            // The record's `Range.ext` is generated, so not searched
            // ([`stitchwort_driver::audit`] counts it apart too).
            ("rangeOrdered", false, Verdict::NoneFound),
            ("rangeEmpty", false, Verdict::False),
        ],
        "{found:?}"
    );
    assert_eq!(
        found[0].3,
        "none in 2000 cases (sizes up to 63; evidence, not a proof)"
    );
    assert_eq!(
        found[1].3,
        "counterexample: r = { lo = 0, hi = 1, ok = byComputing }"
    );
    // Out of scope: said why.
    let out = verdicts("reject/counterexample-out-of-scope.sw");
    assert_eq!(out[0].2, Verdict::NotApplicable, "{out:?}");
    assert_eq!(out[0].3, "not applicable: `f` is a function");
}

/// `f.unfold`, the equation the compiler proves for a `decreasing`
/// definition, is generated: like audit, `check --counterexamples` searches
/// the theorems written in source, not it (SW-2866).
#[test]
fn a_decreasing_definitions_unfold_is_not_searched() {
    let source = "def halvings (n: Nat) (count: Nat): Nat
    decreasing n
:=
  let next := n / 2
  if h: next < n then halvings next (count + 1) else count

theorem written (n: Nat): n = n := byComputing
";
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        let _ = session.load("unfold.sw", source);
        let budget = Budget {
            inputs: 200,
            ..ON_REQUEST
        };
        let names: Vec<String> = session
            .search_theorems(budget, &|_| true)
            .into_iter()
            .map(|s| s.name)
            .collect();
        assert!(names.iter().any(|n| n == "written"), "{names:?}");
        assert!(!names.iter().any(|n| n == "halvings.unfold"), "{names:?}");
    });
}

/// SW-903: a false statement whose hypothesis only short lists satisfy
/// (the numbers from 0 to 29 are a counterexample, but random lists that long
/// are almost never increasing) has none found, and the verdict says the
/// hypotheses held only for inputs of a few constructors, far fewer than
/// the inputs made: weak evidence. Its total size is no help: a list of
/// one large number held, as large in total as anything made.
#[test]
fn hypotheses_held_only_for_small_inputs_are_weak_evidence() {
    let log = only("goals/counterexample-weak-evidence.sw");
    assert!(log.found.is_none(), "{log:?}");
    assert!(log.discarded > 0, "{log:?}");
    // Far below the 30 of a counterexample.
    assert!(log.held_shape <= 5, "{log:?}");
    assert!(log.tried_shape >= 4 * log.held_shape, "{log:?}");
    assert!(
        log.held_size * 2 >= log.enumerated_size.max(log.random_size),
        "{log:?}"
    );
    let found = verdicts("goals/counterexample-weak-evidence.sw");
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].2, Verdict::NoneFound, "{found:?}");
    let line = &found[0].3;
    assert!(
        line.starts_with(
            "none in 2000 cases (evidence, not a proof), but the hypotheses held only for \
             inputs of up to "
        ) && line.ends_with(" made: weak evidence, unless they allow no larger ones"),
        "{line}"
    );
    assert!(line.contains(" constructors of the "), "{line}");
}

/// SW-903: with no hypotheses, or none discarding anything, the size the
/// hypotheses held up to is the size made, and the verdict is as before;
/// with a hypothesis most inputs satisfy (`b <= a`), about as large.
#[test]
fn the_size_held_is_the_size_made_without_discards() {
    let log = only("reject/counterexample-true-statement.sw");
    assert_eq!(log.discarded, 0, "{log:?}");
    assert_eq!(
        log.held_size,
        log.enumerated_size.max(log.random_size),
        "{log:?}"
    );
    assert_eq!(log.held_shape, log.tried_shape, "{log:?}");
    let (_, log) = search("reject/counterexample-sub-add.sw", true);
    let below = &log[1];
    assert!(below.discarded > 0, "{below:?}");
    let made = below.enumerated_size.max(below.random_size);
    assert!(below.held_size * 2 >= made, "{below:?}");
    let found = verdicts("reject/counterexample-sub-add.sw");
    assert!(
        found[1].3.ends_with("; evidence, not a proof)") && !found[1].3.contains("weak"),
        "{found:?}"
    );
}

/// On theorems that check, no counterexample (a soundness canary, §7.3).
#[test]
fn theorems_that_check_have_no_counterexample() {
    for name in ["accept/integers.sw", "accept/list-toolkit.sw"] {
        let found = verdicts(name);
        assert!(found.iter().all(|(_, checked, _, _)| *checked), "{name}");
        assert!(
            found.iter().all(|(_, _, v, _)| *v != Verdict::False),
            "{name}: {found:?}"
        );
        assert!(
            found.iter().any(|(_, _, v, _)| *v == Verdict::NoneFound),
            "{name}: {found:?}"
        );
    }
}

/// Acceptance test 11: the reference evaluator, forced, finds the same
/// counterexamples (and says the same) as the fast runtime.
#[test]
fn the_fast_runtime_and_the_reference_evaluator_agree() {
    for name in [
        "reject/counterexample-reverse-append.sw",
        "reject/counterexample-sub-add.sw",
        "reject/counterexample-true-statement.sw",
        "reject/counterexample-data-type.sw",
        "reject/counterexample-record.sw",
        "reject/counterexample-polymorphic.sw",
        "goals/counterexample-at-hole.sw",
        "reject/counterexample-long-list.sw",
        "reject/counterexample-word-edge.sw",
        "reject/counterexample-proof-field.sw",
        "reject/counterexample-text.sw",
        "reject/counterexample-library-types.sw",
    ] {
        let (fast_notes, fast) = search(name, true);
        let (reference_notes, reference) = search(name, false);
        assert_eq!(fast_notes, reference_notes, "{name}");
        assert!(
            !fast_notes.iter().any(|n| n.contains("internal error")),
            "{name}"
        );
        for (f, r) in fast.iter().zip(&reference) {
            assert_eq!(f.found, r.found, "{name}");
            assert!(!f.disagreed, "{name}");
            assert_eq!(r.runner, Some(Runner::Reference), "{name}");
            if f.found.is_some() {
                assert_eq!(f.runner, Some(Runner::Fast), "{name}");
                assert_eq!(f.tried, r.tried, "{name}");
            }
        }
    }
}

/// Acceptance test 9: theorems that check are never searched.
#[test]
fn theorems_that_check_are_not_searched() {
    for name in [
        "accept/integers.sw",
        "accept/omega-basics.sw",
        "accept/list-toolkit.sw",
    ] {
        let (notes, log) = search(name, true);
        assert!(notes.is_empty() && log.is_empty(), "{name}: {log:?}");
    }
}

/// The proposal's §12 measurement: how many theorems of the library and of
/// the AoC solutions are in scope for the search (their statements could be
/// searched, were their proofs to fail), and why the rest aren't.
/// `cargo test --release -p stitchwort-driver --test counterexamples --
/// --ignored --nocapture scope`.
#[test]
#[ignore]
fn scope() {
    use std::collections::BTreeMap;
    use stitchwort_core::DefId;
    use stitchwort_core::globals::State;
    use stitchwort_driver::project::{DiskFiles, Target};
    with_stack(STACK, || {
        let mut session = Session::eager_for_stack(STACK);
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
        if let Err(errors) = session.load_project(&DiskFiles { root }, "aoc", &Target::Everything) {
            panic!("aoc doesn't load: {errors:#?}");
        }
        let theorems: Vec<(DefId, String)> = (0..session.elab.kernel.env.defs().len())
            .map(DefId)
            .filter(|id| {
                let def = session.elab.kernel.def(*id);
                def.theorem() && def.state() == State::Final && !def.path().contains('%')
            })
            .map(|id| (id, session.elab.kernel.def(id).path().to_string()))
            .collect();
        let mut tally: BTreeMap<(&str, String), usize> = BTreeMap::new();
        for (id, path) in theorems {
            let part = if path.starts_with("Aoc") {
                "aoc"
            } else {
                "std"
            };
            let outcome = match session.elab.counterexample_scope(id) {
                Ok(()) => "in scope".to_string(),
                Err(why) => {
                    let kind = [
                        "is a function",
                        "nothing decides the conclusion",
                        "nothing decides `",
                        "no inputs for",
                        "isn't a type of data",
                        "depends on another parameter",
                    ]
                    .into_iter()
                    .find(|k| why.contains(k))
                    .unwrap_or("other");
                    if kind == "other" || std::env::var("SCOPE_VERBOSE").is_ok() {
                        eprintln!("{path}: {why}");
                    }
                    format!("out: {kind}")
                }
            };
            *tally.entry((part, outcome)).or_default() += 1;
        }
        for ((part, outcome), n) in &tally {
            println!("{part}\t{n}\t{outcome}");
        }
    });
}

/// A kept session probes the same failing theorem over and over (SW-1818):
/// what it holds of the searches stays the same size, and the statement is
/// searched once.
#[test]
fn repeated_probes_of_a_failing_theorem_leave_the_session_the_same_size() {
    let text = example("reject/counterexample-reverse-append.sw");
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        let mark = session.mark();
        let mut notes = Vec::new();
        for _ in 0..20 {
            let diagnostics = session.load("probe.sw", &text).unwrap_err();
            notes.push(
                diagnostics
                    .iter()
                    .flat_map(|d| d.notes.iter())
                    .filter(|n| n.contains("this statement is false"))
                    .cloned()
                    .collect::<Vec<_>>(),
            );
            session.rewind(&mark);
            assert_eq!(session.elab.present.counterexample_log.borrow().len(), 0);
            assert_eq!(session.elab.present.remembered_searches(), 1);
        }
        assert_eq!(notes[0].len(), 1, "{notes:?}");
        assert!(notes.iter().all(|n| *n == notes[0]), "{notes:?}");
    });
}

/// A statement that mentions a definition that failed has no content hash,
/// so no search of it is remembered: editing that definition could not
/// change the key.
#[test]
fn a_statement_mentioning_a_failed_definition_is_not_remembered() {
    use stitchwort_core::DefId;
    use stitchwort_core::hash::type_hash;
    let text = "def bad (n: Nat): Nat := true\n\
                theorem t (n: Nat): bad n = 0 := byComputing\n\
                theorem u (n: Nat): n + 1 = n := byComputing\n";
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        let _ = session.load("failed.sw", text);
        let g = &session.elab.ev();
        let _op = g
            .machine
            .budget
            .operation(stitchwort_core::Limits::for_stack(STACK));
        let hash_of = |name: &str| {
            let id = (0..g.env.defs().len())
                .map(DefId)
                .rev()
                .find(|id| g.def(*id).name().to_string() == name);
            id.map(|id| type_hash(g, id).unwrap())
        };
        let t = hash_of("t").expect("t is declared");
        assert!(t.is_none(), "t mentions a failed definition");
        let u = hash_of("u").expect("u is declared");
        assert!(u.is_some(), "u mentions only final definitions");
    });
}

/// SW-7876: a proof field that takes long to compute stops the making of
/// inputs at the search's own allowance (two million steps on a failing
/// proof), and the next theorem's search is as ever.
#[test]
fn a_slow_proof_field_ends_the_making_of_inputs() {
    let name = "reject/counterexample-slow-proof-field.sw";
    let work = |search: bool| {
        let text = example(name);
        with_stack(STACK, move || {
            let mut session = Session::for_stack(STACK);
            session.elab.options.no_counterexamples = !search;
            let before = session.elab.kernel.machine.budget.total_work();
            assert!(session.load(name, &text).is_err());
            session.elab.kernel.machine.budget.total_work() - before
        })
    };
    let (with, without) = (work(true), work(false));
    assert!(
        with < without + 3_000_000,
        "{with} steps with the search, {without} without"
    );
    let (_, log) = search(name, true);
    assert_eq!(log.len(), 2, "{log:?}");
    assert!(log[0].found.is_none() && !log[0].exhaustive, "{:?}", log[0]);
    assert_eq!(found(&log[1]), ["q = 6"]);
}

/// SW-7876: sixty records with no value of size 0 are enumerated from total
/// size sixty, not after every way of sharing out each smaller total, and
/// the empty sizes before it aren't taken for the end of the inputs.
#[test]
fn many_records_are_enumerated_from_the_smallest_total_they_have() {
    let log = only("reject/counterexample-many-records.sw");
    assert_eq!(log.inputs, MAX_INPUTS / 2, "{log:?}");
    assert!(log.enumerated_size >= 60 && !log.exhaustive, "{log:?}");
}

/// SW-7915: a parameter a hypothesis gives is taken from its computed side
/// though something decides the hypothesis, so nothing is compared in vain.
#[test]
fn a_parameter_a_decided_hypothesis_gives_is_taken_from_it() {
    let (notes, log) = search("reject/counterexample-taken-from-hypothesis.sw", true);
    let all: Vec<Vec<&str>> = log.iter().map(found).collect();
    assert_eq!(notes.len(), log.len(), "{log:?}");
    assert_eq!(
        all,
        [
            vec!["xs = [0]", "count = 1", "first = 7"],
            vec!["xs = [0, 0]", "x = 500", "y = 600"],
            vec!["xs = [0, 0]", "x = 500", "y = 600"],
            vec!["n = 901", "xs = [0]"],
            vec!["xs = [0]", "ys = []", "n = 701"],
            vec!["xs = [0]", "n = 1"],
            vec!["xs = []", "e = 0"],
            vec!["a = 1", "b = 0", "c = 0"],
        ],
        "{log:?}"
    );
    // The enumeration has only `xs` to go through.
    assert!(log[0].tried <= 3, "{:?}", log[0]);
}

/// SW-8424: a parameter that a hypothesis says is in a computed list is
/// taken from one of its elements, also one after the first.
#[test]
fn a_parameter_in_a_computed_list_is_taken_from_it() {
    let (notes, log) = search("reject/counterexample-taken-from-a-list.sw", true);
    let all: Vec<Vec<&str>> = log.iter().map(found).collect();
    assert_eq!(notes.len(), log.len(), "{log:?}");
    assert_eq!(
        all,
        [
            vec![
                "jobs = [{ id = 0, done = False, after = 1 }]",
                "id = 0",
                "job = { id = 0, done = False, after = 1 }"
            ],
            vec!["xs = [1]", "n = 701"],
            vec!["n = 2", "m = 901", "k = 901"],
            vec!["xs = [0, 0, 0]", "n = 501"],
        ],
        "{log:?}"
    );
}

/// SW-5245: a parameter that a hypothesis says is in a list that is itself a
/// parameter is found though its type is a record, and so is a point inside
/// it. Both get smaller together with the list.
#[test]
fn a_parameter_is_taken_from_inside_another() {
    let text = "import Std (Bool, List, Nat)\n\n\
                type Point = { x: Nat, y: Nat }\n\
                type Rect = { corner: Point, width: Nat, height: Nat }\n\
                type Claim = { id: Nat, rect: Rect }\n\n\
                def Rect.contains (rect: Rect) (point: Point): Bool :=\n  \
                rect.corner.x ≤ point.x && point.x < rect.corner.x + rect.width\n    \
                && rect.corner.y ≤ point.y && point.y < rect.corner.y + rect.height\n\n\
                theorem tooWide ∀ (claims: List Claim) (claim: Claim) (member: claim ∈ claims)\n    \
                (point: Point) (inClaim: claim.rect.contains point = True):\n    \
                claim.rect.width ≤ 1 := arithmetic\n";
    let (notes, log) = search_source("inside", text.to_string(), true);
    assert_eq!((notes.len(), log.len()), (1, 1), "{log:?}");
    assert_eq!(log[0].found_by, Some(Phase::Random));
    assert_eq!(log[0].runner, Some(Runner::Fast));
    let claim = "{ id = 0, rect = { corner = { x = 0, y = 0 }, width = 2, height = 1 } }";
    assert_eq!(
        found(&log[0]),
        [
            format!("claims = [{claim}]").as_str(),
            format!("claim = {claim}").as_str(),
            "point = { x = 0, y = 0 }"
        ]
    );
}

/// SW-7915: where the side a parameter would be taken from gives no answer,
/// the parameter is made and compared instead, and what that finds is still
/// found. A definition by well-founded recursion computes only with proofs
/// erased, and a record with a proof field isn't data then.
#[test]
fn a_side_with_no_answer_leaves_the_parameter_made() {
    let text = "import Std (Nat)\n\n\
                type Small = { n: Nat, ok: n ≤ 9 }\n\n\
                theorem stepDown ∀ (k n: Nat) [auto h: k < n]: n - (k + 1) < n - k := arithmetic\n\n\
                def climb (k n: Nat): Nat\n    decreasing n - k\n:=\n  \
                if k < n then 1 + climb (k + 1) n [decreasing := stepDown k n] else 0\n\n\
                def climbSmall (k n: Nat): Small\n    decreasing n - k\n:=\n  \
                if k < n then climbSmall (k + 1) n [decreasing := stepDown k n] else { n = 1 }\n\n\
                theorem number ∀ (k n m: Nat) (h: climb k n = m): m = 0 := byComputing\n\n\
                theorem withProof ∀ (k n: Nat) (s: Small) (h: climbSmall k n = s): s.n = 0 :=\n  \
                byComputing\n";
    let (_, log) = search_source("no-answer", text.to_string(), true);
    assert_eq!(log.len(), 2, "{log:?}");
    // A number is data, erased or not: taken.
    assert_eq!(found(&log[0]), ["k = 0", "n = 1", "m = 1"]);
    assert_eq!(log[0].runner, Some(Runner::Reference));
    // Made: the inputs run on the fast runtime again.
    assert_eq!(
        found(&log[1]),
        ["k = 0", "n = 0", "s = { n = 1, ok = byComputing }"]
    );
    assert_eq!(log[1].runner, Some(Runner::Fast));
    assert_eq!(log[1].theorem, "withProof");
}

/// SW-9037: "every result of `f x` is good" is false at an input that `f`
/// gives a bad result for. Each case is described in the source.
#[test]
fn a_bad_result_of_a_computation_is_a_counterexample() {
    let text = r#"import Std (Nat, Fail, Effect, IO, Fin, Void, Text, Option)

def small (n: Nat): {Fail} Nat := match n with
  | 0 => 0
  | 3 => 12
  | _ => Fail.fail "large"

-- False at 3.
theorem smallSpec ∀ (n: Nat): Effect.Always (x => x < 9) (small n) := ?

-- True: `small` fails on the rest.
theorem smallButThree ∀ (n: Nat) (other: n ≠ 3): Effect.Always (x => x < 9) (small n) := ?

-- False: `small` answers on 0.
theorem smallNever ∀ (n: Nat): Effect.Always (_ => Void) (small n) := ?

-- `P` may depend on the input.
theorem smallSame ∀ (n: Nat): Effect.Always (x => x = n) (small n) := ?

def says (n: Nat): {IO} Nat := match n with
  | 0 => 0
  | Succ _ =>
    IO.print "working"
    n + 1

-- False: what `IO.print` answers changes nothing.
theorem saysSpec ∀ (n: Nat): Effect.Always (x => x = n) (says n) := ?

def reads (n: Nat): {IO} Nat :=
  let line := IO.readLine ()
  if line == Some "x" then n + 1 else n

-- False, but only for one of the lines it may read: nothing is said.
theorem readsSpec ∀ (n: Nat): Effect.Always (x => x = n) (reads n) := ?

ability Ask where
  ask: Nat → {Ask} Fin 0

def asks (n: Nat): {Ask} Nat := match n with
  | 0 => 0
  | Succ _ =>
    let _ := Ask.ask n
    n + 1

-- True: no answer has the type `Fin 0`.
theorem asksSpec ∀ (n: Nat): Effect.Always (x => x = n) (asks n) := ?

-- Nothing decides this of a result.
theorem undecided ∀ (n: Nat): Effect.Always (x => ∀ (k: Nat) => x ≤ x + k) (small n) := ?

theorem down ∀ (k n: Nat) [auto h: k < n]: n - (k + 1) < n - k := arithmetic

def climb (k n: Nat): {Fail} Nat
    decreasing n - k
:=
  if k < n then climb (k + 1) n [decreasing := down k n] else if n == 2 then Fail.fail "two" else k

-- False, of a computation by well-founded recursion.
theorem climbSpec ∀ (n: Nat): Effect.Always (x => x < 3) (climb 0 n) := ?
"#;
    let (notes, log) = search_source("bad-result", text.to_string(), true);
    let all: Vec<(&str, Option<Vec<&str>>)> = (log.iter())
        .map(|l| {
            let found = l
                .found
                .as_ref()
                .map(|f| f.iter().map(String::as_str).collect());
            (l.theorem.as_str(), found)
        })
        .collect();
    assert_eq!(
        all,
        [
            ("smallSpec", Some(vec!["n = 3"])),
            ("smallButThree", None),
            ("smallNever", Some(vec!["n = 0"])),
            ("smallSame", Some(vec!["n = 3"])),
            ("saysSpec", Some(vec!["n = 1"])),
            ("readsSpec", None),
            ("asksSpec", None),
            ("undecided", None),
            ("climbSpec", Some(vec!["n = 3"])),
        ],
        "{log:#?}"
    );
    assert!(
        notes[0].ends_with(
            "n = 3\n`Effect.Always (x => x < 9) (small n)` is false at those values: `small n` \
             gives 12"
        ),
        "{}",
        notes[0]
    );
    // Searched, and nothing found, for the reason the source gives.
    assert!(log[1].results > 0 && log[1].discarded > 0, "{:?}", log[1]);
    assert!(
        log[5].unanswered > 0 && log[5].tried == log[5].unanswered,
        "{:?}",
        log[5]
    );
    assert!(log[6].unanswered > 0, "{:?}", log[6]);
    let why = log[7].out_of_scope.as_deref().expect("out of scope");
    assert!(
        why.starts_with("nothing decides what it says of a result"),
        "{why}"
    );
}

/// SW-9043: a statement about every result of a computation that takes a
/// function, a property or a computation is tried with a few made for it.
/// Each case is described in the source.
#[test]
fn a_function_a_property_or_a_computation_is_made_for_a_bad_result() {
    let text = r#"import Std (Bool, Effect, Fail, List, Nat)
import Std.Effect (Comp)

def pick (keep: Nat → Bool) (xs: List Nat): {Fail} Nat := match xs with
  | [] => Fail.fail "none"
  | [x, ..rest] => if keep x then x else pick keep rest

-- A function to data. False, then true.
theorem pickDropped ∀ (keep: Nat → Bool) (xs: List Nat): Effect.Always (x => keep x = False) (pick keep xs) := ?

theorem pickKept ∀ (keep: Nat → Bool) (xs: List Nat): Effect.Always (x => keep x = True) (pick keep xs) := ?

def twice (step: Nat → {Fail} Nat) (n: Nat): {Fail} Nat := step (step n)

-- A function that performs something. False, then true.
theorem twiceStays ∀ (step: Nat → {Fail} Nat) (n: Nat): Effect.Always (x => x = n) (twice step n) := ?

theorem twiceAny ∀ (step: Nat → {Fail} Nat) (n: Nat): Effect.Always (x => x + n = n + x) (twice step n) := ?

-- A property. False, then false of a list with a good number, then true of
-- one good number.
theorem pickGood ∀ (good: Nat → Prop) (xs: List Nat): Effect.Always good (pick (_ => True) xs) := ?

theorem pickAnyGood ∀ (good: Nat → Prop) (xs: List Nat) (some: List.Any good xs): Effect.Always good (pick (_ => True) xs) := ?

theorem pickZero ∀ (good: Nat → Prop) (zero: good 0): Effect.Always good (pick (_ => True) [0]) := ?

-- A computation of any operations. False, then true.
theorem gives ∀ [op: Type] [res: op → Type] (comp: Comp op res Nat): Effect.Always (x => x = 0) comp := ?

theorem givesAny ∀ [op: Type] [res: op → Type] (comp: Comp op res Nat): Effect.Always (x => Unit) comp := ?

-- Nothing decides what a hypothesis says of every number.
theorem allGood ∀ (good: Nat → Prop) (all: ∀ (x: Nat) => good x) (xs: List Nat): Effect.Always good (pick (_ => True) xs) := ?

-- False, but no function made is one that the hypotheses hold for: nothing
-- is said of the hypotheses either.
theorem particular ∀ (keep: Nat → Bool) (zero: keep 0 = True) (one: keep 1 = False) (two: keep 2 = True)
    (xs: List Nat):
    Effect.Always (x => x = 0) (pick keep xs) :=
  ?
"#;
    let (notes, log) = search_source("made", text.to_string(), true);
    let all: Vec<(&str, Option<Vec<&str>>)> = (log.iter())
        .map(|l| {
            let found = (l.found.as_ref()).map(|f| f.iter().map(String::as_str).collect());
            (l.theorem.as_str(), found)
        })
        .collect();
    assert_eq!(
        all,
        [
            (
                "pickDropped",
                Some(vec![
                    "keep = x => if x = 0 then False else True",
                    "xs = [1]"
                ])
            ),
            ("pickKept", None),
            (
                "twiceStays",
                Some(vec!["step = x => if x = 0 then 0 else 1", "n = 2"])
            ),
            ("twiceAny", None),
            ("pickGood", Some(vec!["good = x => x = 0", "xs = [1]"])),
            (
                "pickAnyGood",
                Some(vec!["good = x => x = 0", "xs = [1, 0]"])
            ),
            ("pickZero", None),
            ("gives", Some(vec!["res = _ => Nat", "comp = Done 1"])),
            ("givesAny", None),
            ("allGood", None),
            ("particular", None),
        ],
        "{log:#?}"
    );
    assert_eq!(notes.len(), 5, "{notes:#?}");
    let of = |name: &str| log.iter().find(|l| l.theorem == name).expect("searched");
    for name in ["pickKept", "twiceAny", "pickZero", "givesAny"] {
        let log = of(name);
        assert!(log.out_of_scope.is_none() && log.results > 0, "{log:?}");
    }
    let why = |name: &str| of(name).out_of_scope.as_deref().expect("out of scope");
    assert!(
        why("allGood").starts_with("nothing decides"),
        "{}",
        why("allGood")
    );
    assert_eq!(
        why("particular"),
        "no function or property tried made its hypotheses true"
    );
}

/// A type whose proof field computes to something other than equations has the
/// inputs for which an instance decides that it holds (SW-9293).
#[test]
fn a_proof_field_is_decided() {
    let text = "import Std (List, Nat, Text)\n\n\
        type Currency = { code: Text, coded: code == \"\" || code.length == 3 }\n\n\
        type Named = { name: Text, named: name ≠ \"\" }\n\n\
        type Posting = { amount: Nat, currency: Currency }\n\n\
        theorem coded ∀ (c: Currency): c.code.length = 0 ∨ c.code.length = 3 := byComputing\n\n\
        theorem ones ∀ (ps: List Posting): ps.length = ps.sumBy .amount := byComputing\n\n\
        theorem short ∀ (n: Named): n.name.length = 1 := byComputing\n";
    let (_, log) = search_source("decided", text.to_string(), true);
    let of = |name: &str| log.iter().find(|l| l.theorem == name).expect("searched");
    let coded = of("coded");
    assert!(
        coded.found.is_none() && coded.out_of_scope.is_none(),
        "{coded:?}"
    );
    assert!(coded.tried > 1 && coded.discarded == 0, "{coded:?}");
    assert_eq!(
        found(of("ones")),
        ["ps = [{ amount = 0, currency = { code = \"\", coded = Std.byDecision } }]"]
    );
    assert_eq!(
        found(of("short")),
        ["n = { name = \"aa\", named = Std.byDecision }"]
    );
}

/// Few texts are a `Currency`, so listing its values takes many steps. Enough
/// are left to run the inputs, with as many inputs as `check --counterexamples`
/// has too (SW-9293).
#[test]
fn a_rare_proof_field_leaves_steps_to_run_the_inputs() {
    let text = "import Std (Int, List, Nat, Option, Text)\n\n\
        type Currency = { code: Text, coded: code == \"\" || code.length == 3 }\n\n\
        type Path = { parts: List Text, some: parts ≠ [] }\n\n\
        type Draft = { path: Path, amount: Option (Int, Currency) }\n\n\
        def signed (drafts: List Draft): List Int := drafts.map (draft =>\n  \
        match draft.amount with\n    | Some (amount, _) => amount\n    | None => 0)\n\n\
        theorem zero ∀ (drafts: List Draft) (one: drafts.count (.amount.isNone) = 1)\n    \
        (_currency: Currency):\n    \
        (signed drafts).sumBy (n => n) = 0 :=\n  byComputing\n";
    let (_, log) = search_source("rare", text.to_string(), true);
    assert!(log[0].found.is_some(), "{log:?}");
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        let _ = session.load("rare", text);
        let searched = session.search_theorems(ON_REQUEST, &|_| true);
        assert_eq!(searched.len(), 1);
        assert!(searched[0].note.is_some(), "{:?}", searched[0].log);
    });
}

/// The texts and the numbers that a type's proof field and a program name are
/// among the inputs, so a type that few of them fit has values (SW-9324).
#[test]
fn texts_in_the_program_are_inputs() {
    let text = "import Std (Nat, Text)\n\n\
        type Currency = { code: Text, known: code == \"EUR\" || code == \"GBP\" }\n\n\
        type Port = { number: Nat, known: number == 8080 || number == 443 }\n\n\
        type Seat = { row: Nat, known: row == 20 || row == 30 }\n\n\
        def greeting (line: Text): Nat := match line with\n  \
        | \"hello there\" => 1\n  | \"hi, \" ++ name => 2\n  | _ => 0\n\n\
        theorem euro ∀ (c: Currency): c.code = \"EUR\" := byComputing\n\n\
        theorem secure ∀ (p: Port): p.number = 443 := byComputing\n\n\
        theorem front ∀ (s: Seat): s.row = 20 := byComputing\n\n\
        theorem compared ∀ (s: Text): (s == \"no such key\") = False := byComputing\n\n\
        theorem silent ∀ (s: Text): greeting s = 0 := byComputing\n\n\
        theorem wordless ∀ (s: Text): (greeting s == 1) = False := byComputing\n";
    let (_, log) = search_source("texts", text.to_string(), true);
    let of = |name: &str| {
        let searched = log.iter().find(|l| l.theorem == name);
        found(searched.expect("searched"))
    };
    assert_eq!(of("euro"), ["c = { code = \"GBP\", known = byComputing }"]);
    assert_eq!(of("secure"), ["p = { number = 8080, known = byComputing }"]);
    assert_eq!(of("front"), ["s = { row = 30, known = byComputing }"]);
    assert_eq!(of("compared"), ["s = \"no such key\""]);
    assert_eq!(of("silent"), ["s = \"hi, \""]);
    assert_eq!(of("wordless"), ["s = \"hello there\""]);
}

/// The values that fit a type's proof fields are found by running those on
/// unknown fields, where hardly any made without looking at them fits (SW-9325):
/// by a check of each character, and for an entry by several at once, one a
/// function of the program's over records. `sent` needs a number far past those
/// listed, and then larger ones too.
#[test]
fn proof_fields_say_which_values_fit() {
    let text = "import Std (Bool, List, Nat, Text)\n\n\
        type Code = { text: Text, coded: text.length == 3 && text.toList.all .isAsciiUppercase }\n\n\
        type Posting = { amount: Nat, out: Bool }\n\n\
        def balanced (ps: List Posting): Bool :=\n  \
        ps.sumBy (p => if p.out then p.amount else 0)\n    \
        == ps.sumBy (p => if p.out then 0 else p.amount)\n\n\
        type Entry = {\n  code: Code,\n  postings: List Posting,\n  \
        several: 2 ≤ postings.length,\n  even: balanced postings,\n  \
        some: 0 < postings.sumBy .amount\n}\n\n\
        type Parcel = { code: Code, weight: Nat, heavy: 2000 ≤ weight }\n\n\
        theorem coded ∀ (c: Code): c.text = \"\" := byComputing\n\n\
        theorem two ∀ (a b: Code): a.text = b.text := byComputing\n\n\
        theorem entered ∀ (e: Entry): e.postings = [] := byComputing\n\n\
        theorem sent ∀ (p: Parcel): p.weight ≤ 2001 := byComputing\n";
    let (_, log) = search_source("fitting", text.to_string(), true);
    let of = |name: &str| {
        let searched = log.iter().find(|l| l.theorem == name);
        found(searched.expect("searched"))
    };
    let aaa = "{ text = \"AAA\", coded = Both byComputing byComputing }";
    assert_eq!(of("coded"), [format!("c = {aaa}")]);
    assert_eq!(of("two")[0], format!("a = {aaa}"));
    assert_eq!(
        of("entered"),
        [format!(
            "e = {{ code = {aaa}, postings = [{{ amount = 1, out = True }}, \
             {{ amount = 1, out = False }}], several = byComputing, even = byComputing, \
             some = byComputing }}"
        )]
    );
    assert_eq!(
        of("sent"),
        [format!(
            "p = {{ code = {aaa}, weight = 2002, heavy = byComputing }}"
        )]
    );
}

/// The statement itself is run on unknown inputs, for what those made without
/// looking at it don't meet (SW-9376): a text that a reader accepts, and a list
/// whose elements are to be at least so much. Not for a proved theorem's audit.
#[test]
fn a_statement_is_run_on_inputs_not_known_yet() {
    let text = "import Std (Bool, Char, List, Nat, Option, Text)\n\n\
        def digit (c: Char): Bool := '0' ≤ c && c ≤ '9'\n\n\
        def clock (line: Text): Option Nat := match line.toList with\n  \
        | [a, b, ':', c, d, ':', e, f] => if [a, b, c, d, e, f].all digit \
        then Some (a.toNat - '0'.toNat) else None\n  | _ => None\n\n\
        theorem early ∀ (line: Text) (hour: Nat) (read: clock line = Some hour): hour = 7 := ?\n\n\
        theorem short ∀ (days: List Nat) (many: 4 ≤ days.length)\n    \
        (late: days.all (day => 30 ≤ day)): days = [] := ?\n";
    let (_, log) = search_source("unknown", text.to_string(), true);
    let of = |name: &str| (log.iter().find(|l| l.theorem == name)).expect("searched");
    assert_eq!(found(of("early")), ["line = \"00:00:00\"", "hour = 0"]);
    assert_eq!(found(of("short")), ["days = [30, 30, 30, 30]"]);
    for log in &log {
        assert_eq!(log.found_by, Some(Phase::Narrowed), "{log:?}");
        assert!(log.narrow_steps <= ON_REQUEST.narrow, "{log:?}");
    }
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        let _ = session.load("unknown", text);
        for searched in session.search_theorems(ON_AUDIT, &|_| true) {
            assert_eq!(searched.log.narrow_steps, 0);
        }
    });
}

/// An input too long to show in full is shown without its proofs, so that every
/// posting and its amount can be read (SW-9378).
#[test]
fn a_long_input_is_shown_without_its_proofs() {
    let text = "import Std (Bool, List, Nat, Text)\n\n\
        type Code = { text: Text, coded: text.length == 3 && text.toList.all .isAsciiUppercase }\n\n\
        type Posting = { account: Code, amount: Nat, positive: 0 < amount }\n\n\
        type Entry = { code: Code, postings: List Posting, several: 2 ≤ postings.length }\n\n\
        theorem entered ∀ (e: Entry): e.postings.length = 0 := byComputing\n\n\
        theorem coded ∀ (c: Code): c.text = \"\" := byComputing\n";
    let (_, log) = search_source("long", text.to_string(), true);
    let posting = "{ account = { text = \"AAA\", … }, amount = 1, … }";
    assert_eq!(
        found(&log[0]),
        [format!(
            "e = {{ code = {{ text = \"AAA\", … }}, postings = [{posting}, {posting}], … }}"
        )],
        "{log:?}"
    );
    assert_eq!(
        found(&log[1]),
        ["c = { text = \"AAA\", coded = Both byComputing byComputing }"]
    );
}

/// Where only a few values of a type were found, the verdict says how many: that
/// many inputs were made of them is no evidence (SW-9377).
#[test]
fn a_type_that_few_values_were_found_of_is_named() {
    let text = "import Std (Nat, Text)\n\n\
        type Currency = { code: Text, known: code == \"EUR\" || code == \"GBP\" }\n\n\
        theorem three ∀ (c: Currency) (n: Nat): c.code.length + n = 3 + n := ?\n\n\
        theorem dollar ∀ (c: Currency) (n: Nat) (is: c.code = \"USD\"): n = 0 := ?\n\n\
        theorem plain ∀ (n: Nat): n + 0 = n := ?\n";
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        let _ = session.load("few", text);
        let searched = session.search_theorems(ON_REQUEST, &|_| true);
        let lines: Vec<String> = searched.iter().map(|s| s.verdict().1).collect();
        let few = "only 2 different values of `Currency` were found";
        assert!(lines[0].starts_with("none in "), "{lines:?}");
        assert!(
            lines[0].ends_with(&format!(
                " (evidence, not a proof), but {few}: weak evidence, unless it has no more"
            )),
            "{lines:?}"
        );
        assert!(
            lines[1].ends_with(&format!(" cases, but {few}, so the cases are much alike")),
            "{lines:?}"
        );
        assert!(!lines[2].contains("values of"), "{lines:?}");
        let weak: Vec<bool> = searched.iter().map(|s| s.is_weak()).collect();
        assert_eq!(weak, [true, true, false], "{lines:?}");
    });
}

/// The characters that a program compares with or matches on are among the
/// inputs, in texts too (SW-9325).
#[test]
fn characters_in_the_program_are_inputs() {
    let text = "import Std (Char, Nat, Text)\n\n\
        def arrows (line: Text): Nat := line.toList.count (c => c == '→')\n\n\
        def level (c: Char): Nat := match c with\n  | '‡' => 2\n  | '†' => 1\n  | _ => 0\n\n\
        theorem plain ∀ (line: Text): arrows line = 0 := byComputing\n\n\
        theorem unmarked ∀ (c: Char): level c ≤ 1 := byComputing\n";
    let (_, log) = search_source("characters", text.to_string(), true);
    assert_eq!(found(&log[0]), ["line = \"→\""]);
    assert_eq!(found(&log[1]), ["c = '‡'"]);
}

/// Where no value was found of a type, the verdict says so, and isn't a count of
/// the inputs without one (SW-9324).
#[test]
fn a_type_that_no_value_was_found_of_is_named() {
    let text = "import Std (List, Nat)\n\n\
        type Never = { n: Nat, known: n < 5 && n > 7 }\n\n\
        type Ticket = { seat: Never, price: Nat, paid: price > 0 }\n\n\
        theorem alone ∀ (x: Ticket): x.price = 3 := byComputing\n\n\
        theorem listed ∀ (xs: List Ticket) (k: Nat): xs.length + k < 3 + k := byComputing\n\n\
        theorem held ∀ (xs: List Never) (some: xs.length = 2): xs = [] := byComputing\n";
    with_stack(STACK, move || {
        let mut session = Session::for_stack(STACK);
        let _ = session.load("never", text);
        let searched = session.search_theorems(ON_REQUEST, &|_| true);
        let lines: Vec<(Verdict, String)> = searched.iter().map(|s| s.verdict()).collect();
        assert!(searched.iter().all(|s| s.is_weak()), "{lines:?}");
        assert_eq!(
            lines[0],
            (
                Verdict::Inconclusive,
                "inconclusive (no value of `Never` was found, so no input was tried)".to_string()
            )
        );
        for (line, verdict, start) in [
            (&lines[1], Verdict::NoneFound, "none in "),
            (
                &lines[2],
                Verdict::NeverHeld,
                "gave up: the hypotheses held in 0 of ",
            ),
        ] {
            assert_eq!(line.0, verdict, "{lines:?}");
            assert!(line.1.starts_with(start), "{lines:?}");
            assert!(
                line.1
                    .contains("but no value of `Never` was found, so only inputs without one"),
                "{lines:?}"
            );
        }
    });
}
