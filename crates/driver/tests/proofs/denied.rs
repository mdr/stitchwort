//! Proofs that rest on what holds as soon as it is computed: a hypothesis that
//! denies it (SW-9386), a rule's premise (SW-9389), and a `let` whose function
//! proves something and has no type written (SW-9388).

use stitchwort_driver::driver::Session;

use crate::common::{BIG_STACK, STACK};
use crate::diagnostics::error_codes;

const HEADER: &str = "import Std (Bool, Char, List, Nat, Text)\n\n\
    type Colour =\n  | Red\n  | Green\n  | Blue\n\n";

/// The codes of the errors in `source`, after [`HEADER`].
fn errors(source: &str) -> Vec<&'static str> {
    let source = format!("{HEADER}{source}");
    std::thread::Builder::new()
        .stack_size(BIG_STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            let loaded = session.load("test.sw", &source);
            error_codes(&loaded.err().unwrap_or_default())
        })
        .unwrap()
        .join()
        .unwrap()
}

/// What is denied, and the variables it is about.
const DENIED: [(&str, &str); 11] = [
    ("(xs: List Nat)", "3 ∉ [3, ..xs]"),
    ("(xs: List Char)", "'<' ∉ ['<', ..xs]"),
    ("(xs: List Char)", "'<' ∉ ['a', '<', ..xs]"),
    ("(xs: List Text)", "\"ab\" ∉ [\"ab\", ..xs]"),
    ("(xs: List Bool)", "True ∉ [True, ..xs]"),
    ("(xs: List Colour)", "Red ∉ [Red, ..xs]"),
    ("(xs: List (Nat, Text))", "(1, \"a\") ∉ [(1, \"a\"), ..xs]"),
    ("(x: Char) (xs: List Char)", "x ∉ [x, ..xs]"),
    ("(a: Type) (x: a) (xs: List a)", "x ∉ [x, ..xs]"),
    ("(c: Char)", "c ≠ c"),
    ("(c: Char)", "¬(c = c ∧ 'a' = 'a')"),
];

#[test]
fn a_hypothesis_that_denies_what_holds_by_computing_is_refuted() {
    for tactic in ["cases", "byFacts"] {
        let source: String = (DENIED.iter().enumerate())
            .map(|(i, (binders, denied))| {
                format!("theorem t{i} ∀ {binders} (h: {denied}): 1 = 2 := {tactic}\n\n")
            })
            .collect();
        assert!(
            errors(&source).is_empty(),
            "{tactic}: {:?}",
            errors(&source)
        );
    }
}

/// What isn't decided by computing is no contradiction.
#[test]
fn a_hypothesis_that_may_hold_is_left_alone() {
    for denied in ["'<' ∉ ['a', ..xs]", "x ∉ ['<', ..xs]", "x ≠ '<'"] {
        for tactic in ["cases", "byFacts"] {
            let source =
                format!("theorem t ∀ (x: Char) (xs: List Char) (h: {denied}): 1 = 2 := {tactic}\n");
            assert_eq!(errors(&source).len(), 1, "{denied}, {tactic}");
        }
    }
}

/// A fact about a huge number, which the proof doesn't need, isn't computed:
/// it would take minutes.
#[test]
fn a_denied_fact_about_a_huge_number_is_left() {
    let source = "def squared (x: Nat): Nat := x * x\n\n\
         def huge (x: Nat): (n: Nat) → Nat\n  | 0 => x\n  | Succ n => squared (huge x n)\n\n\
         theorem t ∀ (n: Nat) (held: ¬(huge 7 27 % 11 = 3)) (p: 1 = 1 → n = 1): n = 1 := byFacts\n";
    let started = std::time::Instant::now();
    assert!(errors(source).is_empty(), "{:?}", errors(source));
    assert!(started.elapsed().as_secs() < 30);
}

const RULES: &str = "def size (xs: List Nat): Nat := xs.length\n\n\
    theorem whenFull ∀ (xs: List Nat) (h: xs ≠ []): size xs = xs.length := byComputing\n\n\
    theorem whenIn ∀ (a: Text) (xs: List Nat) (h: a ∈ [\"b\", \"a\"]): size xs = xs.length :=\n  \
    byComputing\n\n";

#[test]
fn a_premise_that_holds_by_computing_or_by_its_constructors_is_found() {
    let found = format!(
        "{RULES}theorem full ∀ (b: Nat) (rest: List Nat): size [b, ..rest] = [b, ..rest].length :=\n  \
         rewrite whenFull [b, ..rest] _\n\n\
         theorem isIn ∀ (xs: List Nat): size xs = xs.length := rewrite whenIn \"a\" xs _\n"
    );
    assert!(errors(&found).is_empty(), "{:?}", errors(&found));
}

#[test]
fn a_premise_that_may_not_hold_is_still_asked_for() {
    let open = format!(
        "{RULES}theorem full ∀ (xs: List Nat): size xs = xs.length := rewrite whenFull xs _\n\n\
         theorem isIn ∀ (xs: List Nat): size xs = xs.length := rewrite whenIn \"c\" xs _\n"
    );
    assert_eq!(errors(&open), ["E-REWRITE-PREMISE"; 2]);
}

/// The result of `isThere => …` is first a computation in a row nothing has
/// settled, which a pair taken apart inside it was checked with.
#[test]
fn a_let_of_a_proof_with_no_type_written_is_accepted() {
    let source = "theorem small ∀ (xs: List Nat) (fresh: ∀ (n ∈ xs.map (k => k)) => n ≠ 7): \
         7 ∉ (xs.map (k => k)).map (n => n) :=\n  \
         let no := isThere =>\n    \
         let (n, there, same) := List.memMapElim (n => n) 7 (xs.map (k => k)) isThere\n    \
         fresh n there same\n  \
         no\n";
    assert!(errors(source).is_empty(), "{:?}", errors(source));
}
