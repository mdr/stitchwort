//! An arm that failed isn't checked again in a try that is undone anyway,
//! wherever its context can be compared (`known_arms.rs`, SW-8326). How much
//! that saves is `library`'s `failed_arm_cost`.

use stitchwort_driver::driver::Session;

use crate::diagnostics::error_codes;

/// Stack for the thread the source is checked on, so that a debug build has
/// room as a release build does.
const STACK: usize = 64 << 20;

/// Loads `source` in a fresh session: its error codes, and how many arms
/// were known to fail.
fn load(source: String) -> (Vec<&'static str>, usize) {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            stitchwort_elab::metrics::start_collecting();
            let loaded = session.load("test.sw", &source);
            let lines = stitchwort_elab::metrics::finish_collecting();
            let known = lines.iter().filter(|l| *l == "arm: known to fail");
            (
                error_codes(&loaded.err().unwrap_or_default()),
                known.count(),
            )
        })
        .unwrap()
        .join()
        .unwrap()
}

// In both programs the arms on the way to the one that is known come first in
// their `match`es, where `False` does: a try that is undone stops at the first
// that fails (SW-9470).

/// The proposition that a named `match` splits on is kept as it was
/// elaborated, with an unknown for `self`'s type that is solved by the time
/// the arms are checked: the arms inside are comparable all the same
/// (SW-8377).
#[test]
fn an_arm_under_a_named_test_of_solved_unknowns_is_known_to_fail() {
    let under = |test: &str| {
        load(format!(
            "def count: (n: Nat) → Nat\n  | Zero => 0\n  | Succ n => Succ (count n)\n\n\
             def self (x: a): a := x\n\n\
             def Fine (n: Nat): Prop := n ≤ 6\n\n\
             theorem nested ∀ (n a b: Nat) (q r: Nat → Bool): Fine n :=\n  \
             match full: {test} with\n    \
             | True => arithmetic\n    \
             | False =>\n      match q n with\n        \
             | True => arithmetic\n        \
             | False =>\n          match r n with\n            \
             | True => arithmetic\n            \
             | False =>\n              let big: count 40000 = 40000 := byComputing\n              \
             arithmetic\n"
        ))
    };
    let (errors, known) = under("a + n > b");
    assert_eq!(errors, ["E-ARITHMETIC"; 4]);
    assert!(known > 0);
    assert_eq!(under("self (a + n) > b"), (errors, known));
}

/// Such an arm fails at once in the first check of a proof that the second
/// accepts, where `byFacts` searches further: failing at once leaves the note
/// that calls for the second (SW-8377).
#[test]
fn a_proof_with_an_arm_known_to_fail_is_accepted_by_the_second_check() {
    let (errors, known) = load(
        "def count: (n: Nat) → Nat\n  | Zero => 0\n  | Succ n => Succ (count n)\n\n\
         def self (x: a): a := x\n\n\
         def Fine (n: Nat): Prop := n ≤ 6\n\n\
         theorem nested ∀ (n a b: Nat) (q r p: Nat → Bool)\n    \
         (h: ¬(p n = True)) (rule: p n = False → n ≤ 6): Fine n :=\n  \
         match full: self (a + n) > b with\n    \
         | True => byFacts\n    \
         | False =>\n      match q n with\n        \
         | True => byFacts\n        \
         | False =>\n          match r n with\n            \
         | True => byFacts\n            \
         | False =>\n              let big: count 40000 = 40000 := byComputing\n              \
         byFacts\n"
            .to_string(),
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert!(known > 0);
}
