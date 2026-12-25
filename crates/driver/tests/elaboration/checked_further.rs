//! A body or statement that fails at a `byFacts` or an `arithmetic` with more
//! to try is checked once more, with each that fails trying further
//! (`Elaborator::checked_further`, `checked_further` in
//! `STITCHWORT_RETRY_METRICS`; SW-8340, SW-8311). One that checks never is,
//! nor one whose errors have nothing to do with them.

use stitchwort_core::Limits;
use stitchwort_driver::driver::Session;

use crate::diagnostics::error_codes;

/// Stack for the thread the source is checked on, so that a debug build has
/// room as a release build does.
const STACK: usize = 64 << 20;

/// Loads `source` in a fresh session on a thread of its own: its error
/// codes, and what the further checks came to.
fn load(source: &str) -> (Vec<&'static str>, Vec<String>) {
    load_within(Limits::default().work, source)
}

/// [`load`], each declaration within `work` steps.
fn load_within(work: u64, source: &str) -> (Vec<&'static str>, Vec<String>) {
    let source = source.to_string();
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            session.elab.options.limits.work = work;
            stitchwort_elab::metrics::start_collecting();
            let loaded = session.load("test.sw", &source);
            let lines = stitchwort_elab::metrics::finish_collecting();
            let further = (lines.iter())
                .filter_map(|l| l.strip_prefix("retry checked_further: "))
                .map(str::to_string)
                .collect();
            let errors = loaded.err().unwrap_or_default();
            (error_codes(&errors), further)
        })
        .unwrap()
        .join()
        .unwrap()
}

/// `n ≤ 6` follows by `rule`, once `h` is read as `p n = False`, and from
/// nothing else.
const FACTS: &str = "(n: Nat) (p: Nat → Bool) (h: ¬(p n = True)) (rule: p n = False → n ≤ 6)";

const OUT: &str = "type Out (n: Nat) = | A (k: Nat) (ok: n ≤ 6) | B (first: n ≤ 6 ∨ 6 < n)\n\n\
    theorem same ∀ (n: Nat): (7 <= n) = (7 <= n) := byComputing\n\n";

/// Its `byFacts` fails until the arms are checked again with the equation
/// `n <= 6`.
const ARMS: &str = "match 7 <= n with\n    | False => A 1 (byFacts)\n    \
    | True => B (cases then (same n))";

#[test]
fn a_body_that_checks_is_checked_once() {
    let (errors, further) = load(&format!(
        "{OUT}def noted {FACTS}: Out n := {ARMS}\n\n\
         theorem plain ∀ (a b: Prop) (h: a ∧ b): b := byFacts\n"
    ));
    assert_eq!((errors, further), (vec![], vec![]));
}

#[test]
fn a_body_or_a_statement_that_fails_is_checked_once_more() {
    let (errors, further) = load(&format!(
        "theorem body ∀ {FACTS}: n ≤ 6 := byFacts\n\n\
         def at (n: Nat) (ok: n ≤ 6): Nat := n\n\n\
         theorem statement ∀ {FACTS}: at n (byFacts) = n := byComputing\n"
    ));
    assert_eq!(errors, [""; 0]);
    assert_eq!(further, ["fired", "rescued", "fired", "rescued"]);
}

#[test]
fn the_first_errors_are_reported_when_both_checks_fail() {
    let (errors, further) = load(&format!(
        "theorem both ∀ {FACTS}: n ≤ 5 ∧ n ≤ 6 := byFacts\n"
    ));
    assert_eq!(errors, ["E-FACTS"]);
    assert_eq!(further, ["fired", "failed again"]);
}

/// The first check stops at the `byFacts`, which the second closes: the
/// error is what else is wrong.
#[test]
fn an_error_the_second_check_gets_to_is_the_one_reported() {
    let (errors, further) = load(&format!(
        "theorem later ∀ {FACTS}: n ≤ 6 ∧ 1 = 2 :=\n  \
         let small: n ≤ 6 := byFacts\n  (small, byComputing)\n"
    ));
    assert_eq!(errors, ["E-REFL"]);
    assert_eq!(further, ["fired", "failed again"]);
}

/// The `byFacts` fails with more to go on before its arm has the equation,
/// but what the body is refused for is the line after.
#[test]
fn an_error_elsewhere_is_no_reason_to_search_further() {
    let (errors, further) = load(&format!(
        "{OUT}def noted {FACTS}: Out n :=\n  let out: Out n := {ARMS}\n  \
         let wrong: 1 = 2 := byComputing\n  out\n"
    ));
    assert_eq!((errors, further), (vec!["E-REFL"], vec![]));
}

/// `count n` takes about 27 steps for each of `n`.
const COUNT: &str = "def count: (n: Nat) → Nat\n  | Zero => 0\n  | Succ n => Succ (count n)\n\n";

/// The first check stops at the `byFacts`, early, so the second isn't held to
/// what the first cost: what follows takes 26 million steps, in the last also
/// between two of them.
#[test]
fn what_follows_a_by_facts_that_closes_may_cost_any_amount() {
    let (errors, further) = load(&format!(
        "{COUNT}theorem costly ∀ {FACTS}: n ≤ 6 ∧ count 1000000 = 1000000 :=\n  \
         let small: n ≤ 6 := byFacts\n  (small, byComputing)\n\n\
         theorem arms ∀ {FACTS} (c: Bool): n ≤ 6 ∧ count 500000 = 500000 :=\n  \
         match c with\n    \
         | True =>\n      let small: n ≤ 6 := byFacts\n      (small, byComputing)\n    \
         | False =>\n      let small: n ≤ 6 := byFacts\n      (small, byComputing)\n"
    ));
    assert_eq!(errors, [""; 0]);
    assert_eq!(further, ["fired", "rescued", "fired", "rescued"]);
}

/// The other part of the pair isn't left open in the second check
/// (`failed_part.rs`): that would take a third to make the proof.
#[test]
fn a_pair_that_the_second_check_closes_is_not_checked_a_third_time() {
    let (errors, further) = load(&format!(
        "theorem pair ∀ {FACTS}: 1 = 1 ∧ n ≤ 6 := (byComputing, byFacts)\n"
    ));
    assert_eq!((errors, further.len()), (vec![], 2));
    assert_eq!(further, ["fired", "rescued"]);
}

/// Where the steps run out after it closed, that is the error, not the
/// `byFacts`.
#[test]
fn running_out_after_a_by_facts_that_closed_is_the_error() {
    let (errors, further) = load_within(
        5_000_000,
        &format!(
            "{COUNT}theorem costly ∀ {FACTS}: n ≤ 6 ∧ count 1000000 = 1000000 :=\n  \
             let small: n ≤ 6 := byFacts\n  (small, byComputing)\n"
        ),
    );
    assert_eq!(errors, ["E-RESOURCE"]);
    assert_eq!(further, ["fired", "failed again"]);
}

const METRES: &str = "type Metres = { count: Nat }\n\n";

/// `n ≤ 6` follows once `h` is read as a fact about the two numbers.
const SIZES: &str = "(n: Nat) (a b: Metres) (h: a ≤ b) (low: a.count = n) (high: b.count = 6)";

#[test]
fn arithmetic_reads_a_type_of_one_number_in_the_second_check_only() {
    let arms = ARMS.replace("byFacts", "arithmetic");
    let (errors, further) = load(&format!(
        "{METRES}{OUT}def noted {SIZES}: Out n := {arms}\n"
    ));
    assert_eq!((errors, further), (vec![], vec![]));
    let (errors, further) = load(&format!(
        "{METRES}theorem body ∀ {SIZES}: n ≤ 6 := arithmetic\n\n\
         theorem not ∀ {SIZES}: n ≤ 5 := arithmetic\n"
    ));
    assert_eq!(errors, ["E-ARITHMETIC"]);
    assert_eq!(further, ["fired", "rescued", "fired", "failed again"]);
}

/// Nothing checks a type's field again.
#[test]
fn arithmetic_in_a_field_s_type_reads_one_at_once() {
    let (errors, further) = load(&format!(
        "{METRES}def at (n: Nat) (ok: n ≤ 6): Nat := n\n\n\
         type Kept = {{ n: Nat, a: Metres, b: Metres, h: a ≤ b, low: a.count = n, \
         high: b.count = 6, same: at n (arithmetic) = n }}\n"
    ));
    assert_eq!((errors, further), (vec![], vec![]));
}
