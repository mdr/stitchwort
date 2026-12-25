//! A body or statement that fails at a `byFacts` with more to go on is
//! checked once more, with each `byFacts` that fails searching further
//! (`Elaborator::facts_retried`, `facts_further` in
//! `STITCHWORT_RETRY_METRICS`; SW-8340). One that checks never is, nor one
//! whose errors have nothing to do with a `byFacts`.

use stitchwort_driver::driver::Session;

use crate::diagnostics::error_codes;

/// Stack for the thread the source is checked on, so that a debug build has
/// room as a release build does.
const STACK: usize = 64 << 20;

/// Loads `source` in a fresh session on a thread of its own: its error
/// codes, and what the further checks came to.
fn load(source: &str) -> (Vec<&'static str>, Vec<String>) {
    let source = source.to_string();
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut session = Session::for_stack(STACK);
            stitchwort_elab::metrics::start_collecting();
            let loaded = session.load("test.sw", &source);
            let lines = stitchwort_elab::metrics::finish_collecting();
            let further = (lines.iter())
                .filter_map(|l| l.strip_prefix("retry facts_further: "))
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
