//! Goals that state a call which steps at once and heads for a number too
//! large to keep, as `Nat.bitLengthWhen False n` does (2^(2^64)): `rewrite`
//! keeps it as the call, and `search --at` gives up a proof that computes it (SW-7616, SW-7639).
//!
//! Each test counts big-number work, allowing more than anything bounded does
//! but only a few seconds' of it, on numbers of a few megabytes: code that
//! computes the call with no bound fails there, before it takes memory.

use stitchwort_driver::driver::{Session, with_session};
use stitchwort_syntax::Severity;

const STACK: usize = 64 * 1024 * 1024;

/// What a test may take: 15 reads that each stop at their own allowance
/// (`stitchwort_core::budget::READ_WORDS`, all of it charged). An error that
/// takes more reads the call back too often, though each read is bounded.
const WORDS: u64 = 30_000_000_000;

/// `past 40 3 n` squares a number at each of 40 levels, each under a test on
/// `n`: computing it heads for 3^(2^40) in a few hundred steps.
const PAST: &str = "\
import Std (Eq, Nat)

def past: (fuel: Nat) → (b: Nat) → (n: Nat) → Nat
  | Zero, b, _ => b
  | Succ fuel, b, n => if b ≤ n then past fuel (b * b) n else b

";

/// `f`'s result, which must take at most [`WORDS`] words in `session`.
fn counted<T>(session: &mut Session, f: impl FnOnce(&mut Session) -> T) -> T {
    counted_within(session, WORDS, f)
}

/// [`counted`] with at most `words` words.
fn counted_within<T>(session: &mut Session, words: u64, f: impl FnOnce(&mut Session) -> T) -> T {
    let allowance = session.elab.kernel.machine.budget.start_words(words);
    let result = f(session);
    let budget = &session.elab.kernel.machine.budget;
    // An attempt takes running out of words as its own answer, so one more
    // word is asked for at the end.
    let _ = budget.number_words(|| 1);
    assert!(
        !budget.end_words(allowance),
        "it computed the huge number, or read it back too often"
    );
    result
}

/// `theorem` checks after [`PAST`], without computing its call.
#[track_caller]
fn checks(theorem: &'static str) {
    with_session(STACK, Session::for_stack, move |session| {
        let text = format!("{PAST}{theorem}\n");
        let loaded = counted(session, |s| s.load("rewrites.sw", &text).map(|_| ()));
        assert!(loaded.is_ok(), "{loaded:?}");
    });
}

#[test]
fn rewrite_by_a_hypothesis_about_a_huge_call() {
    checks(
        "theorem byHypothesis ∀ (n: Nat) (h: past 40 3 n = 3): past 40 3 n + 1 = 4 := rewrite h",
    );
}

#[test]
fn rewrite_by_a_proof_about_a_huge_call() {
    checks(
        "theorem byProof ∀ (n: Nat) (h: past 40 3 n = 3): past 40 3 n + 1 = 4 :=
  rewrite Eq.flipped (Eq.flipped h)",
    );
}

#[test]
fn rewrite_at_a_hypothesis_about_a_huge_call() {
    checks(
        "theorem atHypothesis ∀ (n: Nat) (h: past 40 3 n = 3) (e: past 40 3 n = 4): 3 = 4 :=
  rewrite h at e then e",
    );
}

#[test]
fn rewrite_repeatedly_by_a_rule_about_a_huge_call() {
    checks(
        "theorem repeatedly ∀ (n: Nat) (h: past 40 3 n = 3): past 40 3 n + 1 = 4 :=
  rewrite repeatedly [h]",
    );
}

/// A rule that isn't in the goal yet is passed over without computing it.
#[test]
fn rewrite_repeatedly_by_rules_that_enable_each_other() {
    checks(
        "theorem enabled ∀ (n m: Nat) (h: past 40 3 n = m) (k: m = 3): past 40 3 n + 1 = 4 :=
  rewrite repeatedly [k, h]",
    );
}

/// A wrong claim about the call gets its error, whose notes read both sides
/// as they compute.
#[test]
fn a_wrong_claim_about_a_huge_call() {
    for (proof, code) in [("byComputing", "E-REFL"), ("h", "E-TYPE-MISMATCH")] {
        with_session(STACK, Session::for_stack, move |session| {
            let text = format!(
                "{PAST}theorem wrong ∀ (n: Nat) (h: past 40 3 n = 3): past 40 3 n = 4 := {proof}\n"
            );
            let loaded = counted(session, |s| s.load("wrong.sw", &text).map(|_| ()));
            let errors = loaded.expect_err("it is wrong");
            assert!(errors.iter().any(|d| d.code == code), "{errors:?}");
        });
    }
}

/// The call given to a lemma for its implicit argument, which the wrong
/// hypothesis then doesn't fit: looking for a dictionary found since in the
/// two types gives up on reading them (SW-9197). Its error reads the call
/// more often than the others' do, each time bounded.
#[test]
fn a_wrong_hypothesis_for_an_implicit_argument_about_a_huge_call() {
    with_session(STACK, Session::for_stack, move |session| {
        let text = format!(
            "{PAST}theorem use ∀ [k: Nat] (h: k = 3): k = 3 := h

theorem wrong ∀ (n: Nat) (h: past 40 3 n = 4): past 40 3 n = 3 := use h\n"
        );
        let loaded = counted_within(session, 2 * WORDS, |s| {
            s.load("wrong.sw", &text).map(|_| ())
        });
        let errors = loaded.expect_err("it is wrong");
        assert!(
            errors.iter().any(|d| d.code == "E-TYPE-MISMATCH"),
            "{errors:?}"
        );
    });
}

/// `byComputing` on containers built from the call goes by the type's own
/// equality last, which computes the call to compare the items: it gives that
/// up, and the ordinary error follows (SW-9196).
#[test]
fn a_wrong_claim_about_a_container_of_a_huge_call() {
    with_session(STACK, Session::for_stack, move |session| {
        let text = format!(
            "{PAST}import Std (List, Set)

theorem wrong ∀ (n: Nat): [past 40 3 n].toSet = [4].toSet := byComputing\n"
        );
        let loaded = counted(session, |s| s.load("wrong.sw", &text).map(|_| ()));
        let errors = loaded.expect_err("it is wrong");
        assert!(errors.iter().any(|d| d.code == "E-REFL"), "{errors:?}");
    });
}

/// A decision of an equation of containers built from the call is found with
/// the call left as it is, and is stuck on `n`, so the search ends with its
/// ordinary error (SW-9203). Each decision tried first computes the call, up
/// to one read's allowance, and the error reads it back, so it takes more than
/// the others here.
#[track_caller]
fn finds_no_decision(proof: &'static str) {
    with_session(STACK, Session::for_stack, move |session| {
        let text = format!(
            "import Std (List, Set, {proof})
{PAST}theorem wrong ∀ (n: Nat): [past 40 3 n].toSet = [4].toSet := {proof}\n"
        );
        let loaded = counted_within(session, 4 * WORDS, |s| {
            s.load("wrong.sw", &text).map(|_| ())
        });
        let errors = loaded.expect_err("it is wrong");
        assert!(
            errors.iter().any(|d| d.code == "E-AUTO-STUCK"),
            "{errors:?}"
        );
    });
}

#[test]
fn auto_on_a_container_of_a_huge_call() {
    finds_no_decision("auto");
}

#[test]
fn by_decision_on_a_container_of_a_huge_call() {
    finds_no_decision("byDecision");
}

/// A proof `search --at` tries is given up rather than computing the call:
/// `algebra` reads both sides unfolded.
#[test]
fn a_proof_tried_at_a_goal_with_a_huge_call() {
    with_session(STACK, Session::for_stack, |session| {
        let text =
            format!("{PAST}theorem goal ∀ (n: Nat): past 40 3 n + 1 = 1 + past 40 3 n := ?\n");
        let mut diagnostics = match session.load("goal.sw", &text) {
            Ok(_) => Vec::new(),
            Err(d) => d,
        };
        diagnostics.append(&mut session.warnings);
        let span = (diagnostics.iter())
            .find(|d| d.severity == Severity::Goal)
            .and_then(|d| d.primary_span())
            .expect("a goal");
        let snapshot = (session.elab.goal_snapshot(span)).expect("the goal as it was");
        let proof = (session.parse_expression("<proof>", "algebra")).expect("it parses");
        let checked = counted(session, |s| {
            s.elab
                .check_proof_at(&snapshot, &[], None, &proof)
                .map(|_| ())
        });
        let error = checked.expect_err("it can't be read within the limit");
        assert_eq!(error.code, "E-RESOURCE", "{error:?}");
    });
}

/// The same for a goal given by its statement, as the search checks one that
/// it has no snapshot of.
#[test]
fn a_proof_tried_at_a_statement_with_a_huge_call() {
    with_session(STACK, Session::for_stack, |session| {
        assert!(session.load("past.sw", PAST).is_ok());
        let proof = session
            .parse_expression(
                "<proof>",
                "((n => algebra): ∀ (n: Nat) => past 40 3 n + 1 = 1 + past 40 3 n)",
            )
            .expect("it parses");
        let checked = counted(session, |s| s.elab.check_proof(&proof).map(|_| ()));
        let error = checked.expect_err("it can't be read within the limit");
        assert_eq!(error.code, "E-RESOURCE", "{error:?}");
    });
}
