//! `auto` proving membership in a long literal list stays cheap: the proof is
//! a chain of cheap steps, not a search that grows with the list.
//!
//! Measured in the evaluator's work (`Budget::clock`: steps and elaboration
//! levels, the same on every run), not in seconds, so a busy machine can't
//! fail it (SW-6558, after SW-2049).

use stitchwort_driver::driver::Session;

/// The work of loading a file whose `auto` argument is `n ∈ [1, …, length]`,
/// with a value that is in the list.
fn membership_work(session: &mut Session, length: usize) -> u64 {
    work(session, length, |list, length| {
        format!(
            "def probe{length} (n: Nat) [auto ok: n ∈ [{list}]]: Nat := n\n\ndef main{length}: Nat := probe{length} {length}"
        )
    })
}

/// The work of loading the declarations `source` gives for the list `1, …,
/// length` (its elements, and its length to name them by).
fn work(session: &mut Session, length: usize, source: impl Fn(&str, usize) -> String) -> u64 {
    let list: Vec<String> = (1..=length).map(|n| n.to_string()).collect();
    let source = format!(
        "import Std (List, auto, byDecision)\n\n{}\n",
        source(&list.join(", "), length)
    );
    let before = session.elab.kernel.machine.budget.clock();
    session
        .load(&format!("membership{length}.sw"), &source)
        .unwrap_or_else(|d| panic!("{length} elements failed: {d:?}"));
    session.elab.kernel.machine.budget.clock() - before
}

/// The long list's work is compared with the short list's: loading the
/// library is paid once, before either is measured. The work is linear in
/// the list's length plus a fixed part (9 elements 7.9 thousand, 100
/// elements 66 thousand, 400 elements 256 thousand, 18 December 2026,
/// SW-6572; it was quadratic before, 9 → 30 thousand, 100 → 938 thousand,
/// 400 → 11.9 million): a ratio of 8 is as expected, 11 would be the
/// lengths' own, and the quadratic cost gave 31. The bar of 16 catches it
/// growing faster than the list.
#[test]
fn membership_in_a_long_list_costs_little_more_than_in_a_short_one() {
    let mut session = Session::new();
    // Warm-up: pays for loading the library.
    membership_work(&mut session, 1);
    let short = membership_work(&mut session, 9);
    let long = membership_work(&mut session, 100);
    eprintln!("work: 9 elements {short}, 100 elements {long}");
    assert!(
        long < short * 16,
        "9 elements took {short} work, 100 took {long}"
    );
}

/// `source` for 100 elements costs little more than for 9, by the bar above.
fn grows_with_the_list(source: impl Fn(&str, usize) -> String) {
    let mut session = Session::new();
    work(&mut session, 1, &source);
    let short = work(&mut session, 9, &source);
    let long = work(&mut session, 100, &source);
    eprintln!("work: 9 elements {short}, 100 elements {long}");
    assert!(
        long < short * 16,
        "9 elements took {short} work, 100 took {long}"
    );
}

/// A theorem's `byDecision` and `auto` take the same way as an `[auto]`
/// argument (SW-7539).
#[test]
fn by_decision_on_a_membership_grows_with_the_list() {
    grows_with_the_list(|list, n| format!("theorem found{n}: 1 ∈ [{list}] := byDecision"));
    grows_with_the_list(|list, n| format!("theorem found{n}: 1 ∈ [{list}] := auto"));
}

/// 1,000 elements ran out of resources (SW-7539).
#[test]
fn by_decision_finds_the_last_of_a_thousand() {
    work(&mut Session::new(), 1000, |list, _| {
        format!("theorem found: 1000 ∈ [{list}] := byDecision")
    });
}

/// Joined with another condition, a membership is still decided with its
/// list as a variable, not as the equations it computes to (SW-5160).
#[test]
fn a_membership_beside_another_condition_grows_with_the_list() {
    grows_with_the_list(|list, n| {
        format!("def f{n} (x: Nat): Nat := if h: x ∈ [{list}] ∧ x ≠ 3 then 1 else 0")
    });
    // A call on a variable beside it, which is put back in its place.
    grows_with_the_list(|list, n| {
        format!("def f{n} (x: Nat): Nat := if h: x ∈ [{list}] ∧ x % 50 ≠ 3 then 1 else 0")
    });
    grows_with_the_list(|list, n| {
        format!("def f{n} (x: Nat): Nat := if h: x ≠ 2 ∧ x % 50 ∈ [{list}] then 1 else 0")
    });
}
