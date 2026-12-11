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
    let list: Vec<String> = (1..=length).map(|n| n.to_string()).collect();
    let source = format!(
        "import Std (List)\n\ndef probe{length} (n: Nat) [auto ok: n ∈ [{}]]: Nat := n\n\ndef main{length}: Nat := probe{length} {length}\n",
        list.join(", ")
    );
    let before = session.elab.kernel.machine.budget.clock();
    session
        .load(&format!("membership{length}.sw"), &source)
        .unwrap_or_else(|d| panic!("{length} elements failed: {d:?}"));
    session.elab.kernel.machine.budget.clock() - before
}

/// The long list's work is compared with the short list's: loading the
/// library is paid once, before either is measured. The work is about
/// quadratic in the list's length (9 elements 26 thousand, 100 elements 897
/// thousand, 400 elements 11.7 million, 11 December 2026): 100 is 11 times 9,
/// so a ratio of 34 is as expected, and 123 would be the square. The bar of
/// 60 catches the cost turning cubic or exponential.
#[test]
fn membership_in_a_long_list_costs_little_more_than_in_a_short_one() {
    let mut session = Session::new();
    // Warm-up: pays for loading the library.
    membership_work(&mut session, 1);
    let short = membership_work(&mut session, 9);
    let long = membership_work(&mut session, 100);
    eprintln!("work: 9 elements {short}, 100 elements {long}");
    assert!(
        long < short * 60,
        "9 elements took {short} work, 100 took {long}"
    );
}
