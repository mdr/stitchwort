//! An equality whose operand mentions a parameter is put into the term as it
//! is, not bound (SW-7027), so the kernel must compare it without computing
//! it: an operand that does a lot of closed work before it needs its
//! argument costs nothing to check (SW-7036, after SW-7027's review).
//!
//! Measured in the evaluator's work (`Budget::clock`, the same on every
//! run), not in seconds, so a busy machine can't fail it.

use stitchwort_driver::driver::Session;

/// The work of loading `body`, after the library is loaded.
fn load_work(session: &mut Session, name: &str, body: &str) -> u64 {
    let source = format!("import Std (Nat, List, Bool)\n\n{body}\n");
    let before = session.elab.kernel.machine.budget.clock();
    session
        .load(&format!("{name}.sw"), &source)
        .unwrap_or_else(|d| panic!("{name} failed: {d:?}"));
    session.elab.kernel.machine.budget.clock() - before
}

/// Each equality below has about a million steps of closed work in an operand
/// that mentions a parameter. Checking it, unforced, takes a few hundred
/// work (measured 15 December 2026); computing the operand would cost 2 million
/// (defining `slow`, which does it once) and a forced million-cell list 80
/// million, which the last assertion shows the clock counts. The bar of
/// 200 thousand catches the kernel starting to force such an operand while
/// leaving room for the elaborator's own work to grow.
#[test]
fn an_equality_operand_that_mentions_a_parameter_is_not_computed_by_the_kernel() {
    let mut session = Session::new();
    load_work(&mut session, "warmup", "def w: Nat := 0");
    let defined = load_work(
        &mut session,
        "slow",
        "def slow (k: Nat): Nat := (List.range 0 1000000).sum + k",
    );
    // Substituted (`dev term` shows `((slow n).decEq m).holds`): the call's
    // million-step sum doesn't need `n`, but nothing needs the call's value
    // either.
    let stuck_call = load_work(
        &mut session,
        "stuck_call",
        "def g (n: Nat) (m: Nat): Bool := slow n == m",
    );
    let stuck_arg = load_work(
        &mut session,
        "stuck_arg",
        "def h (n: Nat) (m: Nat): Bool := slow (n % 2) == m",
    );
    // What forcing costs, to show the clock sees it.
    let forced = load_work(
        &mut session,
        "forced",
        "theorem t: (List.replicate 1000000 0).length = 1000000 := byComputing",
    );
    eprintln!(
        "work: slow {defined}, stuck call {stuck_call}, stuck argument {stuck_arg}, forced {forced}"
    );
    for (shape, work) in [
        ("slow n == m", stuck_call),
        ("slow (n % 2) == m", stuck_arg),
    ] {
        assert!(work < 200_000, "`{shape}` took {work} work to check");
    }
    assert!(
        forced > 1_000_000,
        "computing a million-element list took only {forced} work: the clock no longer sees the kernel's work, so this test can't catch anything"
    );
}
