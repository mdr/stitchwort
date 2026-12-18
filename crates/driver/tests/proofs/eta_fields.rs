//! Record eta's rule 2 on a glued call (`value::eta_fields`): a field of a
//! call is forced once, however deep the calls nest. A `Map` built by
//! folding over the one before it, `n` times on an unknown list, is compared
//! with itself through another name: each level's `m.raw` is a field of the
//! call below, and forcing it used to unfold that call's folded body again,
//! doubling the work at every level (SW-1829: AoC 2024 day 11's
//! `part2Correct`, 75 levels, never finished; at 24 levels it would take
//! hours).
//!
//! A regression must fail, not hang (no nextest profile terminates a test),
//! so the check counts steps, not time, and every run has a cap on them.

use stitchwort_driver::driver::Session;

const PRELUDE: &str = r#"
import Std (Bag, List, Map, Nat)

def blinkCounts (counts: Map Nat Nat): Map Nat Nat :=
  counts.foldLeft Map.empty (blinked stone count => blinked.insertWith stone count Nat.add)

def countAfter (blinks: Nat) (stones: List Nat): Nat :=
  blinks.iterate blinkCounts stones.toBag.toMap |> .values |> .sum
"#;

/// Steps spent checking `solve` and its theorem at `levels` levels, in
/// `session`. A run is stopped at `cap` steps, and then fails to load.
fn steps(session: &mut Session, levels: usize, cap: u64) -> u64 {
    let budget = &session.elab.kernel.machine.budget;
    let before = budget.total_work();
    budget.set_work_cap(Some(budget.clock() + cap));
    let source = format!(
        "def solve{levels} (stones: List Nat): Nat := countAfter {levels} stones\n\n\
         theorem same{levels} (stones: List Nat): solve{levels} stones = countAfter {levels} stones := byComputing\n"
    );
    if let Err(e) = session.load(&format!("level{levels}.sw"), &source) {
        panic!("{levels} levels, cap of {cap} steps: {e:?}");
    }
    session.elab.kernel.machine.budget.total_work() - before
}

/// Work grows polynomially with the levels: each level's field is forced
/// once, so `n` levels cost about `n` times the size of a level, which grows
/// with `n` itself: quadratic, 4 times as much from 6 to 12 levels (5.2
/// measured, with a fixed part). Work that doubled at each level is 64
/// times as much, and cubic work 8, so the bound of 7 times (and, from 12
/// to 24 levels, the same) separates the regression from the quadratic
/// growth. The cap makes a run that has gone wrong fail where it stands,
/// not hang.
#[test]
fn nested_fields_of_calls_are_forced_once() {
    const CAP: u64 = 50_000_000;
    let mut session = Session::eager();
    if let Err(e) = session.load("prelude.sw", PRELUDE) {
        panic!("{e:?}");
    }
    let counts: Vec<u64> = [6, 8, 10, 12].map(|n| steps(&mut session, n, CAP)).into();
    eprintln!("eta_fields steps at 6, 8, 10, 12 levels: {counts:?}");
    assert!(
        counts[3] < 7 * counts[0],
        "steps at 6, 8, 10, 12 levels grow faster than quadratically: {counts:?}"
    );
    // The case that once never finished.
    let deep = steps(&mut session, 24, CAP);
    assert!(
        deep < 7 * counts[3],
        "{deep} steps at 24 levels, {} at 12",
        counts[3]
    );
}
