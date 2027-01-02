//! Guards the steps that the search for a decision takes where the library's
//! procedures for `∀ (x ∈ xs)` and `∃ (x ∈ xs)` don't fit
//! (`examples/reject/one-sided-splits-in-tactics-false.sw`): each `a ≠ 0` there
//! is a function into `False`, and a procedure for `∀ x => x ∈ xs → p x` gave an
//! unknown the whole of `a = 0` before the `False` refused it. Whatever
//! `auto` and `cases` try goes through that search, so proofs that came near a
//! limit ran out (SW-9438, `crates/elab/src/decided_form.rs`).

use stitchwort_driver::driver::{Session, par_map};
use stitchwort_syntax::Severity;

const STACK: usize = 64 * 1024 * 1024;

const PROGRAM: &str =
    include_str!("../../../../examples/reject/one-sided-splits-in-tactics-false.sw");

/// The most steps it may take: 190,000, 297,000 before the two procedures were
/// in the library, and 422,000 with them but no look at a procedure's form.
const LIMIT: u64 = 240_000;

/// Loads `text` into `session`: the steps it took, and its errors' codes.
fn load(session: &mut Session, text: &str) -> (u64, Vec<&'static str>) {
    let before = session.elab.kernel.machine.budget.total_work();
    let errors = match session.load("decide_cost.sw", text) {
        Ok(_) => Vec::new(),
        Err(ds) => (ds.iter())
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code)
            .collect(),
    };
    let steps = session.elab.kernel.machine.budget.total_work() - before;
    (steps, errors)
}

#[test]
fn an_inequality_pays_nothing_for_the_decisions_over_a_list() {
    let (steps, errors) = par_map(STACK, &[()], |()| {
        let mut session = Session::eager_for_stack(STACK);
        session.use_test_library();
        assert_eq!(load(&mut session, "import Std (Bool, Nat)\n").1, [""; 0]);
        let mark = session.mark();
        // Once unmeasured: the first use of what the library declares takes
        // some thousand steps more where the cache had just been filled.
        load(&mut session, PROGRAM);
        session.rewind(&mark);
        load(&mut session, PROGRAM)
    })
    .remove(0);
    assert_eq!(errors, ["E-CASES"]);
    assert!(steps < LIMIT, "it took {steps} steps, over {LIMIT}");
}
