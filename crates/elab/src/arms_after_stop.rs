//! The arms after one that ran out (SW-8901).
//!
//! An arm that runs out of steps, or of another limit, stops the check: it may
//! be right, and nothing is left to check the others with. So a mistake in an
//! arm after it wasn't told, and the user who had mended or shortened the dear
//! arm met the next one only then.
//!
//! The check has failed whatever the other arms are. So each is looked at once
//! more, only for its errors, with a few steps of its own, taken
//! [aside](stitchwort_core::budget::Budget::aside): one that isn't done in those
//! says nothing. What the looks leave is undone, and the check stops as it did,
//! with the errors found beside the one it stopped with
//! ([`crate::retries::stopped_beside`], which also says which of them another
//! check may not have). Of `match`es inside each other each looks at its own
//! arms, so all that come after are looked at, once.
//!
//! The `else` of an `if` is such an arm, and so are the arms after a guard, which
//! are its `else` ([`crate::both_branches`], `matching::refined_guard`). An `if`
//! in such an arm goes on to its other branch when one is wrong, as in the last
//! look of a declaration that failed otherwise, so of a chain of them every wrong
//! branch is told.
//!
//! Not looked at: any arm inside a `cases`: those that it splits into
//! are its own and not the program's, what it runs out of there is its own limit,
//! after which it has other tries, and what it notes of the cases it met, which
//! those tries and its error go by, isn't undone (SW-8957).

use std::ops::Range;

use stitchwort_core::Limits;
use stitchwort_syntax::{Diagnostic, Kind, Limit};

use crate::check::{Ctx, Result};
use crate::{both_branches, known_arms, retries, undo};

/// The most evaluation steps that the look at one arm may take: about half a
/// second.
const ARM_STEPS: u64 = 5_000_000;

/// The most that those at the arms of one `match` may take between them.
const ALL_STEPS: u64 = 20_000_000;

/// `stop`, the error that ended the check of a `match` at the arm before
/// `arms`, with the errors that `check` finds in those beside it.
#[cold]
#[inline(never)]
pub(crate) fn looked_at<'e>(
    cx: &mut Ctx<'e>,
    stop: Diagnostic,
    arms: Range<usize>,
    check: &mut dyn FnMut(&mut Ctx<'e>, usize) -> Result<()>,
) -> Diagnostic {
    if arms.is_empty()
        || cx.cases.is_some()
        || !retries::said_beside(&stop)
        // Nobody reads the error.
        || cx.e.only_tested()
        || cx.e.decl.recomputing_leaves.get()
        || cx.e.decl.known_arms.failure_undone()
    {
        return stop;
    }
    let budget = &cx.e.kernel.machine.budget;
    let mut left = ALL_STEPS;
    let mut found = Vec::new();
    for arm in arms {
        let limits = budget.limits();
        let limits = Limits {
            work: ARM_STEPS.min(left).min(limits.work),
            ..limits
        };
        let snapshot = undo::Snapshot::take(cx);
        let notes = undo::LeftForRetries::note(cx);
        let before = budget.total_work();
        let looked = both_branches::each_told(cx, |cx| {
            known_arms::uncounted(cx, |cx| {
                known_arms::with_whole_steps_afresh(cx, |cx| {
                    budget.aside(limits, || check(cx, arm))
                })
            })
        });
        left = left.saturating_sub(budget.total_work().saturating_sub(before));
        let others = snapshot.others(cx);
        snapshot.restore(cx);
        notes.put_back(cx);
        if let Err(e) = looked {
            // The host has asked for the check to end.
            if matches!(e.kind, Kind::Resource(Limit::Deadline | Limit::Cancelled)) {
                return e;
            }
            let mut e = e.with_beside(others);
            if e.is_resource() {
                found.extend(e.take_beside());
            } else {
                found.push(e);
            }
        }
        if left == 0 {
            break;
        }
    }
    retries::stopped_beside(cx, stop, found)
}
