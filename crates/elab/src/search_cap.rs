//! The work and the time that one check of `search --at` may take, looked at
//! between the cases of a `cases` (SW-9155).
//!
//! The budget looks at its work cap and its deadline each [`POLL`] steps of
//! the operation running, and every attempt starts that count again. A proof
//! that fails is elaborated many times over in attempts of a few hundred
//! steps, so a check could go on to its end, at any cost, without one look.
//!
//! Only `cases` looks this way. Another tactic whose check is made of many
//! short attempts could still go past its cap.

use stitchwort_core::Limits;
use stitchwort_core::budget::POLL;

use crate::check::{Ctx, Result};

/// Stops the check running, as the budget itself does at a deadline, if it is
/// one of the search's and has had its work or its time.
///
/// Only the search sets a work cap ([`Budget::set_work_cap`]), for a check
/// that has only a time as well. In a proof that is checked there is none,
/// and this does nothing.
///
/// [`Budget::set_work_cap`]: stitchwort_core::budget::Budget::set_work_cap
#[inline(never)]
pub(crate) fn look(cx: &Ctx) -> Result<()> {
    let budget = &cx.g().machine.budget;
    if budget.work_cap().is_none() {
        return Ok(());
    }
    let limits = Limits {
        work: u64::MAX,
        ..budget.limits()
    };
    // The budget looks when an operation has taken `POLL` steps. These are
    // not counted, so a check that goes on is as it would have been.
    let looked = budget.uncounted(|| budget.aside(limits, || budget.spend(POLL + 1)));
    if looked.is_ok() {
        return Ok(());
    }
    // An attempt that finds it out ends the operation it is part of too.
    let _attempt = budget.attempt(limits);
    Ok(budget.spend(POLL + 1)?)
}
