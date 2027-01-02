//! Evaluating as a guess: what is asked only to choose the better way, or to
//! say more, and is done without where it can't be worked out.
//!
//! Dropping the error of an evaluation (`.ok()`, `unwrap_or(false)`) is not
//! enough to go on without it. The operation it ran in stays run out
//! ([`Budget::step`]), so the next step fails, which may be the check of
//! something small and right (SW-9443, SW-9456). These give back what was run
//! out of ([`Budget::guess`]); `scan_tests` finds an evaluation whose error is
//! dropped without them.
//!
//! [`Budget::step`]: stitchwort_core::budget::Budget::step
//! [`Budget::guess`]: stitchwort_core::budget::Budget::guess

use stitchwort_core::{Ev, Value, value};

use crate::check::Ctx;

impl Ctx<'_> {
    /// What `read` gives, whose failure the caller drops ([`Budget::guess`]).
    ///
    /// [`Budget::guess`]: stitchwort_core::budget::Budget::guess
    pub(crate) fn guess<T>(&self, read: impl FnOnce() -> T) -> T {
        self.e.kernel.machine.budget.guess(read)
    }
}

/// Whether `a` and `b` are the same, as far as can be told.
pub(crate) fn conv(g: &Ev, level: usize, a: &Value, b: &Value) -> bool {
    (g.machine.budget).guess(|| value::conv(g, level, a, b).unwrap_or(false))
}

/// `value` computed as far as its head, if it can be.
pub(crate) fn force(g: &Ev, value: &Value) -> Option<Value> {
    (g.machine.budget).guess(|| value::force(g, value.clone()).ok())
}
