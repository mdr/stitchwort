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
//! Each is one evaluation, and its error ends here. A whole way of checking
//! something (`undo::transaction`, `undo::only_to_say`) isn't a guess: what it
//! ran out of may be the limit of a way further out, which goes by that.
//! `only_to_say` was one, and `rewrite::checks_without_rewrite` passes on in it
//! that it ran out. So a try of a law with its loop moved (`moved_loop`), which
//! ran out of its own steps, ended the whole proof.
//! `examples/accept/law-for-a-moved-loop.sw` was refused, and
//! `examples/reject/cases-then-moved-loop-item-open.sw` stopped before the try
//! of `cases` that says what is open: these two guard it.
//!
//! [`Budget::step`]: stitchwort_core::budget::Budget::step
//! [`Budget::guess`]: stitchwort_core::budget::Budget::guess

use stitchwort_core::{Ev, Value, value};

use crate::check::Ctx;

impl Ctx<'_> {
    /// What `read` gives, if it can be worked out ([`Budget::guess`]).
    ///
    /// [`Budget::guess`]: stitchwort_core::budget::Budget::guess
    pub(crate) fn guess<T, E>(&self, read: impl FnOnce() -> Result<T, E>) -> Option<T> {
        self.e.kernel.machine.budget.guess(read)
    }
}

/// Whether `a` and `b` are the same, as far as can be told.
pub(crate) fn conv(g: &Ev, level: usize, a: &Value, b: &Value) -> bool {
    (g.machine.budget)
        .guess(|| value::conv(g, level, a, b))
        .unwrap_or(false)
}

/// `value` computed as far as its head, if it can be.
pub(crate) fn force(g: &Ev, value: &Value) -> Option<Value> {
    (g.machine.budget).guess(|| value::force(g, value.clone()))
}
