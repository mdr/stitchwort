//! Stopping what the checker thread does when an edit arrives.
//!
//! The checker polls one flag while it checks, and the main thread sets it
//! for each edit it sends. The checker clears it before each piece of work,
//! a step or a job (a rename, a lint's fix). An edit sent just before would
//! be forgotten then, though the checker hasn't taken it in, so the edits
//! sent and taken in are counted, and clearing the flag keeps it set while
//! one is on its way (SW-5591, SW-5600).

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

/// The flag and the counts. Each is read and written in one order that all
/// threads see (`SeqCst`): [`Interrupt::clear`] either sees the edit counted
/// or comes before the flag is set for it.
#[derive(Default)]
pub(super) struct Interrupt {
    flag: Arc<AtomicBool>,
    sent: AtomicUsize,
    taken: AtomicUsize,
}

impl Interrupt {
    /// The flag to poll: set means stop.
    pub(super) fn flag(&self) -> Arc<AtomicBool> {
        self.flag.clone()
    }

    /// Stops the work running, and what begins before the edit that `send`
    /// sends is taken in.
    pub(super) fn with_edit(&self, send: impl FnOnce()) {
        self.sent.fetch_add(1, Ordering::SeqCst);
        send();
        self.flag.store(true, Ordering::SeqCst);
    }

    /// Stops the checker's work for good: as an edit that is never taken in.
    pub(super) fn for_good(&self) {
        self.with_edit(|| ());
    }

    /// The checker takes in an edit sent by [`Interrupt::with_edit`].
    pub(super) fn taken(&self) {
        self.taken.fetch_add(1, Ordering::SeqCst);
    }

    /// Before a piece of work: clears what the edits taken in left set,
    /// unless another is on its way.
    pub(super) fn clear(&self) {
        self.flag.store(false, Ordering::SeqCst);
        if self.taken.load(Ordering::SeqCst) < self.sent.load(Ordering::SeqCst) {
            self.flag.store(true, Ordering::SeqCst);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clearing_keeps_an_edit_on_its_way_and_forgets_one_taken_in() {
        let interrupt = Interrupt::default();
        let stopped = || interrupt.flag().load(Ordering::SeqCst);
        interrupt.with_edit(|| ());
        interrupt.clear();
        assert!(stopped(), "the edit hasn't been taken in");
        interrupt.taken();
        interrupt.clear();
        assert!(!stopped(), "it has, and nothing else was sent");
        // Sent, but the main thread hasn't come to setting the flag.
        interrupt.with_edit(|| {
            interrupt.clear();
            assert!(stopped());
        });
        interrupt.taken();
        interrupt.for_good();
        interrupt.clear();
        assert!(stopped());
    }
}
