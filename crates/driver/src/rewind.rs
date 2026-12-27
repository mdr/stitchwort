//! Rewinding a session and cancelling a check
//! (docs/proposals/language-server.md §5.1 and §3.3, stages 0b and 0c).
//!
//! A language server keeps one session and checks the namespace being
//! edited again and again: it marks the session before the namespace
//! ([`Session::mark`]), and before each new check rewinds to the mark
//! ([`Session::rewind`]). A check made stale by an edit is cancelled through
//! a flag another thread sets ([`Session::cancel_flag`]); the check stops
//! within a fraction of a millisecond of evaluation, and
//! [`Session::cancellable`] then rewinds and says [`Cancelled`] instead of
//! returning what the half-finished check reported.
//!
//! Nothing here reads files or starts threads (D498): the playground's
//! worker can use it as it is. (The worker can't share a flag with the
//! page, so it cancels by ending the worker, as now.)

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::driver::Session;

/// A point a [`Session`] can be rewound to. It stays valid, and can be
/// rewound to any number of times, until the session is rewound to an
/// earlier mark. One no longer wanted is released ([`Session::release`]):
/// until then, the session logs what each change replaces, for it.
pub struct Mark {
    sources: usize,
    warnings: usize,
    elab: stitchwort_elab::Mark,
}

/// A point to start each of many programs from in one session, as if
/// each had a new session: [`Session::mark_fresh`]. The test sweeps keep
/// one session per worker thread, so the core is elaborated once a thread
/// rather than once an example (docs/proposals/core-cache.md, option D).
pub struct FreshMark {
    sources: usize,
    warnings: usize,
    elab: stitchwort_elab::FreshMark,
}

/// A check stopped because the session's cancellation flag was set. What it
/// had found is gone: it is never a diagnostic, and never cached.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cancelled;

impl Session {
    /// Where the session is now. Only between loads, not during one.
    pub fn mark(&mut self) -> Mark {
        Mark {
            sources: self.sources.len(),
            warnings: self.warnings.len(),
            elab: self.elab.mark(),
        }
    }

    /// The warnings made since `mark`, taken out of the session; those
    /// from before it stay, so a rewind to `mark` finds what it left.
    pub fn warnings_since(&mut self, mark: &Mark) -> Vec<stitchwort_syntax::Diagnostic> {
        self.warnings
            .split_off(mark.warnings.min(self.warnings.len()))
    }

    /// Puts the session back as it was at `mark`: the files, declarations,
    /// names, warnings, library files loaded and everything recorded about
    /// them since are forgotten (`stitchwort_elab::rewind`), so checking the
    /// same text again gives what a fresh session gives.
    pub fn rewind(&mut self, mark: &Mark) {
        assert!(
            mark.sources <= self.sources.len(),
            "a mark from after the point the session was rewound to"
        );
        self.sources.truncate(mark.sources);
        self.warnings.truncate(mark.warnings);
        self.elab.rewind(&mark.elab);
    }

    /// Where the session is now, to [`Session::rewind_fresh`] to before
    /// each program. Only between loads. Its fields are named, so a new
    /// one doesn't compile until it says how it is put back.
    pub fn mark_fresh(&mut self) -> FreshMark {
        let Session {
            sources,
            elab,
            warnings,
            // How the host set the session up, which no check changes.
            probes_on_demand: _,
        } = self;
        FreshMark {
            sources: sources.len(),
            warnings: warnings.len(),
            elab: elab.mark_fresh(),
        }
    }

    /// [`Session::rewind`] to `mark`, with the counters and logs a rewind
    /// leaves put back too (`Elaborator::rewind_fresh`): the next program
    /// reports what it would in a new session. Not after a panic, which
    /// may leave a check half done: make a new session then.
    pub fn rewind_fresh(&mut self, mark: &FreshMark) {
        let Session {
            sources,
            elab,
            warnings,
            // How the host set the session up, which no check changes.
            probes_on_demand: _,
        } = self;
        assert!(
            mark.sources <= sources.len(),
            "a mark from after the point the session was rewound to"
        );
        sources.truncate(mark.sources);
        warnings.truncate(mark.warnings);
        elab.rewind_fresh(&mark.elab);
    }

    /// Lets go of `mark`, the newest mark still open: what was done since
    /// stays. An older one is let go of by rewinding to one older still.
    pub fn release(&mut self, mark: Mark) {
        self.elab.release(mark.elab);
    }

    /// The flag that cancels this session's [`Session::cancellable`]
    /// checks: set it (from any thread) to stop the one running. Nothing
    /// else looks at it, so printing or running tests afterwards never
    /// stops; and checking outside `cancellable` costs nothing extra.
    pub fn cancel_flag(&mut self) -> Arc<AtomicBool> {
        let budget = &self.elab.kernel.machine.budget;
        if let Some(flag) = budget.cancel_flag() {
            return flag;
        }
        let flag = Arc::new(AtomicBool::new(false));
        budget.set_cancel_flag(flag.clone());
        flag
    }

    /// Runs the check `f` so that it can be cancelled: the flag is cleared
    /// first (a request made before the check began was for an older
    /// one), and if it is set while `f` runs, the session is rewound to
    /// where it was before `f` and the result is [`Cancelled`]. The mark it
    /// takes is released either way, so `f` mustn't leave one of its own
    /// open.
    pub fn cancellable<T>(&mut self, f: impl FnOnce(&mut Session) -> T) -> Result<T, Cancelled> {
        let mark = self.mark();
        let result = self.cancellable_at(&mark, f);
        self.release(mark);
        result
    }

    /// [`Session::cancellable`], with a mark the caller has already taken
    /// (marking costs a few milliseconds in a big session): `mark` must be
    /// where the session is now, and a cancelled check rewinds to it.
    pub fn cancellable_at<T>(
        &mut self,
        mark: &Mark,
        f: impl FnOnce(&mut Session) -> T,
    ) -> Result<T, Cancelled> {
        self.cancel_flag().store(false, Ordering::Relaxed);
        self.watching_at(mark, f)
    }

    /// [`Session::cancellable_at`] without clearing the flag first: for a
    /// caller that clears it itself when it takes in what a request could
    /// be for (the language server, as it applies the edits waiting), so
    /// that one made after that, while the check plans, still stops it.
    pub fn watching_at<T>(
        &mut self,
        mark: &Mark,
        f: impl FnOnce(&mut Session) -> T,
    ) -> Result<T, Cancelled> {
        self.elab.kernel.machine.budget.watch_cancel(true);
        // A check that panics mustn't leave the flag watched: a server that
        // catches the panic goes on to checks that aren't cancellable.
        let result = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(self))) {
            Ok(result) => result,
            Err(panic) => {
                self.elab.kernel.machine.budget.watch_cancel(false);
                std::panic::resume_unwind(panic);
            }
        };
        // Read once more at the end: a check replayed from the cache, say,
        // may run no operation that would have seen the flag.
        let cancelled = self.elab.kernel.machine.budget.cancel_requested();
        self.elab.kernel.machine.budget.watch_cancel(false);
        if cancelled {
            self.rewind(mark);
            return Err(Cancelled);
        }
        Ok(result)
    }

    /// Makes `flag` the one that cancels this session's checks (instead of
    /// one [`Session::cancel_flag`] makes): one flag can then stop whichever
    /// of several sessions is checking.
    pub fn share_cancel_flag(&mut self, flag: Arc<AtomicBool>) {
        self.elab.kernel.machine.budget.set_cancel_flag(flag);
    }
}
