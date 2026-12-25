//! What a tactic tries only where the definition doesn't check without
//! (SW-8340, SW-8311).
//!
//! A failure can tell what is around a tactic something: a `rewrite` tries
//! another place, a `match` checks its arms again with its equation, `cases`
//! goes on splitting. A tactic that found a proof there after all, by a new
//! way of looking for one, would change what they make, and so the terms of
//! programs that were accepted; a theorem that says what such a definition is
//! would fail. So the first check of a body or a statement goes without: a
//! tactic that fails and has more to try only notes where it is
//! ([`Checks::allowed`]). If the whole then fails there, it is checked once
//! more, and each tactic that fails tries further
//! (`Elaborator::checked_further`). What checks the first time never meets
//! any of it.
//!
//! Two tactics have more to try: `byFacts` searches further
//! ([`crate::facts`]), and `arithmetic` reads a type of one number as its
//! number (`omega/one_field.rs`).

use std::cell::{Cell, RefCell};

use stitchwort_syntax::{Diagnostic, Span};

use crate::lift::within;

/// The steps the further tries of a short proof may take before they have to
/// be in proportion to it ([`Checks`]): about a second's.
const FAILING_STEPS: u64 = 8_000_000;

/// Which check of the body or statement it stands in this is.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Check {
    /// Neither: a type's field, an expression typed in. Nothing checks it
    /// again, so a tactic tries further at once.
    #[default]
    Outside,
    First,
    Second,
}

/// `state::Decl::further`. The further tries of a second check that fail may
/// take as many steps between them as all else, both checks, and
/// [`FAILING_STEPS`] more: a failure costs in proportion to what it did
/// without them, and what checks can have any number that succeed.
#[derive(Default)]
pub(crate) struct Checks {
    check: Cell<Check>,
    /// The tactics that failed last time they ran: in the first check, with
    /// more to try; in the second, for all that.
    noted: RefCell<Vec<Span>>,
    /// Those whose error from the further try says more than the first's.
    clearer: RefCell<Vec<Span>>,
    /// The steps taken before the second check (`Budget::total_work`), less
    /// those of the first.
    start: Cell<u64>,
    /// The steps of the second check's further tries that failed.
    failing: Cell<u64>,
}

impl Checks {
    pub(crate) fn is_empty(&self) -> bool {
        self.check.get() == Check::Outside
            && self.noted.borrow().is_empty()
            && self.clearer.borrow().is_empty()
    }

    pub(crate) fn outside(&self) -> bool {
        self.check.get() == Check::Outside
    }

    pub(crate) fn begin_first(&self) {
        self.check.set(Check::First);
        self.noted.take();
    }

    /// Starts the second check, the first having taken `spent` steps, where
    /// `total` have been taken in all.
    pub(crate) fn begin_second(&self, spent: u64, total: u64) {
        self.check.set(Check::Second);
        self.noted.take();
        self.clearer.take();
        self.start.set(total.saturating_sub(spent));
        self.failing.set(0);
    }

    pub(crate) fn end(&self) {
        self.check.set(Check::Outside);
        self.noted.take();
        self.clearer.take();
    }

    /// The most steps, up to `most`, that the tactic at `at`, which failed
    /// and has more to try, may take for it, `total` having been taken in
    /// all; `None` if it is left to the second check.
    pub(crate) fn allowed(&self, at: Span, total: u64, most: u64) -> Option<u64> {
        match self.check.get() {
            Check::Outside => Some(most),
            Check::First => {
                self.noted.borrow_mut().push(at);
                None
            }
            Check::Second => {
                let failing = self.failing.get();
                let others = total
                    .saturating_sub(self.start.get())
                    .saturating_sub(failing);
                let left = others.saturating_add(FAILING_STEPS).saturating_sub(failing);
                Some(left.min(most))
            }
        }
    }

    /// Notes how the further try of the tactic at `at` ended, after `took`
    /// steps.
    pub(crate) fn tried(&self, at: Span, found: bool, took: u64) {
        if self.outside() {
            return;
        }
        let mut noted = self.noted.borrow_mut();
        noted.retain(|&f| f != at);
        if !found {
            noted.push(at);
            self.failing.set(self.failing.get().saturating_add(took));
        }
    }

    /// Notes that the further try of the tactic at `at` failed with an error
    /// that says more than the one it had without.
    pub(crate) fn says_more(&self, at: Span) {
        if !self.outside() {
            self.clearer.borrow_mut().push(at);
        }
    }

    /// Whether `again`, the second check's error, is `first` said better.
    pub(crate) fn clearer(&self, first: &Diagnostic, again: &Diagnostic) -> bool {
        let at = again.primary_span();
        at == first.primary_span() && at.is_some_and(|at| self.clearer.borrow().contains(&at))
    }

    /// Whether one of `errors` is at a tactic that is noted, or at a `cases`
    /// or another expression with one in it.
    pub(crate) fn blamed<'d>(&self, errors: impl IntoIterator<Item = &'d Diagnostic>) -> bool {
        let noted = self.noted.borrow();
        errors
            .into_iter()
            .filter_map(Diagnostic::primary_span)
            .any(|at| noted.iter().any(|&f| within(at, f) || within(f, at)))
    }
}
