//! The last check of a body: once a declaration has failed for good, once more
//! with what the checks before only noted. What is accepted without never gets
//! to it, and keeps its term.
//!
//! **A type left unchecked** (SW-8922). How a `match` or a split of `cases`
//! generalises its scrutinee is chosen by checking the type each way gives. A
//! type that mentions something still to be lifted can't be checked while the
//! body is elaborated: a `match`, or the proof a call is given (`t.getLt 0`
//! under an `if h:`), in one field of a record, met by a law in another. So none
//! of the ways is seen to work: a split takes one of them anyway, and a `match`
//! is checked only once it is lifted, when it is too late for another way. Most
//! hold. If one doesn't, the declaration is refused, though a theorem about the
//! same function as a `def` of its own is proved.
//!
//! A failed body has its finished `match`es admitted and is elaborated again
//! ([`crate::Elaborator::preadmit`]), and a type that mentions those can be
//! checked. So in the last check such a type is an error where it is met
//! ([`LastCheck::stops`]): what it needs is admitted, lifted proofs too, and the
//! next attempt chooses with that finished. A proof that is a variable in scope
//! is given as that from the start.
//!
//! **A scrutinee that only its equation reaches** (SW-8921). The goal in an arm
//! can hold `f { from = p, to = p }.from.y` where the `match` found `f p.y` only
//! in a hypothesis. With the fields taken (`matching/fields.rs`) the goal has the
//! scrutinee, and the arm's proof is carried across its equation
//! ([`crate::check::Ctx::refined_again`]). Used in an earlier check, that would
//! be found before what proves some theorems now (nested `match`es, say), and
//! change their terms.
//!
//! **What it costs.** A whole check, with all its steps, for a declaration that
//! fails with something noted. It isn't made beside the check for a `cases`
//! that ran out ([`crate::cases_followed`]), so a failing body has no more whole
//! checks than before.

use std::cell::{Cell, RefCell};

use stitchwort_core::globals::KernelMark;
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::cases_followed::BodyBefore;
use crate::check::Result;
use crate::{Elaborator, retries, undo};

/// `state::Decl::last_check`.
#[derive(Default)]
pub(crate) struct LastCheck {
    /// The `match`es and `cases` with a type left unchecked.
    unchecked: RefCell<Vec<Span>>,
    /// Whether the type of one of them was refused.
    refused: Cell<bool>,
    /// Whether a scrutinee was found with fields taken that only its equation
    /// reaches.
    fields: Cell<bool>,
    /// Whether this is the last check.
    on: Cell<bool>,
}

impl LastCheck {
    pub(crate) fn is_empty(&self) -> bool {
        self.unchecked.borrow().is_empty()
            && !self.refused.get()
            && !self.fields.get()
            && !self.on.get()
    }

    /// A body's check begins, in which a `match` may take fields or not. If
    /// not, it may be one started over without
    /// ([`Elaborator::starts_over`]), and what the check with them noted of
    /// fields stands.
    pub(crate) fn begin(&self, fields: bool) {
        self.unchecked.borrow_mut().clear();
        self.refused.set(false);
        self.on.set(false);
        if fields {
            self.fields.set(false);
        }
    }

    /// Whether no type is to be left unchecked.
    pub(crate) fn finishes(&self) -> bool {
        self.on.get() && self.refused.get()
    }

    /// Whether the `match` or `cases` at `at`, whose type can't be checked yet
    /// for something unfinished, is to fail for it; else that is noted.
    pub(crate) fn stops(&self, at: Span) -> bool {
        if self.on.get() {
            return self.refused.get();
        }
        let mut unchecked = self.unchecked.borrow_mut();
        if !unchecked.contains(&at) {
            unchecked.push(at);
        }
        false
    }

    /// Notes that the type of the `match` or `cases` at `at` was refused once
    /// it was lifted.
    pub(crate) fn note_refused(&self, at: Span) {
        if !self.on.get() && self.unchecked.borrow().contains(&at) {
            self.refused.set(true);
        }
    }

    /// Whether a scrutinee found with fields taken, which only its equation
    /// reaches, is to be used; else that is noted.
    pub(crate) fn uses_fields(&self) -> bool {
        if !self.on.get() {
            self.fields.set(true);
        }
        self.on.get()
    }

    /// Whether that is noted, and not to be used in this check.
    pub(crate) fn noted_fields(&self) -> bool {
        self.fields.get() && !self.on.get()
    }
}

impl Elaborator {
    /// Whether the body that failed with `first` for good is to be checked once
    /// more ([the module](self)).
    pub(crate) fn has_last_check(&self, first: &Diagnostic) -> bool {
        (self.decl.last_check.refused.get() || self.decl.last_check.fields.get())
            && !undo::fatal(first)
            && !first.is_certain()
            // [`Elaborator::cases_followed`]'s.
            && first.kind != Kind::CasesBudget
            && self.goals.borrow().pending.is_empty()
    }

    /// What `attempt`, the check of a body once more, gives with what was only
    /// noted; `first`, the error of the check before, if that fails too.
    pub(crate) fn checked_last<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.decl.last_check.on.set(true);
        let limits = self.kernel.machine.budget.limits();
        let site = retries::Site::LastCheck;
        let again = self.check_again(first, at_start, start, limits, site, |e| {
            if e.decl.last_check.fields.get() {
                e.decl.cases_followed.take_fields_again();
            }
            attempt(e)
        });
        self.no_more_fields();
        // Nor for the checks made for the first error's message.
        self.decl.last_check.on.set(false);
        again
    }
}
