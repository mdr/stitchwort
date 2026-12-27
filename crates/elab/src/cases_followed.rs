//! A last check of a body that failed because a `cases` ran out (SW-8771):
//! each `cases` that did follows the program from the start.
//!
//! The tries of a `cases` ([`crate::cases`]) go inside what a program tests
//! before they split it as the program does. On a proof about a handler that
//! can take all the steps there are, each try 20 million, before the one that
//! would close the goal in five is made. A case too large to write out ended
//! those tries early, so a handler that hashed a token was proved where the
//! same handler without the hash wasn't.
//!
//! Which of its tries proves a `cases` decides the term, and what surrounds a
//! `cases` goes by its failure (`t` in another's `then`, a retry of the body).
//! So nothing is tried where a `cases` fails. The body is checked again, once,
//! where the declaration has failed for good and every error it has is that a
//! `cases` ran out ([`Elaborator::cases_followed`]). What is accepted without
//! that check never gets to it, and keeps its term.
//!
//! In it, each `cases` that ran out before makes only the tries that follow
//! the program ([`crate::cases`]'s `followed`), and any other the tries it
//! always does. If the check fails too, the first check's errors are reported.
//!
//! **What it costs** a proof that fails: at most a quarter of the steps it
//! took to fail, or [`LEAST`] if that is more. One that ran out took tens of
//! millions, and most of what the second check does again is what led to that.
//!
//! **A split the kernel refuses.** The early look inside calls
//! (`cases::inside_early`, SW-8870) can prove a `cases` before the try that
//! would have. Nothing around a proof depends on which it is, but the kernel
//! can refuse the type of one of its splits, once the body is done
//! (`cases::refused_split`), and then the other try's might have been fine. So
//! such a body is checked again without early looks, with all the steps there
//! are ([`Elaborator::without_early_looks`]).
//!
//! **Where.** The bodies of definitions and theorems. Not one with a `?`:
//! its goals are those of the first check.

use std::cell::{Cell, RefCell};

use stitchwort_core::globals::KernelMark;
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::Elaborator;
use crate::check::Result;
use crate::further::Before;
use crate::{progress, retries, undo};

/// The steps the second check may take however few the first did, as after a
/// `cases` that ran out of cases early: a quarter of what one try of a
/// `cases` has, about a quarter of a second.
const LEAST: u64 = 5_000_000;

/// `state::Decl::cases_followed`.
#[derive(Default)]
pub(crate) struct Followed {
    /// Each `cases` that ran out in the first check.
    ran_out: RefCell<Vec<Span>>,
    /// Whether this is the second.
    again: Cell<bool>,
    /// Whether an early look inside calls proved a `cases` in this check.
    looked: Cell<bool>,
    /// Whether the kernel refused the type of a `match` in it, as of a
    /// `cases`' split, or of one in its `t`.
    refused: Cell<bool>,
    /// Whether early looks are made: in a body, which can be checked again
    /// without them, and not in that check.
    looks: Cell<bool>,
}

impl Followed {
    pub(crate) fn is_empty(&self) -> bool {
        self.ran_out.borrow().is_empty()
            && !self.again.get()
            && !self.looked.get()
            && !self.refused.get()
            && !self.looks.get()
    }

    /// A body's first check begins.
    fn begin(&self) {
        self.ran_out.borrow_mut().clear();
        self.looked.set(false);
        self.refused.set(false);
        self.looks.set(true);
    }

    /// Whether `cases` may look inside calls early.
    pub(crate) fn may_look(&self) -> bool {
        self.looks.get()
    }

    /// Notes that an early look inside calls proved a `cases`.
    pub(crate) fn note_look(&self) {
        self.looked.set(true);
    }

    /// Notes that the kernel refused the type of a `match`.
    pub(crate) fn note_refused(&self) {
        self.refused.set(true);
    }

    /// Notes that the `cases` at `at` failed, having run out.
    pub(crate) fn note(&self, at: Span) {
        let mut ran_out = self.ran_out.borrow_mut();
        if !self.again.get() && !ran_out.contains(&at) {
            ran_out.push(at);
        }
    }

    /// Whether the `cases` at `at` is to follow the program.
    pub(crate) fn follows(&self, at: Span) -> bool {
        self.again.get() && self.ran_out.borrow().contains(&at)
    }
}

/// What there was before a body's first check ([`Elaborator::before_body`]).
pub(crate) struct BodyBefore {
    pub(crate) before: Before,
    pub(crate) local_helpers: Vec<(String, stitchwort_core::DefId, Span)>,
    pub(crate) work: u64,
}

impl Elaborator {
    pub(crate) fn before_body(&self) -> BodyBefore {
        self.decl.cases_followed.begin();
        self.decl.said_where.forget();
        BodyBefore {
            before: self.before_check(),
            local_helpers: self.decl.local_helpers.clone(),
            work: self.kernel.machine.budget.total_work(),
        }
    }

    /// What `attempt`, the check of a body once more, gives, if its first
    /// check failed with `first` for want of steps or cases of a `cases` and
    /// nothing else ([the module](self)); else, or if it fails too, `first`.
    /// `start` is where the kernel was before the first.
    pub(crate) fn cases_followed<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let ran_out = |e: &Diagnostic| e.kind == Kind::CasesBudget;
        if undo::fatal(&first)
            || !ran_out(&first)
            || !self.attempt.branch_errors.borrow().iter().all(ran_out)
            || self.decl.cases_followed.ran_out.borrow().is_empty()
            || !self.goals.borrow().pending.is_empty()
        {
            return Err(first);
        }
        let budget = &self.kernel.machine.budget;
        let took = budget.total_work().saturating_sub(at_start.work);
        let mut limits = budget.limits();
        limits.work = limits.work.min((took / 4).max(LEAST));
        self.decl.cases_followed.again.set(true);
        let site = retries::Site::CasesFollowed;
        let second = self.check_again(first, at_start, start, limits, site, attempt);
        self.decl.cases_followed.again.set(false);
        second
    }

    /// What `attempt` gives without early looks inside calls, if the first
    /// check failed with `first` after such a look proved a `cases` and the
    /// kernel refused the type of a `match` ([the module](self)); else, or if it
    /// fails too, an error.
    pub(crate) fn without_early_looks<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let followed = &self.decl.cases_followed;
        if undo::fatal(&first)
            || !followed.looked.get()
            || !followed.refused.get()
            || !self.goals.borrow().pending.is_empty()
        {
            return Err(first);
        }
        followed.looks.set(false);
        let limits = self.kernel.machine.budget.limits();
        let site = retries::Site::NoEarlyLooks;
        self.check_again(first, at_start, start, limits, site, attempt)
    }

    /// `attempt` once more from where things were before the first check of a
    /// body, within `limits`; `first`, with what that check left, if it fails.
    fn check_again<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        limits: stitchwort_core::Limits,
        site: retries::Site,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let before = &at_start.before;
        let aside = self.set_aside(before);
        self.forget_check(before);
        self.keep_nothing_since(start);
        self.forget_failed_run();
        (self.decl.local_helpers).clone_from(&at_start.local_helpers);
        let fired = retries::fire(site, None, &first);
        let telling = progress::retrying(self, &first);
        let saved = self.kernel.machine.budget.start_attempt(limits);
        let second = attempt(self);
        // The declaration's time or stack, which end it.
        let ended = self.kernel.machine.budget.restore_attempt(saved);
        drop(telling);
        let second = fired.finish(second);
        if second.is_ok() || ended {
            return second;
        }
        self.put_back(before, aside);
        Err(first)
    }
}
