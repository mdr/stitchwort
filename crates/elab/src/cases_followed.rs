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
//! **Without costly facts.** If that check fails too, and a fact in scope at a
//! `cases` that ran out takes a great many steps to compute, the body is
//! checked once more in the same way, those `cases` leaving such facts out, and
//! so the `byFacts` and `arithmetic` in them (SW-9130)
//! ([`crate::spared_facts`], SW-7939): reading `h: slow 22 = x` can take all
//! the steps there are before anything is split. Then, and not where the
//! `cases` fails, for the reason above, and so that a proof that needs the
//! fact has been tried with it. A fact that is only large, `f: x ≠ full 22`,
//! doesn't cost much but makes every case too large to write out: it is left
//! out in one check more, in which those `cases` make their usual tries too,
//! which couldn't split such a case (SW-9150).
//!
//! **Where.** The bodies of definitions and theorems. Not one with a `?`:
//! its goals are those of the first check.
//!
//! # Checked again without early looks
//!
//! The early look inside calls (`cases::inside_early`, SW-8870) can prove a
//! `cases` before the try that would have. A declaration can then fail where
//! it wouldn't have with that try's proof:
//!
//! - the kernel can refuse the type of a split (`cases::refused_split`);
//! - `t` of a `cases then t` can call the theorem itself, in a case only one
//!   of the two tries comes to, and not terminate;
//! - the kernel's check, or a term, can run out of steps, size or depth;
//! - what the rest of the body may take goes by what was taken before it: a
//!   `rewrite`'s second try has more steps after a longer search
//!   ([`crate::known_arms::steps`]).
//!
//! So whatever it failed with, in its body or in the kernel's check of the
//! whole, it is checked again from its body, once, as it would have been
//! without looks, with all the steps it had
//! ([`Elaborator::starts_over`]), and that check's errors are its errors. One
//! that fails then takes as long as it did without looks, and what the first
//! check took on top.
//!
//! The last check of a body that ran out, above, makes no looks either: it isn't
//! made a second time.
//!
//! # And without the fields a `match` took
//!
//! A `match` that finds its scrutinee only once the fields of written-out
//! records are taken (`matching/fields.rs`, SW-8915) leaves its arms other
//! goals and hypotheses than one that finds nothing, and what comes after it
//! can fail for that. So this too is done only where the declaration can be
//! checked again from its body, and it is given up first: the next check is
//! what the declaration's first would be without it, looks and all its steps
//! included, and may itself be made again without looks ([`Ways::fewer`]).
//!
//! Nothing learnt with fields taken answers in a check without. The arms known
//! to fail ([`crate::known_arms`]) are forgotten where any attempt at a body
//! starts, and what may be done changes only between attempts. The failed tries
//! of a `cases` ([`crate::cases_failed`]) outlast an attempt, so they are
//! forgotten here ([`Elaborator::forget_with_fields`]).
//!
//! The checks made only for messages ([`Elaborator::look_again`]) take no
//! fields: nothing would check again without them, and a right branch could be
//! blamed for a field taken in it. Where the check that failed took none, they
//! do as it did in all it came to, so its errors and theirs are of one state.
//! Where it took some, it was made again without, unless its error is one that
//! no way avoids. Looks they make as that check did.
//!
//! Looks are made only where that can be done: in the body of a theorem that is
//! in no group with others. The kernel refuses a group part by part, and what
//! was admitted by then can't be taken back. And after the kernel's check more
//! is made of a definition's body (its equations, its time), but nothing of a
//! theorem's.

use std::cell::{Cell, RefCell};

use stitchwort_core::globals::KernelMark;
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::Elaborator;
use crate::check::Result;
use crate::further::Before;
use crate::pass_rules::{Rule, note};
use crate::spared_facts::Spares;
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
    /// Whether a fact was in scope at one of them that costs a lot to read or
    /// is large.
    costly: Cell<Spares>,
    /// Whether this is the second.
    again: Cell<bool>,
    /// Which such facts it leaves out: none, or it is one of those after.
    spares: Cell<Spares>,
    /// Whether an early look inside calls proved a `cases` in this check.
    looked: Cell<bool>,
    /// Whether a `match` kept what it found by taking fields.
    took_fields: Cell<bool>,
    /// What may be done in this check.
    ways: Cell<Ways>,
}

/// What a body's check may do because the declaration can be checked again
/// without it ([the module](self)).
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Ways {
    /// `cases` may look inside calls early.
    looks: bool,
    /// A `match` may look for its scrutinee with fields taken.
    fields: bool,
}

impl Ways {
    pub(crate) fn all_if(may_start_over: bool) -> Ways {
        Ways {
            looks: may_start_over,
            fields: may_start_over,
        }
    }
}

impl Followed {
    pub(crate) fn is_empty(&self) -> bool {
        self.ran_out.borrow().is_empty()
            && self.costly.get() == Spares::None
            && !self.again.get()
            && !self.looked.get()
            && !self.took_fields.get()
            && self.ways.get() == Ways::default()
    }

    /// A body's first check begins.
    fn begin(&self, ways: Ways) {
        self.ran_out.borrow_mut().clear();
        self.costly.set(Spares::None);
        self.looked.set(false);
        self.took_fields.set(false);
        self.ways.set(ways);
    }

    /// The bodies are done.
    pub(crate) fn no_more_looks(&self) {
        self.ways.take();
    }

    /// The ways of the next check, where this one failed: without the fields
    /// taken if any were, else without looks.
    pub(crate) fn fewer(&self) -> Ways {
        Ways {
            looks: self.ways.get().looks && self.took_fields.get(),
            fields: false,
        }
    }

    /// Whether `cases` may look inside calls early.
    pub(crate) fn may_look(&self) -> bool {
        note(Rule::Looks);
        self.ways.get().looks
    }

    /// Whether something was done in this check without which the declaration
    /// is to be checked again if it fails.
    pub(crate) fn may_start_over(&self) -> bool {
        self.looked.get() || self.took_fields.get()
    }

    /// The retry that check is counted as.
    pub(crate) fn site(&self) -> retries::Site {
        match self.took_fields.get() {
            true => retries::Site::NoFieldsTaken,
            false => retries::Site::NoEarlyLooks,
        }
    }

    /// Whether a `match` may look for its scrutinee with fields taken.
    pub(crate) fn may_take_fields(&self) -> bool {
        note(Rule::Fields);
        self.ways.get().fields
    }

    /// The values of [`Rule::Follows`], [`Rule::Looks`] and [`Rule::Fields`].
    pub(crate) fn as_rules(&self) -> [u64; 3] {
        let follows = match (self.again.get(), self.spares.get()) {
            (false, _) => 0,
            (true, Spares::None) => 1,
            (true, Spares::Large) => 2,
            (true, Spares::Costly) => 3,
        };
        let ways = self.ways.get();
        [follows, ways.looks.into(), ways.fields.into()]
    }

    /// Lets one in the last check of a body ([`crate::last_check`]).
    pub(crate) fn take_fields_again(&self) {
        self.ways.set(Ways {
            looks: false,
            fields: true,
        });
    }

    /// Notes that one did.
    pub(crate) fn note_fields(&self) {
        self.took_fields.set(true);
    }

    /// Notes that one did.
    pub(crate) fn note_look(&self) {
        self.looked.set(true);
    }

    /// Notes that the `cases` at `at` failed, having run out, and the least
    /// that leaves out a `costly` or large fact in scope there.
    pub(crate) fn note(&self, at: Span, costly: impl FnOnce() -> Spares) {
        let mut ran_out = self.ran_out.borrow_mut();
        if !self.again.get() && !ran_out.contains(&at) {
            ran_out.push(at);
            self.costly.set(match self.costly.get() {
                Spares::Costly => Spares::Costly,
                Spares::None => costly(),
                Spares::Large => match costly() {
                    Spares::Costly => Spares::Costly,
                    _ => Spares::Large,
                },
            });
        }
    }

    /// Which facts a `cases` that follows the program leaves out.
    pub(crate) fn spares(&self) -> Spares {
        note(Rule::Follows);
        self.spares.get()
    }

    /// Whether the `cases` at `at` is to follow the program.
    pub(crate) fn follows(&self, at: Span) -> bool {
        note(Rule::Follows);
        self.again.get() && self.ran_out.borrow().contains(&at)
    }
}

/// What there was before a body's first check ([`Elaborator::before_body`]).
pub(crate) struct BodyBefore {
    pub(crate) before: Before,
    pub(crate) local_helpers: Vec<(String, stitchwort_core::DefId, Span)>,
    pub(crate) work: u64,
    /// [`crate::known_arms::taken`].
    taken: u64,
}

impl Elaborator {
    pub(crate) fn before_body(&self, ways: Ways) -> BodyBefore {
        self.decl.cases_followed.begin(ways);
        self.decl.last_check.begin(ways.fields);
        self.decl.said_where.forget();
        self.decl.both_branches.forget();
        BodyBefore {
            before: self.before_check(),
            local_helpers: self.decl.local_helpers.clone(),
            work: self.kernel.machine.budget.total_work(),
            taken: crate::known_arms::taken(self),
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
        attempt: impl Fn(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let ran_out = |e: &Diagnostic| e.kind == Kind::CasesBudget;
        if undo::fatal(&first)
            || !ran_out(&first)
            || self.only_waits(&first)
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
        let mut second = self.check_again(first, at_start, start.clone(), limits, site, &attempt);
        let costly = self.decl.cases_followed.costly.get();
        for spares in [Spares::Costly, Spares::Large] {
            second = match second {
                Err(first)
                    if costly != Spares::None && costly <= spares && !undo::fatal(&first) =>
                {
                    self.decl.cases_followed.spares.set(spares);
                    self.check_again(first, at_start, start.clone(), limits, site, &attempt)
                }
                settled => settled,
            };
        }
        self.decl.cases_followed.spares.set(Spares::None);
        self.decl.cases_followed.again.set(false);
        second
    }

    /// Whether the declaration, which failed with `first`, is to be checked
    /// again from its body, without early looks inside calls or without fields
    /// taken: it used one ([the module](self)). If so, everything is as it was
    /// `at_start`, with the kernel at `start` and all the steps there were.
    pub(crate) fn starts_over(
        &mut self,
        first: &Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
    ) -> bool {
        // An error no other way avoids, and the goal of a `?`, which is one.
        if !self.decl.cases_followed.may_start_over()
            || first.is_certain()
            || self.only_waits(first)
            || !self.goals.borrow().pending.is_empty()
            || !self.kernel.machine.budget.start_over(at_start.work)
        {
            return false;
        }
        self.forget_with_fields();
        crate::known_arms::leave_out_since(self, at_start.taken);
        // What it ran out of, for messages.
        drop(self.set_aside(&at_start.before));
        self.forget_check(&at_start.before);
        self.keep_nothing_since(start);
        self.forget_failed_run();
        (self.decl.local_helpers).clone_from(&at_start.local_helpers);
        true
    }

    /// The last check of a body is over, in which fields could be taken:
    /// nothing learnt with them answers after it, and the declaration, which
    /// failed without, isn't started over for them.
    pub(crate) fn no_more_fields(&mut self) {
        self.forget_with_fields();
        self.decl.cases_followed.took_fields.set(false);
    }

    /// Forgets the failed tries of `cases` if fields were taken in the check
    /// that made them ([the module](self)).
    fn forget_with_fields(&mut self) {
        if self.decl.cases_followed.took_fields.get() {
            self.decl.failed_cases.get_mut().forget_tries();
        }
    }

    /// `attempt` once more from where things were before the first check of a
    /// body, within `limits`; `first`, with what that check left, if it fails.
    pub(crate) fn check_again<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        limits: stitchwort_core::Limits,
        site: retries::Site,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        // Nothing would start this check over if it failed after a look.
        let ways = self.decl.cases_followed.ways.take();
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
        self.decl.cases_followed.ways.set(ways);
        let second = fired.finish(second);
        if second.is_ok() || ended {
            return second;
        }
        self.put_back(before, aside);
        Err(first)
    }

    /// `attempt`, the check of a body that failed with `first` for good, once
    /// more, only for what `read` finds in it to say: in at most `most` steps,
    /// and with what the first check left put back after. Where the
    /// declaration's time or stack ends it, the first error is still the one
    /// to report.
    pub(crate) fn look_again<T, R>(
        &mut self,
        first: &Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        (most, site): (u64, retries::Site),
        attempt: impl FnOnce(&mut Self) -> Result<T>,
        read: impl FnOnce(&mut Self, Result<T>) -> R,
    ) -> R {
        let before = &at_start.before;
        let mut limits = self.kernel.machine.budget.limits();
        limits.work = limits.work.min(most);
        let helpers = self.decl.local_helpers.clone();
        self.forget_with_fields();
        let ways = self.decl.cases_followed.ways.get();
        let without = Ways {
            fields: false,
            ..ways
        };
        self.decl.cases_followed.ways.set(without);
        let aside = self.set_aside(before);
        self.forget_check(before);
        self.keep_nothing_since(start);
        self.forget_failed_run();
        (self.decl.local_helpers).clone_from(&at_start.local_helpers);
        let fired = retries::fire(site, None, first);
        let saved = self.kernel.machine.budget.start_attempt(limits);
        let second = attempt(self);
        self.kernel.machine.budget.restore_attempt(saved);
        self.decl.cases_followed.ways.set(ways);
        fired.outcome(&second);
        self.decl.local_helpers = helpers;
        let found = read(self, second);
        self.put_back(before, aside);
        found
    }
}
