//! A last look at a `match` that a failed proof may have on the wrong
//! expression (SW-8872).
//!
//! A `match` on what only a hypothesis has is an ordinary one: its arms use
//! what it finds. It is also what is left when the proof asks another question
//! than the program does. Then the arms have the goal as it was, and the error
//! is a mismatch somewhere in them, about a goal nobody wrote.
//!
//! What the program asks there can be found, but not for nothing, and most
//! failures of a `match` are of a way of checking it that another gets past.
//! So a failed `match` only notes itself here ([`SaidWhere::given`]), from what
//! [`crate::matching`]'s search for a message has found out anyway. Where the
//! declaration has failed for good, and its error is in an arm of one noted,
//! the body is checked once more, only as far as that `match`
//! ([`Elaborator::said_where`]). There the search is made against its goal and
//! the check stopped ([`Kind::Looked`]). Nothing is kept of it but the label
//! for the first check's error.
//!
//! **What it costs** a proof that fails so: what it takes to get to the
//! `match`, at most a quarter of the steps it took to fail, or [`LEAST`] if
//! that is more, and the search's own limit. Nothing elsewhere.
//!
//! **Where.** The bodies of definitions and theorems, as
//! [`crate::cases_followed`]. Not one with a `?`: its goals are those of the
//! first check.

use std::cell::{Cell, RefCell};

use stitchwort_core::globals::KernelMark;
use stitchwort_syntax::{Diagnostic, Kind, Label, Span};

use crate::Elaborator;
use crate::cases_followed::BodyBefore;
use crate::check::Result;
use crate::{retries, undo};

/// The steps the second check may take however few the first did: about a
/// quarter of a second.
const LEAST: u64 = 5_000_000;

/// How often one `match` is looked at whose goal isn't known yet.
const LOOKS: usize = 4;

/// A `match` to look at.
#[derive(Clone)]
struct Noted {
    /// The expression it is on.
    at: Span,
    /// The right-hand sides of its alternatives.
    arms: Vec<Span>,
    /// What its errors say of it already, if anything.
    said: Option<String>,
    /// Whether the `match` is on nothing else.
    alone: bool,
}

/// What the goal asks in place of what a `match` is on.
pub(crate) struct Asked {
    /// The label for the error.
    pub(crate) text: String,
    /// Whether no hypothesis has what it is on either, as far as was seen, so
    /// that the `match` decides nothing at all.
    pub(crate) idle: bool,
}

/// `state::Decl::said_where`.
#[derive(Default)]
pub(crate) struct SaidWhere {
    noted: RefCell<Vec<Noted>>,
    /// The alternatives of each failed `match` on something that its goal
    /// hasn't got.
    elsewhere: RefCell<Vec<Vec<Span>>>,
    /// While the body is checked for it: the expressions still to look at,
    /// each with how often it may be.
    wanted: RefCell<Vec<(Span, usize)>>,
    /// What was found, and of which.
    found: RefCell<Option<(Span, Asked)>>,
    /// Where the error is that it is for, while looking.
    looking: Cell<Option<Span>>,
}

impl SaidWhere {
    pub(crate) fn is_empty(&self) -> bool {
        self.noted.borrow().is_empty()
            && self.elsewhere.borrow().is_empty()
            && self.looking.get().is_none()
    }

    pub(crate) fn forget(&self) {
        self.noted.borrow_mut().clear();
        self.elsewhere.borrow_mut().clear();
    }

    /// Notes that a failed `match` with the alternatives `arms` is on
    /// something that its goal hasn't got.
    pub(crate) fn elsewhere(&self, arms: impl Iterator<Item = Span>) {
        self.elsewhere.borrow_mut().push(arms.collect());
    }

    /// `others`, found beside the errors `told`, without those that follow
    /// from what one before them does: in a `match` on something that the goal
    /// hasn't got, every alternative may fail for that alone, so one of its
    /// errors is enough.
    pub(crate) fn without_follow_ups(
        &self,
        told: &[&Diagnostic],
        others: Vec<Diagnostic>,
    ) -> Vec<Diagnostic> {
        let elsewhere = self.elsewhere.borrow();
        let within = |arms: &[Span], e: &Diagnostic| {
            (e.primary_span()).is_some_and(|at| arms.iter().any(|arm| holds(arm, at)))
        };
        let mut told_in: Vec<bool> = (elsewhere.iter())
            .map(|arms| told.iter().any(|e| within(arms, e)))
            .collect();
        let mut kept = Vec::new();
        for e in others {
            let mut follows = false;
            for (arms, told) in elsewhere.iter().zip(&mut told_in) {
                if within(arms, &e) {
                    follows |= std::mem::replace(told, true);
                }
            }
            if !follows {
                kept.push(e);
            }
        }
        kept
    }

    /// Notes that a failed `match` is on the expression at `at`, which a
    /// hypothesis has and the goal, as far as was seen, hasn't; or that its
    /// errors say `said` of it, which could be said better. `alone`: it is on
    /// nothing else.
    pub(crate) fn note(&self, at: Span, arms: Vec<Span>, said: Option<String>, alone: bool) {
        let mut noted = self.noted.borrow_mut();
        if self.looking.get().is_some() || noted.iter().any(|n| n.at == at && n.said == said) {
            return;
        }
        noted.push(Noted {
            at,
            arms,
            said,
            alone,
        });
    }

    /// Where the error is that the body is being checked again for.
    pub(crate) fn blamed(&self) -> Option<Span> {
        self.looking.get()
    }

    /// Whether the expression at `at` is one to look at now.
    pub(crate) fn wants(&self, at: Span) -> bool {
        self.looking.get().is_some() && self.wanted.borrow().iter().any(|(w, _)| *w == at)
    }

    /// What a look at the expression at `at` came to: `label`, or nothing to
    /// say, which is the last word unless the goal wasn't known (`unsettled`).
    /// Whether the check is done with.
    pub(crate) fn looked(&self, at: Span, label: Option<Asked>, unsettled: bool) -> bool {
        if let Some(label) = label {
            self.found.replace(Some((at, label)));
            return true;
        }
        let mut wanted = self.wanted.borrow_mut();
        for (w, looks) in wanted.iter_mut() {
            if *w == at {
                *looks = if unsettled { *looks - 1 } else { 0 };
            }
        }
        wanted.retain(|(_, looks)| *looks > 0);
        wanted.is_empty()
    }
}

impl Elaborator {
    /// `first`, the error a body has failed with for good, with what the goal
    /// asks in place of what a `match` around it is on ([the
    /// module](self)). `attempt` checks the body once more; `start` is where
    /// the kernel was before the first check.
    pub(crate) fn said_where<T>(
        &mut self,
        mut first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Diagnostic {
        let noted = self.decl.said_where.noted.take();
        if noted.is_empty() || undo::fatal(&first) || !self.goals.borrow().pending.is_empty() {
            return first;
        }
        // About the error the source has first, which is where one reads.
        let blamed = (self.attempt.branch_errors.borrow().iter())
            .chain([&first])
            .filter_map(Diagnostic::primary_span)
            .min_by_key(|at| at.start);
        let Some(blamed) = blamed else { return first };
        let around: Vec<&Noted> = (noted.iter())
            .filter(|n| n.arms.iter().any(|arm| holds(arm, blamed)))
            .collect();
        if around.is_empty() {
            return first;
        }
        let wanted = around.iter().map(|n| (n.at, LOOKS)).collect();
        let before = &at_start.before;
        let budget = &self.kernel.machine.budget;
        let took = budget.total_work().saturating_sub(at_start.work);
        let mut limits = budget.limits();
        limits.work = limits.work.min((took / 4).max(LEAST));
        let helpers = self.decl.local_helpers.clone();
        let aside = self.set_aside(before);
        self.forget_check(before);
        self.keep_nothing_since(start);
        self.forget_failed_run();
        (self.decl.local_helpers).clone_from(&at_start.local_helpers);
        let fired = retries::fire(retries::Site::SaidWhere, None, &first);
        self.decl.said_where.wanted.replace(wanted);
        self.decl.said_where.looking.set(Some(blamed));
        let saved = self.kernel.machine.budget.start_attempt(limits);
        let second = attempt(self);
        // Where the declaration's time or stack ended this, the first error is
        // still the one to report.
        self.kernel.machine.budget.restore_attempt(saved);
        self.decl.said_where.looking.set(None);
        self.decl.said_where.wanted.take();
        fired.outcome(&second);
        self.decl.local_helpers = helpers;
        self.put_back(before, aside);
        let found = self.decl.said_where.found.take();
        let Some((at, Asked { text, idle })) = found else {
            return first;
        };
        let instead: Vec<&String> = (around.iter())
            .filter(|n| n.at == at)
            .filter_map(|n| n.said.as_ref())
            .collect();
        let mut branches = self.attempt.branch_errors.borrow_mut();
        for e in branches.iter_mut().chain([&mut first]) {
            let there = (e.labels.iter().skip(1))
                .position(|l| l.span == at && instead.contains(&&l.message));
            match there {
                Some(i) => e.labels[i + 1].message.clone_from(&text),
                None if e.primary_span() == Some(blamed) => e.labels.push(Label {
                    span: at,
                    message: text.clone(),
                }),
                None => {}
            }
        }
        if idle {
            let arms: Vec<Span> = (around.iter().filter(|n| n.at == at && n.alone))
                .flat_map(|n| n.arms.iter().copied())
                .collect();
            let mut warnings = self.attempt.lambda_warnings.borrow_mut();
            follows_from_outer(&mut warnings, &arms, || branches.iter().chain([&first]));
        }
        drop(branches);
        first
    }
}

/// Takes from `warnings` those that a `match` in one of `arms` didn't find its
/// expression. `arms` are of a `match` that an error now says decides nothing:
/// the goal in them is as it was, so a `match` that is right once the outer one
/// is mended isn't found either, and the warning would send the reader to it
/// (SW-8884). One that is wrong as well is warned about then. One of `errors`
/// may point at such a warning, as that of a `match` with missing cases does;
/// that warning stays.
pub(crate) fn follows_from_outer<'d, E: Iterator<Item = &'d Diagnostic>>(
    warnings: &mut Vec<Diagnostic>,
    arms: &[Span],
    errors: impl Fn() -> E,
) {
    warnings.retain(|w| {
        let Some(at) = w.primary_span().filter(|_| w.kind == Kind::MatchNotFound) else {
            return true;
        };
        !(arms.iter()).any(|arm| holds(arm, at))
            || errors().any(|e| e.is_missing_unrefined() && e.labels.iter().any(|l| l.span == at))
    });
}

fn holds(arm: &Span, at: Span) -> bool {
    arm.file == at.file && arm.start <= at.start && at.end <= arm.end
}

/// The error that ends the check of a body for [`Elaborator::said_where`]. It
/// is never shown.
pub(crate) fn done(at: Span) -> Diagnostic {
    Diagnostic::error("E-INTERNAL", "looked at this `match`")
        .with_label(at, "this one")
        .with_kind(Kind::Looked)
}
