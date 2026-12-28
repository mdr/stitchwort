//! The mistakes in the other branch of an `if` (SW-8899).
//!
//! A `match` goes on to its other arms when one fails, so all their mistakes
//! are told at once. An `if` stops at its first wrong branch: most failures
//! of a branch are of one way of checking the code around it that another
//! gets past, and a look at the other branch would take steps in programs
//! that are right, and could leave notes that change which ways are tried.
//!
//! So a failed `if` only notes which branch it didn't come to
//! ([`BothBranches::left`]). Where the declaration has failed for good, and an
//! error it is about to report is in the branch before one of those, the body
//! is checked once more, and each `if` goes on to its other branch as a
//! `match` does ([`Elaborator::both_branches`]). Of that check only the errors
//! in the branches not come to before are kept, as the errors of other arms
//! that an undone try found ([`Detail::beside`]): what is reported of the
//! first check stays as it is. The arms below a guarded arm of a `match`, the
//! `else` of its guard, are such a branch too.
//!
//! **An argument with a wrong first arm** (SW-8929). In `f (match n with …)`
//! with an arm that performs, the `match` is run before the call and nothing
//! is expected of it, so its type is the one its first arm gives. If that arm
//! is the wrong one, the right ones are blamed. The terms of programs that
//! check follow from this, so it stays. A failed argument is noted
//! ([`note_untyped`]), and in the last check it is checked against the
//! parameter's type, where that is known. The mistakes in it are then those of
//! the last check, if that found any there. Where it ended before it ran what
//! an arm waits for, the first check's stay.
//!
//! **A branch that is right isn't told.** It is checked in all the ways the
//! first was, by the same rules as the other arms of a `match`, and
//! - what the wrong one did is undone before the other is checked. Where a
//!   type around the `if` isn't worked out, the wrong one might have said what
//!   it is, so the other's error isn't told if it is that something isn't known;
//! - where a proof in it lacks the fact of a plain `Bool` test, the way that
//!   gives the branches that fact decides (`check::check_if_in`).
//!
//! **What it costs** a declaration that fails so: at most the steps it took to
//! fail, or [`LEAST`] if that is more. Nothing elsewhere.
//!
//! **Where.** The bodies of definitions and theorems, as
//! [`crate::said_where`]. Not one with a `?`: its goals are those of the first
//! check.
//!
//! [`Detail::beside`]: stitchwort_syntax::Detail::beside

use std::cell::{Cell, RefCell};

use stitchwort_core::globals::KernelMark;
use stitchwort_core::value::Head;
use stitchwort_core::{Term, Value};
use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::Elaborator;
use crate::cases_followed::BodyBefore;
use crate::check::{Ctx, IfBranch, Result};
use crate::undo::{self, Snapshot};
use crate::{effects, lift, retries};

/// The steps the last check may take however few the first did: about a
/// quarter of a second.
const LEAST: u64 = 5_000_000;

/// An `if` whose first branch failed.
#[derive(PartialEq)]
struct Left {
    /// Where what failed is written.
    failed: Vec<Span>,
    /// Where the branch is that wasn't checked.
    unchecked: Vec<Span>,
}

/// `state::Decl::both_branches`.
#[derive(Default)]
pub(crate) struct BothBranches {
    left: RefCell<Vec<Left>>,
    /// The arguments that failed with the type one of their arms gave, where
    /// the parameter's was not asked ([`note_untyped`]).
    untyped: RefCell<Vec<Span>>,
    /// How many times an arm or a branch failed that was checked against the
    /// type another gave.
    by_another: Cell<usize>,
    /// Where the last check left something for a run that it didn't come to
    /// ([`Self::not_run`]).
    not_run: RefCell<Vec<Span>>,
    /// Whether this is the last check, for the other branches.
    looking: Cell<bool>,
}

impl BothBranches {
    pub(crate) fn is_empty(&self) -> bool {
        self.left.borrow().is_empty()
            && self.untyped.borrow().is_empty()
            && self.by_another.get() == 0
            && self.not_run.borrow().is_empty()
            && !self.looking.get()
    }

    pub(crate) fn forget(&self) {
        self.left.borrow_mut().clear();
        self.untyped.borrow_mut().clear();
        self.by_another.set(0);
        self.not_run.borrow_mut().clear();
    }

    /// How many arms and branches failed against the type another gave
    /// ([`note_by_another`]), for [`note_untyped`].
    pub(crate) fn times_by_another(&self) -> usize {
        self.by_another.get()
    }

    /// Notes where the last check left something for a run that it ended
    /// before.
    pub(crate) fn not_run<'d>(&self, errors: impl Iterator<Item = &'d Diagnostic>) {
        if self.looking() {
            let spans = errors.filter_map(Diagnostic::primary_span);
            self.not_run.borrow_mut().extend(spans);
        }
    }

    pub(crate) fn looking(&self) -> bool {
        self.looking.get()
    }
}

/// The two branches of an `if` whose type is `goal`, each checked by `branch`,
/// which is told whether it is the first.
pub(crate) fn check(
    cx: &mut Ctx,
    goal: &Value,
    then: &mut dyn IfBranch,
    otherwise: &mut dyn IfBranch,
    branch: &mut dyn FnMut(&mut Ctx, bool, &mut dyn IfBranch) -> Result<Term>,
) -> Result<(Term, Term)> {
    let before = match cx.e.decl.both_branches.looking() {
        true => Some(before_first(cx, goal)),
        false => None,
    };
    match branch(cx, true, then) {
        Ok(then) => match (branch(cx, false, otherwise), before) {
            (Err(mut e), Some((_, true))) => {
                e.mark_type_from_arm();
                Err(e)
            }
            (Err(e), None) => {
                note_by_another(cx, goal);
                Err(e)
            }
            (otherwise, _) => Ok((then, otherwise?)),
        },
        Err(e) => {
            let mut other = |cx: &mut Ctx| branch(cx, false, otherwise);
            if !cx.e.decl.both_branches.looking() {
                note(cx, &e, then, otherwise);
                return Err(e);
            }
            Err(with_other(cx, e, before, &mut other))
        }
    }
}

/// What there was before an `if`, and whether a type around it isn't worked
/// out: its own, `goal`, or a variable's.
#[cold]
#[inline(never)]
fn before_first(cx: &Ctx, goal: &Value) -> (Box<Snapshot>, bool) {
    let known = |ty: &Value| {
        crate::check::unknowns_in(cx, ty)
            .is_some_and(|unknowns| unknowns.iter().all(|(_, solution)| solution.is_some()))
    };
    let known = known(goal) && cx.types.iter().all(known);
    (Box::new(Snapshot::take(cx)), !known)
}

#[cold]
#[inline(never)]
fn note(cx: &Ctx, e: &Diagnostic, then: &dyn IfBranch, otherwise: &dyn IfBranch) {
    if undo::stops_arms(e) {
        return;
    }
    let new = Left {
        failed: then.spans(),
        unchecked: otherwise.spans(),
    };
    let mut left = cx.e.decl.both_branches.left.borrow_mut();
    if !left.contains(&new) {
        left.push(new);
    }
}

/// Notes that an arm or a branch failed against `goal`, if that, or what it
/// is a computation of, was an unknown when the `match` or the `if` began:
/// `goal` is as it was then.
#[cold]
#[inline(never)]
pub(crate) fn note_by_another(cx: &Ctx, goal: &Value) {
    let unknown = |ty: &Value| matches!(ty, Value::Neutral(Head::Meta(_), _));
    if unknown(goal) || effects::comp_parts_aside(cx, goal).is_some_and(|(_, ty)| unknown(&ty)) {
        let times = &cx.e.decl.both_branches.by_another;
        times.set(times.get() + 1);
    }
}

/// Notes that `argument` was inferred and failed with `e`, though what it is
/// given to may say its type: if an arm in it failed against the type another
/// gave since there were `before` ([`BothBranches::times_by_another`]).
#[cold]
#[inline(never)]
pub(crate) fn note_untyped(cx: &Ctx, argument: &Expr, before: usize, e: &Diagnostic) {
    let both = &cx.e.decl.both_branches;
    if both.looking() || undo::stops_arms(e) || both.times_by_another() == before {
        return;
    }
    let mut untyped = both.untyped.borrow_mut();
    if !untyped.contains(&argument.span()) {
        untyped.push(argument.span());
    }
}

/// `e`, the error of an `if`'s first branch, with that of the `other` noted
/// beside it, if that fails too; or the other's, if it is the certain one.
#[cold]
#[inline(never)]
fn with_other(
    cx: &mut Ctx,
    e: Diagnostic,
    before: Option<(Box<Snapshot>, bool)>,
    other: &mut dyn FnMut(&mut Ctx) -> Result<Term>,
) -> Diagnostic {
    let ran_out = |cx: &Ctx| cx.g().machine.budget.exhausted().is_some();
    if undo::stops_arms(&e) || ran_out(cx) {
        return e;
    }
    // What the first left in scope, too, isn't the other's.
    let (e, open) = match before {
        Some((before, open)) => (before.restore_with(cx, e), open),
        None => (e, false),
    };
    // The `if` has failed, so what a right other branch leaves goes too.
    let after_first = Snapshot::take(cx);
    let second = match other(cx) {
        Ok(_) => {
            after_first.restore(cx);
            return e;
        }
        Err(second) => after_first.restore_with(cx, second),
    };
    if undo::stops_arms(&second) || ran_out(cx) {
        return retries::stopped_beside(cx, second, vec![e]);
    }
    let not_known = second.kind == Kind::CannotInfer
        || second.shows_unknown()
        || second.has_parameters_unknown();
    if open && not_known {
        return e;
    }
    let (first, others) = undo::first_failed(vec![e, second]).expect("two errors");
    cx.e.attempt.branch_errors.borrow_mut().extend(others);
    first
}

/// Whether one of the errors noted since there were `noted`, in the branches
/// of an `if` on a plain test that failed with `e`, may be for want of the
/// test's fact. Where `e` ends the search, so that this isn't tried, such an
/// error is dropped.
#[cold]
pub(crate) fn wants_fact_too(cx: &Ctx, noted: usize, e: &Diagnostic) -> bool {
    if !cx.e.decl.both_branches.looking() {
        return false;
    }
    if undo::fatal(e) {
        keep_noted(cx, noted, |other| !crate::check::wants_test_fact(other));
        return false;
    }
    (cx.e.attempt.branch_errors.borrow().iter().skip(noted)).any(crate::check::wants_test_fact)
}

/// Of the errors noted since there were `noted`, drops those that may be for
/// want of the test's fact where the way that has it, which failed with
/// `with_fact`, found none.
#[cold]
pub(crate) fn wrong_with_fact_too(cx: &Ctx, noted: usize, with_fact: Option<&Diagnostic>) {
    if cx.e.decl.both_branches.looking() {
        let found = |other: &Diagnostic| {
            (with_fact.iter())
                .flat_map(|e| std::iter::once(*e).chain(e.beside()))
                .any(|e| undo::same_place(e, other))
        };
        keep_noted(cx, noted, |other| {
            !crate::check::wants_test_fact(other) || found(other)
        });
    }
}

fn keep_noted(cx: &Ctx, noted: usize, kept: impl Fn(&Diagnostic) -> bool) {
    let mut errors = cx.e.attempt.branch_errors.borrow_mut();
    let later = errors.split_off(noted);
    errors.extend(later.into_iter().filter(kept));
}

/// `e`, with the errors noted since there were `noted` beside it.
#[cold]
pub(crate) fn with_others(cx: &Ctx, noted: usize, e: Diagnostic) -> Diagnostic {
    if !cx.e.decl.both_branches.looking() {
        return e;
    }
    let errors = cx.e.attempt.branch_errors.borrow();
    e.with_beside(errors.get(noted..).unwrap_or_default().to_vec())
}

impl Elaborator {
    /// `first`, the error a body has failed with for good, with those of the
    /// branches beside it that no `if` came to ([the module](self)). `attempt`
    /// checks the body once more; `start` is where the kernel was before the
    /// first check.
    pub(crate) fn both_branches<T>(
        &mut self,
        first: Diagnostic,
        at_start: &BodyBefore,
        start: KernelMark,
        attempt: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Diagnostic {
        let left = self.decl.both_branches.left.take();
        let untyped = self.decl.both_branches.untyped.take();
        if left.is_empty() && untyped.is_empty()
            || undo::stops_arms(&first)
            || !self.goals.borrow().pending.is_empty()
        {
            return first;
        }
        let (unchecked, untyped) = {
            let others = self.attempt.branch_errors.borrow();
            let told: Vec<Span> = (others.iter().chain([&first]))
                .flat_map(|e| std::iter::once(e).chain(e.beside()))
                .filter(|e| !e.is_untold())
                .filter_map(Diagnostic::primary_span)
                .collect();
            let unchecked: Vec<Span> = (left.into_iter())
                .filter(|l| told.iter().any(|&at| within(&l.failed, at)))
                .flat_map(|l| l.unchecked)
                .collect();
            let untyped: Vec<Span> = (untyped.into_iter())
                .filter(|&argument| told.iter().any(|&at| within(&[argument], at)))
                .collect();
            (unchecked, untyped)
        };
        if unchecked.is_empty() && untyped.is_empty() {
            return first;
        }
        let took = (self.kernel.machine.budget.total_work()).saturating_sub(at_start.work);
        self.decl.both_branches.looking.set(true);
        let found = self.look_again(
            &first,
            at_start,
            start,
            (took.max(LEAST), retries::Site::BothBranches),
            attempt,
            |e, second| {
                let Err(second) = second else {
                    return Vec::new();
                };
                let mut found = e.attempt.branch_errors.take();
                found.push(second);
                let beside: Vec<Diagnostic> = (found.iter_mut())
                    .flat_map(Diagnostic::take_beside)
                    .collect();
                found.extend(beside);
                // A `?` in such a branch.
                e.drop_goals_since(0);
                found
            },
        );
        self.decl.both_branches.looking.set(false);
        let not_run = self.decl.both_branches.not_run.take();
        self.decl.both_branches.forget();
        let ended = found.iter().any(undo::fatal);
        let stopped = found.iter().any(undo::stops_arms);
        let at =
            |e: &Diagnostic, code: &[Span]| e.primary_span().is_some_and(|at| within(code, at));
        let mut found: Vec<Diagnostic> = (found.into_iter())
            .filter(|e| !undo::stops_arms(e) && e.kind != Kind::OpenGoal && !e.is_untold())
            .filter(|e| !(ended && e.awaits_run()))
            .collect();
        // Of an argument whose type is known now, the mistakes are those of
        // this check, if it found any, but where it didn't look.
        let untyped: Vec<Span> = (untyped.into_iter())
            .filter(|&argument| !stopped && found.iter().any(|e| at(e, &[argument])))
            .collect();
        let replaced = |e: &Diagnostic| at(e, &untyped) && !at(e, &not_run);
        found.retain(|e| at(e, &unchecked) || replaced(e));
        if untyped.is_empty() {
            return first.with_beside(found);
        }
        let mut others = self.attempt.branch_errors.borrow_mut();
        crate::further::drop_errors(&mut others, replaced);
        let mut first = first.keep_beside(|e| !replaced(e));
        if replaced(&first) {
            first.mark_untold();
        }
        first.with_beside(found)
    }
}

fn within(code: &[Span], at: Span) -> bool {
    code.iter().any(|&around| lift::within(around, at))
}
