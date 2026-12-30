//! A body that failed inside one part of a tuple of proofs, and is about to
//! be elaborated whole again another way: that part is tried first, with
//! the parts that checked left open (SW-8233).
//!
//! A service's rule is proved by a tuple with one proof for each route.
//! With a mistake in one of them the whole body was elaborated again
//! without the types settled from expected ones
//! (`Elaborator::settle_retried`), then without variable propagation
//! (`Elaborator::variables_retried`), then without both, and in each of
//! those ways every route's proof again, though nothing was wrong with them:
//! a minute or more for a theorem that checks in ten seconds. A way can only
//! help if the part that failed passes in it, so that is asked first.
//!
//! **What is left open.** In the tuple of a chain of `∧`
//! (`check::proof_tuple`), each part that checked in an earlier attempt and
//! has none of the failed one's errors in it, if another part has one
//! ([`leave_open`]): it is taken as `?` is, so its goal is assumed and
//! everything else is elaborated and finished as usual.
//!
//! **Why a failure is then the way's own.** A part left open must be one
//! that can't change what happens outside it: nothing in scope and nothing
//! in its goal has an unknown, so elaborating it can solve none but its own;
//! nothing waits in the queue, and no automatic argument or row comparison
//! is outstanding, which its elaboration might have resumed; the later
//! parts of a `∧` don't mention it; and the tuple is in no arm of a
//! `match` and no local definition, whose helper couldn't be admitted early
//! with an open goal in it. Then the way fails in the failed part with the
//! other parts elaborated too.
//!
//! **Otherwise** (the body passes with the parts left open, or is only
//! unfinished), nothing is concluded: everything this run at the body did is
//! undone, and it is made again from its start with nothing left open
//! ([`Elaborator::run_again_in_full`]). So a body that some way accepts is
//! accepted with the terms and the helpers' numbers it always had.
//!
//! Only those two retries ask, since they repeat the whole body only for
//! rules that seldom matter. The others (`local_retries`, `rows_joined`,
//! `propositions_retried`, `rows_in_order`) run as they did, but for the
//! passes they make inside one of these two. Not with code navigation on,
//! which shows what the last attempt learnt about every part.

use std::cell::{Cell, RefCell};

use stitchwort_core::budget::Limits;
use stitchwort_core::globals::KernelMark;
use stitchwort_core::{DefId, Term, Value};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::check::{Ctx, Result};
use crate::lift::within;
use crate::{Elaborator, goals, undo};

/// `state::Decl::failed_part`.
#[derive(Default)]
pub(crate) struct FailedPart {
    /// Whether the run at the body being made may leave parts open.
    allowed: Cell<bool>,
    /// The parts of tuples that checked in some attempt of the run.
    checked: RefCell<Vec<Span>>,
    /// The program's own `?`s met in the run: a part with one is elaborated,
    /// so that its goal is reported.
    goals: RefCell<Vec<Span>>,
    /// Where the errors of the attempt being retried are; empty while
    /// everything is elaborated.
    errors: RefCell<Vec<Span>>,
    /// The parts the current attempt left open.
    left_open: RefCell<Vec<Span>>,
    /// Whether an attempt of the run left a part open.
    tried: Cell<bool>,
    /// Set when an attempt with parts left open didn't fail.
    undecided: Cell<bool>,
    /// The warnings of the last attempt that elaborated everything: those in
    /// a part left open since are the declaration's still.
    warnings: RefCell<Vec<Diagnostic>>,
}

impl FailedPart {
    pub(crate) fn is_empty(&self) -> bool {
        !self.allowed.get()
            && self.checked.borrow().is_empty()
            && self.goals.borrow().is_empty()
            && self.errors.borrow().is_empty()
            && self.left_open.borrow().is_empty()
            && !self.tried.get()
            && !self.undecided.get()
            && self.warnings.borrow().is_empty()
    }
}

/// Notes that the part `at` of a tuple checked.
pub(crate) fn part_checked(cx: &Ctx, at: Span) {
    let failed = &cx.e.decl.failed_part;
    if failed.allowed.get() {
        failed.checked.borrow_mut().push(at);
    }
}

/// Whether the current attempt may leave parts of `tuple` open: one of the
/// errors is in a part of it, and nothing outside it waits
/// ([the module](self)). Asked where the tuple begins.
pub(crate) fn applies(cx: &Ctx, tuple: Span) -> Result<bool> {
    let errors = cx.e.decl.failed_part.errors.borrow();
    if !errors.iter().any(|e| within(tuple, *e) && *e != tuple) {
        return Ok(false);
    }
    let attempt = &cx.e.attempt;
    if cx.e.goals.borrow().arm.is_some()
        || cx.cases.is_some()
        || cx.e.decl.owner.borrow().len() != 1
        || !attempt.obligations.borrow().is_empty()
        || !attempt.row_constraints.borrow().is_empty()
        || !attempt.awaiting_helpers.borrow().is_empty()
        || crate::queue::waiting_since(cx, 0)
    {
        return Ok(false);
    }
    for value in cx.types.iter().chain(cx.env.iter()) {
        if crate::interfaces::has_unsolved(cx, value)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The part `at` of a tuple, a proof of `goal`, left open, if it may be.
/// The caller has asked [`applies`].
pub(crate) fn leave_open(cx: &mut Ctx, at: Span, goal: &Value) -> Result<Option<Term>> {
    let failed = &cx.e.decl.failed_part;
    let touches = |spans: &[Span]| spans.iter().any(|s| within(at, *s) || within(*s, at));
    if !failed.checked.borrow().contains(&at)
        || touches(&failed.errors.borrow())
        || touches(&failed.goals.borrow())
        || crate::interfaces::has_unsolved(cx, goal)?
    {
        return Ok(None);
    }
    failed.left_open.borrow_mut().push(at);
    failed.tried.set(true);
    let outer = std::mem::replace(&mut cx.span, at);
    let term = goals::hole(cx, goal);
    cx.span = outer;
    Ok(Some(term))
}

/// What a run at a body changes, as it was before.
struct BodyStart {
    kernel: KernelMark,
    local_helpers: Vec<(String, DefId, Span)>,
    warnings: usize,
    lambda_warnings: usize,
    branch_errors: usize,
    lint_facts: usize,
    step_lines: usize,
    failed_mentioned: bool,
    stuck_on_goal: Vec<DefId>,
    /// With the steps that were left.
    limits: Limits,
}

impl Elaborator {
    /// `run`, a run at a body with every retry it has; made again with
    /// nothing left open if leaving a part open decided nothing.
    pub(crate) fn trying_failed_part<T>(
        &mut self,
        mut run: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        // The helpers another run kept for this one couldn't be put back.
        let fresh = {
            let mut preadmitted = self.decl.preadmitted.borrow_mut();
            let kept = preadmitted.kept.take();
            let fresh = preadmitted.is_clear();
            preadmitted.kept = kept;
            fresh
        };
        if self.present.nav.is_some() || !fresh {
            return run(self);
        }
        let budget = &self.kernel.machine.budget;
        let mut limits = budget.limits();
        // None are counted outside an operation.
        if budget.work_left() > 0 {
            limits.work = budget.work_left();
        }
        let start = BodyStart {
            kernel: self.kernel.mark(),
            local_helpers: self.decl.local_helpers.clone(),
            warnings: self.unit.warnings.len(),
            lambda_warnings: self.attempt.lambda_warnings.borrow().len(),
            branch_errors: self.attempt.branch_errors.borrow().len(),
            lint_facts: self.pending_lint_facts(),
            step_lines: self.decl.step_lines.borrow().len(),
            failed_mentioned: self.decl.failed_mentioned.get(),
            stuck_on_goal: self.decl.stuck_on_goal.borrow().clone(),
            limits,
        };
        let outer = std::mem::take(&mut self.decl.failed_part);
        self.decl.failed_part.allowed.set(true);
        let result = run(self);
        let failed = std::mem::replace(&mut self.decl.failed_part, outer);
        // A way that passed after another was given up early may number its
        // helpers otherwise.
        let again = failed.undecided.get() || failed.tried.get() && result.is_ok();
        if !again {
            return result;
        }
        drop(result);
        self.run_again_in_full(start, run)
    }

    /// `run` from `start`, as if nothing had been tried since, with the
    /// steps that were left then: a body that checks within its limit
    /// still does.
    fn run_again_in_full<T>(
        &mut self,
        start: BodyStart,
        mut run: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.drop_goals_since(0);
        self.drop_local_types_since(0);
        self.drop_steps_since(0);
        self.drop_probe_pending();
        self.drop_lint_facts_since(start.lint_facts);
        {
            let mut preadmitted = self.decl.preadmitted.borrow_mut();
            preadmitted.clear();
            preadmitted.kept = Some(start.kernel);
        }
        self.forget_failed_run();
        self.decl.preadmitted.borrow_mut().kept = None;
        self.decl.local_helpers = start.local_helpers;
        self.unit.warnings.truncate(start.warnings);
        (self.attempt.lambda_warnings.borrow_mut()).truncate(start.lambda_warnings);
        (self.attempt.branch_errors.borrow_mut()).truncate(start.branch_errors);
        self.decl.step_lines.borrow_mut().truncate(start.step_lines);
        self.decl.failed_mentioned.set(start.failed_mentioned);
        *self.decl.stuck_on_goal.borrow_mut() = start.stuck_on_goal;
        self.attempt.take_rigid_divergence();
        let saved = self.kernel.machine.budget.start_attempt(start.limits);
        let result = run(self);
        // What it passes on (the stack, a deadline) is the declaration's.
        let _ = self.kernel.machine.budget.restore_attempt(saved);
        result
    }

    /// Before a body that failed with `e` is elaborated another way, and
    /// before what the failed attempt left is dropped: the attempts until
    /// [`Self::failed_part_retried`] may leave open the parts of a tuple
    /// that have none of its errors, those of the bad branches after the
    /// first `branches` included. Gives what to put back.
    pub(crate) fn failed_part_retrying(&self, e: &Diagnostic, branches: usize) -> Vec<Span> {
        let failed = &self.decl.failed_part;
        if !failed.allowed.get() {
            return Vec::new();
        }
        let goals = self.goals.borrow();
        (failed.goals.borrow_mut()).extend(goals.pending.iter().map(|p| p.span));
        let branch_errors = self.attempt.branch_errors.borrow();
        let errors = std::iter::once(e)
            .chain(branch_errors.iter().skip(branches))
            .filter_map(Diagnostic::primary_span)
            .collect();
        failed.errors.replace(errors)
    }

    pub(crate) fn failed_part_retried(&self, outer: Vec<Span>) {
        self.decl.failed_part.errors.replace(outer);
    }

    /// What one attempt at the body gave, `result`, if it left parts open:
    /// its failure is the way's, with the warnings of the parts left open
    /// put back; anything else decides nothing, and ends the run
    /// ([`Self::failed_part_undecided`]). `lambda_warnings` is how many
    /// warnings there were before the attempt.
    pub(crate) fn failed_part_attempted<T>(
        &mut self,
        result: Result<T>,
        lambda_warnings: usize,
    ) -> Result<T> {
        let failed = &self.decl.failed_part;
        if !failed.allowed.get() {
            return result;
        }
        let left_open = failed.left_open.take();
        if left_open.is_empty() {
            if result.is_err() {
                let warnings = self.attempt.lambda_warnings.borrow();
                let new = warnings.get(lambda_warnings..).unwrap_or_default();
                failed.warnings.replace(new.to_vec());
            }
            return result;
        }
        (self.goals.borrow_mut().pending).retain(|p| !left_open.contains(&p.span));
        match result {
            Err(e) if undo::fatal(&e) => Err(e),
            Err(e) if e.kind != Kind::OpenGoal => {
                let in_one = |at: Span| left_open.iter().any(|part| within(*part, at));
                let warnings = failed.warnings.borrow();
                let kept = (warnings.iter()).filter(|w| w.primary_span().is_some_and(in_one));
                (self.attempt.lambda_warnings.borrow_mut()).extend(kept.cloned());
                Err(e)
            }
            _ => {
                failed.undecided.set(true);
                Err(goals::open_goal(left_open[0]))
            }
        }
    }

    /// Whether the run at the body is over, to be made again in full.
    pub(crate) fn failed_part_undecided(&self) -> bool {
        self.decl.failed_part.undecided.get()
    }
}
