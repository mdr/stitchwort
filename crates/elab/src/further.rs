//! What a tactic tries only where the definition doesn't check without
//! (SW-8340).
//!
//! A failure can tell what is around a tactic something: a `rewrite` tries
//! another place, a `match` checks its arms again with its equation, `cases`
//! goes on splitting. A tactic that found a proof there after all, by a new
//! way of looking for one, would change what they make, and so the terms of
//! programs that were accepted; a theorem that says what such a definition is
//! would fail. So the first check goes without: a tactic that fails and has
//! more to try only notes that ([`Checks::allowed`]). If the whole then fails
//! with a note left, it is checked once more, and each tactic that fails
//! tries further ([`Elaborator::checked_further`]). What checks the first
//! time never meets any of it.
//!
//! **When.** Whenever a note is left, wherever the error is: a `rewrite` that
//! tried two places tells the first's, and the tactic may have failed at the
//! second. Nor does a note go once something around the tactic is proved
//! without it: that proof may have settled an unknown another way, which what
//! comes after depends on.
//!
//! Not after an error that no second check could avoid, or that ends the
//! declaration (`undo::fatal`): its steps, its time or the thread's stack ran
//! out, it was cancelled, or the error is certain (a proof written `_` that
//! nothing in the call's own type can settle, whatever is around it). The
//! frames and the size of a term that ran out are the first check's alone.
//!
//! **What stays as it was.** What the first check accepts, on its own: a
//! statement, or a definition, keeps the term it has without, also where a
//! part checked later (the statement's proof, another definition) needs the
//! one a further try would have given, and is refused.
//!
//! **What it costs.** Nothing where the first check passes, or no note is
//! left. Else the second check repeats the first, and costs as much, until a
//! further try succeeds; what follows one is new, and has the steps the first
//! check had. The further tries that fail may take as many steps between them
//! as all else, both checks, and [`FAILING_STEPS`] more. So a failure costs in
//! proportion to what it did before, and what checks can have any number that
//! succeed.
//!
//! **Where.** Every body (`Elaborator::with_local_retries`: definitions,
//! tests, defaults, partial bodies and `decreasing` steps), and apart from
//! those a definition's statement, a type's or an interface's parameters and
//! indices, its constructors and fields, a `decreasing` measure and an
//! expression typed in ([`Elaborator::stated_further`]). Elsewhere (a proof
//! `search --at` tries, a lint's rewriting) a tactic tries further at once:
//! nothing keeps the term.
//!
//! **For another tactic**: ask [`Checks::allowed`] where it has failed and
//! has more to try, and tell [`Checks::tried`] how that went. `byFacts`
//! searches further ([`crate::facts`]).

use std::cell::{Cell, RefCell};

use stitchwort_core::globals::KernelMark;
use stitchwort_syntax::{Diagnostic, Kind, Limit, Span};

use crate::Elaborator;
use crate::check::Result;
use crate::lift::within;
use crate::{goals, progress, retries, undo};

/// The steps the further tries of a short proof may take before they have to
/// be in proportion to it: about a second's.
const FAILING_STEPS: u64 = 8_000_000;

/// Which check this is.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Check {
    /// Neither: nothing checks it again, so a tactic tries further at once.
    #[default]
    Outside,
    First,
    Second,
}

/// `state::Decl::further`.
#[derive(Default)]
pub(crate) struct Checks {
    check: Cell<Check>,
    /// The tactics that failed: in the first check, with more to try; in the
    /// second, for all that.
    noted: RefCell<Vec<Span>>,
    /// Whether a further try of the second check succeeded.
    found: Cell<bool>,
    /// The steps taken before the second check (`Budget::total_work`), less
    /// those of the first.
    start: Cell<u64>,
    /// The steps of the second check's further tries that failed.
    failing: Cell<u64>,
}

impl Checks {
    pub(crate) fn is_empty(&self) -> bool {
        self.check.get() == Check::Outside && self.noted.borrow().is_empty()
    }

    fn begin(&self, check: Check) {
        self.check.set(check);
        self.noted.take();
        self.found.set(false);
        self.failing.set(0);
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
                let others = (total.saturating_sub(self.start.get())).saturating_sub(failing);
                let left = others.saturating_add(FAILING_STEPS).saturating_sub(failing);
                Some(left.min(most))
            }
        }
    }

    /// Notes how the further try of the tactic at `at` ended, after `took`
    /// steps.
    pub(crate) fn tried(&self, at: Span, found: bool, took: u64) {
        if self.check.get() == Check::Outside {
            return;
        }
        let mut noted = self.noted.borrow_mut();
        noted.retain(|&f| f != at);
        if found {
            self.found.set(true);
        } else {
            noted.push(at);
            self.failing.set(self.failing.get().saturating_add(took));
        }
    }

    /// Whether one of `errors` is at a tactic that is noted, or at a `cases`
    /// or another expression with one in it.
    fn blamed<'d>(&self, errors: impl IntoIterator<Item = &'d Diagnostic>) -> bool {
        let noted = self.noted.borrow();
        errors
            .into_iter()
            .filter_map(Diagnostic::primary_span)
            .any(|at| noted.iter().any(|&f| within(at, f) || within(f, at)))
    }
}

/// What there was before a check, to go back to before another.
struct Before {
    warnings: usize,
    lambda_warnings: usize,
    branch_errors: usize,
    lint_facts: usize,
    step_lines: usize,
    facts: usize,
    walks: (usize, usize),
    rewrites: Option<usize>,
    failed_mentioned: bool,
    stuck_on_goal: Vec<stitchwort_core::DefId>,
}

impl Elaborator {
    /// Runs `attempt`, the elaboration of a body or a statement with every
    /// other retry it has; if it fails and a tactic in it had more to try,
    /// once more, with each that fails trying further ([the
    /// module](crate::further)). Outermost, and only then: what checks some
    /// way without is the same term as if there were nothing further.
    ///
    /// If the second check fails too, the first's errors are reported, unless
    /// a further try succeeded and each tactic they are at has its proof now:
    /// then what is wrong is elsewhere, be it that the steps ran out, and the
    /// second check found it.
    ///
    /// The second check has the steps that were left at the start of the
    /// first, so what checks in one checks in two. It leaves no part of a
    /// tuple open (`failed_part.rs`): one that then checked would be a third
    /// check, in every check of the program.
    pub(crate) fn checked_further<T>(
        &mut self,
        mut attempt: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        if self.decl.further.check.get() != Check::Outside {
            return attempt(self);
        }
        let budget = &self.kernel.machine.budget;
        let mut limits = budget.limits();
        // None are counted outside an operation.
        if budget.work_left() > 0 {
            limits.work = budget.work_left();
        }
        let before = Before {
            warnings: self.unit.warnings.len(),
            lambda_warnings: self.attempt.lambda_warnings.borrow().len(),
            branch_errors: self.attempt.branch_errors.borrow().len(),
            lint_facts: self.pending_lint_facts(),
            step_lines: self.decl.step_lines.borrow().len(),
            facts: self.session.facts.borrow().len(),
            walks: self.session.walks.borrow().len(),
            rewrites: (self.session.expansions.borrow().as_ref()).map(Vec::len),
            failed_mentioned: self.decl.failed_mentioned.get(),
            stuck_on_goal: self.decl.stuck_on_goal.borrow().clone(),
        };
        let work = self.kernel.machine.budget.total_work();
        self.decl.further.begin(Check::First);
        let first = attempt(self);
        let left = !self.decl.further.noted.borrow().is_empty();
        self.decl.further.begin(Check::Outside);
        let e = match first {
            Err(e)
                if left
                    && e.code != goals::UNFINISHED
                    && !self.failed_part_undecided()
                    && (!undo::fatal(&e) || self.first_checks_limit(&e)) =>
            {
                e
            }
            first => return first,
        };
        let budget = &self.kernel.machine.budget;
        let spent = budget.total_work() - work;
        let ran_out = (
            budget.take_ran_out_in(),
            budget.take_too_large(),
            budget.take_deepest(),
        );
        let first_branches =
            (self.attempt.branch_errors.borrow_mut()).split_off(before.branch_errors);
        let first_warnings = self.unit.warnings.split_off(before.warnings);
        let first_lambda =
            (self.attempt.lambda_warnings.borrow_mut()).split_off(before.lambda_warnings);
        let first_mentioned = self.decl.failed_mentioned.get();
        let first_stuck = self.stuck_goals(&self.decl.stuck_on_goal.borrow());
        self.forget_check(&before);
        let fired = retries::fire(retries::Site::CheckedFurther, None, &e);
        let telling = progress::retrying(&e);
        let saved = self.kernel.machine.budget.start_attempt(limits);
        self.decl.further.begin(Check::Second);
        let total = self.kernel.machine.budget.total_work();
        self.decl.further.start.set(total.saturating_sub(spent));
        let second = attempt(self);
        // The declaration's time or stack, which end it.
        let ended = self.kernel.machine.budget.restore_attempt(saved);
        drop(telling);
        fired.outcome(&second);
        let further = &self.decl.further;
        let elsewhere =
            further.found.get() && !further.blamed(std::iter::once(&e).chain(&first_branches));
        further.begin(Check::Outside);
        // An undecided one is made again in full, both checks.
        if second.is_ok() || ended || elsewhere || self.failed_part_undecided() {
            return second;
        }
        self.unit.warnings.truncate(before.warnings);
        self.unit.warnings.extend(first_warnings);
        {
            let mut lambda = self.attempt.lambda_warnings.borrow_mut();
            lambda.truncate(before.lambda_warnings);
            lambda.extend(first_lambda);
            let mut branches = self.attempt.branch_errors.borrow_mut();
            branches.truncate(before.branch_errors);
            branches.extend(first_branches);
        }
        self.decl.failed_mentioned.set(first_mentioned);
        self.restore_stuck_goals(&first_stuck);
        let budget = &self.kernel.machine.budget;
        if e.kind == Kind::Resource(Limit::Depth) {
            budget.too_much_pending();
        }
        budget.set_ran_out_in(ran_out.0);
        budget.set_too_large(ran_out.1);
        budget.set_deepest(ran_out.2);
        Err(e)
    }

    /// Whether the first check's error `e` is a limit that is that check's
    /// alone, and the declaration goes on: a term too large, or too many
    /// frames pending.
    fn first_checks_limit(&self, e: &Diagnostic) -> bool {
        let budget = &self.kernel.machine.budget;
        match e.kind {
            Kind::Resource(Limit::Size) => budget.exhausted().is_none(),
            Kind::Resource(Limit::Depth) => budget.go_on_after_frames(),
            _ => false,
        }
    }

    /// [`Self::checked_further`] for what isn't a body with its retries
    /// (`Self::with_local_retries`): what the first check declared is
    /// forgotten before the second.
    pub(crate) fn stated_further<T>(
        &mut self,
        mut attempt: impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let start: KernelMark = self.kernel.mark();
        let mut again = false;
        self.checked_further(|e| {
            if std::mem::replace(&mut again, true) {
                e.keep_nothing_since(start.clone());
                e.forget_failed_run();
                e.decl.preadmitted.borrow_mut().kept = None;
            }
            attempt(e)
        })
    }

    /// Drops what an attempt left behind, before another.
    fn forget_check(&mut self, before: &Before) {
        // Pending since `attempt`'s first `clear_metas`, so all its own.
        self.drop_goals_since(0);
        self.drop_local_types_since(0);
        self.drop_steps_since(0);
        self.drop_probe_pending();
        self.drop_lint_facts_since(before.lint_facts);
        self.decl
            .step_lines
            .borrow_mut()
            .truncate(before.step_lines);
        // What `check --expand-…` writes the calls as.
        self.session.facts.borrow_mut().truncate(before.facts);
        self.session.walks.borrow_mut().truncate(before.walks);
        if let (Some(rewrites), Some(len)) = (
            self.session.expansions.borrow_mut().as_mut(),
            before.rewrites,
        ) {
            rewrites.truncate(len);
        }
        self.unit.warnings.truncate(before.warnings);
        (self.attempt.lambda_warnings.borrow_mut()).truncate(before.lambda_warnings);
        (self.attempt.branch_errors.borrow_mut()).truncate(before.branch_errors);
        self.decl.failed_mentioned.set(before.failed_mentioned);
        self.decl
            .stuck_on_goal
            .borrow_mut()
            .clone_from(&before.stuck_on_goal);
        // What a `match` learnt of its arms, which may pass now.
        self.decl.wanted_equation.take();
        self.decl.auto_equation.take();
        self.decl.equation_wanted.take();
    }
}
