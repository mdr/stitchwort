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
//! **An arm known to fail** ([`crate::known_arms`]) isn't checked again where
//! its failure is undone anyway. It then leaves the notes its check would
//! ([`Checks::repeat`]), and the steps of that check count as taken.
//!
//! **For another tactic**: ask [`Checks::allowed`] where it has failed and
//! has more to try, and tell [`Checks::tried`] how that went, and
//! [`Checks::ran_out`] if it was for want of steps. Three do: `byFacts`
//! searches further ([`crate::facts`]), `arithmetic` reads a type of one
//! number as its number (`omega/one_field.rs`, SW-8311), and an `[auto]`
//! argument asks the unnamed `match`es around it for their equations
//! ([`crate::auto::Obligation::wants_equation_of`], SW-8499).
//!
//! **A call that can't be judged** before it is elaborated, as performing or
//! not, is left to the second check too ([`Checks::unjudged`]): the first
//! takes it to perform nothing (docs/proposals/bound-names-perform.md).
//!
//! **A call that was left unrun.** Where any type will do (`const 1 (…)`,
//! `let _ := …`), code checks with such a call as a plain value though it is
//! a computation, which then never runs. A check that passes having met one
//! ([`Checks::left_unrun`]) is made again with that call taken to perform,
//! and stands as it was if that fails: the code may have meant the
//! computation itself.

use std::cell::{Cell, RefCell};

use stitchwort_core::budget::Limits;
use stitchwort_core::globals::KernelMark;
use stitchwort_syntax::{Diagnostic, Kind, Limit, Span};

use crate::Elaborator;
use crate::check::Result;
use crate::known_arms::steps;
use crate::lift::within;
use crate::{goals, progress, retries, undo};

/// The steps the further tries of a short proof may take before they have to
/// be in proportion to it: about a second's.
const FAILING_STEPS: u64 = 8_000_000;

/// Which check this is.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum Check {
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
    /// The tactics whose error from the further try says more than the one
    /// they had without.
    clearer: RefCell<Vec<Span>>,
    /// The steps taken before the second check ([`steps`]), less those of
    /// the first.
    start: Cell<u64>,
    /// The steps of the second check's further tries that failed.
    failing: Cell<u64>,
    /// The tactics tried further in the second check, in order.
    tries: RefCell<Vec<Span>>,
    /// How many further tries, or looks at whether there is more to try, ran
    /// out of steps.
    ran_out: Cell<u64>,
    /// Whether a call was met that the effects pre-pass can't judge. The
    /// first check took it to perform nothing.
    unjudged: Cell<bool>,
    /// The expressions with a call that can't be judged that this check left
    /// as computations never run.
    unrun: RefCell<Vec<Span>>,
    /// The ones the check before left, which this one takes to perform.
    /// `None` once that has failed: `unrun` is then no longer noted.
    performing: RefCell<Option<Vec<Span>>>,
}

/// Where the [`Checks`] were when the check of a `match`'s arm began.
#[derive(Clone, Copy)]
pub(crate) struct ArmBegan {
    tries: usize,
    ran_out: u64,
}

/// What a failed check of an arm in the second check did to the notes:
/// whatever was noted of the tactics it `tried` further went, and it left
/// `noted`. The first check only adds notes, so those of its arms are there
/// still.
pub(crate) struct ArmNotes {
    tried: Vec<Span>,
    noted: Vec<Span>,
}

impl Checks {
    pub(crate) fn is_empty(&self) -> bool {
        self.check.get() == Check::Outside && self.noted.borrow().is_empty()
    }

    fn begin(&self, check: Check) {
        self.check.set(check);
        self.noted.take();
        self.found.set(false);
        self.clearer.take();
        self.failing.set(0);
        self.tries.take();
        self.unjudged.set(false);
        self.unrun.take();
    }

    /// Whether expressions left unrun are noted ([`Checks::left_unrun`]).
    pub(crate) fn notes_unrun(&self) -> bool {
        self.check.get() != Check::Outside && self.performing.borrow().is_some()
    }

    /// Notes that the expression at `at`, whose call can't be judged, is a
    /// computation that this check passes on as a value.
    pub(crate) fn left_unrun(&self, at: Span) {
        self.unrun.borrow_mut().push(at);
    }

    /// How many are noted, for an attempt that may be undone, and back to
    /// that many.
    pub(crate) fn unrun_noted(&self) -> usize {
        self.unrun.borrow().len()
    }

    pub(crate) fn drop_unrun_since(&self, noted: usize) {
        self.unrun.borrow_mut().truncate(noted);
    }

    /// Whether the expression at `at` performs, as the check before found.
    pub(crate) fn performs(&self, at: Span) -> bool {
        (self.performing.borrow().as_ref()).is_some_and(|known| known.contains(&at))
    }

    /// How many expressions are known to perform: it grows from one check to
    /// the next, and is what tells them apart.
    pub(crate) fn performing(&self) -> usize {
        self.performing.borrow().as_ref().map_or(0, Vec::len)
    }

    /// Takes what this check left unrun as performing in the next. Whether
    /// there was any that wasn't taken so already.
    fn run_unrun(&self) -> bool {
        let unrun = self.unrun.take();
        let mut performing = self.performing.borrow_mut();
        let Some(known) = performing.as_mut() else {
            return false;
        };
        let before = known.len();
        for at in unrun {
            if !known.contains(&at) {
                known.push(at);
            }
        }
        known.len() > before
    }

    /// Whether `ask` meets a call that can't be judged. The notes for the
    /// second check stay as they were.
    pub(crate) fn meets_unjudged<T>(&self, ask: impl FnOnce() -> T) -> (T, bool) {
        let before = self.unjudged.replace(false);
        let answer = ask();
        (answer, self.unjudged.replace(before))
    }

    /// Whether a call that can't be judged before it is elaborated may
    /// perform (`effects::unjudged`): not in the first check, which notes
    /// that it met one.
    pub(crate) fn unjudged(&self) -> bool {
        self.unjudged.set(true);
        self.check.get() != Check::First
    }

    /// Whether the first check left something for the second.
    fn left_some(&self) -> bool {
        self.unjudged.get() || !self.noted.borrow().is_empty()
    }

    /// Which check this is.
    pub(crate) fn check(&self) -> Check {
        self.check.get()
    }

    /// Notes that a further try, or a look at whether there is more to try,
    /// ran out of steps.
    pub(crate) fn ran_out(&self) {
        self.ran_out.set(self.ran_out.get() + 1);
    }

    pub(crate) fn arm_began(&self) -> ArmBegan {
        ArmBegan {
            tries: self.tries.borrow().len(),
            ran_out: self.ran_out.get(),
        }
    }

    /// What the check of an arm that began at `began` and has failed did.
    /// `None` if a try in it ran out of steps: it may be allowed more the next
    /// time ([`Checks::allowed`]), or have less left to compute.
    pub(crate) fn arm_notes(&self, began: ArmBegan) -> Option<ArmNotes> {
        if self.ran_out.get() != began.ran_out {
            return None;
        }
        let mut tried = Vec::new();
        for at in self.tries.borrow().get(began.tries..).unwrap_or_default() {
            if !tried.contains(at) {
                tried.push(*at);
            }
        }
        let noted = self.noted.borrow();
        let noted = (noted.iter().copied())
            .filter(|at| tried.contains(at))
            .collect();
        Some(ArmNotes { tried, noted })
    }

    /// Leaves the notes that the arm's check would if it were made again. The
    /// steps of its further tries aren't added to those that failed: they
    /// aren't taken, so what comes after is allowed no less than if they were.
    pub(crate) fn repeat(&self, arm: &ArmNotes) {
        let mut noted = self.noted.borrow_mut();
        noted.retain(|at| !arm.tried.contains(at));
        noted.extend_from_slice(&arm.noted);
        self.tries.borrow_mut().extend_from_slice(&arm.tried);
    }

    /// The most steps, up to `most`, that the tactic at `at`, which failed
    /// and has more to try, may take for it, `total` having been taken in
    /// all ([`steps`]); `None` if it is left to the second check.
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
        self.tries.borrow_mut().push(at);
        let mut noted = self.noted.borrow_mut();
        noted.retain(|&f| f != at);
        if found {
            self.found.set(true);
        } else {
            noted.push(at);
            self.failing.set(self.failing.get().saturating_add(took));
        }
    }

    /// Notes that the further try of the tactic at `at` failed with an error
    /// that says more than the one it had without.
    pub(crate) fn says_more(&self, at: Span) {
        if self.check.get() != Check::Outside {
            self.clearer.borrow_mut().push(at);
        }
    }

    /// Whether `again`, the second check's error, is `first` said better.
    fn clearer(&self, first: &Diagnostic, again: &Diagnostic) -> bool {
        let at = again.primary_span();
        at == first.primary_span() && at.is_some_and(|at| self.clearer.borrow().contains(&at))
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
    /// second check found it. Or unless the second says the same better
    /// ([`Checks::says_more`]).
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
        let work = steps(self);
        let first = self.with_unrun_run(Check::First, None, &before, limits, &mut attempt);
        let left = self.decl.further.left_some();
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
        let spent = steps(self).saturating_sub(work);
        let budget = &self.kernel.machine.budget;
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
        let telling = progress::retrying(self, &e);
        let saved = self.kernel.machine.budget.start_attempt(limits);
        let start = steps(self).saturating_sub(spent);
        let second = self.with_unrun_run(Check::Second, Some(start), &before, limits, &mut attempt);
        // The declaration's time or stack, which end it.
        let ended = self.kernel.machine.budget.restore_attempt(saved);
        drop(telling);
        fired.outcome(&second);
        let further = &self.decl.further;
        let elsewhere =
            further.found.get() && !further.blamed(std::iter::once(&e).chain(&first_branches));
        let clearer = (second.as_ref().err()).is_some_and(|again| further.clearer(&e, again));
        further.begin(Check::Outside);
        // An undecided one is made again in full, both checks.
        if second.is_ok() || ended || elsewhere || clearer || self.failed_part_undecided() {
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

    /// One of the two checks, made again as long as it passes having left a
    /// call unrun ([the module](crate::further)). Each time has at least one
    /// more that runs, so it ends; what it finds with them is what stands,
    /// or, if they can't all run, what it found taking none to perform.
    fn with_unrun_run<T>(
        &mut self,
        check: Check,
        start: Option<u64>,
        before: &Before,
        limits: Limits,
        attempt: &mut impl FnMut(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let mut once = |e: &mut Self| {
            e.decl.further.begin(check);
            if let Some(start) = start {
                e.decl.further.start.set(start);
            }
            attempt(e)
        };
        self.decl.further.performing.replace(Some(Vec::new()));
        let mut found = once(self);
        while found.is_ok() && self.decl.further.run_unrun() {
            self.forget_check(before);
            let saved = self.kernel.machine.budget.start_attempt(limits);
            found = once(self);
            self.kernel.machine.budget.restore_attempt(saved);
            if found.is_err() {
                self.decl.further.performing.take();
                self.forget_check(before);
                let saved = self.kernel.machine.budget.start_attempt(limits);
                found = once(self);
                self.kernel.machine.budget.restore_attempt(saved);
            }
        }
        self.decl.further.performing.take();
        found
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
