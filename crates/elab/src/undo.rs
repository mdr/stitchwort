//! Undoing a failed attempt (docs/proposals/syntax-conveniences.md §7.3).
//!
//! The unifier isn't atomic: a comparison that fails part-way keeps the
//! solutions it made before failing. So anything that tries one way and,
//! if it doesn't work, another, runs the first inside a transaction.
//!
//! The elaborator's inference state, all of it reachable from a [`Ctx`].
//! Most of it is in [`crate::state::Attempt`], metavariables included,
//! whose `mark` and `restore` name every field; the rest is listed in
//! [`Snapshot`]:
//! - the metavariables (the attempt's `MetaStore`): their solutions are
//!   undone from its trail, and those created since are dropped;
//! - lifted helpers not yet resolved (`lift.rs`), whether a call of one
//!   admitted early has waited for a row (`Preadmitted::deferred`), and the
//!   local definitions' keys met so far (`local.rs`);
//! - pending auto obligations and defaulted-literal records;
//! - the queued checks and the resumption log of their states
//!   (`queue.rs`): an attempt undone takes back both the checks it queued
//!   and the resumptions it made, with the terms they filled in;
//! - with code navigation on, the local variables' types noted for printing
//!   (`nav.rs`), which may mention the metavariables dropped, and the
//!   references noted;
//! - the open goals noted (`goals.rs`), the `_`s noted as proofs, and a
//!   probe's steps and pending context, for the same reason;
//! - the facts noted for lints (`lint::LintFacts`), which are about the
//!   elaboration that is kept;
//! - the local context and the current span;
//! - the unifier's note of solutions made by comparing arguments
//!   (`Attempt::lossy`), cut with the trail. Its other state is set around
//!   a single comparison by guards, which an attempt is wholly inside or
//!   outside of, except `Attempt::rigid_divergence`, which an undone
//!   attempt keeps on purpose (see the field).
//!
//! Warnings mostly aren't part of it: declaration-level code adds most of
//! them (it needs `&mut Elaborator`, which a `Ctx` doesn't have), and those
//! found while checking (`W-LAMBDA-SHADOW` and the like) stay true of the
//! code whatever the attempt. The exceptions say something about the attempt
//! itself, such as `W-NO-EFFECT`, judged from the types it knew, and
//! `W-MATCH-NOT-FOUND`, from its goal: one found in an attempt undone is
//! dropped, and found again if the code is checked again. Where the error of
//! the attempt is the one reported, so is the latter, which explains it
//! ([`Snapshot::restore_saying`]). Nor are resource
//! budgets: running out of resources is an error that stops elaboration,
//! passed on without undoing anything, and what was used isn't refunded.
//!
//! A rule for every caller (docs/proposals/postponement.md §5.7, T1): an
//! attempt site has a fixed, finite list of alternatives, and repeats one
//! only in a loop that runs again on progress (an obligation solved, a
//! comparison settled). Elaboration ends because the attempts form a
//! finite tree; the step budget is a resource limit on top of that, not
//! what makes it end. A site that retries without a bound needs its own
//! argument that it ends.

use std::rc::Rc;

use stitchwort_core::Value;
use stitchwort_syntax::{Diagnostic, Kind, Limit, Span};

use crate::Ctx;
use crate::auto::Marks;
use crate::check::{Mark, Result};
use crate::state::AttemptMark;
use crate::unify::ByUnknown;

/// The inference state at some point, to return to with [`Snapshot::restore`]:
/// the [`Attempt`](crate::state::Attempt)'s mark, and what is still outside
/// it (the local types and goals noted for presentation, the local context
/// and span).
pub(crate) struct Snapshot {
    mark: Mark,
    span: Span,
    attempt: AttemptMark,
    local_types: usize,
    refs: usize,
    goals: usize,
    steps: usize,
    lint_facts: usize,
    step_lines: usize,
    /// How many builds the attempt had made ([`crate::build::Builds::made`]).
    made: usize,
    deferred: bool,
    probe_pending: Option<Box<crate::goals::ProbePending>>,
}

impl Snapshot {
    pub(crate) fn take(cx: &Ctx) -> Snapshot {
        Snapshot {
            mark: cx.mark(),
            span: cx.span,
            attempt: cx.e.attempt.mark(),
            local_types: cx.e.pending_local_types(),
            refs: cx.e.pending_refs(),
            goals: cx.e.pending_goals(),
            steps: cx.e.pending_steps(),
            lint_facts: cx.e.pending_lint_facts(),
            step_lines: cx.e.decl.step_lines.borrow().len(),
            made: cx.e.decl.builds.borrow().made.len(),
            deferred: cx.e.decl.preadmitted.borrow().deferred.get(),
            probe_pending: cx.e.probe_pending(),
        }
    }

    /// [`Snapshot::take`] on the heap, for a frame that nested expressions
    /// stand on.
    #[inline(never)]
    pub(crate) fn boxed(cx: &Ctx) -> Box<Snapshot> {
        Box::new(Snapshot::take(cx))
    }

    /// How many metavariables there were: those numbered below were made
    /// before the snapshot.
    pub(crate) fn metas(&self) -> usize {
        self.attempt.metas()
    }

    /// How many number literals had been made `Nat` at once
    /// (`numbers::Defaulted`).
    pub(crate) fn defaulted(&self) -> usize {
        self.attempt.defaulted()
    }

    /// Whether local definitions or `match`es have been drafted for lifting
    /// (`lift.rs`) since the snapshot was taken.
    pub(crate) fn drafted_since(&self, cx: &Ctx) -> bool {
        cx.e.attempt.drafted() > self.attempt.drafts()
    }

    /// The metavariables solved (or re-solved) since the snapshot was taken.
    pub(crate) fn solved_since(&self, cx: &Ctx) -> Vec<usize> {
        cx.e.attempt.store.meta_trail.borrow()[self.attempt.trail()..]
            .iter()
            .map(|(m, _)| *m)
            .collect()
    }

    /// Whether what failed since the snapshot was taken left nothing that is
    /// read after a failure but its error and warnings: no helper drafted, no
    /// error of another arm, no open goal or step of a probe, no expression
    /// built that a note tells of. What it left for the editor is
    /// [`Self::left_for_editor`].
    pub(crate) fn left_only_warnings(&self, cx: &Ctx) -> bool {
        self.left_only_warnings_and_builds(cx) && self.made == cx.e.decl.builds.borrow().made.len()
    }

    /// The same, for a caller that leaves again what was built.
    pub(crate) fn left_only_warnings_and_builds(&self, cx: &Ctx) -> bool {
        !self.drafted_since(cx) && !self.opened_since(cx) && self.left_no_others(cx)
    }

    /// Whether open goals have been noted since the snapshot was taken.
    pub(crate) fn opened_since(&self, cx: &Ctx) -> bool {
        self.goals != cx.e.pending_goals()
            || self.attempt.known_open() != cx.e.attempt.known_open.get()
    }

    /// Whether what failed since left no error of another arm, and no step of a
    /// probe.
    pub(crate) fn left_no_others(&self, cx: &Ctx) -> bool {
        self.attempt.branch_errors() == cx.e.attempt.branch_errors.borrow().len()
            && self.steps == cx.e.pending_steps()
    }

    /// What has been noted for the editor since the snapshot was taken, with
    /// code navigation on.
    pub(crate) fn left_for_editor(&self, cx: &Ctx) -> Option<Rc<crate::nav::LeftForEditor>> {
        (cx.e.left_for_editor(self.refs, self.local_types)).map(Rc::new)
    }

    /// Whether nothing was warned of since the snapshot was taken.
    pub(crate) fn warned_nothing(&self, cx: &Ctx) -> bool {
        self.attempt.warnings() == cx.e.attempt.lambda_warnings.borrow().len()
    }

    /// Undoes everything done since the snapshot was taken.
    pub(crate) fn restore(self, cx: &mut Ctx) {
        crate::effects::keep_moved_open(cx.e, self.attempt.metas());
        cx.e.restore_attempt(self.attempt);
        cx.e.drop_local_types_since(self.local_types);
        cx.e.drop_refs_since(self.refs);
        cx.e.drop_goals_since(self.goals);
        cx.e.drop_steps_since(self.steps);
        cx.e.drop_lint_facts_since(self.lint_facts);
        cx.e.decl.step_lines.borrow_mut().truncate(self.step_lines);
        cx.e.decl.builds.borrow_mut().made.truncate(self.made);
        cx.e.decl.preadmitted.borrow().deferred.set(self.deferred);
        cx.e.restore_probe_pending(self.probe_pending);
        cx.reset(self.mark);
        cx.span = self.span;
    }

    /// [`Self::restore`], for a caller that may report the error of the
    /// attempt undone: with what the attempt said that explains it, to say
    /// again if so.
    pub(crate) fn restore_saying(self, cx: &mut Ctx) -> Said {
        let said = Said {
            warnings: cx.e.not_found_since(self.attempt.warnings()),
            others: Vec::new(),
            beside: self.others(cx),
        };
        self.restore(cx);
        said
    }

    /// [`Self::restore`], and `e`, the error of the attempt undone, with the
    /// errors of other arms the attempt found (`Detail::beside`).
    pub(crate) fn restore_with(self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        let e = e.with_beside(self.others(cx));
        self.restore(cx);
        e
    }

    /// The errors of other arms noted since.
    pub(crate) fn others(&self, cx: &Ctx) -> Vec<Diagnostic> {
        let errors = cx.e.attempt.branch_errors.borrow();
        (errors.get(self.attempt.branch_errors()..))
            .unwrap_or_default()
            .to_vec()
    }

    /// [`Self::restore_saying`], where no other way is tried if the error is
    /// reported: with those errors of other arms that are to be `kept`, as a
    /// later try would find them too.
    pub(crate) fn restore_saying_all(
        self,
        cx: &mut Ctx,
        kept: impl Fn(&Diagnostic) -> bool,
    ) -> Said {
        let reported = self.attempt.branch_errors();
        let others = (cx.e.attempt.branch_errors.borrow().iter())
            .skip(reported)
            .filter(|other| kept(other))
            .cloned()
            .collect();
        Said {
            others,
            beside: Vec::new(),
            ..self.restore_saying(cx)
        }
    }
}

/// What a failure leaves for the code around it, outside a [`Snapshot`]: which
/// other ways to check the body are worth a try, and what its error says of
/// this one. A search made only to word an error takes it all back, or its
/// note would change how the rest is checked, or what else the error says.
/// So does what elaborates code again for a hint, where the program checks.
/// Every field of `Decl` is gone through in
/// docs/reviews/SW-8881-what-a-search-leaves.md.
/// Not a `match` or a `cases` that the search noted for another way of
/// checking (`Decl::laws_kept`, `Decl::unfound`, `Decl::cases_followed`): one
/// of the program's at the same place is then checked that way too, and might
/// be accepted for it (SW-8893).
/// Nor which failed definitions and open goals were printed
/// (`Decl::failed_mentioned`, `Decl::stuck_on_goal`): the search may have
/// printed what the error goes on to say.
pub(crate) struct LeftForRetries {
    settled: usize,
    let_rows: usize,
    given_props: usize,
    holes_retry_skipped: bool,
    variable_plans: usize,
    proposition_waited: bool,
    proposition_differs: bool,
    equation_wanted: Vec<Span>,
    outer_rows: crate::effects::OuterRows,
    moved_open: Option<Vec<crate::effects::RowSeed>>,
    lambda_waits: crate::state::LambdaWaits,
    proof_waits: crate::state::LambdaWaits,
    holes_rescued: u64,
    rewrites: crate::rewrite::SecondTries,
    hole_log: Option<usize>,
    unfold_kept: u64,
    unfold_kept_late: u64,
    row_joins: crate::row_joins::Joins,
}

impl LeftForRetries {
    pub(crate) fn note(cx: &Ctx) -> LeftForRetries {
        let decl = &cx.e.decl;
        LeftForRetries {
            settled: decl.settled.borrow().len(),
            let_rows: decl.let_rows.borrow().len(),
            given_props: decl.given_props.borrow().len(),
            holes_retry_skipped: decl.holes_retry_skipped.get(),
            variable_plans: decl.variable_plans.get(),
            proposition_waited: decl.proposition_waited.get(),
            proposition_differs: decl.proposition_differs.get(),
            equation_wanted: decl.equation_wanted.borrow().clone(),
            outer_rows: decl.outer_rows.get(),
            moved_open: decl.moved_open.borrow().clone(),
            lambda_waits: decl.lambda_waits.get(),
            proof_waits: decl.proof_waits.get(),
            holes_rescued: decl.holes_rescued.get(),
            rewrites: decl.rewrite_places.borrow().second_tries(),
            hole_log: decl.hole_log.borrow().as_ref().map(Vec::len),
            unfold_kept: crate::unfold_path::kept(),
            unfold_kept_late: crate::unfold_path::kept_late(),
            row_joins: decl.row_joins.borrow().clone(),
        }
    }

    /// Takes back what was left since. After [`Snapshot::restore`], which
    /// keeps the rows it undoes for a retry (`effects::keep_moved_open`).
    pub(crate) fn put_back(self, cx: &Ctx) {
        let decl = &cx.e.decl;
        decl.settled.borrow_mut().truncate(self.settled);
        decl.let_rows.borrow_mut().truncate(self.let_rows);
        decl.given_props.borrow_mut().truncate(self.given_props);
        decl.holes_retry_skipped.set(self.holes_retry_skipped);
        decl.variable_plans.set(self.variable_plans);
        decl.proposition_waited.set(self.proposition_waited);
        decl.proposition_differs.set(self.proposition_differs);
        decl.equation_wanted.replace(self.equation_wanted);
        decl.outer_rows.set(self.outer_rows);
        decl.moved_open.replace(self.moved_open);
        decl.lambda_waits.set(self.lambda_waits);
        decl.proof_waits.set(self.proof_waits);
        decl.holes_rescued.set(self.holes_rescued);
        (decl.rewrite_places.borrow_mut()).put_back_second_tries(self.rewrites);
        if let (Some(log), Some(before)) = (decl.hole_log.borrow_mut().as_mut(), self.hole_log) {
            log.truncate(before);
        }
        crate::unfold_path::put_back_kept(self.unfold_kept);
        crate::unfold_path::put_back_kept_late(self.unfold_kept_late);
        decl.row_joins.replace(self.row_joins);
    }
}

/// What an attempt undone said.
#[must_use]
pub(crate) struct Said {
    /// The warnings that its error may be due to
    /// ([`Snapshot::restore_saying`]).
    warnings: Vec<Diagnostic>,
    /// The errors beside the one it failed with
    /// ([`Snapshot::restore_saying_all`]).
    others: Vec<Diagnostic>,
    /// All of those, for its error to take with it ([`Self::with`]).
    beside: Vec<Diagnostic>,
}

impl Said {
    /// `e`, the attempt's error, with the errors of other arms the attempt
    /// found ([`Detail::beside`]).
    ///
    /// [`Detail::beside`]: stitchwort_syntax::Detail::beside
    pub(crate) fn with(&mut self, e: Diagnostic) -> Diagnostic {
        e.with_beside(std::mem::take(&mut self.beside))
    }

    /// [`Self::again`] for an attempt whose error, `e`, is reported with no
    /// other way tried: with the errors of other arms it found.
    pub(crate) fn again_with(mut self, cx: &Ctx, e: Diagnostic) -> Diagnostic {
        let e = self.with(e);
        self.again(cx);
        e
    }

    /// [`Self::again_with`], where another way failed too, with `second`:
    /// only the errors of arms that are wrong both ways ([`wrong_too`]).
    pub(crate) fn again_after(self, cx: &Ctx, e: Diagnostic, second: &Diagnostic) -> Diagnostic {
        wrong_too(self.again_with(cx, e), second)
    }

    /// Notes them again, beside the attempt's error, which is reported. One
    /// that is noted already, of a later try, isn't noted twice.
    pub(crate) fn again(self, cx: &Ctx) {
        (cx.e.attempt.branch_errors.borrow_mut()).extend(self.others);
        let mut noted = cx.e.attempt.lambda_warnings.borrow_mut();
        for warning in self.warnings {
            if !noted.iter().any(|w| same(w, &warning)) {
                noted.push(warning);
            }
        }
    }

    /// Puts them in place of those that a later try noted for the same
    /// `match`es, where this attempt had the goal as the program has it.
    pub(crate) fn in_place(self, cx: &Ctx) {
        let mut noted = cx.e.attempt.lambda_warnings.borrow_mut();
        for warning in self.warnings {
            if let Some(later) = noted.iter_mut().find(|w| same(w, &warning)) {
                *later = warning;
            }
        }
    }
}

/// `first`, the error one way failed with, with those errors beside it that
/// are at a place where another way, which failed with `second`, found one too.
/// An arm that the other way got past isn't wrong by itself. Where the first
/// refused a computation and the other ran it, and found what is wrong in the
/// code around it (the arms of a `match` on it), that is told instead.
pub(crate) fn wrong_too(first: Diagnostic, second: &Diagnostic) -> Diagnostic {
    let found = std::iter::once(second).chain(second.beside());
    keep_found_too(past_beside(first, found.clone()), found)
}

/// `first`, with those errors beside it that are [`found_too`], each told if
/// it is [`told_too`].
///
/// An error not to be told itself has beside it those that one way found
/// further on, which are told instead ([`crate::further::WayTried`]). Another
/// way that stopped before those says nothing of them, so they stay told where
/// nothing else would be: the first error was known to be that way's alone.
fn keep_found_too<'d>(
    first: Diagnostic,
    found: impl Iterator<Item = &'d Diagnostic> + Clone,
) -> Diagnostic {
    let instead =
        first.is_untold() && !told_beside(&first).any(|other| told_too(other, found.clone()));
    first.keep_beside_for(
        |other| found_too(other, found.clone()),
        |other| {
            told_too(other, found.clone()) || instead && other.is_unnoted() && !other.is_untold()
        },
    )
}

/// `first`, with [`found_past`] told in place of each error beside it that has
/// any.
pub(crate) fn past_beside<'d>(
    first: Diagnostic,
    second: impl Iterator<Item = &'d Diagnostic> + Clone,
) -> Diagnostic {
    let inside = std::cell::RefCell::new(Vec::<Diagnostic>::new());
    let past = |other: &Diagnostic| {
        let here = match other.is_untold() {
            true => Vec::new(),
            false => found_past(other, second.clone()),
        };
        let ran = !here.is_empty();
        inside.borrow_mut().extend(here);
        ran
    };
    let first = first.keep_beside_for(|_| true, |other| !past(other));
    let mut inside = inside.into_inner();
    inside.retain(|e| !told_beside(&first).any(|told| same_place(told, e)));
    first.with_told(inside)
}

fn told_beside(e: &Diagnostic) -> impl Iterator<Item = &Diagnostic> {
    e.beside().iter().filter(|e| !e.is_untold())
}

/// The errors of `second` in the code that `e` is at, if `e` refused a
/// computation there and the way that found `second` ran it. None if that way
/// refused it too, or an ability it has, or found an error that may come only
/// of the type another arm gave.
pub(crate) fn found_past<'d>(
    e: &Diagnostic,
    second: impl Iterator<Item = &'d Diagnostic>,
) -> Vec<Diagnostic> {
    if !e.told_if_run() {
        return Vec::new();
    }
    let here: Vec<&Diagnostic> = second
        .filter(|other| !other.is_untold() && same_place(other, e))
        .collect();
    let ran = here.iter().all(|other| {
        !performs(other) && !other.has_type_from_arm() && other.primary_span() != e.primary_span()
    });
    match ran {
        true => (here.into_iter())
            .map(|other| other.clone().keep_beside(|_| false))
            .collect(),
        false => Vec::new(),
    }
}

/// Whether `e` is that something performs, or is a computation.
fn performs(e: &Diagnostic) -> bool {
    e.told_if_run() || e.kind == Kind::Ability
}

/// [`wrong_too`], where what the second way did isn't undone: it noted errors
/// too, after the first `noted` of them. Of those, one told beside `first`
/// already isn't told twice, and one that may come only of the type another
/// arm gave isn't told, as `first` knew more.
#[cold]
pub(crate) fn wrong_too_noted(
    cx: &Ctx,
    first: Diagnostic,
    second: &Diagnostic,
    noted: usize,
) -> Diagnostic {
    let mut errors = cx.e.attempt.branch_errors.borrow_mut();
    let later = errors.get_mut(noted..).unwrap_or_default();
    let found = std::iter::once(second).chain(&*later);
    let found = found.flat_map(|e| std::iter::once(e).chain(e.beside()));
    let first = keep_found_too(first, found);
    for e in later {
        let mut beside = first.beside().iter().filter(|other| same_place(other, e));
        let noted = beside.clone().any(|other| !other.is_unnoted());
        let told = beside.any(|other| !other.is_untold());
        let from_arm = e.has_type_from_arm();
        e.keep_for(!from_arm && !noted, !from_arm && !told);
    }
    first
}

/// `plain`, the error that code failed with as written, where it was then
/// `run` in the row around it and failed too: with those errors told that the
/// run found, in the plain way's words where that found the same one. A
/// branch that only the plain way refused performs what the row allows. Where
/// it refused a computation, or an ability, and the run found another mistake
/// there, the run's is told.
///
/// `plain` itself stays the error that is given back, whether it is told or
/// not, and all beside it stay noted, since what is tried next goes by them.
#[cold]
pub(crate) fn told_by_run(plain: Diagnostic, mut run: Diagnostic) -> Diagnostic {
    let mut found = run.take_beside();
    found.push(run);
    let same = |e: &Diagnostic| {
        let run = found.iter().filter(|run| performs(run) || !performs(e));
        told_too(e, run)
    };
    let found_here = same(&plain);
    // As in [`keep_found_too`], where the run found nothing but `plain`.
    let instead = plain.is_untold()
        && !told_beside(&plain).any(same)
        && !found
            .iter()
            .any(|e| !e.is_untold() && !same_place(&plain, e));
    let mut told = (plain.clone()).keep_beside_for(
        |_| true,
        |e| same(e) || instead && e.is_unnoted() && !e.is_untold(),
    );
    found.retain(|e| {
        let said = found_here && same_place(&plain, e);
        !said && !e.is_untold() && !told_beside(&told).any(|t| same_place(t, e))
    });
    told = told.with_told(found);
    if found_here {
        return told;
    }
    if told_beside(&told).next().is_none() {
        return plain;
    }
    told.mark_untold();
    told
}

/// Whether `e` is at a place where another way found one of the errors
/// `second`. Where all that is wrong may be that a computation wasn't run, not
/// one that may come only of the type another arm gave.
///
/// Which error is handed on, and so what is tried next, is decided by this:
/// only by what is noted, and not by what is there or left out for the telling
/// ([`told_too`]).
pub(crate) fn found_too<'d>(
    e: &Diagnostic,
    mut second: impl Iterator<Item = &'d Diagnostic>,
) -> bool {
    second.any(|other| {
        !other.is_unnoted()
            && same_place(other, e)
            && !(e.awaits_run() && other.has_type_from_arm())
    })
}

/// [`found_too`] for whether `e` is told: by the errors of `second` that are.
pub(crate) fn told_too<'d>(
    e: &Diagnostic,
    mut second: impl Iterator<Item = &'d Diagnostic>,
) -> bool {
    second.any(|other| {
        !other.is_untold()
            && same_place(other, e)
            && !(e.told_if_run() && other.has_type_from_arm())
    })
}

/// Whether one of two errors is at a part of what the other is at.
pub(crate) fn same_place(a: &Diagnostic, b: &Diagnostic) -> bool {
    let (Some(a), Some(b)) = (a.primary_span(), b.primary_span()) else {
        return false;
    };
    crate::lift::within(a, b) || crate::lift::within(b, a)
}

/// Whether two warnings are the same one about the same code.
fn same(a: &Diagnostic, b: &Diagnostic) -> bool {
    a.code == b.code && a.primary_span() == b.primary_span()
}

impl crate::Elaborator {
    /// Undoes the attempt state to `mark`, through every path that restores
    /// it. Calls noted as settled after the mark may mention the
    /// metavariables dropped here, which printing would read: they are
    /// marked undone first.
    pub(crate) fn restore_attempt(&self, mark: AttemptMark) {
        self.forget_not_found_since(mark.warnings());
        let before = mark.metas();
        for entry in self.decl.settled.borrow_mut().iter_mut() {
            entry.undone |= entry.metas > before;
        }
        self.attempt.restore(mark);
        self.caches.failed_receiver.take();
    }
}

/// Whether `e` means elaboration must stop, rather than that this way
/// didn't work. Core's ill-typed error is one: it says nothing about the
/// way tried, so taking it as "no" could pick another way on a false
/// premise. So is a certain error ([`Diagnostic::is_certain`]), which no
/// other way avoids, such as a name that means nothing here. So is a bug in `arithmetic` or `algebra`
/// ([`Kind::WrongProof`]): `auto`, `cases` and `rewrite` must report it, not take it as "not
/// proved" and hide it from users and the elaboration fuzzer (SW-1936).
/// So is an item's clash that the literal around it acts on (`row_joins`), and
/// the end of a check made for a message (`said_where`).
pub(crate) fn fatal(e: &Diagnostic) -> bool {
    matches!(
        e.kind,
        Kind::Resource(_) | Kind::ItemsJoin | Kind::WrongProof | Kind::Looked
    ) || e.is_ill_typed()
        || e.is_certain()
}

/// Whether `e`, the error of one arm, stops the check of the others: as
/// [`fatal`], but not a certain error, which says nothing about them.
pub(crate) fn stops_arms(e: &Diagnostic) -> bool {
    fatal(e) && !e.is_certain()
}

/// The first of the errors of the arms that `failed`, to fail with, and the
/// others: a certain one, if there is one, so that the `match` isn't tried
/// another way. (They are reported in source order whatever this one is.)
pub(crate) fn first_failed(mut failed: Vec<Diagnostic>) -> Option<(Diagnostic, Vec<Diagnostic>)> {
    if failed.is_empty() {
        return None;
    }
    let first = failed.iter().position(Diagnostic::is_certain).unwrap_or(0);
    Some((failed.remove(first), failed))
}

/// Whether `e` is running out of resources in a way the declaration can go
/// on from: a value too large to read back, with the operation itself not
/// out of steps, stack or time (those are sticky, [`Budget::exhausted`]).
///
/// [`Budget::exhausted`]: stitchwort_core::budget::Budget::exhausted
///
/// A caller that goes on from it calls [`recovered`].
pub(crate) fn recoverable(cx: &Ctx, e: &Diagnostic) -> bool {
    // A nesting error is also not marked exhausted, but is not a value too
    // large to show.
    e.kind == Kind::Resource(Limit::Size) && cx.g().machine.budget.exhausted().is_none()
}

/// After going on from a [`recoverable`] error: the definition it noted as
/// too large is forgotten, so a later report doesn't name it.
pub(crate) fn recovered(cx: &Ctx) {
    cx.g().machine.budget.take_too_large();
}

/// Runs `look`, a search that only words a message, and undoes all it did to the
/// attempt. So it does with a clash between two types that `look` noted in place
/// of the program's own, which [`Snapshot::restore`] leaves there: by that, a
/// body that failed is checked again with wider types (`row_joins`).
/// [`for_a_hint`] puts back more, and gives the search steps of its own.
pub(crate) fn only_to_say<'e, T>(cx: &mut Ctx<'e>, look: impl FnOnce(&mut Ctx<'e>) -> T) -> T {
    let snapshot = Snapshot::take(cx);
    let joins = cx.e.decl.row_joins.borrow().clone();
    let budget = &cx.e.kernel.machine.budget;
    let found = budget.guess(|| look(cx));
    snapshot.restore(cx);
    cx.e.decl.row_joins.replace(joins);
    found
}

/// The most evaluation steps [`for_a_hint`] may take: about a second.
const HINT_STEPS: u64 = 10_000_000;

/// The most all the calls of [`for_a_hint`] that one declaration makes may take,
/// as a multiple of [`HINT_STEPS`]: no limit around them counts their steps, and
/// code that is checked several ways looks for its hints each time.
const HINTS_AT_MOST: u64 = 3;

/// Runs `look`, which finds out whether code that is being checked earns a
/// hint or a warning, and which undoes what it did to the attempt itself
/// ([`Snapshot`]). It has steps of its own, so that neither a limit around it
/// nor what checks the code another way goes by it; `None` if they run out, or
/// the declaration's hints have taken all that they may ([`HINTS_AT_MOST`]),
/// which is no reason to refuse the code.
pub(crate) fn for_a_hint<'e, T>(
    cx: &mut Ctx<'e>,
    look: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
) -> Result<Option<T>> {
    let budget = &cx.e.kernel.machine.budget;
    let taken = cx.e.decl.further.hint_steps.get();
    let work = (HINTS_AT_MOST * hint_steps()).saturating_sub(taken);
    if work == 0 {
        return Ok(None);
    }
    let left = LeftForRetries::note(cx);
    let further = cx.e.decl.further.noted_so_far();
    let limits = stitchwort_core::Limits {
        work: work.min(hint_steps()),
        ..budget.limits()
    };
    let before = budget.total_work();
    let found = budget.aside(limits, || look(cx));
    // Set, not added: what a hint looked for inside it took is part of this.
    let took = budget.total_work().saturating_sub(before);
    (cx.e.decl.further.hint_steps).set(taken.saturating_add(took));
    left.put_back(cx);
    cx.e.decl.further.put_back(further);
    match found {
        Ok(found) => Ok(Some(found)),
        Err(e) if e.is_resource() => {
            crate::trace::error_dropped(&e, "looking for a hint or a warning");
            recovered(cx);
            Ok(None)
        }
        Err(e) => Err(e),
    }
}

/// [`HINT_STEPS`], or in a test build `STITCHWORT_TEST_HINT_STEPS`: a hint that
/// runs out is otherwise hard to build.
fn hint_steps() -> u64 {
    #[cfg(feature = "test-bypass")]
    if let Some(steps) =
        (std::env::var("STITCHWORT_TEST_HINT_STEPS").ok()).and_then(|s| s.parse().ok())
    {
        return steps;
    }
    HINT_STEPS
}

/// Runs `f`, undoing everything it did unless it gives `Ok(Some(_))`.
/// `Ok(None)` means this way didn't work, so another may be tried; other
/// errors are passed on, after undoing, except running out of resources,
/// which is passed on as it is. What `f` ran out of and didn't say, a value
/// that it needed only for a message, is given back ([`Budget::guess`]).
///
/// [`Budget::guess`]: stitchwort_core::budget::Budget::guess
pub(crate) fn transaction<T>(
    cx: &mut Ctx,
    f: impl FnOnce(&mut Ctx) -> Result<Option<T>>,
) -> Result<Option<T>> {
    let snapshot = Snapshot::take(cx);
    let budget = &cx.e.kernel.machine.budget;
    let guess = budget.begin_guess();
    let done = f(cx);
    if !matches!(&done, Err(e) if fatal(e)) {
        budget.end_guess(guess);
    }
    match done {
        // The error goes on to the caller, and with it the errors of other
        // arms, and the builds it may be inside of: they stay for its note
        // (`build::again`).
        Err(e) if !fatal(&e) => {
            let made = (cx.e.decl.builds.borrow().made.get(snapshot.made..))
                .map(<[_]>::to_vec)
                .unwrap_or_default();
            let e = snapshot.restore_saying(cx).again_with(cx, e);
            cx.e.decl.builds.borrow_mut().made.extend(made);
            Err(e)
        }
        Ok(None) => {
            snapshot.restore(cx);
            Ok(None)
        }
        done => done,
    }
}

/// [`transaction`] with at most `READ_WORDS` words of big-number work
/// ([`stitchwort_core::budget::READ_WORDS`]), which steps don't bound: for a
/// way that is tried last, whose failure is told by the error that follows.
/// Needing more is `Ok(None)`, everything undone.
pub(crate) fn transaction_within_words<T>(
    cx: &mut Ctx,
    f: impl FnOnce(&mut Ctx) -> Result<Option<T>>,
) -> Result<Option<T>> {
    let snapshot = Snapshot::take(cx);
    let words = stitchwort_core::budget::read_words();
    let allowance = cx.g().machine.budget.start_words(words);
    let done = transaction(cx, f);
    if cx.g().machine.budget.end_words(allowance) {
        snapshot.restore(cx);
        return Ok(None);
    }
    done
}

/// Runs `f`, or if it fails (other than by running out of resources),
/// undoes what it did and gives `None`. The error is dropped, and with it what
/// rendering it marked the declaration with ([`Marks`]): kept, a mistake
/// elsewhere in a declaration that goes on another way would be reported as
/// waiting for a goal, or for a declaration with errors, that only the dropped
/// error showed (SW-8095).
#[track_caller]
pub(crate) fn attempt<T>(cx: &mut Ctx, f: impl FnOnce(&mut Ctx) -> Result<T>) -> Result<Option<T>> {
    let at = std::panic::Location::caller();
    let marks = Marks::of(cx.e);
    transaction(cx, |cx| match f(cx) {
        Ok(found) => Ok(Some(found)),
        Err(e) if fatal(&e) => Err(e),
        Err(e) => {
            crate::trace::error_dropped_at(&e, "to go on another way", at);
            marks.put_back(cx.e);
            Ok(None)
        }
    })
}

/// [`attempt`], with where it began on the heap: for one that nested
/// expressions stand on.
#[track_caller]
pub(crate) fn attempt_nested<T>(
    cx: &mut Ctx,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<Option<T>> {
    let at = std::panic::Location::caller();
    let snapshot = Snapshot::boxed(cx);
    let marks = Marks::of(cx.e);
    let budget = &cx.e.kernel.machine.budget;
    let guess = Box::new(budget.begin_guess());
    let done = f(cx);
    if !matches!(&done, Err(e) if fatal(e)) {
        budget.end_guess(*guess);
    }
    match done {
        Ok(found) => Ok(Some(found)),
        Err(e) => attempt_failed(cx, (snapshot, marks), e, at).map(|()| None),
    }
}

/// [`attempt_nested`] where that failed with `e`.
#[allow(clippy::boxed_local)]
#[cold]
#[inline(never)]
fn attempt_failed(
    cx: &mut Ctx,
    (snapshot, marks): (Box<Snapshot>, Marks),
    e: Diagnostic,
    at: &'static std::panic::Location<'static>,
) -> Result<()> {
    if fatal(&e) {
        return Err(e);
    }
    crate::trace::error_dropped_at(&e, "to go on another way", at);
    marks.put_back(cx.e);
    snapshot.restore(cx);
    Ok(())
}

/// Whether `a` and `b` unify; if they don't, nothing is solved.
#[track_caller]
pub(crate) fn unify(cx: &mut Ctx, a: &Value, b: &Value) -> Result<bool> {
    let at = std::panic::Location::caller();
    Ok(transaction(cx, |cx| {
        Ok(crate::unify::unify_at(&cx.u_typed(), cx.level(), a, b, at)?.then_some(()))
    })?
    .is_some())
}

/// [`crate::unify::unify_solving_arguments`], undoing what it solved if it fails.
#[track_caller]
pub(crate) fn unify_solving_arguments(cx: &mut Ctx, a: &Value, b: &Value) -> Result<bool> {
    let at = std::panic::Location::caller();
    Ok(transaction(cx, |cx| {
        Ok(
            crate::unify::unify_solving_arguments_at(&cx.u_typed(), cx.level(), a, b, at)?
                .then_some(()),
        )
    })?
    .is_some())
}

/// [`crate::unify::unify_reading_arguments`], undoing what it solved if it fails.
#[track_caller]
pub(crate) fn unify_reading_arguments(cx: &mut Ctx, a: &Value, b: &Value) -> Result<bool> {
    let at = std::panic::Location::caller();
    Ok(transaction(cx, |cx| {
        Ok(
            crate::unify::unify_reading_arguments(&cx.u_typed(), cx.level(), a, b, at)?
                .then_some(()),
        )
    })?
    .is_some())
}

/// [`crate::unify::unify_abstracting`], undoing what it solved if it fails.
#[track_caller]
pub(crate) fn unify_abstracting(cx: &mut Ctx, a: &Value, b: &Value) -> Result<bool> {
    let at = std::panic::Location::caller();
    Ok(transaction(cx, |cx| {
        Ok(crate::unify::unify_abstracting(&cx.u_typed(), cx.level(), a, b, at)?.then_some(()))
    })?
    .is_some())
}

/// [`crate::unify::unify_by_unknown_arguments`], undoing what it solved if it fails.
#[track_caller]
pub(crate) fn unify_by_unknown_arguments(cx: &mut Ctx, a: &Value, b: &Value) -> Result<ByUnknown> {
    let at = std::panic::Location::caller();
    let mut found = ByUnknown::Unasked;
    transaction(cx, |cx| {
        found = crate::unify::unify_by_unknown_arguments(&cx.u_typed(), cx.level(), a, b, at)?;
        Ok((found == ByUnknown::Same).then_some(()))
    })?;
    Ok(found)
}

/// [`crate::unify::unify_by_unknown_thunks`], undoing what it solved if it fails.
#[track_caller]
pub(crate) fn unify_by_unknown_thunks(cx: &mut Ctx, a: &Value, b: &Value) -> Result<bool> {
    let at = std::panic::Location::caller();
    Ok(transaction(cx, |cx| {
        let found = crate::unify::unify_by_unknown_thunks(&cx.u_typed(), cx.level(), a, b, at)?;
        Ok((found == ByUnknown::Same).then_some(()))
    })?
    .is_some())
}

#[cfg(test)]
mod tests {
    use stitchwort_core::budget::Limits;
    use stitchwort_core::value::{Elim, Head};
    use stitchwort_core::{Icit, ResourceError, Sort};
    use stitchwort_syntax::SourceMap;

    use super::*;

    fn span() -> Span {
        let mut sources = SourceMap::new();
        Span::point(sources.add("test", ""), 0)
    }

    fn ty(n: u32) -> Value {
        Value::Sort(Sort::Type(n))
    }

    /// Core's ill-typed error stops elaboration, with or without the notes
    /// and labels a caller adds on the way out (SW-6958).
    #[test]
    fn an_ill_typed_value_is_fatal() {
        let d = Diagnostic::from(ResourceError::IllTyped);
        assert!(fatal(&d));
        assert!(fatal(
            &d.clone()
                .with_note("while checking")
                .with_label(span(), "here")
        ));
        assert!(fatal(&Diagnostic::from(ResourceError::Work)));
        // The marker decides, not the wording.
        assert!(!fatal(&Diagnostic::error(
            "E-INTERNAL",
            "internal error: something else"
        )));
        let mut reworded = Diagnostic::error("E-INTERNAL", "any other words");
        reworded.detail_mut().ill_typed = true;
        assert!(fatal(&reworded));
        assert!(!fatal(&Diagnostic::error("E-INTERNAL", d.message.clone())));
    }

    /// A bug in `arithmetic` or `algebra` is not "this way didn't work": `auto`,
    /// `cases` and `rewrite` must not take it as "not proved" and go on
    /// (SW-1936).
    #[test]
    fn an_internal_error_of_arithmetic_or_algebra_is_fatal() {
        assert!(fatal(&crate::omega::internal(span(), String::new())));
        assert!(fatal(&crate::ring::internal(span(), String::new())));
        assert!(!fatal(&Diagnostic::error("E-ARITHMETIC", "can't prove it")));
    }

    /// What is only told, and what isn't, leaves what is noted beside an
    /// error, and so what is tried next, as it is without (SW-8929).
    #[test]
    fn what_is_told_changes_nothing_that_is_noted() {
        let mut seed = 1_u64;
        let mut next = |most: u64| {
            seed = (seed.wrapping_mul(6_364_136_223_846_793_005))
                .wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) % most
        };
        // The same error twice: with marks and errors only for the telling,
        // and without.
        let mut two = |name: &str| {
            let one = |next: &mut dyn FnMut(u64) -> u64, message: String| {
                let start = next(4) as u32 * 10;
                let at = Span {
                    start,
                    end: start + 5 + next(2) as u32 * 10,
                    ..span()
                };
                let mut e = Diagnostic::error("E-TEST", message).with_label(at, "");
                if next(2) == 0 {
                    e = e.with_awaits_run();
                }
                if next(4) == 0 {
                    e.mark_type_from_arm();
                }
                e
            };
            let plain = one(&mut next, name.to_string());
            let others: Vec<_> = (0..next(4))
                .map(|i| one(&mut next, format!("{name} {i}")))
                .collect();
            let mut marked = Vec::new();
            for e in &others {
                let mut e = e.clone();
                if next(3) == 0 {
                    e = e.with_told_if_run();
                }
                if next(3) == 0 {
                    e.mark_untold();
                }
                marked.push(e);
            }
            // Some of them are noted as well.
            let told = (0..next(4))
                .map(|i| match others.get(i as usize) {
                    Some(e) if next(2) == 0 => e.clone(),
                    _ => one(&mut next, format!("{name}, told {i}")),
                })
                .collect();
            let with_marks = match next(2) {
                0 => plain.clone().with_beside(marked).with_told(told),
                _ => plain.clone().with_told(told).with_beside(marked),
            };
            (with_marks, plain.with_beside(others))
        };
        let noted = |e: &Diagnostic| {
            let noted = e.beside().iter().filter(|e| !e.is_unnoted());
            let mut noted: Vec<_> = (noted.map(|e| (e.message.clone(), e.awaits_run()))).collect();
            noted.sort();
            noted
        };
        for _ in 0..2_000 {
            let ((first, first_noted), (second, second_noted)) = (two("first"), two("second"));
            assert_eq!(noted(&first), noted(&first_noted));
            let all = |e: &Diagnostic| {
                std::iter::once(e.clone().keep_beside(|_| false))
                    .chain(e.beside().iter().cloned())
                    .collect::<Vec<_>>()
            };
            assert_eq!(
                found_too(&first, all(&second).iter()),
                found_too(&first_noted, all(&second_noted).iter()),
            );
            assert_eq!(
                noted(&told_by_run(first.clone(), second.clone())),
                noted(&first)
            );
            assert_eq!(
                noted(&wrong_too(first, &second)),
                noted(&first_noted.keep_beside(|e| found_too(e, all(&second_noted).iter()))),
            );
        }
    }

    /// What one way found further on is told in place of an error that only
    /// another way made, also once a third way is tried that stops at that
    /// error too; and an error of an arm that the third way got past isn't
    /// (SW-9398).
    #[test]
    fn what_is_told_in_place_of_an_error_stays_told() {
        let error = |message: &str, start: u32| {
            let at = Span {
                start,
                end: start + 5,
                ..span()
            };
            Diagnostic::error("E-TEST", message).with_label(at, "")
        };
        let told = |e: &Diagnostic| {
            (std::iter::once(e).chain(e.beside()))
                .filter(|e| !e.is_untold())
                .map(|e| e.message.clone())
                .collect::<Vec<_>>()
        };
        let mut untold = error("before the mistake", 10).with_told(vec![error("mistake", 30)]);
        untold.mark_untold();
        assert_eq!(told(&untold), ["mistake"]);
        let third = error("before the mistake", 10);
        let both = wrong_too(untold.clone(), &third);
        assert_eq!(told(&both), ["mistake"]);
        assert_eq!(told(&wrong_too(both, &third)), ["mistake"]);
        let e = crate::Elaborator::test_elaborator();
        let cx = Ctx::new(&e, span());
        let noted = wrong_too_noted(&cx, untold.clone(), &third, 0);
        assert_eq!(told(&noted), ["mistake"]);
        assert_eq!(told(&told_by_run(untold, third)), ["mistake"]);

        let arm = error("mistake", 10).with_beside(vec![error("arm", 30)]);
        assert_eq!(told(&wrong_too(arm, &error("mistake", 10))), ["mistake"]);
    }

    /// `a = b`: a value with two parts, unified left to right.
    fn eq(a: Value, b: Value) -> Value {
        Value::Eq(Rc::new(ty(5)).into(), Rc::new(a).into(), Rc::new(b).into())
    }

    /// A fresh metavariable applied to the variables at `levels`.
    fn meta(cx: &Ctx, levels: &[usize]) -> (usize, Value) {
        let m = cx.metas().new_meta(span());
        let spine = levels
            .iter()
            .map(|l| Elim::App(Value::var_unmarked(*l), Icit::Explicit))
            .collect();
        (m, Value::Neutral(Head::Meta(m), spine))
    }

    fn solved(cx: &Ctx, m: usize) -> bool {
        cx.g().meta_solution(m).is_some()
    }

    /// A deep recursion keeps one `Snapshot` alive per level, so a field
    /// added here multiplies its cost across the whole recursion: an
    /// unboxed `Option<ProbePending>` once raised a benchmark's peak heap
    /// from 1.9 MB to 2.6 MB. A new field must be boxed, or this bound
    /// raised with a reason. (The size is for a 64-bit target.) 288: the
    /// context's `Mark` carries its identity and epoch (SW-4891), 16 bytes
    /// that don't scale with anything, and the lint facts' log length (SW-5806),
    /// 8 bytes, the `if` lines' count (SW-6686), 8 bytes, and the kept
    /// rewrite motives' count (SW-7022), 8 bytes, and the navigation
    /// references' log length (SW-1911), 8 bytes, and the builds' count
    /// (SW-3138), 8 bytes, and the count of the unknown types met by calls
    /// that can't be judged (SW-8815), 8 bytes, and the count of the rows
    /// that a function given says (SW-8760), 8 bytes, and the count of the types
    /// that a search for a proof guessed (SW-8179), 8 bytes, and the counts of the
    /// failures known that had left helpers or goals (SW-9449), 4 bytes each:
    /// boxes wouldn't make these smaller.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn snapshot_size_is_bounded() {
        let size = std::mem::size_of::<Snapshot>();
        assert!(
            size <= 288,
            "Snapshot grew to {size} bytes, over the 288-byte bound: box the new field, or raise the bound with a reason"
        );
    }

    /// A reference noted in an attempt that is undone is taken back, and
    /// one it replaced is put back; those noted before the attempt, or in
    /// one that is kept, stay (SW-1911).
    #[test]
    fn references_noted_in_an_undone_attempt_are_taken_back() {
        let mut e = crate::Elaborator::test_elaborator();
        e.enable_navigation();
        let note = |e: &crate::Elaborator, start: u32, key: &str| {
            let at = Span {
                start,
                end: start + 1,
                ..span()
            };
            let noted = crate::nav::Noted {
                key: key.to_string(),
                target: at,
                global: crate::Global::Ability(0),
                dot: None,
            };
            e.note(at, noted);
            at
        };
        let key_at = |e: &crate::Elaborator, at: Span| {
            let nav = e.present.nav.as_ref().expect("navigation is on");
            let nav = nav.borrow();
            nav.refs.get(&at).map(|n| n.key.clone())
        };
        let before = note(&e, 0, "before");
        let mut cx = Ctx::new(&e, span());
        let kept = attempt(&mut cx, |cx| Ok(note(cx.e, 1, "kept"))).unwrap();
        let kept = kept.expect("an attempt that works is kept");
        let undone = attempt(&mut cx, |cx| {
            note(cx.e, 2, "undone");
            note(cx.e, 0, "replaces `before`");
            Err::<(), _>(Diagnostic::error("E-TEST", "this way doesn't work"))
        })
        .unwrap();
        assert!(undone.is_none());
        let gone = Span {
            start: 2,
            end: 3,
            ..span()
        };
        assert_eq!(key_at(&e, gone), None);
        assert_eq!(key_at(&e, before).as_deref(), Some("before"));
        assert_eq!(key_at(&e, kept).as_deref(), Some("kept"));
    }

    #[test]
    fn a_comparison_that_fails_part_way_solves_nothing() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        // `?a = Type1` against `Type0 = Type0`: `?a := Type0`, then `Type1`
        // against `Type0` fails.
        let (a, lhs) = meta(&cx, &[]);
        let (lhs, rhs) = (eq(lhs, ty(1)), eq(ty(0), ty(0)));
        // The unifier on its own keeps the first solution (why the
        // transaction exists)...
        let before = Snapshot::take(&cx);
        assert!(!cx.unify(&lhs, &rhs).unwrap());
        assert!(solved(&cx, a));
        before.restore(&mut cx);
        assert!(!solved(&cx, a));
        // ...and inside one, nothing survives.
        assert!(!unify(&mut cx, &lhs, &rhs).unwrap());
        assert!(!solved(&cx, a));
        assert_eq!(cx.metas().metas.borrow().len(), 1);
    }

    /// Test 16 (docs/proposals/proof-irrelevance.md §7.4): `MkT ?p 1`
    /// against `MkT q 2`, field 0 a proof, solves the whole proof `?p := q`
    /// and then fails at field 1. Bare unification keeps the solution; the
    /// transaction takes it back.
    #[test]
    fn a_proof_solved_before_a_failure_is_undone() {
        let mut e = crate::Elaborator::test_elaborator();
        let p = crate::unify::proof_fixture::build(&mut e.kernel);
        let mut cx = Ctx::new(&e, span());
        let n = |k: usize| {
            (0..k).fold(Value::Ctor(p.n, 0, Vec::new().into()), |v, _| {
                Value::Ctor(p.n, 1, [v].into())
            })
        };
        let proof = Value::Ctor(p.q, 0, [n(0)].into());
        let (m, m_value) = meta(&cx, &[]);
        let mk_t = |h: Value, k: usize| Value::Ctor(p.t, 0, [h, n(k)].into());
        let (lhs, rhs) = (mk_t(m_value, 1), mk_t(proof.clone(), 2));
        let before = Snapshot::take(&cx);
        assert!(!cx.unify(&lhs, &rhs).unwrap());
        assert!(solved(&cx, m));
        before.restore(&mut cx);
        assert!(!unify(&mut cx, &lhs, &rhs).unwrap());
        assert!(!solved(&cx, m));
        // Paired: with the data fields equal, `?p := q`.
        assert!(unify(&mut cx, &lhs, &mk_t(proof, 1)).unwrap());
        assert!(solved(&cx, m));
    }

    /// A type or instance written to an older unknown in an attempt that
    /// is undone goes back with it: it may name unknowns the attempt made
    /// (SW-7277, as for the noted subject, SW-7137).
    #[test]
    fn a_type_or_instance_written_to_an_older_unknown_is_undone() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let (old, _) = meta(&cx, &[]);
        let (typed, _) = meta(&cx, &[]);
        cx.metas().set_meta_type(typed, ty(0), 0);
        let before = Snapshot::take(&cx);
        let (newer, newer_value) = meta(&cx, &[]);
        cx.metas().set_meta_type(old, newer_value.clone(), 0);
        cx.metas().set_meta_type(typed, newer_value.clone(), 1);
        let made = crate::state::InstanceType {
            ty: newer_value,
            level: 0,
            scope: Vec::new().into(),
        };
        cx.metas().set_meta_instance(old, made);
        // Something made after, so the writes above aren't to the newest.
        let _ = meta(&cx, &[]);
        assert!(newer > typed);
        before.restore(&mut cx);
        assert!(cx.metas().meta_type(old).is_none());
        assert!(cx.metas().meta_instance(old).is_none());
        assert!(matches!(
            cx.metas().meta_type(typed),
            Some((Value::Sort(_), 0))
        ));
    }

    /// The value an unknown is noted as part of the type of goes back with the
    /// attempt that elaborated it, also where that made no unknown (SW-8782): a
    /// message would say to annotate a value the program hasn't.
    #[test]
    fn a_subject_noted_for_an_older_unknown_is_undone() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let (kept, _) = meta(&cx, &[]);
        let (old, _) = meta(&cx, &[]);
        let note = |cx: &Ctx, m, k| {
            let value = stitchwort_core::Term::Sort(stitchwort_core::Sort::Type(k));
            cx.metas()
                .note_subject(m, &value, &ty(k + 1), || Vec::new().into());
        };
        note(&cx, kept, 0);
        let before = Snapshot::take(&cx);
        note(&cx, old, 1);
        before.restore(&mut cx);
        assert!(cx.metas().meta_subject(old).is_none());
        assert!(cx.metas().meta_subject(kept).is_some());
    }

    /// A fallback given to an older unknown in an attempt that is undone
    /// goes back with it: the surviving attempt never chose it (SW-7281).
    #[test]
    fn a_fallback_written_to_an_older_unknown_is_undone() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let fallback = |n| crate::state::Fallback {
            solution: ty(n),
            ty: None,
        };
        let (old, _) = meta(&cx, &[]);
        let (kept, _) = meta(&cx, &[]);
        cx.metas().add_meta_fallback(kept, fallback(0));
        let before = Snapshot::take(&cx);
        let _ = meta(&cx, &[]);
        cx.metas().add_meta_fallback(old, fallback(1));
        cx.metas().add_meta_fallback(kept, fallback(2));
        // Something made after, so the writes above aren't to the newest.
        let _ = meta(&cx, &[]);
        before.restore(&mut cx);
        let metas = cx.metas().metas.borrow();
        assert!(metas[old].fallbacks.is_empty());
        assert!(matches!(
            &metas[kept].fallbacks[..],
            [crate::state::Fallback {
                solution: Value::Sort(_),
                ..
            }]
        ));
    }

    #[test]
    fn metavariables_made_by_pruning_are_dropped() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        cx.bind_hidden("x".into(), ty(0));
        // `?a = Type1` against `(?b x0 = Type0) = Type0`, with `?a` unable to
        // depend on `x0`: pruning makes a new `?c` with `?b := _ => ?c`,
        // then `Type1` against `Type0` fails.
        let (a, a_value) = meta(&cx, &[]);
        let (b, b_applied) = meta(&cx, &[0]);
        let lhs = eq(a_value, ty(1));
        let rhs = eq(eq(b_applied, ty(0)), ty(0));
        let metas = cx.metas().metas.borrow().len();
        let trail = cx.metas().meta_trail.borrow().len();
        assert!(!unify(&mut cx, &lhs, &rhs).unwrap());
        assert!(!solved(&cx, a));
        assert!(!solved(&cx, b));
        assert_eq!(cx.metas().metas.borrow().len(), metas);
        assert_eq!(cx.metas().meta_trail.borrow().len(), trail);
        // The same comparison outside a transaction does prune.
        assert!(!cx.unify(&lhs, &rhs).unwrap());
        assert!(cx.metas().metas.borrow().len() > metas);
    }

    #[test]
    fn obligations_and_context_are_restored_but_work_is_not_refunded() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let _op = cx.g().machine.budget.operation(Limits::default());
        let level = cx.level();
        let work = cx.g().machine.budget.total_work();
        // The work done inside, whatever implicit_arg itself spends.
        let spent = std::cell::Cell::new(0);
        let found: Option<()> = transaction(&mut cx, |cx| {
            cx.bind("y", ty(0));
            crate::check::implicit_arg(cx, Icit::Auto, &ty(0));
            assert_eq!(cx.e.attempt.obligations.borrow().len(), 1);
            cx.g().machine.budget.step().unwrap();
            spent.set(cx.g().machine.budget.total_work());
            Ok(None)
        })
        .unwrap();
        assert!(found.is_none());
        assert_eq!(cx.level(), level);
        assert!(cx.lookup("y").is_none());
        assert!(cx.e.attempt.obligations.borrow().is_empty());
        assert!(cx.metas().metas.borrow().is_empty());
        assert!(spent.get() > work);
        assert_eq!(cx.g().machine.budget.total_work(), spent.get());
    }

    #[test]
    fn a_rigid_divergence_met_in_an_undone_attempt_still_counts() {
        // Deliberately sticky (SW-1147, `Attempt::rigid_divergence`): it only
        // asks `Elaborator::group` to check a failed body once more with the
        // signature's divergence total, so a meeting in an attempt that was
        // undone can cost a second check but never changes the answer.
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let found: Option<()> = transaction(&mut cx, |cx| {
            cx.e.attempt.note_rigid_divergence();
            Ok(None)
        })
        .unwrap();
        assert!(found.is_none());
        assert!(cx.e.attempt.take_rigid_divergence());
        // Taking it clears it, as `group` does before each body.
        assert!(!cx.e.attempt.take_rigid_divergence());
    }

    #[test]
    fn lint_facts_noted_in_an_undone_attempt_are_taken_back() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let field = span();
        cx.e.note_lint_dot(field, stitchwort_core::DefId(1));
        let before = cx.e.pending_lint_facts();
        let found: Option<()> = transaction(&mut cx, |cx| {
            // A new fact, and one that replaces an older fact's value.
            cx.e.note_lint_collection(field);
            cx.e.note_lint_dot(field, stitchwort_core::DefId(2));
            assert_eq!(cx.e.lint_dot(field), Some(stitchwort_core::DefId(2)));
            Ok(None)
        })
        .unwrap();
        assert!(found.is_none());
        assert_eq!(cx.e.pending_lint_facts(), before);
        assert_eq!(cx.e.lint_dot(field), Some(stitchwort_core::DefId(1)));
        // Kept when the attempt succeeds.
        transaction(&mut cx, |cx| {
            cx.e.note_lint_collection(field);
            Ok(Some(()))
        })
        .unwrap();
        assert_eq!(cx.e.pending_lint_facts(), before + 1);
    }

    /// `L-UNUSED-ABILITY` reads what the ability checker noted it moved into
    /// a row: an attempt undone (an E-ABILITY trial) leaves nothing behind.
    #[test]
    fn abilities_performed_in_an_undone_attempt_are_taken_back() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        cx.e.note_lint_performed(&[1, 0], &[0], 0);
        let found: Option<()> = transaction(&mut cx, |cx| {
            cx.e.note_lint_performed(&[0, 1], &[1], 0);
            assert_eq!(cx.e.lint_performed(&[1, 0], 0).len(), 2);
            Ok(None)
        })
        .unwrap();
        assert!(found.is_none());
        let kept: Vec<usize> = cx.e.lint_performed(&[0, 1], 0).into_iter().collect();
        assert_eq!(kept, [0]);
        // Another row's abilities are its own, and so are a lambda's inside
        // it with the same abilities.
        assert!(cx.e.lint_performed(&[0], 0).is_empty());
        cx.e.note_lint_performed(&[0, 1], &[1], 1);
        assert_eq!(cx.e.lint_performed(&[0, 1], 0).len(), 1);
    }

    #[test]
    fn running_out_of_resources_is_passed_on_without_undoing() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let limits = Limits {
            work: 3,
            ..Limits::default()
        };
        let _op = cx.g().machine.budget.operation(limits);
        let (a, _) = meta(&cx, &[]);
        let result: Result<Option<()>> = transaction(&mut cx, |cx| {
            cx.metas().solve_meta(a, ty(0));
            loop {
                cx.g().machine.budget.step()?;
            }
        });
        assert_eq!(result.unwrap_err().code, "E-RESOURCE");
        assert!(solved(&cx, a), "nothing is undone");
        // Any other error means this way didn't work: undone.
        let (b, _) = meta(&cx, &[]);
        let found = attempt(&mut cx, |cx| -> Result<()> {
            cx.metas().solve_meta(b, ty(0));
            Err(Diagnostic::error("E-TYPE-MISMATCH", "no"))
        })
        .unwrap();
        assert!(found.is_none());
        assert!(!solved(&cx, b));
    }

    /// The hints of one declaration have a limit together, which nothing
    /// around them counts (SW-9159).
    #[test]
    fn the_hints_of_a_declaration_take_no_more_than_their_limit() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let _op = cx.g().machine.budget.operation(Limits::default());
        let before = cx.g().machine.budget.total_work();
        for _ in 0..8 {
            let found = for_a_hint(&mut cx, |cx| -> Result<()> {
                loop {
                    cx.g().machine.budget.step()?;
                }
            });
            assert_eq!(found.unwrap(), None);
        }
        let took = cx.g().machine.budget.total_work() - before;
        assert!(took >= HINT_STEPS, "{took}");
        assert!(took <= HINTS_AT_MOST * HINT_STEPS + 100, "{took}");
        assert_eq!(for_a_hint(&mut cx, |_| Ok(())).unwrap(), None);
    }

    /// A call noted as settled inside an attempt undone through the
    /// elaborator's attempt restore is marked undone when it may mention a
    /// metavariable the restore drops (SW-7237).
    #[test]
    fn a_settled_call_noted_inside_a_direct_restore_is_marked_undone() {
        let e = crate::Elaborator::test_elaborator();
        let cx = Ctx::new(&e, span());
        let kept = crate::state::Settled {
            span: span(),
            param: "t".into(),
            given: ty(0),
            metas: cx.e.attempt.store.mark().metas,
            undone: false,
            given_shown: None,
            note: None,
        };
        cx.e.decl.settled.borrow_mut().push(kept);
        let mark = cx.e.attempt.mark();
        let (_, value) = meta(&cx, &[]);
        let undone = crate::state::Settled {
            span: span(),
            param: "t".into(),
            given: value,
            metas: cx.e.attempt.store.mark().metas,
            undone: false,
            given_shown: None,
            note: None,
        };
        cx.e.decl.settled.borrow_mut().push(undone);
        cx.e.restore_attempt(mark);
        let settled = cx.e.decl.settled.borrow();
        assert!(
            !settled[0].undone,
            "a call noted before the mark stays printable"
        );
        assert!(
            settled[1].undone,
            "a call whose type argument was dropped can't be printed"
        );
    }

    /// A lambda that a search put off, a retry accepted in it, or a clash it
    /// met, says nothing of the attempt around it (SW-8881, SW-8890).
    #[test]
    fn a_search_leaves_nothing_for_the_retries_around_it() {
        use crate::state::LambdaWaits;
        let e = crate::Elaborator::test_elaborator();
        let cx = Ctx::new(&e, span());
        let decl = &e.decl;
        decl.lambda_waits.set(LambdaWaits::Allowed);
        decl.proof_waits.set(LambdaWaits::Allowed);
        let left = LeftForRetries::note(&cx);
        assert!(LambdaWaits::put_off(&decl.lambda_waits));
        assert!(LambdaWaits::put_off(&decl.proof_waits));
        decl.holes_rescued.set(1);
        let kept = crate::unfold_path::kept();
        crate::unfold_path::note_kept();
        let kept_late = crate::unfold_path::kept_late();
        crate::unfold_path::count_late(1);
        decl.row_joins.borrow_mut().wanted = true;
        left.put_back(&cx);
        assert!(!decl.row_joins.borrow().again_wanted());
        assert_eq!(decl.lambda_waits.get(), LambdaWaits::Allowed);
        assert_eq!(decl.proof_waits.get(), LambdaWaits::Allowed);
        assert_eq!(decl.holes_rescued.get(), 0);
        assert_eq!(crate::unfold_path::kept(), kept);
        assert_eq!(crate::unfold_path::kept_late(), kept_late);
        // What the program put off itself stays.
        assert!(LambdaWaits::put_off(&decl.lambda_waits));
        LeftForRetries::note(&cx).put_back(&cx);
        assert_eq!(decl.lambda_waits.get(), LambdaWaits::Used);
    }

    /// Nor does a search that only words a message put its clash in place of
    /// the program's (SW-9207).
    #[test]
    fn a_search_for_a_message_keeps_the_program_s_clash() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let clash = |wanted| e.decl.row_joins.borrow_mut().wanted = wanted;
        only_to_say(&mut cx, |_| clash(true));
        assert!(!e.decl.row_joins.borrow().again_wanted());
        clash(true);
        only_to_say(&mut cx, |_| clash(false));
        assert!(e.decl.row_joins.borrow().again_wanted());
    }

    /// G2: a metavariable frozen inside an attempt is thawed when the
    /// attempt is undone, even an older one.
    #[test]
    fn an_undone_attempt_thaws_what_it_froze() {
        let e = crate::Elaborator::test_elaborator();
        let mut cx = Ctx::new(&e, span());
        let (older, _) = meta(&cx, &[]);
        let before = Snapshot::take(&cx);
        let (newer, _) = meta(&cx, &[]);
        cx.metas().freeze_meta(older);
        cx.metas().freeze_meta(newer);
        before.restore(&mut cx);
        assert!(!cx.metas().meta_frozen(older));
        assert!(cx.metas().frozen_metas.borrow().is_empty());
    }
}
