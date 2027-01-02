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
//! Not where all there is to say is that the definition uses one that has an
//! error (`Elaborator::only_waits`). And not after an error that no second check
//! could avoid, or that ends the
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
//! [`Checks::ran_out`] if it was for want of steps. These do: `byFacts`
//! searches further ([`crate::facts`]), `arithmetic` reads a type of one
//! number as its number (`omega/one_field.rs`, SW-8311) and what `x ∉ a ..< b`
//! says of the bounds (`omega/read.rs`, SW-8408), or `¬(p ∧ q)` of its two
//! sides (the same, SW-8752), and takes the sides of a disjunction apart (`omega/either.rs`, SW-8588), an `[auto]` argument
//! asks the unnamed `match`es around it for their equations
//! ([`crate::auto::Obligation::wants_equation_of`], SW-8499) and has
//! `arithmetic` read ranges as their bounds (`auto.rs`, SW-8752), be tried
//! where only its library is there, and prove a goal with an `if` in it by
//! `cases` (`by_arithmetic_further`, SW-8772), and a `match`
//! on several expressions is made as nested ones (`matching/one_by_one.rs`,
//! SW-8587) or with the laws of the goal's records taken out
//! (`matching/laws_first.rs`, SW-8752), and a law that doesn't fit a loop moved
//! whole to more abilities is tried with the loop's items moved
//! ([`crate::moved_loop`], SW-8873). A tactic whose goal was made before an
//! unknown in it was solved is run on it computed again
//! (`queue::again_afresh`, SW-1844).
//!
//! **A way added since** would still change what an accepted definition is,
//! one that takes the second check: the tactic may fail there too, and what
//! is around it go on from that. So one asks [`Checks::allowed_alone`], which
//! says yes only where the first check left nothing else for the second:
//! without that way there would be no second check, and the definition would
//! have failed. So a tactic leaves the second check nothing that is no help:
//! `arithmetic` reads the dates it meets in a try of its own first, and notes
//! them only if that proves the goal ([`Checks::nothing_noted`], SW-9428).
//!
//! These ask it: `arithmetic` bounds `x / y * y` by `x` (`omega/remainder.rs`, SW-8015), says what `x.toNat` is (SW-8172) and uses
//! up to twice as many arms above a last one (SW-7885); `arithmetic` as `auto`,
//! `cases` and a premise of `rewrite` ask it takes more one-sided case splits
//! than its depth (`omega/mod.rs`, `chains_further`, SW-8016); an `[auto]` argument
//! proves `p ∨ q` from one side (`auto.rs`, `either_further`, SW-7890); a
//! guarded arm and those below it know a `Bool` condition (`check/checking.rs`,
//! `guard_with_fact`, SW-7816); a split of `cases` carries the whole record
//! of a decision that joins others (`matching.rs`, `with_proposition_kept`,
//! SW-7792), and one in a case too large to compute is made of the goal as
//! written (`matching/as_written.rs`, `opened`, SW-8568); `arithmetic` takes the tests known in scope out of a listed fact
//! (`omega/known_tests.rs`, SW-8349) and turns `k * t` round for a large `k`
//! (`omega/multiples.rs`, SW-9135) and leaves out a fact with a number too large
//! for its search (`omega/linear.rs`, SW-3831); and `rewrite` puts a rule off until after
//! a later one (`shown_only_retried`, SW-8955), proves a premise from the arms
//! above a last one (`premise_from_arms`, SW-8253), looks under other
//! binders for a rule headed by a parameter (`rewrite_once`, SW-8354) and, in a
//! goal too large to compute, for a rule's left side opened one step
//! (`opened_a_step`, SW-9266), and for a rule's `_`, in what the goal's calls
//! open to (`rewrite/in_calls.rs`, SW-9298); and `byComputing` takes a program
//! that performs nothing, moved to other abilities, for its result
//! ([`crate::moved_pure`], SW-9364). So do a
//! plain `if` with a record update in a branch that waits for its type, which is
//! given the test's fact (`check/checking.rs`, `waiting_wants_fact`, SW-7984), a
//! `let` of a computation's type, which is given a call unrun
//! (`effects::run_or_pass`, SW-9157), and a `match` on a computation through
//! sealed definitions, which is then admitted alone ([`crate::local`],
//! SW-8962), and a call whose type is an unknown property of a variable reads it
//! off the type expected (`check/apply.rs`, `property_read_off`, SW-9153). So do
//! a `match` whose arms are functions, whose type then doesn't depend on what it
//! matches (`matching.rs`, `function_apart`, SW-8227), and a record of functions
//! with no type written, which is read as the one record type with its fields
//! (`records.rs`, `open_row_by_names`, SW-8227), and a call whose type isn't yet
//! the one expected, for an unknown record in it that a proof given to it says,
//! which is checked first (`check/apply.rs`, `equations_first`, SW-8485), and
//! `byFacts`, which applies a rule for one part of what it concludes
//! ([`crate::facts`], SW-4524), and a value given for a parameter of type `f a`,
//! with `f` unknown, says what `f` is by its type (`check/compare.rs`,
//! `container_by_value`, SW-5313).
//!
//! **A call that can't be judged** before it is elaborated, as performing or
//! not, is left to the second check too ([`Checks::unjudged`]): the first
//! takes it to perform nothing (docs/proposals/bound-names-perform.md).

use std::cell::{Cell, RefCell};

use stitchwort_core::globals::KernelMark;
use stitchwort_core::{Term, Value};
use stitchwort_syntax::{CasesFailure, Diagnostic, Kind, Limit, Span};

use crate::Elaborator;
use crate::check::Result;
use crate::known_arms::steps;
use crate::lift::within;
use crate::{progress, retries, undo};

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
    /// Whether a tactic that failed in the first check has more to try by
    /// [`Checks::allowed_alone`].
    noted_alone: Cell<bool>,
    /// Whether that is all this second check is for.
    alone: Cell<bool>,
    /// Whether a further try of the second check succeeded.
    found: Cell<bool>,
    /// The tactics whose error from the further try says more than the one
    /// they had without.
    clearer: RefCell<Vec<Span>>,
    /// Where the first check said that something may not perform, though the
    /// further try, which failed elsewhere, let it.
    may_perform: RefCell<Vec<Span>>,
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
    /// The steps that looking for hints has taken, in both checks
    /// ([`undo::for_a_hint`]).
    pub(crate) hint_steps: Cell<u64>,
    /// Whether this check met a call the effects pre-pass can't judge: the
    /// first takes it to perform nothing.
    unjudged: Cell<bool>,
    /// Set while asking whether an expression performs only by calls in bare
    /// rows, with those that can't be judged counted as performing
    /// (`effects::performs_in_bare_rows_alone`).
    pub(crate) unjudged_counted: Cell<bool>,
    /// The facts this check goes without ([`crate::unread`]).
    pub(crate) unread: crate::unread::Unread,
    /// The `match`es being checked against an unknown type, by it and where
    /// their arms' bodies are (`effects::with_arms_of`), innermost last.
    pub(crate) arms: RefCell<Vec<(Value, Vec<Span>)>>,
    /// The `if`s and `match`es whose branches are being run, of a type `t`
    /// that was unknown (`effects::values_decide`), innermost last: `t`, how
    /// many variables were in scope, and, once a branch has shown it, the type
    /// that the branches' values have.
    pub(crate) deciding: RefCell<Vec<(Value, usize, Option<Term>)>>,
    /// Set while a call that can't be judged, and couldn't run, is left as
    /// written whatever is beside it (`effects::plainly_or_run_branches`).
    pub(crate) values_fit: Cell<bool>,
    /// How many receivers, and arguments of another type than their
    /// parameter's, this check has looked at (`unavoidable.rs`).
    pub(crate) receivers: Cell<usize>,
    /// The last expression found to be of another data type than the one
    /// wanted of it (`unavoidable::another_type`).
    pub(crate) another_type: Cell<Option<Span>>,
}

/// What [`Checks`] had noted when a search for a message began.
pub(crate) struct Noted {
    noted: Vec<Span>,
    noted_alone: bool,
    found: bool,
    clearer: Vec<Span>,
    failing: u64,
    tries: Vec<Span>,
    ran_out: u64,
    unjudged: bool,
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
        self.check.get() == Check::Outside
            && self.noted.borrow().is_empty()
            && !self.noted_alone.get()
    }

    fn begin(&self, check: Check) {
        self.check.set(check);
        self.noted.take();
        self.noted_alone.set(false);
        self.alone.set(false);
        self.found.set(false);
        self.clearer.take();
        self.may_perform.take();
        self.failing.set(0);
        self.tries.take();
        self.unjudged.set(false);
        self.unread.clear();
        self.arms.take();
        self.deciding.take();
    }

    /// Whether a call that can't be judged before it is elaborated may
    /// perform (`effects::unjudged`): not in the first check, which notes
    /// that it met one.
    pub(crate) fn unjudged(&self) -> bool {
        let check = self.check.get();
        if check != Check::Outside {
            self.unjudged.set(true);
        }
        check != Check::First
    }

    /// What is noted, for [`Checks::put_back`] after a search that only words
    /// an error. What it elaborates isn't the program: a note of its own would
    /// have the program checked once more just as it was, to fail again. The
    /// `there` of a later arm, read outside it, was such a call that can't be
    /// judged (SW-8809).
    pub(crate) fn noted_so_far(&self) -> Noted {
        Noted {
            noted: self.noted.borrow().clone(),
            noted_alone: self.noted_alone.get(),
            found: self.found.get(),
            clearer: self.clearer.borrow().clone(),
            failing: self.failing.get(),
            tries: self.tries.borrow().clone(),
            ran_out: self.ran_out.get(),
            unjudged: self.unjudged.get(),
        }
    }

    pub(crate) fn put_back(&self, before: Noted) {
        self.noted.replace(before.noted);
        self.noted_alone.set(before.noted_alone);
        self.found.set(before.found);
        self.clearer.replace(before.clearer);
        self.failing.set(before.failing);
        self.tries.replace(before.tries);
        self.ran_out.set(before.ran_out);
        self.unjudged.set(before.unjudged);
    }

    /// Whether this check, the first or the second, has met one.
    pub(crate) fn met_unjudged(&self) -> bool {
        self.check.get() != Check::Outside && self.unjudged.get()
    }

    /// [`Checks::met_unjudged`], or this is no check of a declaration's, where
    /// none is noted.
    pub(crate) fn may_have_met_unjudged(&self) -> bool {
        self.check.get() == Check::Outside || self.unjudged.get()
    }

    /// Whether the first check left something for the second.
    fn left_some(&self) -> bool {
        self.noted_alone.get() || self.left_more()
    }

    /// Whether it left something that isn't by [`Checks::allowed_alone`].
    fn left_more(&self) -> bool {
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

    /// How many did.
    pub(crate) fn times_ran_out(&self) -> u64 {
        self.ran_out.get()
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

    /// Whether this is the first check and nothing is noted for the second yet,
    /// but by [`Checks::allowed_alone`]: a tactic that would note something
    /// then tries it first, as the note bars those others from the second
    /// check. Not once such tries that failed have taken
    /// [`FAILING_STEPS`]: then it is noted untried.
    pub(crate) fn nothing_noted(&self) -> bool {
        self.check.get() == Check::First && !self.left_more() && self.failing.get() < FAILING_STEPS
    }

    /// Notes that such a try failed, in `took` steps.
    pub(crate) fn tried_first(&self, took: u64) {
        self.failing.set(self.failing.get().saturating_add(took));
    }

    /// [`Checks::allowed`] for a way to go on that a definition which takes
    /// the second check without it must not meet ([the module](self)): only
    /// where nothing else was left for that check, and in no other, since what
    /// is around a tactic may go on from its failure there.
    pub(crate) fn allowed_alone(&self, at: Span, total: u64, most: u64) -> Option<u64> {
        match self.check.get() {
            Check::First => {
                self.noted_alone.set(true);
                None
            }
            Check::Second if self.alone.get() => self.allowed(at, total, most),
            Check::Second | Check::Outside => None,
        }
    }

    /// Whether this is the first check of two there may be.
    pub(crate) fn is_first(&self) -> bool {
        self.check.get() == Check::First
    }

    /// Notes that a fact was left out which the second check reads
    /// ([`crate::unread`]).
    pub(crate) fn leave_alone(&self) {
        if self.is_first() {
            self.noted_alone.set(true);
        }
    }

    /// Whether a try since the last [`Checks::begin_leaves`] has left something
    /// to [`Checks::allowed_alone`].
    pub(crate) fn leaves(&self) -> bool {
        self.noted_alone.get()
    }

    /// Before a try of which [`Checks::end_leaves`] tells whether it left
    /// something to [`Checks::allowed_alone`].
    pub(crate) fn begin_leaves(&self) -> bool {
        self.noted_alone.replace(false)
    }

    /// Whether the try since [`Checks::begin_leaves`], which gave `before`, did.
    pub(crate) fn end_leaves(&self, before: bool) -> bool {
        let left = self.noted_alone.get();
        self.noted_alone.set(before || left);
        left
    }

    /// Whether [`Checks::allowed_alone`] says yes: for a tactic that would
    /// run out of what ends the definition before it failed.
    pub(crate) fn alone(&self) -> bool {
        self.check.get() == Check::Second && self.alone.get()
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

    /// Notes that what is at each of `places` may perform what it does: the
    /// abilities were refused only for want of the further try, which failed at
    /// something else. The errors there aren't told ([`Self::is_let_perform`]).
    pub(crate) fn may_perform_there(&self, places: impl Iterator<Item = Span>) {
        self.may_perform.borrow_mut().extend(places);
    }

    /// Whether the further try of the second check let what `e`, an error of
    /// the first, says may not perform.
    fn is_let_perform(&self, e: &Diagnostic) -> bool {
        e.kind == Kind::Ability
            && (e.primary_span()).is_some_and(|at| self.may_perform.borrow().contains(&at))
    }

    /// Whether `e`, met in the first check, is at a tactic that has more to
    /// try in the second.
    pub(crate) fn may_mend(&self, e: &Diagnostic) -> bool {
        self.check.get() == Check::First && self.blamed([e])
    }

    /// Whether `again`, the second check's error, is `first` said better. One
    /// that ran out has no place, and what the further try says is an answer.
    fn clearer(&self, first: &Diagnostic, again: &Diagnostic) -> bool {
        let at = again.primary_span();
        let same = at == first.primary_span()
            || first.primary_span().is_none() && matches!(first.kind, Kind::Resource(_));
        same && at.is_some_and(|at| self.clearer.borrow().contains(&at))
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

/// Whether `first` says that a `cases` left a goal with an unknown open, and
/// `again` the same of a goal that is all known.
fn goal_known(first: &Diagnostic, again: &Diagnostic) -> bool {
    first.cases_failure() == Some(CasesFailure::OpenUnknown)
        && matches!(
            again.cases_failure(),
            Some(CasesFailure::Open | CasesFailure::Unprovable | CasesFailure::RanOutOpen)
        )
}

/// All the errors of a check that failed with `e` and `others`, unless it
/// stopped before it came to every arm.
fn all_errors(e: Option<&Diagnostic>, others: &[Diagnostic]) -> Option<Vec<Diagnostic>> {
    let e = e.filter(|e| !undo::stops_arms(e))?;
    let all = std::iter::once(e).chain(others);
    let all = all.flat_map(|e| std::iter::once(e).chain(e.beside()));
    Some(all.filter(|e| !e.is_dropped()).cloned().collect())
}

/// Leaves out those of the noted `errors`, and of those beside them, that are
/// to be `dropped` from what decides the next try, and those `untold` from what
/// is told. The next try is still chosen by the kinds of all of `errors`.
pub(crate) fn drop_errors(
    errors: &mut [Diagnostic],
    dropped: impl Fn(&Diagnostic) -> bool,
    untold: impl Fn(&Diagnostic) -> bool,
) {
    for e in errors {
        e.keep_for(!dropped(e), !untold(e));
        if !e.beside().is_empty() {
            *e = (e.clone()).keep_beside_for(|other| !dropped(other), |other| !untold(other));
        }
    }
}

/// Has `e` and `branches`, the errors of a try, stay what the next one is
/// chosen by, and those of a try after it, `found`, told in their place.
#[cold]
pub(crate) fn told_instead(
    e: Diagnostic,
    branches: &mut [Diagnostic],
    found: Vec<Diagnostic>,
) -> Diagnostic {
    if !(found
        .iter()
        .flat_map(|e| std::iter::once(e).chain(e.beside())))
    .any(|e| !e.is_untold())
    {
        return e;
    }
    drop_errors(branches, |_| false, |_| true);
    let mut e = e.keep_beside_for(|_| true, |_| false).with_told(found);
    e.mark_untold();
    e
}

/// What a way of checking some code failed with, where another way is tried
/// whose error stands, for what is told of the two.
///
/// The second way can fail at something the first had done: a `rewrite` finds
/// its rule in a goal partly folded and not in the one computed. What the
/// first failed at, further on, is then what is wrong with the program, and
/// the second's error is one that it wouldn't have with that mended (SW-9354).
pub(crate) struct WayTried(Vec<Diagnostic>);

impl WayTried {
    /// A way that failed with `e`, and with `others` in other arms.
    pub(crate) fn new(e: &Diagnostic, others: Vec<Diagnostic>) -> WayTried {
        let mut found = Vec::new();
        for e in std::iter::once(e).chain(&others) {
            found.extend(std::iter::once(e).chain(e.beside()).filter(|e| {
                // Neither an error for more to be known, which the second way
                // may have known, nor one that only chooses what is tried.
                let waits = e.kind.is_unfinished()
                    || matches!(e.kind, Kind::CannotInfer | Kind::OwnCallEscapes);
                !e.is_untold() && !waits && !undo::fatal(e) && e.kind != Kind::OpenGoal
            }));
        }
        WayTried(
            (found.into_iter())
                .map(|e| e.clone().keep_beside(|_| false))
                .collect(),
        )
    }

    /// `second`, what the second way failed with, which noted errors of other
    /// arms after the first `noted`: with those of its errors that the first
    /// way got past left untold, and what that failed at further on told in
    /// their place. What is tried next still goes by all the second's.
    #[cold]
    pub(crate) fn told_where_further(
        self,
        cx: &crate::check::Ctx,
        second: Diagnostic,
        noted: usize,
    ) -> Diagnostic {
        if undo::fatal(&second) || second.kind == Kind::OpenGoal {
            return second;
        }
        let after = |e: &Diagnostic, f: &Diagnostic| match (e.primary_span(), f.primary_span()) {
            (Some(e), Some(f)) => e.file == f.file && e.end <= f.start,
            _ => false,
        };
        let mut branches = cx.e.attempt.branch_errors.borrow_mut();
        let later = branches.get_mut(noted..).unwrap_or_default();
        let errors = std::iter::once(&second).chain(&*later);
        let told: Vec<&Diagnostic> = errors
            .flat_map(|e| std::iter::once(e).chain(e.beside()))
            .filter(|e| !e.is_untold())
            .collect();
        // What the second way failed at too it got to itself, and its errors
        // before that are in other arms.
        let missed: Vec<&Diagnostic> = (self.0.iter())
            .filter(|f| !told.iter().any(|e| undo::same_place(e, f)))
            .collect();
        let (past, kept): (Vec<&Diagnostic>, Vec<&Diagnostic>) =
            (told.into_iter()).partition(|e| {
                missed.iter().any(|f| after(e, f)) && !self.0.iter().any(|f| undo::same_place(e, f))
            });
        if past.is_empty() {
            return second;
        }
        let further = (missed.into_iter()).filter(|f| past.iter().any(|e| after(e, f)));
        let found = (kept.into_iter().chain(further))
            .map(|e| e.clone().keep_beside(|_| false))
            .collect();
        told_instead(second, later, found)
    }
}

/// What there was before a check, to go back to before another.
pub(crate) struct Before {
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

/// What a check that failed left for its errors to be reported with, set
/// aside while another is made ([`Elaborator::set_aside`]).
pub(crate) struct Aside {
    /// Where it ran out, the definition too large and the deepest ones, of
    /// the [`Budget`](stitchwort_core::budget::Budget).
    ran_out: (Option<usize>, Option<usize>, Vec<(usize, usize)>),
    branches: Vec<Diagnostic>,
    warnings: Vec<Diagnostic>,
    lambda_warnings: Vec<Diagnostic>,
    mentioned: bool,
    stuck: Vec<stitchwort_core::globals::Assumption>,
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
    /// ([`Checks::says_more`]). Or unless the first is of a `cases` on a goal with
    /// an unknown in it, and the second found one that is all known open: a law
    /// that fits only in the second knows what it asks of an item (SW-8902). Or
    /// unless the first is that a computation
    /// isn't what its place needs, because a call that can't be judged was
    /// taken to perform nothing, and the second ran it
    /// ([`stitchwort_syntax::Detail::unrun`]).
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
        let before = self.before_check();
        let work = steps(self);
        self.decl.further.begin(Check::First);
        let first = attempt(self);
        let left = self.decl.further.left_some();
        let alone = !self.decl.further.left_more();
        let first = match first {
            Err(e) if e.is_certain() => Err(self.without_what_it_may_mend(&before, e)),
            first => first,
        };
        self.decl.further.begin(Check::Outside);
        let e = match first {
            Err(e)
                if left
                    && e.kind != Kind::OpenGoal
                    && !self.failed_part_undecided()
                    && !self.only_waits(&e)
                    && (!undo::fatal(&e) || self.first_checks_limit(&e)) =>
            {
                e
            }
            first => return first,
        };
        let spent = steps(self).saturating_sub(work);
        let mut aside = self.set_aside(&before);
        self.forget_check(&before);
        let fired = retries::fire(retries::Site::CheckedFurther, None, &e);
        let telling = progress::retrying(self, &e);
        let saved = self.kernel.machine.budget.start_attempt(limits);
        self.decl.further.begin(Check::Second);
        self.decl.further.alone.set(alone);
        (self.decl.further.start).set(steps(self).saturating_sub(spent));
        let second = attempt(self);
        // The declaration's time or stack, which end it.
        let ended = self.kernel.machine.budget.restore_attempt(saved);
        drop(telling);
        fired.outcome(&second);
        let further = &self.decl.further;
        let elsewhere =
            further.found.get() && !further.blamed(std::iter::once(&e).chain(&aside.branches));
        let clearer = (second.as_ref().err()).is_some_and(|again| further.clearer(&e, again));
        let rest: Option<Vec<Diagnostic>> = (std::iter::once(&e).chain(&aside.branches))
            .any(|e| further.is_let_perform(e))
            .then(|| {
                let all = all_errors(Some(&e), &aside.branches).unwrap_or_default();
                (all.into_iter())
                    .filter(|e| !further.is_let_perform(e))
                    .map(|mut e| {
                        e.take_beside();
                        e
                    })
                    .collect()
            });
        further.begin(Check::Outside);
        let ran = second.as_ref().is_err_and(|again| {
            let others = self.attempt.branch_errors.borrow();
            let others = others.get(before.branch_errors..).unwrap_or_default();
            let unrun = |first, others: &[Diagnostic]| {
                (std::iter::once(first).chain(others))
                    .filter(|e| e.is_unrun())
                    .count()
            };
            !undo::stops_arms(again) && unrun(again, others) < unrun(&e, &aside.branches)
        });
        // The first's errors that a run may have mended and the second hasn't:
        // of its own, `e`, and of other arms.
        let mended = {
            let others = self.attempt.branch_errors.borrow();
            let others = others.get(before.branch_errors..).unwrap_or_default();
            all_errors(second.as_ref().err(), others)
        };
        let found = mended.as_deref().unwrap_or_default();
        for e in &mut aside.branches {
            let past = undo::found_past(e, found.iter());
            if !past.is_empty() {
                e.mark_untold();
            }
            *e = undo::past_beside(e.clone(), found.iter()).with_told(past);
        }
        let all_found = mended.as_ref();
        let mended = |first: &Diagnostic| {
            all_found
                .is_some_and(|second| first.awaits_run() && !undo::found_too(first, second.iter()))
        };
        let untold = |first: &Diagnostic| {
            all_found
                .is_some_and(|second| first.told_if_run() && !undo::told_too(first, second.iter()))
        };
        let ran = ran || (second.as_ref()).is_err() && mended(&e);
        // The error that goes on decides what is tried next: only its words
        // are the second's where only the telling has it mended.
        let instead = untold(&e).then(|| found.to_vec());
        drop_errors(&mut aside.branches, mended, untold);
        // An undecided one is made again in full, both checks.
        if second.is_ok() || ended || elsewhere || clearer || ran || self.failed_part_undecided() {
            // Where the tactics that failed have their proofs now, the first
            // check's error isn't what is wrong.
            return match elsewhere {
                true => second,
                false => retries::ran_out_after(&e, second),
            };
        }
        let ran_out = retries::ran_out(&second);
        let said = (second.as_ref().err())
            .filter(|again| goal_known(&e, again))
            .cloned();
        let mut e = match second {
            // The second got past an arm that isn't among its errors, as by
            // running a computation that the first left as written.
            Err(again) if ran_out.is_none() => {
                let others = self.attempt.branch_errors.borrow();
                let others = others.get(before.branch_errors..).unwrap_or_default();
                undo::wrong_too(e, &again.with_beside(others.to_vec()))
            }
            _ => e.keep_beside_for(|other| !other.awaits_run(), |other| !other.told_if_run()),
        };
        // Only the words: what comes next goes by the first's kind and arms.
        if let Some(mut said) = said {
            said.take_beside();
            e = said.with_kind(e.kind).with_beside(e.take_beside());
        }
        if ran_out.is_some() {
            let branches = &mut aside.branches;
            drop_errors(branches, Diagnostic::awaits_run, Diagnostic::told_if_run);
        }
        if let Some(found) = instead {
            e = told_instead(e, &mut aside.branches, found);
        } else if let Some(rest) = rest {
            e = told_instead(e, &mut aside.branches, rest);
        }
        self.put_back(&before, aside);
        if e.kind == Kind::Resource(Limit::Depth) {
            self.kernel.machine.budget.too_much_pending();
        }
        retries::with_ran_out(Err(e), ran_out)
    }

    /// `e`, a certain error, which ends the first check with no second. Drops
    /// the errors of other arms that a second might have mended.
    #[cold]
    fn without_what_it_may_mend(&self, before: &Before, e: Diagnostic) -> Diagnostic {
        let stands = |other: &Diagnostic, awaits_run: bool| {
            other.is_certain() || !awaits_run && !self.decl.further.may_mend(other)
        };
        let noted = |other: &Diagnostic| stands(other, other.awaits_run());
        let told = |other: &Diagnostic| stands(other, other.told_if_run());
        let mut others = self.attempt.branch_errors.borrow_mut();
        let own = others.get_mut(before.branch_errors..).unwrap_or_default();
        self.decl.both_branches.not_run(
            (own.iter()
                .flat_map(|other| std::iter::once(other).chain(other.beside())))
            .chain(e.beside())
            .filter(|other| !told(other)),
        );
        drop_errors(own, |other| !noted(other), |other| !told(other));
        e.keep_beside_for(noted, told)
    }

    pub(crate) fn before_check(&self) -> Before {
        Before {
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
        }
    }

    /// Takes what the check since `before`, which failed, left for messages.
    pub(crate) fn set_aside(&mut self, before: &Before) -> Aside {
        let budget = &self.kernel.machine.budget;
        Aside {
            ran_out: (
                budget.take_ran_out_in(),
                budget.take_too_large(),
                budget.take_deepest(),
            ),
            branches: (self.attempt.branch_errors.borrow_mut()).split_off(before.branch_errors),
            warnings: self.unit.warnings.split_off(before.warnings),
            lambda_warnings: (self.attempt.lambda_warnings.borrow_mut())
                .split_off(before.lambda_warnings),
            mentioned: self.decl.failed_mentioned.get(),
            stuck: self.stuck_goals(&self.decl.stuck_on_goal.borrow()),
        }
    }

    /// Puts back what [`Self::set_aside`] took, in place of what a check
    /// since has left.
    pub(crate) fn put_back(&mut self, before: &Before, aside: Aside) {
        self.unit.warnings.truncate(before.warnings);
        self.unit.warnings.extend(aside.warnings);
        {
            let mut lambda = self.attempt.lambda_warnings.borrow_mut();
            lambda.truncate(before.lambda_warnings);
            lambda.extend(aside.lambda_warnings);
            let mut branches = self.attempt.branch_errors.borrow_mut();
            branches.truncate(before.branch_errors);
            branches.extend(aside.branches);
        }
        self.decl.failed_mentioned.set(aside.mentioned);
        self.restore_stuck_goals(&aside.stuck);
        let budget = &self.kernel.machine.budget;
        budget.set_ran_out_in(aside.ran_out.0);
        budget.set_too_large(aside.ran_out.1);
        budget.set_deepest(aside.ran_out.2);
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
    pub(crate) fn forget_check(&mut self, before: &Before) {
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
