//! Finding proofs for `[auto x : P]` arguments (DESIGN.md §6).
//!
//! When an auto argument is inserted, the elaborator records an obligation and
//! carries on. Once the declaration has been elaborated, so unification has
//! worked out as much as it can, each obligation is proved, in this order:
//!
//! 1. a hypothesis in scope whose type is `P` (e.g. the `h` in
//!    `if h : d != 0 then n / d else 0`);
//! 2. a decision procedure for `P`: any definition marked `instance` whose
//!    result type is `Decidable …` (D163), trying the most recently defined
//!    first (so a file's own procedures take priority over the prelude's).
//!    An equation none of them decides is decided through its type's
//!    `DecEq` instance (`interfaces::decide_eq`, docs/proposals/interfaces.md
//!    §5.12, §5.16). Only definitions that
//!    are already checked, and, in the same module, written above the use:
//!    declarations may be checked out of source order
//!    (docs/proposals/mutual-recursion.md §8.1), and one waiting for its
//!    dependencies isn't available yet. That's a deliberate limitation;
//!    passing a procedure explicitly makes it a dependency, checked first. Its arguments are found by unification, and any
//!    `Decidable` or auto arguments it needs are found recursively, one
//!    deeper each time, up to `MAX_DEPTH`. It's run at
//!    compile time, and its test must be `True`. The proof is then `d.sound
//!    rfl`, which the kernel re-checks by computing `d`'s test itself.
//!
//! Between 1 and 2, a lexicographic `decreasing` obligation, `Nat.LexLess a1
//! a2 b1 b2`, is split: `a1 < b1`, or else `a1` the same as `b1` and `a2 <
//! b2`, each proved this same way (docs/proposals/well-founded-recursion.md,
//! stage 3d); `Nat.LexLess3` and `Nat.LexLess4` likewise, part by part.
//!
//! A goal that computing doesn't decide is then tried against the decision
//! procedures again as written, its calls matched by their arguments
//! (`Nat.pow 2 (Succ k) ≠ 0` before it computes to `Nat.pow 2 k * 2 ≠ 0`),
//! and then proved from the facts in scope where that's quick: `d ≠ 0` from
//! a fact `Succ k ≤ d`, `Nat.toInt d ≠ 0` from `d ≠ 0`, and, in a module that
//! loads `arithmetic`'s library, an arithmetic goal by `arithmetic` within a small
//! budget (`from_facts`; where the module writes no `arithmetic` itself, and
//! for a goal with an `if` in it, only in the second check of what fails
//! without, `by_arithmetic_further`). Last, the parts of the facts in scope are facts
//! too, each as in 1 or as `Succ k ≤ d` (`from_hypothesis_parts`): the
//! sides of a conjunction (`h: b ≠ 0 ∧ c ≠ 0`, or the proof an `if b != 0
//! && c != 0` gives its branch), and what a test fact reads as
//! (docs/proposals/bool-as-proposition.md §9: `h: (b != 0 && c != 0) =
//! True` as `b ≠ 0 ∧ c ≠ 0`), taken apart in turn. Failing that, a context
//! that contradicts itself proves anything: `e = True` beside `e = False`, or
//! an equation of different constructors (`cases`' closer, `by_contradiction`).
//! Last of all, a goal with parts is proved from them, each by this same
//! search one level deeper (`by_parts`): `p ∧ q` from `p` and `q`, and an
//! equation of one constructor's applications from its fields' equations.
//!
//! An obligation whose type is an interface applied to a type is an instance
//! to find instead (`interfaces.rs`, docs/proposals/interfaces.md §5.5).
//! One may have to wait, until solving others has said more about its type
//! or its candidates; obligations are retried in rounds while a round makes
//! progress.
//!
//! The order in which a declaration's unknowns are settled. While it is
//! elaborated: an explicit argument is checked where it is written; a
//! default argument is filled in where its call is elaborated; an instance
//! whose type is known when its argument is inserted is found there, and
//! the checks an application queued are resumed at its end (`queue.rs`, W1).
//! Everything else is left to the obligations loop
//! ([`Elaborator::solve_obligations_until_stuck`]), run before helpers are
//! lifted and at the end of each part of the declaration. A round takes the
//! obligations in the order they were made: an instance is found or waits;
//! a proof is searched for. An instance found may make obligations for its
//! own arguments, which join the next round, so a proof written after an
//! instance argument can come before the instances that one is built from.
//! With no obligations left, the queued checks whose unknown is solved are
//! resumed (W3), then the row comparisons put aside, then the waiting
//! obligations go round again; defaults (a literal's type, a record
//! literal's) are applied only once all of that has stopped, one at a time,
//! with the loop after each (W4).
//!
//! So a proof's proposition may mention what the loop hasn't reached: an
//! instance's argument not found yet, or the placeholder of a queued check
//! (a getter section waiting for its record's type). The search is still
//! run at once, and a proof found is kept, as it holds whatever the unknown
//! turns out to be. One that fails as stuck (`Kind::StuckGoal`), or that no
//! procedure decides (`Kind::NoInstance`), while its
//! proposition mentions such an unknown waits instead, as an instance does
//! (a proof only: data the search finds, a decision or an `[auto k: Nat]`,
//! doesn't wait, since which value is found is part of the program):
//! what the search did is undone, and it is searched for once more, in the
//! first round in which its proposition mentions none. That second search
//! is its last, found or not, so there are two at most, however deep the
//! instances nest; a round in between costs one read of the proposition.
//! If the loop stops with it still waiting, the error of its first search
//! is reported.
//! A proposition found false is reported at once: no unknown would have
//! made it true. Waiting ends with the loop that began it, so a default
//! doesn't settle a waiting proof.
//!
//! A variable in scope may have a type nothing has said yet: in `[1, 2].map
//! (k => small k 1)`, `k`'s is said by the literals' default. Unifying it
//! with a proposition always works, so taking `k` for the proof would be a
//! guess ([`OpenTypes`]). A search that comes to such a variable waits too,
//! past the loop and through the defaults, since they may say the type. Only
//! where nothing is left that could (`Elaborator::solve_obligations_to_the_end`)
//! is the variable taken, which then says its type.
//!
//! A body that fails may be elaborated again another way
//! (`Elaborator::with_local_retries`: with the literals of a named
//! condition settled first, say). A proof that waits and is then found
//! makes the first way succeed, so that one's term is the body's, as it is
//! for any body that needs no second way.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::rc::Rc;

use stitchwort_core::collections::HashSet;
use stitchwort_core::globals::State;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, conv, force, force_solved, is_folded, unfold_folded};
use stitchwort_core::{DataId, DefId, Ev, Icit, Name, ProofMark, ResourceError, Term, Value};
use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::case_path::CasePath;
use crate::check::{Ctx, builtin_ctor, builtin_data, builtin_def};
use crate::decided_form::Goal;
use crate::false_part::Step;
use crate::further::Check;
use crate::interfaces::{self, Attempt};
use crate::met::Met;
use crate::module::Phase;
use crate::reads::Ask;
use crate::state::AutoArithmetic;
use crate::unread::{Against, Named, read_fact};
use crate::{Elaborator, Global};

type Result<T> = std::result::Result<T, Diagnostic>;

/// What one level of dependence between decision procedures costs.
const LEVEL: usize = 256;

/// How deep decision procedures may depend on each other: eight levels. A
/// procedure that needs the decision of a smaller part of its own proposition
/// (`Decidable.orElse` on `a ∨ rest`, which membership in a literal list unfolds
/// to) costs 1 instead of `LEVEL`, so such a chain may be a couple of
/// thousand steps long and the search is still bounded.
const MAX_DEPTH: usize = 8 * LEVEL;

/// The most steps one try of a proof with the equations of the `match`es
/// around it takes ([`Obligation::wants_equation_of`]).
const EQUATION_STEPS: u64 = 4_000_000;

/// What an automatic argument is for, named when its proof fails.
#[derive(Clone, Debug)]
pub enum Wanted {
    /// An argument of this call: "so `f` can't be called".
    Call(Called),
    /// A proof field left out of a record literal: "so `field` can't be
    /// filled".
    Field(String),
}

/// The call an automatic argument is for, and which of its arguments it is.
#[derive(Clone, Copy, Debug)]
pub struct Called {
    pub to: stitchwort_core::DefId,
    /// The parameter's place among all of the definition's.
    pub place: usize,
}

/// An auto argument still to be proved: the metavariable standing for it, its
/// type, and the context it was created in.
#[derive(Clone)]
pub struct Obligation {
    pub env: Vec<Value>,
    pub types: Vec<Value>,
    pub names: Vec<Name>,
    /// The context's types as written (`Ctx::written`): with gluing off,
    /// a test fact's type has its calls unfolded, and the reader starts
    /// from the type as written to read it by its function (`reading.rs`).
    pub written: Vec<Option<crate::dot::Written>>,
    /// The names in scope there (`Ctx::scope`), so a message names the
    /// variables as the arm that asked for the proof does.
    pub scope: Vec<(String, usize)>,
    pub goal: Value,
    pub meta: Term,
    pub span: Span,
    /// The obligation tree it belongs to (an obligation and the
    /// prerequisites finding its instance created), whose step budget it
    /// spends: the first one's metavariable.
    pub tree: usize,
    /// What the argument is for, named in a message if the proof fails.
    pub call: Option<Wanted>,
    /// A note for the message if no instance is found: where the goal came
    /// from, when that isn't the code at `span` itself (an interface's
    /// `auto` parameter, `data_auto.rs`).
    pub note: Option<String>,
    /// Set where it was asked for in the right side of a proposition's `∧`
    /// or `∨`.
    pub beside: Option<Rc<Beside>>,
    /// The scrutinees of the unnamed `match`es around it
    /// ([`Ctx::unnamed_scrutinees`]).
    pub(crate) unnamed: Vec<crate::check::ArmScrutinee>,
}

/// An obligation the queue won't be able to prove
/// ([`Elaborator::unprovable_since`]).
pub(crate) struct Unprovable {
    /// The obligation's own.
    pub span: Span,
    pub error: Diagnostic,
}

impl Obligation {
    /// The context it was created in.
    pub(crate) fn context<'e>(&self, e: &'e Elaborator) -> Ctx<'e> {
        let mut cx = Ctx::from_parts(
            e,
            self.env.clone(),
            self.types.clone(),
            self.names.clone(),
            self.span,
        );
        cx.set_written_scope(self.written.clone(), self.scope.clone());
        cx.auto_call = self.call.clone();
        cx.auto_beside = self.beside.clone();
        cx
    }

    /// Whether it is for a proof, not data: `cx` is its context.
    pub(crate) fn is_proof(&self, cx: &Ctx) -> bool {
        cx.mark_of_type(&self.goal) == stitchwort_core::ProofMark::Proof
    }

    /// Notes, where it can't be proved, that the equation of a `match` around
    /// it may do it, though its goal doesn't mention what is matched on: the
    /// second check asks that `match` for it ([`crate::further`],
    /// `matching::made_wants_equation`).
    fn note_unproved(&self, cx: &Ctx) {
        if self.unnamed.is_empty() || !self.is_proof(cx) {
            return;
        }
        let further = &cx.e.decl.further;
        match further.check() {
            Check::First => {
                further.allowed(self.span, 0, 0);
            }
            Check::Second => further.tried(self.span, false, 0),
            Check::Outside => {}
        }
    }

    /// For an obligation that isn't proved as it is, in the second check:
    /// whether the hidden equations of the unnamed `match`es around it prove
    /// it, and those of the scrutinees at `spans` are needed for that. `cx`
    /// is its context.
    pub(crate) fn wants_equation_of(&self, cx: &mut Ctx, spans: &[Span]) -> Result<bool> {
        let (ours, others): (Vec<_>, Vec<_>) =
            (self.unnamed.iter().cloned()).partition(|u| spans.contains(&u.2));
        let total = crate::known_arms::steps(cx.e);
        if ours.is_empty() {
            return Ok(false);
        }
        let Some(work) = (cx.e.decl.further).allowed(self.span, total, EQUATION_STEPS) else {
            return Ok(false);
        };
        let limits = crate::omega::try_limits(work);
        let prove = |cx: &mut Ctx| Ok(self.prove_in(cx, false)?.is_none());
        let before = cx.g().machine.budget.total_work();
        let wants = crate::omega::proves_with_equations(cx, &self.unnamed, limits, prove)?
            && (others.is_empty()
                || !crate::omega::proves_with_equations(cx, &others, limits, prove)?);
        let took = cx.g().machine.budget.total_work() - before;
        (cx.e.decl.further).tried(self.span, wants, took);
        Ok(wants)
    }

    /// Searches for its proof in `cx`, its context, and with `keep` solves
    /// its metavariable with the one found, or gives the search's error,
    /// with nothing changed.
    pub(crate) fn prove_in(&self, cx: &mut Ctx, keep: bool) -> Result<Option<Diagnostic>> {
        let mut failure = None;
        crate::undo::transaction(cx, |cx| {
            match prove(cx, &self.goal, 0) {
                Err(e) if !crate::undo::fatal(&e) => failure = Some(e),
                Err(e) => return Err(e),
                Ok(proof) => {
                    let proof = cx.eval(&proof)?;
                    let placeholder = cx.eval(&self.meta)?;
                    if cx.unify(&placeholder, &proof)? && keep {
                        return Ok(Some(()));
                    }
                }
            }
            Ok(None::<()>)
        })?;
        Ok(failure)
    }
}

/// Kept in a [`Ctx`] while a proof is searched for that can still wait: a
/// variable whose type nothing has said yet (a lambda's parameter, whose
/// type an argument beside it or a default says) fits any proposition, so
/// taking it would only guess its type. The search stops at one it would
/// take, and sets this.
#[derive(Clone)]
pub(crate) struct OpenTypes(Rc<Cell<bool>>);

/// The error of a search stopped by [`OpenTypes`]. Not reported: such a
/// proof is searched for again.
fn untyped_error(cx: &Ctx) -> Diagnostic {
    cx.error(
        "E-AUTO-STUCK",
        "a variable's type isn't known yet",
        "needed for this",
    )
    .with_kind(Kind::StuckGoal)
}

/// The unknown `ob` is to solve.
pub(crate) fn own_unknown(ob: &Obligation) -> Option<usize> {
    match ob.meta.spine().0 {
        Term::Meta(m) => Some(*m),
        _ => None,
    }
}

/// What rendering error messages has marked the declaration with
/// (`Decl::failed_mentioned`, `Decl::stuck_on_goal`). A snapshot doesn't
/// hold them: an error that is passed on after its attempt is undone keeps
/// its marks. One that is dropped takes them with it ([`crate::undo::attempt`]),
/// and a search whose error is set aside takes them off, and sets them where
/// that error is reported.
#[derive(Clone, Default)]
pub(crate) struct Marks {
    failed_mentioned: bool,
    stuck_on_goal: Vec<DefId>,
}

impl Marks {
    /// The marks now.
    pub(crate) fn of(e: &Elaborator) -> Marks {
        Marks {
            failed_mentioned: e.decl.failed_mentioned.get(),
            stuck_on_goal: e.decl.stuck_on_goal.borrow().clone(),
        }
    }

    /// Whether there are none.
    pub(crate) fn none(&self) -> bool {
        !self.failed_mentioned && self.stuck_on_goal.is_empty()
    }

    /// Puts these back, giving those there since.
    pub(crate) fn put_back(self, e: &Elaborator) -> Marks {
        Marks {
            failed_mentioned: e.decl.failed_mentioned.replace(self.failed_mentioned),
            stuck_on_goal: e.decl.stuck_on_goal.replace(self.stuck_on_goal),
        }
    }

    /// Adds these to the declaration's.
    pub(crate) fn set(self, e: &Elaborator) {
        if self.failed_mentioned {
            e.decl.failed_mentioned.set(true);
        }
        let mut stuck = e.decl.stuck_on_goal.borrow_mut();
        stuck.extend(self.stuck_on_goal);
        stuck.sort_by_key(|id| id.0);
        stuck.dedup();
    }
}

/// The `∧` or `∨` of propositions whose right side asked for an automatic
/// argument. Its sides are propositions on their own, so the right side is
/// checked without the left (docs/proposals/named-conditions.md).
#[derive(Clone)]
pub struct Beside {
    /// The left side.
    pub left: Value,
    /// `∧`, not `∨`.
    pub and: bool,
    /// Whether it is the condition of an `if h: …`.
    pub named: bool,
    /// Whether the right side would know the left sides, this one and
    /// `outer`'s, if the condition had no name
    /// (`silent::known_without_name`).
    pub known_without_name: bool,
    /// For a `Bool` test `!(…)` on the left of `&&` or `||`, which tells
    /// the right side nothing: its outcome there, `left = True` or `left =
    /// False`.
    pub negated: Option<Value>,
    /// The left sides of the `∧`s and `∨`s this one is in the right side
    /// of, nearest first, each with whether it is an `∧`: for the third
    /// side of `a ∧ b ∧ c`, whose own left is `b`, this has `a`.
    pub outer: Vec<(Value, bool)>,
}

impl Elaborator {
    /// Proves every outstanding obligation, and finds every instance. An
    /// instance that can't be found yet waits; the waiting ones are retried
    /// while anything else gets solved, and reported once nothing does.
    pub(crate) fn solve_obligations(&self) -> Result<()> {
        match self.solve_obligations_to_the_end()? {
            None => Ok(()),
            Some(stuck) => {
                // Reported: nothing is left waiting.
                self.attempt.obligations.borrow_mut().clear();
                Err(stuck)
            }
        }
    }

    /// [`Elaborator::solve_obligations`], except that when the instances
    /// still waiting stop making progress they're kept, to be retried, and
    /// the error that would be reported is returned instead: at the end of a
    /// declaration a row unknown defaulted to the empty row may yet settle
    /// them (`Elaborator::settle_rows`, D1123).
    ///
    /// A search that would take a variable whose type nothing has said yet
    /// as the proof ([`OpenTypes`]) is kept the same way: what says the type
    /// may be a default still to come.
    pub(crate) fn solve_obligations_until_stuck(&self) -> Result<Option<Diagnostic>> {
        self.solve_obligations_in_rounds(false)
    }

    /// [`Elaborator::solve_obligations_until_stuck`] where nothing later
    /// says a variable's type: a variable whose type is still open then is
    /// taken as the proof it can be, which says its type.
    pub(crate) fn solve_obligations_to_the_end(&self) -> Result<Option<Diagnostic>> {
        self.solve_obligations_in_rounds(true)
    }

    fn solve_obligations_in_rounds(&self, to_the_end: bool) -> Result<Option<Diagnostic>> {
        // Each with why it waits, but for an instance whose type is unknown:
        // that is told of only if it is reported.
        let mut waiting: Vec<(Obligation, Option<Diagnostic>)> = Vec::new();
        // The proofs that have waited ([`Elaborator::proof_waits`]), by
        // their unknown, each with the error of its one search so far and
        // what rendering that error marked the declaration with.
        let mut searched: BTreeMap<usize, (Diagnostic, Marks)> = BTreeMap::new();
        // The unknowns of the proofs waiting for a variable's type.
        let mut untyped: BTreeSet<usize> = BTreeSet::new();
        // Those of them that may take the variable as it is.
        let mut may_take: BTreeSet<usize> = BTreeSet::new();
        let mut progress = false;
        loop {
            let obligations = std::mem::take(&mut *self.attempt.obligations.borrow_mut());
            if obligations.is_empty() {
                // Queued checks whose unknown is solved now (`queue.rs`,
                // W3): they may make obligations.
                if self.resume_setting_aside(&mut waiting)? {
                    progress = true;
                    continue;
                }
                // Row comparisons put aside: one that's settled now is
                // progress.
                if self.retry_rows()? {
                    progress = true;
                }
                if waiting.is_empty() {
                    return Ok(None);
                }
                let first = (waiting.iter())
                    .position(|(ob, _)| own_unknown(ob).is_some_and(|m| untyped.contains(&m)));
                if !progress && let Some(first) = first {
                    if !to_the_end {
                        let stuck = waiting.swap_remove(first);
                        let why = self.waits_because(&stuck.0, stuck.1)?;
                        let mut kept = self.attempt.obligations.borrow_mut();
                        kept.push(stuck.0);
                        kept.extend(waiting.into_iter().map(|(ob, _)| ob));
                        return Ok(Some(why));
                    }
                    // One at a time: the type it says may be what another
                    // waits for.
                    let m = own_unknown(&waiting[first].0);
                    untyped.retain(|n| Some(*n) != m);
                    may_take.extend(m);
                    progress = true;
                }
                if !progress {
                    // A proof's error first, and as an error: its search
                    // was the one that failed; the instances beside it only
                    // wait.
                    let proof = waiting.iter().find_map(|(ob, _)| match ob.meta.spine().0 {
                        Term::Meta(m) => searched.remove(m),
                        _ => None,
                    });
                    if let Some((error, marks)) = proof {
                        marks.set(self);
                        return Err(error);
                    }
                    let stuck = waiting.swap_remove(0);
                    let why = self.waits_because(&stuck.0, stuck.1)?;
                    let mut kept = self.attempt.obligations.borrow_mut();
                    kept.push(stuck.0);
                    kept.extend(waiting.into_iter().map(|(ob, _)| ob));
                    return Ok(Some(why));
                }
                progress = false;
                self.attempt
                    .obligations
                    .borrow_mut()
                    .extend(waiting.drain(..).map(|(ob, _)| ob));
                continue;
            }
            let mut obligations = obligations.into_iter();
            while let Some(ob) = obligations.next() {
                if let Some((interface, arg)) = interfaces::interface_goal(self, &ob.goal)? {
                    // Every default taken comes round to all that wait, so a
                    // long definition asks this of each of its numerals once
                    // for every other: cheaply, with no message.
                    let why = match self.type_unknown(&ob, &arg)? {
                        true => None,
                        false => match self.instance_attempt(&ob, interface, &arg)? {
                            Attempt::Solved => {
                                progress = true;
                                continue;
                            }
                            Attempt::Wait(why) => Some(why),
                        },
                    };
                    (self.session.instance_waits).set(self.session.instance_waits.get() + 1);
                    waiting.push((ob, why));
                    continue;
                }
                let mut cx = ob.context(self);
                let placeholder = cx.eval(&ob.meta)?;
                if !matches!(
                    force(&cx.g(), placeholder.clone())?,
                    Value::Neutral(Head::Meta(_), _)
                ) {
                    continue; // already determined by unification
                }
                let own = own_unknown(&ob);
                let mut goal = ob.goal.clone();
                // Whether this is its second search, which is its last:
                // a proof waits once, whatever a failed search leaves.
                let mut again = false;
                if let Some(m) = own.filter(|m| searched.contains_key(m)) {
                    // Computed again: what was stuck on an unknown solved
                    // since computes now.
                    goal = cx.eval(&cx.quote_folded(&goal)?)?;
                    let others =
                        (obligations.as_slice().iter()).chain(waiting.iter().map(|w| &w.0));
                    if self.proof_waits(&cx, &goal, own, others)? {
                        let why = searched[&m].0.clone();
                        waiting.push((ob, Some(why)));
                        continue;
                    }
                    again = true;
                }
                let before = crate::undo::Snapshot::take(&cx);
                let marks = Marks::of(self);
                let open = Rc::new(Cell::new(false));
                if own.is_some_and(|m| !may_take.contains(&m)) {
                    cx.open_types = Some(OpenTypes(open.clone()));
                }
                let proved = crate::queue::counted_search(
                    &mut cx,
                    &goal,
                    crate::queue::Search::Auto,
                    |cx| prove(cx, &goal, 0),
                );
                if open.get()
                    && let Some(m) = own
                    && !matches!(&proved, Err(e) if crate::undo::fatal(e))
                {
                    before.restore(&mut cx);
                    marks.put_back(self);
                    // Progress only where it is new, so that the rounds end.
                    progress |= untyped.insert(m);
                    let why = untyped_error(&cx);
                    waiting.push((ob, Some(why)));
                    continue;
                }
                progress = true;
                if let Some(m) = own {
                    untyped.remove(&m);
                    searched.remove(&m);
                }
                let proof = match proved {
                    Ok(proof) => proof,
                    Err(e) => {
                        let e = crate::decreasing::explain_obligation(&mut cx, &ob.goal, e);
                        // Its `if` was checked again with the test's fact,
                        // which proved this and failed further on.
                        let failed = (ob.span, e.message.clone());
                        let retried = cx.e.decl.if_retry_failed.borrow().get(&failed).cloned();
                        let e = match retried {
                            Some(further) if !crate::undo::fatal(&e) => further,
                            _ => e,
                        };
                        let e = unsettled(&cx, &goal, e);
                        // Stuck on what the loop has still to settle: it
                        // waits for that, with this error if it never is.
                        // Only a proof: for data (a decision, `[auto k:
                        // Nat]`) which value is found matters, and the
                        // construct that asked may find it another way
                        // from this failure (an `if`'s test, checked again).
                        // No procedure's statement fits: one may, once the
                        // unknown is settled.
                        let undecided = matches!(e.kind, Kind::StuckGoal | Kind::NoInstance);
                        if undecided
                            && !again
                            && let Some(m) = own
                            && ob.is_proof(&cx)
                        {
                            let others =
                                (obligations.as_slice().iter()).chain(waiting.iter().map(|w| &w.0));
                            if self.proof_waits(&cx, &goal, own, others)? {
                                before.restore(&mut cx);
                                // The message isn't reported yet: what
                                // rendering it marked goes with it.
                                let marked = marks.put_back(self);
                                searched.insert(m, (e.clone(), marked));
                                waiting.push((ob, Some(e)));
                                continue;
                            }
                        }
                        if undecided {
                            ob.note_unproved(&cx);
                        }
                        return Err(e);
                    }
                };
                let proof_value = cx.eval(&proof)?;
                if !cx.unify(&placeholder, &proof_value)? {
                    return Err(cx.error(
                        "E-AUTO",
                        "internal error: a found proof doesn't fit",
                        "here",
                    ));
                }
            }
        }
    }
}

impl Elaborator {
    /// Whether the instance obligation `ob`, about the type `arg`, waits
    /// because nothing says yet what `arg` is, as [`interfaces::attempt`]
    /// would find.
    fn type_unknown(&self, ob: &Obligation, arg: &Value) -> Result<bool> {
        let g = self.ev();
        let open = own_unknown(ob).is_some_and(|m| g.meta_solution(m).is_none());
        Ok(open && matches!(force(&g, arg.clone())?, Value::Neutral(Head::Meta(_), _)))
    }

    /// One try at finding the instance that `ob` asks for.
    fn instance_attempt(
        &self,
        ob: &Obligation,
        interface: stitchwort_core::DataId,
        arg: &Value,
    ) -> Result<Attempt> {
        let mut cx = Ctx::from_parts(
            self,
            ob.env.clone(),
            ob.types.clone(),
            ob.names.clone(),
            ob.span,
        );
        cx.auto_call = ob.call.clone();
        cx.auto_beside = ob.beside.clone();
        interfaces::attempt(&mut cx, ob, interface, arg)
    }

    /// The error of `ob`, which waits: `why`, or where that was left out
    /// ([`Self::type_unknown`]), what a try at it says.
    fn waits_because(&self, ob: &Obligation, why: Option<Diagnostic>) -> Result<Diagnostic> {
        if let Some(why) = why {
            return Ok(why);
        }
        let (interface, arg) =
            interfaces::interface_goal(self, &ob.goal)?.expect("only an instance has no error yet");
        match self.instance_attempt(ob, interface, &arg)? {
            Attempt::Wait(why) => Ok(why),
            Attempt::Solved => unreachable!("the type is unknown"),
        }
    }

    /// Whether `goal`, the proposition of the proof obligation whose unknown
    /// is `own`, in its context `cx`, mentions something the obligations
    /// loop has still to settle: a queued check's placeholder or the
    /// unknown it waits on ([`crate::queue::pending`]), or the unknown of
    /// another obligation not solved yet, among `others` (the rest of the
    /// round and those waiting) and those made since the round began. A
    /// proof stuck on one of these may be decided once it is settled.
    fn proof_waits<'o>(
        &self,
        cx: &Ctx,
        goal: &Value,
        own: Option<usize>,
        others: impl Iterator<Item = &'o Obligation>,
    ) -> Result<bool> {
        let g = cx.g();
        let mut pending = crate::queue::pending(cx)?;
        let mut note = |ob: &Obligation| {
            if let Term::Meta(m) = ob.meta.spine().0
                && Some(*m) != own
                && g.meta_solution(*m).is_none()
            {
                pending.insert(*m);
            }
        };
        others.for_each(&mut note);
        self.attempt.obligations.borrow().iter().for_each(&mut note);
        if pending.is_empty() {
            return Ok(false);
        }
        let term = interfaces::scanned(cx, goal)?;
        let term = self.zonk_keeping(&term, cx.level(), &|_| true)?;
        Ok(term
            .subterms()
            .any(|(t, _)| matches!(t, Term::Meta(m) if pending.contains(m))))
    }

    /// [`Elaborator::resume_from`] the start, with the obligations `waiting`
    /// to be retried in [`Attempt::set_aside`](crate::state::Attempt) while
    /// it runs, and back in `waiting` after, in order, failing or not.
    fn resume_setting_aside(
        &self,
        waiting: &mut Vec<(Obligation, Option<Diagnostic>)>,
    ) -> Result<bool> {
        let base = self.attempt.set_aside.borrow().len();
        let mut whys = Vec::with_capacity(waiting.len());
        {
            let mut aside = self.attempt.set_aside.borrow_mut();
            for (ob, why) in waiting.drain(..) {
                aside.push(ob);
                whys.push(why);
            }
        }
        let resumed = self.resume_from(0);
        let back = self.attempt.set_aside.borrow_mut().split_off(base);
        waiting.extend(back.into_iter().zip(whys));
        resumed
    }

    /// The unknowns before `end` that outstanding obligations for proofs are to
    /// solve. Not those for data: which value is found matters, and a later line
    /// may fix it.
    pub(crate) fn proofs_waiting_before(&self, end: usize) -> Vec<usize> {
        (self.attempt.obligations.borrow().iter())
            .filter_map(|ob| match ob.meta.spine().0 {
                Term::Meta(m) if *m < end && ob.is_proof(&ob.context(self)) => Some(*m),
                _ => None,
            })
            .collect()
    }

    /// Tries to prove the outstanding obligations whose metavariable is one
    /// of `wanted`, now rather than once the declaration is elaborated:
    /// `rewrite` needs to see the proof it would abstract over. One that
    /// can't be proved yet is left for later, unchanged. Whether any was
    /// proved.
    pub(crate) fn prove_now(&self, wanted: &dyn Fn(usize) -> bool) -> Result<bool> {
        let pending: Vec<_> = self
            .attempt
            .obligations
            .borrow()
            .iter()
            .filter(|ob| matches!(ob.meta.spine().0, Term::Meta(m) if wanted(*m)))
            .map(|ob| ob.meta.clone())
            .collect();
        let mut proved = false;
        for meta in pending {
            let ob = {
                let obligations = self.attempt.obligations.borrow();
                let id = |t: &Term| match t.spine().0 {
                    Term::Meta(m) => Some(*m),
                    _ => None,
                };
                let Some(ob) = obligations.iter().find(|ob| id(&ob.meta) == id(&meta)) else {
                    continue;
                };
                Obligation {
                    env: ob.env.clone(),
                    types: ob.types.clone(),
                    names: ob.names.clone(),
                    written: ob.written.clone(),
                    scope: ob.scope.clone(),
                    goal: ob.goal.clone(),
                    meta: ob.meta.clone(),
                    span: ob.span,
                    tree: ob.tree,
                    call: ob.call.clone(),
                    note: ob.note.clone(),
                    beside: ob.beside.clone(),
                    unnamed: ob.unnamed.clone(),
                }
            };
            let (goal, span) = (ob.goal.clone(), ob.span);
            let mut cx = Ctx::from_parts(
                self,
                ob.env.clone(),
                ob.types.clone(),
                ob.names.clone(),
                span,
            );
            cx.set_written_scope(ob.written.clone(), ob.scope.clone());
            cx.auto_call = ob.call.clone();
            cx.auto_beside = ob.beside.clone();
            let placeholder = cx.eval(&meta)?;
            if !matches!(
                force(&cx.g(), placeholder.clone())?,
                Value::Neutral(Head::Meta(_), _)
            ) {
                continue;
            }
            if interfaces::interface_goal(self, &goal)?.is_some() {
                self.solve_now(&meta)?;
                let placeholder = cx.eval(&meta)?;
                proved |= !matches!(
                    force(&cx.g(), placeholder)?,
                    Value::Neutral(Head::Meta(_), _)
                );
                continue;
            }
            let solved = crate::undo::attempt(&mut cx, |cx| {
                let proof = prove(cx, &goal, 0)?;
                let proof_value = cx.eval(&proof)?;
                if cx.unify(&placeholder, &proof_value)? {
                    Ok(())
                } else {
                    Err(cx.error("E-AUTO", "a found proof doesn't fit", "here"))
                }
            })?;
            proved |= solved.is_some();
        }
        Ok(proved)
    }
}

impl Elaborator {
    /// How many auto obligations are queued, to ask later about those queued
    /// after this point ([`Elaborator::unprovable_since`]).
    pub(crate) fn obligations_queued(&self) -> usize {
        self.attempt.obligations.borrow().len()
    }

    /// The calls of the proofs lifted to theorems of their own
    /// (`lift::lift_proof`): frozen unknowns until the declaration's helpers
    /// are lifted, after every `[auto]` proof is searched for. In a computing
    /// definition such a call is what a term holds in place of an `[auto]`
    /// argument's proof. Which proof it is changes nothing the term computes
    /// to or equals (rules I and F, docs/core.md), and no search can solve
    /// it, so it leaves no goal or fact open.
    pub(crate) fn lifted_proofs(&self) -> HashSet<usize> {
        (self.attempt.drafts.borrow().iter())
            .filter(|d| d.proof)
            .map(|d| d.meta)
            .collect()
    }

    /// Whether `values`, in `cx`, are as they will be when the queue comes to
    /// an obligation about them: with no unknown but the calls of lifted
    /// proofs, after proving the outstanding obligations they mention (the
    /// bound of an earlier `xs.getLt a`), which the queue does before. What
    /// is proved stays: the caller undoes it. `false` where one of those
    /// can't be proved now, or another unknown is left: nothing can be said
    /// yet. `tried` holds the obligations tried already.
    pub(crate) fn settle<'v>(
        &self,
        cx: &Ctx,
        values: impl IntoIterator<Item = &'v Value>,
        tried: &mut HashSet<usize>,
    ) -> Result<bool> {
        let mut lifted = None;
        for value in values {
            if !interfaces::has_unsolved(cx, value)? {
                continue;
            }
            let lifted = lifted.get_or_insert_with(|| self.lifted_proofs());
            while let Some(m) = interfaces::unsolved_besides(cx, value, &|m| lifted.contains(&m))? {
                if !tried.insert(m) || !self.prove_outstanding(m, tried)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Proves the outstanding obligation `m` stands for, for
    /// [`Elaborator::settle`]: whether it could, now. Not one that is data
    /// (`[auto k: Nat]`): which value is found matters, and a later line may
    /// fix it before the queue would search.
    fn prove_outstanding(&self, m: usize, tried: &mut HashSet<usize>) -> Result<bool> {
        let found = (self.attempt.obligations.borrow().iter())
            .find(|ob| matches!(ob.meta.spine().0, Term::Meta(n) if *n == m))
            .cloned();
        let Some(ob) = found else {
            return Ok(false);
        };
        let mut cx = ob.context(self);
        if interfaces::interface_goal(self, &ob.goal)?.is_some() || !ob.is_proof(&cx) {
            return Ok(false);
        }
        let values = std::iter::once(&ob.goal).chain(cx.types.iter());
        if !self.settle(&cx, values, tried)? {
            return Ok(false);
        }
        let marks = Marks::of(self);
        let failure = ob.prove_in(&mut cx, true)?;
        if failure.is_some() {
            // The queue asks again, and reports it.
            crate::undo::recovered(&cx);
            marks.put_back(self);
        }
        Ok(failure.is_none())
    }

    /// The obligations among `made`, in order, that may be judged now
    /// ([`Elaborator::unprovable_since`], `matching::auto_wants_equation`):
    /// all but those for data that mention an unknown, a proof's included.
    /// A value found early would be kept over the one a later line fixes, so
    /// data isn't settled for. With `keep`, one that mentions only earlier
    /// ones of `made` stays, since those are solved by its turn.
    pub(crate) fn judgeable(&self, made: Vec<Obligation>, keep: bool) -> Result<Vec<Obligation>> {
        if made.iter().all(|ob| ob.is_proof(&ob.context(self))) {
            return Ok(made);
        }
        let mut solved = HashSet::default();
        let mut out = Vec::with_capacity(made.len());
        for ob in made {
            let cx = ob.context(self);
            let instance = interfaces::interface_goal(self, &ob.goal)?.is_some();
            let mut open = instance;
            for value in std::iter::once(&ob.goal).chain(cx.types.iter()) {
                open = open
                    || interfaces::unsolved_besides(&cx, value, &|m| solved.contains(&m))?
                        .is_some();
            }
            if open && !instance && !ob.is_proof(&cx) {
                continue;
            }
            if keep
                && !open
                && let Term::Meta(m) = ob.meta.spine().0
            {
                solved.insert(*m);
            }
            out.push(ob);
        }
        Ok(out)
    }

    /// The first obligation queued since `since`, not an interface's, that
    /// the queue won't be able to prove: each is searched for in the
    /// queue's order, with what it mentions settled first
    /// ([`Elaborator::settle`]). With `keep`, each proof found is kept (the
    /// queue then finds its obligation solved, and doesn't search again);
    /// the caller undoes them with the rest of what it did if it doesn't
    /// keep that. Without, they are dropped at the end, so the queue proves
    /// them as it would have. `None` where each can be proved, or may yet be
    /// (a goal or context that isn't settled, or an error that isn't the
    /// search's): a later step may fill a hypothesis in and make the goal
    /// provable.
    pub(crate) fn unprovable_since(&self, since: usize, keep: bool) -> Result<Option<Unprovable>> {
        Ok(self.judged_since(since, keep)?.0)
    }

    /// Whether every obligation queued since `since` can be proved now, but
    /// an interface's, which reads no fact: `false` where one may yet be
    /// ([`Elaborator::unprovable_since`]). Nothing found is kept.
    pub(crate) fn provable_since(&self, since: usize) -> Result<bool> {
        let (unprovable, all_settled) = self.judged_since(since, false)?;
        Ok(unprovable.is_none() && all_settled)
    }

    /// [`Elaborator::unprovable_since`], and whether each obligation before
    /// that one could be judged.
    fn judged_since(&self, since: usize, keep: bool) -> Result<(Option<Unprovable>, bool)> {
        let new: Vec<Obligation> = self
            .attempt
            .obligations
            .borrow()
            .iter()
            .skip(since)
            .cloned()
            .collect();
        let made = new.len();
        let new = self.judgeable(new, keep)?;
        let mut all_settled = new.len() == made;
        let Some(first) = new.first() else {
            return Ok((None, all_settled));
        };
        let mut outer = Ctx::from_parts(self, Vec::new(), Vec::new(), Vec::new(), first.span);
        let before = (!keep).then(|| crate::undo::Snapshot::take(&outer));
        let mut tried = HashSet::default();
        let mut unprovable = None;
        for ob in new {
            if interfaces::interface_goal(self, &ob.goal)?.is_some() {
                continue;
            }
            let mut cx = ob.context(self);
            let placeholder = cx.eval(&ob.meta)?;
            if !matches!(
                force(&cx.g(), placeholder)?,
                Value::Neutral(Head::Meta(_), _)
            ) {
                continue;
            }
            let values = std::iter::once(&ob.goal).chain(cx.types.iter());
            if !self.settle(&cx, values, &mut tried)? {
                all_settled = false;
                continue;
            }
            let kept = keep || ob.is_proof(&cx);
            if let Some(error) = ob.prove_in(&mut cx, kept)? {
                let error = match keep {
                    true => crate::decreasing::explain_obligation(&mut cx, &ob.goal, error),
                    false => error,
                };
                unprovable = Some(Unprovable {
                    span: ob.span,
                    error,
                });
                break;
            }
        }
        if let Some(before) = before {
            before.restore(&mut outer);
        }
        Ok((unprovable, all_settled))
    }

    /// [`Elaborator::unprovable_since`], as `cases then t` asks it of `t`:
    /// a `t` whose `[auto]` arguments fail in the context as it is, such as
    /// one tried before the split that settles them, mustn't close the case
    /// (SW-7005). A goal or context that isn't settled is skipped.
    pub(crate) fn failing_obligation(&self, from: usize) -> Result<Option<Diagnostic>> {
        Ok(self.unprovable_since(from, false)?.map(|u| u.error))
    }
}

/// The name of a definition called, for a message about its argument.
fn called_name(cx: &Ctx, id: DefId) -> String {
    cx.g().def(id).name().to_string()
}

/// `e`, the error of a search for the proof of `goal`, asked for in `cx`,
/// with what the library says to write instead of the call it is for
/// ([`Ctx::auto_help`]), if the goal is undecided.
///
/// Deciding computes the goal, and on values not known here that may be too
/// large to read back (a hash of a text): the error is then about the goal,
/// at the call. Its kind stays, so that nothing takes it as an answer.
fn unsettled(cx: &Ctx, goal: &Value, mut e: Diagnostic) -> Diagnostic {
    if crate::undo::recoverable(cx, &e) && e.labels.is_empty() {
        e.message = format!(
            "can't decide `{}` here: computing it gives a value too large to write out",
            cx.show(goal)
        );
        e = e
            .with_label(
                cx.span,
                "this is decided as the program is compiled, and it involves values that \
                 aren't known here",
            )
            .with_generic_note("establish it first, with `if h: … then … else …`");
    } else if e.kind != Kind::StuckGoal {
        return e;
    }
    cx.auto_help(e)
}

/// A proof of `goal`. (For an instance, an obligation to find it, solved
/// with the declaration's others.)
pub fn prove(cx: &mut Ctx, goal: &Value, depth: usize) -> Result<Term> {
    #[cfg(feature = "test-bypass")]
    if depth == 0 {
        crate::work_counts::searched();
    }
    let written = goal.clone();
    let goal = force(&cx.g(), goal.clone())?;
    if interfaces::interface_goal(cx.e, &goal)?.is_some() {
        return Ok(crate::check::implicit_arg(cx, Icit::Auto, &goal));
    }
    for level in (0..cx.level()).rev() {
        let ty = cx.types[level].clone();
        // Its type if nothing says it yet, read without a step taken.
        let open = match &ty {
            Value::Neutral(Head::Meta(m), _) if cx.g().meta_solution(*m).is_none() => Some(*m),
            _ => None,
        };
        if let Some(waits) = cx.open_types.clone()
            && matches!(
                force(&cx.g(), ty.clone())?,
                Value::Neutral(Head::Meta(_), _)
            )
        {
            let mut fits = false;
            attempt(cx, |cx| {
                fits = cx.unify(&ty, &goal)?;
                Ok(None::<()>)
            })?;
            if fits {
                waits.0.set(true);
                return Err(untyped_error(cx));
            }
            continue;
        }
        if attempt(cx, |cx| {
            Ok((crate::queue::could_be(cx, &ty, &goal)? && cx.unify(&ty, &goal)?).then_some(()))
        })?
        .is_some()
        {
            if let Some(m) = open {
                cx.e.attempt.guessed_types.borrow_mut().push(m);
            }
            return Ok(Term::Var(cx.level() - 1 - level));
        }
    }
    if let Some(proof) = lex_less(cx, &goal, depth)? {
        return Ok(proof);
    }
    if let Some(decision) = decide_listed_membership(cx, &written, depth)? {
        return from_yes(cx, &written, decision);
    }
    // A membership in a long range is proved from the bounds or not at all:
    // the search below takes it for a disjunction of one equation for each
    // number, and its cost grows with their cube.
    let asked = force_solved(&cx.g(), written.clone())?;
    let range = crate::omega::is_range_member(cx, &asked)?;
    let long_range = crate::omega::long_range(cx, &asked)?;
    if long_range.is_some()
        && cx.e.arithmetic_for_auto() == AutoArithmetic::Yes
        && let Some(proof) = from_bounds(cx, &asked, RANGE_STEPS)?
    {
        return Ok(proof);
    }
    let decided = match &long_range {
        Some(long) => decide_range(cx, long, depth)?,
        None => None,
    };
    let decision = match decided.map_or_else(|| decide(cx, &goal, depth), Ok) {
        Ok(decision) => decision,
        // No decision for a call of a sealed `def … : Prop` of an abstract
        // type's home, which computes to an equation only inside it.
        Err(e) if !crate::undo::fatal(&e) => match closed_sealed(cx, &goal, &written, None)? {
            Some(settled) => return settled,
            None if e.kind == Kind::NoInstance => {
                if let Some(proof) = same_propositions(cx, &goal)? {
                    return Ok(proof);
                }
                return Err(record_made_again(cx, &goal, &e)?.unwrap_or(e));
            }
            None => return Err(e),
        },
        Err(e) => return Err(e),
    };
    let shown = cx.show(if range { &asked } else { &goal });
    match verdict(cx, &decision)? {
        Some(true) => from_yes(cx, &goal, decision),
        Some(false) => Err(false_goal(cx, &goal, &written, None)?),
        _ => {
            if let Some(settled) = closed_sealed(cx, &goal, &written, Some(&decision))? {
                return settled;
            }
            // A goal decided false as written is still left to the steps
            // below: a contradiction among the facts in scope proves it.
            let as_written = match long_range {
                Some(_) => AsWritten::Unknown,
                None => decide_as_written(cx, &goal, depth)?,
            };
            let false_as_written = match as_written {
                AsWritten::Yes(proof) => return Ok(proof),
                AsWritten::No => true,
                AsWritten::Unknown => false,
            };
            let mut left = crate::omega::Left::default();
            if let Some(proof) = from_facts(cx, &goal, &mut left)? {
                return Ok(proof);
            }
            let latest_first: Vec<usize> = (0..cx.level()).rev().collect();
            let Collected {
                parts,
                cut,
                failed: failed_readings,
            } = collect_parts(cx, &latest_first)?;
            if let Some(proof) = from_hypothesis_parts(cx, &goal, &parts)? {
                return Ok(proof);
            }
            if cut && let Some(proof) = AndSides::collect(cx, &latest_first)?.find(cx, &goal)? {
                return Ok(proof);
            }
            if let Some(proof) = crate::literal_facts::prove(cx, &goal)? {
                return Ok(proof);
            }
            let levels: Vec<usize> = (0..cx.level()).collect();
            if let Some(proof) = crate::cases::by_contradiction(cx, &goal, &levels)? {
                return Ok(proof);
            }
            if let Some(proof) = from_rules(cx, &goal, &parts)? {
                return Ok(proof);
            }
            if let Some(proof) = same_sides(cx, &goal)? {
                return Ok(proof);
            }
            if let Some(proof) = same_propositions(cx, &goal)? {
                return Ok(proof);
            }
            let tried = range && long_range.is_some();
            if let Some(proof) = by_arithmetic_further(cx, &asked, range || left.range, tried)? {
                return Ok(proof);
            }
            if false_as_written {
                return Err(false_goal(cx, &goal, &written, None)?);
            }
            match by_parts(cx, &goal, depth)? {
                Parts::Proved(proof) => return Ok(proof),
                Parts::OneStuck(error) => {
                    return Err(error.with_note(format!("it is part of `{shown}`")));
                }
                Parts::NotTried => {}
            }
            if let Some(proof) = either_further(cx, &goal, &parts)? {
                return Ok(proof);
            }
            // Stuck, and what it asks about is a declaration that has an
            // error, known only by its type: this one waits for that error
            // to be fixed, and the report says so, not what didn't compute.
            if let Some(failed) = mentioned_failure(cx, &goal)? {
                stitchwort_core::Shown::note_failed_mentioned(cx.e, failed);
            }
            let for_field = match &cx.auto_call {
                Some(Wanted::Field(field)) => Some(field.clone()),
                _ => None,
            };
            // Inside an unnamed `match` whose equation was bound and still
            // didn't prove it, naming the `match` wouldn't either.
            let named_match_tried =
                cx.e.decl
                    .auto_equation_failed
                    .borrow()
                    .contains_key(&cx.span);
            let how = match depth {
                0 => how_to_write(cx, &goal)?,
                _ => None,
            };
            // Where there is no such advice: a check of a text, on one put
            // together from parts, says which part isn't known, not what
            // the check computed to.
            let spliced = match how {
                None => text_with_variable(cx, &written),
                Some(_) => None,
            };
            // As it is said once it is one of the declaration's errors: a
            // decision's test as the `a == b` it came from.
            let undecided = |cx: &Ctx, computed: bool, shown: &str, before: &str, after: &str| {
                let goal = if range { &asked } else { &goal };
                CasePath::undecided(cx, goal, computed, shown.to_string()).said(cx.e, before, after)
            };
            let cant_decide = |cx: &Ctx| match depth {
                0 => undecided(cx, false, &shown, "can't decide `", "` here"),
                _ => format!("can't decide `{shown}` here"),
            };
            let error = match (&how, &spliced) {
                (Some((label, _)), _) => cx.error("E-AUTO-STUCK", cant_decide(cx), label.as_str()),
                (None, Some(variable)) => {
                    let text = match &cx.auto_call {
                        Some(Wanted::Call(call)) => {
                            format!("the text given to `{}`", called_name(cx, call.to))
                        }
                        _ => "this text".to_string(),
                    };
                    cx.error(
                        "E-AUTO-STUCK",
                        format!("{text} has `{variable}` in it, so it can't be checked here"),
                        format!("`{variable}` isn't known here"),
                    )
                    .with_note(format!(
                        "the check is `{shown}`, and it is made as the program is compiled: \
                         only a text written out in full can pass it"
                    ))
                }
                (None, None) => cx.error(
                    "E-AUTO-STUCK",
                    cant_decide(cx),
                    // Not "it depends on run-time values": `most + 1 ≠ 0` before
                    // `Nat.decAddSuccNotZero` holds for every `most`, but
                    // didn't compute (games/rogue/NOTES.md §2).
                    "it involves values that aren't known here, and computing it doesn't settle it",
                ),
            }
            .with_kind(Kind::StuckGoal);
            // Not inside `cases`, which takes the failure as a sign to split
            // further and has `arithmetic` of its own.
            let written_out = left.cut_short
                && depth == 0
                && cx.cases.is_none()
                && crate::omega::proves_written_out(cx, &goal, cx.span)?;
            let mut error = match how {
                Some((_, note)) => error.with_note(note),
                None if written_out => error.with_note(format!(
                    "`arithmetic` proves it: `auto` stops at a smaller limit. Prove it first, \
                     `let ok: {shown} := arithmetic`"
                )),
                None => error.with_generic_note(if spliced.is_some() {
                    "for a text made while the program runs, test it there, with `if h: … then … \
                     else …`, and say what happens when it fails"
                } else if named_match_tried {
                    "establish it first, with `if h: … then … else …`"
                } else {
                    "establish it first, with `if h: … then … else …` or `match h: … with`"
                }),
            };
            if let Some(field) = for_field {
                error = error.with_note(format!(
                    "it is for the proof field `{field}`, which was left out"
                ));
            }
            if depth == 0 && lacks_arithmetic(cx, &goal, range)? {
                error = error.with_note(format!(
                    "`auto` does no arithmetic in this file, as nothing in it uses `arithmetic`: \
                     if this follows from the facts by arithmetic, prove it first, `let ok: \
                     {shown} := arithmetic`"
                ));
            }
            // What the goal computes to, where that isn't how it is shown
            // (`E-REFL`'s "computing gives" note).
            let computed = cx.show_unfolded(&goal);
            if computed != shown && computed != "…" && spliced.is_none() {
                error = error.with_note(match depth {
                    0 if !range => undecided(cx, true, &computed, "computing it gives `", "`"),
                    _ => format!("computing it gives `{computed}`"),
                });
            }
            if let Some(note) = hidden_name_note(&shown) {
                error = error.with_note(note);
            }
            // A fact whose reading failed to check gave no parts, which may
            // be what the goal needed; the reading's own error says why.
            for (p, fact) in failed_readings.iter().take(MAX_FAILED_NOTES) {
                error = error.with_note(crate::reading::pending_note(cx.e, *p, fact));
            }
            if failed_readings.len() > MAX_FAILED_NOTES {
                error = error.with_note(format!(
                    "and {} more facts whose reading failed to check",
                    failed_readings.len() - MAX_FAILED_NOTES
                ));
            }
            let error = crate::if_line::note_below_step(cx, cx.span, error);
            let error = cx.with_opaque_notes(error, &[&goal]);
            // The `[auto]` call's unnamed `match` was retried with its
            // equation and the proof failed there too. The retry has the
            // equation's facts, so where it ended in an error saying
            // something else at the same place, it got further than this
            // way did, as when it names the one side of a conjunction that
            // is still unproved (SW-7015); it is reported instead.
            if depth == 0
                && let Some(Some(retry)) = cx.e.decl.auto_equation_failed.borrow().get(&cx.span)
                && retry.code == error.code
                && retry.message != error.message
            {
                return Err(retry.clone());
            }
            Err(error)
        }
    }
}

/// A proof of a goal `p ∨ q`, whose sides may be disjunctions too, where the
/// rest of the search failed: from the first side that is a fact in scope or a
/// part of one (`parts`), or by `arithmetic`, which also takes a disjunction in
/// scope apart. Only for a goal that is all known, since a side would settle an
/// unknown one way of several, and only where the definition fails without
/// ([`crate::further::Checks::allowed_alone`]).
#[inline(never)]
fn either_further(cx: &mut Ctx, goal: &Value, parts: &[(Term, Value)]) -> Result<Option<Term>> {
    let or = builtin_data(cx, Builtin::Or)?;
    if !matches!(goal, Value::Data(d, _) if *d == or) || interfaces::has_unsolved(cx, goal)? {
        return Ok(None);
    }
    let (at, total) = (cx.span, crate::known_arms::steps(cx.e));
    let Some(steps) = (cx.e.decl.further).allowed_alone(at, total, RANGE_STEPS) else {
        return Ok(None);
    };
    let before = cx.g().machine.budget.total_work();
    let mut found = by_a_side(cx, or, goal, parts)?;
    if found.is_none() && cx.e.arithmetic_for_auto() != AutoArithmetic::No {
        found = crate::omega::prove_either_for_auto(cx, goal, at, steps)?;
    }
    let took = cx.g().machine.budget.total_work() - before;
    (cx.e.decl.further).tried(at, found.is_some(), took);
    Ok(found)
}

/// How many disjunctions and sides of them [`by_a_side`] looks at.
const MAX_SIDES: usize = 32;

/// A proof of `goal`, a disjunction (`or`), from the first of its sides that is
/// a fact in scope or one of `parts`.
fn by_a_side(
    cx: &mut Ctx,
    or: DataId,
    goal: &Value,
    parts: &[(Term, Value)],
) -> Result<Option<Term>> {
    let mut left = vec![(Vec::new(), goal.clone())];
    for _ in 0..MAX_SIDES {
        let Some((path, side)) = left.pop() else {
            break;
        };
        // The goal itself was looked for already.
        if !path.is_empty()
            && let Some(proof) = a_fact(cx, &side, parts)?
        {
            let side_of = |proof, &c: &usize| Term::ctor(or, c, vec![proof]);
            return Ok(Some(path.iter().rev().fold(proof, side_of)));
        }
        if let Value::Data(d, sides) = force(&cx.g(), side)?
            && d == or
        {
            for (c, side) in sides.iter().enumerate().rev() {
                left.push(([&path[..], &[c]].concat(), side.clone()));
            }
        }
    }
    Ok(None)
}

/// The latest fact in scope that is `goal`, or one of `parts` that is.
fn a_fact(cx: &mut Ctx, goal: &Value, parts: &[(Term, Value)]) -> Result<Option<Term>> {
    for level in (0..cx.level()).rev() {
        let ty = cx.types[level].clone();
        if !matches!(
            force(&cx.g(), ty.clone())?,
            Value::Neutral(Head::Meta(_), _)
        ) && attempt(cx, |cx| Ok(cx.unify(&ty, goal)?.then_some(())))?.is_some()
        {
            return Ok(Some(Term::Var(cx.level() - 1 - level)));
        }
    }
    from_hypothesis_parts(cx, goal, parts)
}

/// What [`by_parts`] found.
enum Parts {
    /// A proof from the parts.
    Proved(Term),
    /// The goal has parts and only some were proved: the first failure, which
    /// names the part that wasn't.
    OneStuck(Diagnostic),
    /// The goal has no parts, or none of them was proved: the goal's own
    /// failure stands.
    NotTried,
}

/// A proof of a goal the rest of the search is stuck on, from its parts,
/// each proved by [`prove`] one level deeper: `p ∧ q` from `p` and `q`,
/// and an equation of two applications of one constructor, `(x1, x2) =
/// (y1, y2)`, from `x1 = y1` and `x2 = y2` by congruence (a field whose
/// sides unify needs no proof). Every part costs `LEVEL`, as a
/// decision's dependence does, so nesting stops at `MAX_DEPTH`. The parts
/// come from the goal after its definitions unfold, so they aren't strictly
/// smaller: the depth bound is what bounds the search, about 2^8 part
/// searches in the worst case. Tried last, so no goal proved another way
/// changes its proof.
fn by_parts(cx: &mut Ctx, goal: &Value, depth: usize) -> Result<Parts> {
    if depth + LEVEL > MAX_DEPTH {
        return Ok(Parts::NotTried);
    }
    let and = builtin_data(cx, Builtin::And)?;
    let mut proved = 0;
    let mut first_failure = None;
    // In one transaction with the parts' proofs: matching the fields may
    // solve unknowns, which a failure must undo.
    let found = attempt(cx, |cx| {
        let shape = match goal {
            Value::Data(d, args) if *d == and && args.len() == 2 => {
                Some(Shape::Conjunction(*d, args.to_vec()))
            }
            Value::Eq(ty, a, b) => {
                match congruence_shape(cx, &ty.clone(), &a.clone(), &b.clone()) {
                    Ok(shape) => shape,
                    Err(e) if crate::undo::fatal(&e) => return Err(e),
                    Err(_) => return Ok(None),
                }
            }
            _ => None,
        };
        let Some(shape) = shape else {
            return Ok(None);
        };
        let parts: Vec<Value> = match &shape {
            Shape::Conjunction(_, sides) => sides.clone(),
            Shape::Congruence { pending, .. } => pending.iter().map(|(_, eq)| eq.clone()).collect(),
        };
        let mut proofs = Vec::new();
        for part in &parts {
            match prove(cx, part, depth + LEVEL) {
                Ok(proof) => {
                    proved += 1;
                    proofs.push(proof);
                }
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(e) => {
                    first_failure.get_or_insert(e);
                }
            }
            if proved > 0 && first_failure.is_some() {
                break;
            }
        }
        if proofs.len() < parts.len() {
            return Ok(None);
        }
        Ok(Some(match &shape {
            Shape::Conjunction(and, _) => Term::ctor(*and, 0, proofs),
            Shape::Congruence {
                ty,
                data,
                ctor,
                left,
                right,
                pending,
            } => match congruence(cx, ty, *data, *ctor, left, right, pending, proofs) {
                Ok(term) => term,
                Err(e) if crate::undo::fatal(&e) => return Err(e),
                Err(_) => return Ok(None),
            },
        }))
    })?;
    Ok(match (found, first_failure) {
        (Some(proof), _) => Parts::Proved(proof),
        (None, Some(error)) if proved > 0 => Parts::OneStuck(error),
        _ => Parts::NotTried,
    })
}

/// A goal [`by_parts`] can take apart.
enum Shape {
    /// `p ∧ q`, with `And`'s id.
    Conjunction(DataId, Vec<Value>),
    /// `C x1 … xn = C y1 … yn` at type `ty`, `C` constructor `ctor` of
    /// `data`, the fields quoted; `pending` has, for each field whose sides
    /// don't unify, its index and the equation `xi = yi` to prove.
    Congruence {
        ty: Term,
        data: DataId,
        ctor: usize,
        left: Vec<Term>,
        right: Vec<Term>,
        pending: Vec<(usize, Value)>,
    },
}

/// The [`Shape::Congruence`] of `a = b` at `ty`: both sides applications of
/// the same constructor of a type without indices whose fields' types don't
/// mention earlier fields (so each field can be replaced on its own), and
/// with some field to prove.
fn congruence_shape(cx: &mut Ctx, ty: &Value, a: &Value, b: &Value) -> Result<Option<Shape>> {
    let g = cx.g();
    let (Value::Ctor(d, c, xs), Value::Ctor(d2, c2, ys)) =
        (force(&g, a.clone())?, force(&g, b.clone())?)
    else {
        return Ok(None);
    };
    let Value::Data(td, params) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    if d != d2 || c != c2 || td != d || xs.len() != ys.len() {
        return Ok(None);
    }
    let data = g.data(d);
    let fields = &data.ctors()[c].fields;
    if fields.len() != xs.len()
        || !data.indices().is_empty()
        || (0..fields.len()).any(|i| stitchwort_core::check::later_types_mention(fields, i))
    {
        return Ok(None);
    }
    let field_types: Vec<Term> = fields.iter().map(|(_, t)| t.clone()).collect();
    let mut pending = Vec::new();
    for (i, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
        let (x, y) = (x.clone(), y.clone());
        if attempt(cx, |cx| Ok(cx.unify(&x, &y)?.then_some(())))?.is_some() {
            continue;
        }
        // No field's type mentions another, so the parameters are its
        // whole context; the earlier fields' places are filled with `x`s.
        let mut env: Vec<Value> = params.to_vec();
        env.extend(xs.iter().take(i).cloned());
        let field_ty = stitchwort_core::value::eval(&cx.g(), &env, &field_types[i])?;
        pending.push((
            i,
            Value::Eq(
                Rc::new(field_ty).into(),
                Rc::new(x).into(),
                Rc::new(y).into(),
            ),
        ));
    }
    if pending.is_empty() {
        return Ok(None);
    }
    let quote = |cx: &Ctx, vs: &[Value]| -> Result<Vec<Term>> {
        vs.iter().map(|v| cx.quote_or_written(v)).collect()
    };
    Ok(Some(Shape::Congruence {
        ty: cx.quote_folded(ty)?,
        data: d,
        ctor: c,
        left: quote(cx, &xs)?,
        right: quote(cx, &ys)?,
        pending,
    }))
}

/// `C x1 … xn = C y1 … yn` from `proofs` of the `pending` fields'
/// equations: from `rfl`, each proof transports the right side's field
/// from `xi` to `yi` in turn (`J (y' p' => C x… = C y1 … y' x…) before pi`).
#[allow(clippy::too_many_arguments)]
fn congruence(
    cx: &Ctx,
    ty: &Term,
    data: DataId,
    ctor: usize,
    left: &[Term],
    right: &[Term],
    pending: &[(usize, Value)],
    proofs: Vec<Term>,
) -> Result<Term> {
    let g = cx.g();
    let under = |t: &Term| -> Result<Term> { Ok(t.shift(&g, 2, 0)?) };
    let left_ctor = Term::ctor(data, ctor, left.to_vec());
    let mut done: Vec<Term> = left.to_vec();
    let mut proof = Term::Refl;
    for ((i, _), pi) in pending.iter().zip(proofs) {
        let mut fields: Vec<Term> = done.iter().map(&under).collect::<Result<_>>()?;
        fields[*i] = Term::Var(1);
        let body = Term::Eq(
            Some(Rc::new(under(ty)?)),
            Rc::new(under(&left_ctor)?),
            Rc::new(Term::ctor(data, ctor, fields)),
        );
        let motive = Term::Lam(
            "y".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "p".into(),
                Icit::Explicit,
                Rc::new(body),
                stitchwort_core::ProofMark::Unknown,
            )),
            stitchwort_core::ProofMark::Unknown,
        );
        proof = Term::transport(
            Rc::new(motive),
            Rc::new(proof),
            Rc::new(pi),
            stitchwort_core::ProofMark::Unknown,
        );
        done[*i] = right[*i].clone();
    }
    Ok(proof)
}

/// `E-AUTO-FALSE` for `goal`, decided false; `written` is the goal before it
/// was forced, for the message.
fn false_goal(
    cx: &mut Ctx,
    goal: &Value,
    written: &Value,
    computed: Option<(&Term, &Term)>,
) -> Result<Diagnostic> {
    let message = match not_in_list(cx, goal)? {
        Some(message) => message,
        None => format!("`{}` is false", cx.show_as_written(written)),
    };
    let message = match &cx.auto_call {
        Some(Wanted::Call(call)) => {
            format!(
                "{message}, so `{}` can't be called",
                called_name(cx, call.to)
            )
        }
        Some(Wanted::Field(field)) => format!("{message}, so `{field}` can't be filled"),
        None => message,
    };
    let mut error = cx
        .error(
            "E-AUTO-FALSE",
            message,
            "this needs a proof that can't exist",
        )
        .with_kind(Kind::FalseGoal);
    if let Some(Wanted::Call(call)) = &cx.auto_call
        && let Some(argument) = crate::check::argument_asked_of(cx, call)
    {
        error.detail_mut().false_of = Some(stitchwort_syntax::FalseOf {
            call: cx.span,
            argument,
        });
    }
    // What each side of an equation computed to, where that isn't what is
    // written: `problem "2026-13-01"` is `Some "the month is 01 to 12"`.
    // Not for a `Bool` test, `(1 <= xs.length) = True`: "is false" says it.
    let (bool, _) = builtin_ctor(cx, Builtin::True)?;
    let test = match goal {
        Value::Eq(ty, _, _) => {
            matches!(force(&cx.g(), (**ty).clone())?, Value::Data(d, _) if d == bool)
        }
        _ => false,
    };
    if let (Value::Eq(_, a, b), false) = (goal, test) {
        let sides = match computed {
            Some((ca, cb)) => [(a, cx.show_term(ca)), (b, cx.show_term(cb))],
            None => [(a, computed_side(cx, a)?), (b, computed_side(cx, b)?)],
        };
        let sealed = computed.is_some();
        for (side, computed) in sides {
            let as_written = cx.show_as_written(side);
            if computed != as_written && computed != "…" {
                let as_written = crate::shown::cut_to(&as_written, COMPUTED_SHOWN);
                let listed = if sealed { None } else { texts_listed(cx, side) };
                error = match listed {
                    Some(listed) => {
                        let note = format!("`{as_written}` is {listed}");
                        // A note that the statement is false shows the
                        // same list, and then this one is dropped.
                        error.detail_mut().listed_sides.push(note.clone());
                        error.with_note(note)
                    }
                    None => error.with_note(format!(
                        "`{as_written}` is `{}`",
                        crate::shown::cut_to(&computed, COMPUTED_SHOWN)
                    )),
                };
            }
        }
    }
    // Which part of a `Bool` test made of several is the false one: for a
    // test asked to be `True`, so one that computed to `False`. One asked
    // to be `False`, or to equal another, has no false part to name.
    if let (Value::Eq(_, a, b), true) = (goal, test)
        && let (_, true_) = builtin_ctor(cx, Builtin::True)?
        && matches!(force(&cx.g(), (**b).clone())?, Value::Ctor(d, c, _) if d == bool && c == true_)
    {
        for note in false_part(cx, a)? {
            error = error.with_note(note);
        }
    }
    // A sealed proposition that computed to a false equation.
    if let (Some((a, b)), false) = (computed, matches!(goal, Value::Eq(..))) {
        let computed = format!("{} = {}", cx.show_term(a), cx.show_term(b));
        error = error.with_note(format!(
            "`{}` is `{}`",
            crate::shown::cut_to(&cx.show_as_written(written), COMPUTED_SHOWN),
            crate::shown::cut_to(&computed, COMPUTED_SHOWN)
        ));
    }
    Ok(error)
}

/// For a `Bool` test that computed to `False`, notes saying which part of it
/// did, where it is made of parts: the first false operand of an `&&` chain,
/// the first item an `all` is false for, and what a check written with
/// `Throw` threw (`(Throw.toOption read).isSome`). The test is followed as
/// written, through the definitions it calls (a `fine` whose body is three
/// rules joined by `&&`), for as long as each step is one of those; an
/// opaque or sealed definition is not looked into. A part found in a
/// definition is shown as the definition writes it, with its parameters'
/// names, since the values it has there would show it already computed.
/// Empty where the test is one part: the message stands without them.
///
/// Following it computes the parts again, after the check that found the
/// test false, so it has a small allowance of its own ([`NOTE_WORK`]) and
/// the check's budget is put back after it: a test that is costly to
/// compute loses its notes, and nothing else. Only running out of that
/// allowance is taken so. Out of stack or time, a cancelled check, and an
/// error that isn't about resources (an ill-typed evaluation would be a
/// mistake in the terms built here) are the caller's.
fn false_part(cx: &mut Ctx, test: &Value) -> Result<Vec<String>> {
    Ok(within_allowance(cx, |cx| false_part_notes(cx, test))?.unwrap_or_default())
}

/// What `read` finds to say in a message, on an allowance of its own
/// ([`NOTE_WORK`]), or `None` where it runs out of that or fails. Out of
/// what is the whole check's, or a cancelled check, is the caller's.
fn within_allowance<T>(
    cx: &mut Ctx,
    read: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<Option<T>> {
    let limits = stitchwort_core::budget::Limits {
        work: NOTE_WORK,
        size: NOTE_WORK,
        frames: NOTE_FRAMES,
        ..cx.e.options.limits
    };
    let saved = cx.e.kernel.machine.budget.start_attempt(limits);
    let found = read(cx);
    let passed_on = cx.e.kernel.machine.budget.restore_attempt(saved);
    match found {
        Ok(found) => Ok(Some(found)),
        Err(e) if own_allowance(&e) && !passed_on => Ok(None),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(None),
    }
}

/// What is made from every record `from` of type `ty`, where it isn't seen to
/// be that record.
struct MadeAgain {
    /// The record's type.
    ty: String,
    /// The variable standing for the record made from, as it is shown.
    from: String,
    made: Made,
}

/// How far what is made computes.
enum Made {
    /// To a record: each field of it that isn't given the other's field of
    /// the same name.
    Fields(Vec<Given>),
    /// To no record, such as an `if` on a field; as it is shown.
    Stuck(String),
}

/// A field, and the column it is given.
struct Given {
    field: String,
    /// The other record's field, where it is given one of those.
    other: Option<String>,
    shown: String,
}

/// `error`, for a proposition that nothing decides, made to say what differs
/// where `goal` says that a record made again from its own fields is that record
/// ([`made_again_goal`]), as a table asks of its columns and a path of its
/// holes. It compares the record made, field by field, with the one it is made
/// from; two values of one type given in the wrong order are the usual mistake. Only the words change: a caller that
/// takes a failure as information reads the kind. `None` for any other goal,
/// and where nothing is seen to differ.
pub(crate) fn record_made_again(
    cx: &mut Ctx,
    goal: &Value,
    error: &Diagnostic,
) -> Result<Option<Diagnostic>> {
    /// The most fields a message names.
    const NAMED: usize = 3;
    let Some((row, again)) = made_again_goal(cx, goal) else {
        return Ok(None);
    };
    let mark = cx.mark();
    // What comparing the fields settles is undone: this only words a message.
    let mut made = None;
    let compared = attempt(cx, |cx| {
        made = within_allowance(cx, |cx| made_again(cx, &row, again))?.flatten();
        Ok(None::<()>)
    });
    cx.reset(mark);
    compared?;
    let Some(MadeAgain { ty, from, made }) = made else {
        return Ok(None);
    };
    let label = match &cx.auto_call {
        Some(Wanted::Call(call)) => format!("so `{}` can't be called", called_name(cx, call.to)),
        Some(Wanted::Field(field)) => format!("so `{field}` can't be filled"),
        None => "the compiler needs a proof of this".to_string(),
    };
    let differ = match made {
        Made::Fields(differ) => differ,
        Made::Stuck(shown) => {
            let shown = crate::shown::cut_to(&shown, 2 * COMPUTED_SHOWN);
            let given = match &cx.auto_call {
                Some(Wanted::Field(field)) => format!("{field} = {{ same = … }}"),
                _ => "[whole := { same = … }]".to_string(),
            };
            return Ok(Some(
                cx.error(
                    error.code,
                    format!("computing doesn't show that `{shown}` is `{from}`, for every `{ty}` `{from}`"),
                    label,
                )
                .with_kind(error.kind)
                .with_note(format!(
                    "if it is, prove it in a theorem of its own and give that, as `{given}`"
                )),
            ));
        }
    };
    let given = |g: &Given| {
        let shown = g.other.as_ref().unwrap_or(&g.shown);
        format!(
            "`{}` is given `{}`",
            g.field,
            crate::shown::cut_to(shown, COMPUTED_SHOWN)
        )
    };
    let mut parts: Vec<String> = differ.iter().take(NAMED).map(given).collect();
    if differ.len() > NAMED {
        parts.push(format!("{} more fields differ", differ.len() - NAMED));
    }
    let last = parts.pop().unwrap_or_default();
    let all = match parts.is_empty() {
        true => last,
        false => format!("{}, and {last}", parts.join(", ")),
    };
    let article = crate::article(&ty);
    let mut better = cx
        .error(
            error.code,
            format!("{article} `{ty}` made again from its own fields isn't the same `{ty}`: {all}"),
            label,
        )
        .with_kind(error.kind);
    if differ.iter().any(|g| g.other.is_none()) {
        better = better.with_note(format!("`{from}` is the `{ty}` it is made from"));
    }
    // Each field that differs is given another of them.
    let moved = differ.len() > 1
        && (differ.iter()).all(|g| {
            (g.other.as_ref()).is_some_and(|other| differ.iter().any(|d| d.field == *other))
        });
    Ok(Some(match moved {
        true => better.with_note(
            "the values are given in the wrong order: the function that makes the record takes them \
             in the order of its parameters, whatever the names of the fields they come from",
        ),
        false => better.with_note("each field must be given its own value, as it is"),
    }))
}

/// The type `row` and the function `again` where `goal` is a proposition
/// declared as `type P (row: Type) (again: row → row): Prop = { same: ∀ (r:
/// row) => again r = r }`, whatever its name and its field's.
fn made_again_goal(cx: &Ctx, goal: &Value) -> Option<(Value, Value)> {
    let Value::Data(d, args) = goal else {
        return None;
    };
    let ([row, again], g) = (&args[..], cx.g()) else {
        return None;
    };
    let data = g.data(*d);
    let [ctor] = data.ctors() else {
        return None;
    };
    let [(_, same)] = &ctor.fields[..] else {
        return None;
    };
    let is = |term: &Term, index: usize| matches!(term.strip_loc(), Term::Var(i) if *i == index);
    // Under the parameters `row` and `again`, and then under `r`.
    let Term::Pi(_, Icit::Explicit, of, equal, _) = same.strip_loc() else {
        return None;
    };
    let Term::Eq(_, made, from) = equal.strip_loc() else {
        return None;
    };
    let Term::App(f, r, ..) = made.strip_loc() else {
        return None;
    };
    let says_so = data.indices().is_empty() && is(of, 1) && is(f, 1) && is(r, 0) && is(from, 0);
    says_so.then(|| (row.clone(), again.clone()))
}

/// [`record_made_again`]'s comparison of what `again` makes from a `row` with
/// that row, or `None` where the row is no record or no field is seen to
/// differ. Leaves the variable standing for the row bound.
fn made_again(cx: &mut Ctx, row: &Value, again: Value) -> Result<Option<MadeAgain>> {
    let g = &cx.u();
    let Value::Data(record, _) = force(g, row.clone())? else {
        return Ok(None);
    };
    let data = g.data(record);
    if !data.record() || !data.eta() {
        return Ok(None);
    }
    let ty = cx.show(row);
    let from = cx.fresh_var(row);
    cx.bind("row", row.clone());
    let made = match force(g, stitchwort_core::value::apply(g, again, from.clone())?)? {
        Value::Ctor(d, _, fields) if d == record => fields,
        made => {
            let made = Made::Stuck(cx.show(&made));
            let from = cx.show(&from);
            return Ok(Some(MadeAgain { ty, from, made }));
        }
    };
    let names: Vec<String> = (data.ctors()[0].fields.iter())
        .map(|(name, _)| name.to_string())
        .collect();
    let own = |i: usize| stitchwort_core::value::project(record, i, from.clone());
    let mut differ = Vec::new();
    for (i, value) in made.iter().enumerate() {
        if cx.unify(value, &own(i))? {
            continue;
        }
        let mut other = None;
        for (j, name) in names.iter().enumerate() {
            if j != i && cx.unify(value, &own(j))? {
                other = Some(name.clone());
                break;
            }
        }
        differ.push(Given {
            field: names[i].clone(),
            other,
            shown: cx.show_as_written(value),
        });
    }
    Ok((!differ.is_empty()).then(|| MadeAgain {
        ty,
        from: cx.show(&from),
        made: Made::Fields(differ),
    }))
}

/// The most evaluation steps, and nodes read back, [`false_part`] spends.
/// The notes of a check on a short text or a few numbers take a few
/// thousand.
const NOTE_WORK: u64 = 200_000;

/// The most frames of pending work [`false_part`]'s evaluation may hold.
const NOTE_FRAMES: usize = 10_000;

/// Whether `e` is running out of what an attempt's own limits allow
/// (steps, frames or size), not of what is the whole check's (stack, time)
/// or a cancellation.
fn own_allowance(e: &Diagnostic) -> bool {
    use stitchwort_syntax::Limit;
    matches!(
        e.kind,
        Kind::Resource(Limit::Work | Limit::Depth | Limit::Size)
    )
}

/// What sort of character `item` is, where that says more than the
/// character as written does: a rule about characters is usually about a
/// class of them.
fn character_kind(cx: &Ctx, item: &Value) -> Result<Option<&'static str>> {
    let g = cx.g();
    let Some(text) = g.env.builtins().text.as_ref() else {
        return Ok(None);
    };
    let Value::Ctor(d, _, fields) = force(&g, item.clone())? else {
        return Ok(None);
    };
    let (true, Some(code)) = (d == text.char, fields.first()) else {
        return Ok(None);
    };
    let Value::Nat(code) = force(&g, code.clone())? else {
        return Ok(None);
    };
    let Some(c) = u32::try_from(&*code).ok().and_then(char::from_u32) else {
        return Ok(None);
    };
    Ok(match c {
        c if c.is_control() => Some("a control character"),
        c if c.is_uppercase() => Some("a capital letter"),
        ' ' => Some("a space"),
        c if !c.is_ascii() => Some("not ASCII"),
        _ => None,
    })
}

/// [`false_part`]'s notes, or the error that stopped it.
fn false_part_notes(cx: &mut Ctx, test: &Value) -> Result<Vec<String>> {
    let g = cx.g();
    let term = stitchwort_core::value::quote_as_written_shown(&g, cx.level(), test)?;
    let why = crate::false_part::follow(cx.e, &g, cx.env.to_vec(), cx.shown_names(false), term)?;
    let mut notes = Vec::new();
    for step in &why.steps {
        match step {
            Step::Part(part) => notes.push(part.note()),
            Step::Item { item, .. } => {
                let kind = character_kind(cx, item)?;
                notes.push(format!(
                    "the first item it is false for is `{}`{}",
                    crate::shown::cut_to(&cx.show_as_written(item), COMPUTED_SHOWN),
                    kind.map(|kind| format!(", {kind}")).unwrap_or_default()
                ));
            }
            // The list is in the test shown above.
            Step::NoItem { .. } | Step::Member { .. } => {}
            Step::Threw(thrown) => notes.push(format!(
                "the check stops with {}",
                crate::shown::cut_to(&cx.show_as_written(thrown), 2 * COMPUTED_SHOWN)
            )),
            // Said of a failing test only.
            Step::Neither(_) | Step::Denied(_) | Step::If { .. } | Step::Match { .. } => {}
        }
    }
    Ok(notes)
}

/// What `side` computes to, for `E-AUTO-FALSE`'s note: its normal form if
/// that is small (a text made by `"${n} days"` reads as the text), and
/// otherwise the top of it.
fn computed_side(cx: &Ctx, side: &Value) -> Result<String> {
    /// The most nodes of a normal form that are read back to show it.
    const NODES: u64 = 4000;
    let read = || {
        Ok(stitchwort_core::value::quote_at_most(
            &cx.g(),
            cx.level(),
            side,
            NODES,
        )?)
    };
    Ok(match cx.within_note_work(read) {
        Some(normal) => cx.show_term(&normal),
        None => cx.show_unfolded(side),
    })
}

/// The most characters of a side, and of what it computed to, that
/// `E-AUTO-FALSE`'s note shows.
const COMPUTED_SHOWN: usize = 120;

/// The most nodes of one text of a list that are read back to show it.
const TEXT_NODES: u64 = 20_000;

/// What `side` computes to, for `E-AUTO-FALSE`'s note, where that is a list
/// of texts too long for the note's one line ([`COMPUTED_SHOWN`]): the
/// texts one to a line ([`crate::shown::texts_lines`]). `None` for any
/// other value, and for a list that fits on the line.
fn texts_listed(cx: &Ctx, side: &Value) -> Option<String> {
    use crate::shown::TEXTS_SHOWN;
    let g = cx.g();
    let full = stitchwort_core::pretty::full_terms();
    let is_list = |d: DataId| g.env.registry().is_data(Builtin::List, d);
    // The texts shown, and how many the list has. The walk is over the
    // value, so a list of any length is counted without being read back.
    let read = || -> Result<Option<(Vec<String>, usize)>> {
        let (mut shown, mut count) = (Vec::new(), 0usize);
        let mut rest = force(&g, side.clone())?;
        loop {
            match rest {
                Value::Ctor(d, 0, _) if is_list(d) => return Ok(Some((shown, count))),
                Value::Ctor(d, 1, fields) if is_list(d) && fields.len() == 2 => {
                    if full || count < TEXTS_SHOWN {
                        let item = stitchwort_core::value::quote_at_most(
                            &g,
                            cx.level(),
                            &fields[0],
                            TEXT_NODES,
                        )?;
                        match item {
                            // A text written out has no names in it, and is
                            // printed whole: a message's printer shortens.
                            Some(item) if crate::shown::is_text(&g, &item) => {
                                shown.push(stitchwort_core::pretty::term(&g, &[], &item))
                            }
                            _ => return Ok(None),
                        }
                    }
                    count += 1;
                    rest = force(&g, fields[1].clone())?;
                }
                _ => return Ok(None),
            }
        }
    };
    let (shown, count) = crate::check::within_read_work(&g, read).ok()???;
    crate::shown::texts_lines(count, &shown, COMPUTED_SHOWN)
}

/// `goal`, stuck on a definition sealed in an abstract type's home, settled
/// as `byComputing` settles it outside the home (docs/proposals/
/// abstract-types.md §6a rule 3): a closed goal that computes, with the
/// sealed definitions unfolded, to an equation of first-order data. Equal
/// sides give the proof, a helper theorem that unfolds them, which the
/// kernel checks; different ones the goal's `E-AUTO-FALSE`, unless `decision`
/// says that they are equal all the same
/// ([`crate::abstract_types::closed_sealed_decided`]). `None` for any
/// other goal, one with a variable in it above all, which stays stuck.
fn closed_sealed(
    cx: &mut Ctx,
    goal: &Value,
    written: &Value,
    decision: Option<&Term>,
) -> Result<Option<Result<Term>>> {
    use crate::abstract_types::ClosedSealed;
    Ok(match crate::abstract_types::closed_sealed_goal(cx, goal)? {
        None => None,
        Some(ClosedSealed::Same(set)) => Some(crate::lift::draft_unfolding(cx, goal, set)),
        Some(ClosedSealed::Differ(a, b)) => {
            let equal =
                crate::abstract_types::closed_sealed_decided(cx, goal, |_| Ok(decision.cloned()))?;
            if let Some(proof) = equal {
                return Ok(Some(Ok(proof)));
            }
            Some(Err(false_goal(cx, goal, written, Some((&a, &b)))?))
        }
    })
}

/// `byComputing` for an equation whose two sides are the same term, as
/// written or by the conversion check `byComputing` runs (no definition is
/// unfolded beyond what it does). Tried last, after the decision procedure
/// and the rest are stuck, so no goal they prove changes its proof: the
/// decision for `C (blank t) = C (blank t)` is stuck on the variable `t`
/// although the sides need no computing.
fn same_sides(cx: &mut Ctx, goal: &Value) -> Result<Option<Term>> {
    let Value::Eq(_, a, b) = goal else {
        return Ok(None);
    };
    let (a, b) = ((**a).clone(), (**b).clone());
    attempt(cx, |cx| Ok(cx.unify(&a, &b)?.then_some(Term::Refl)))
}

/// `p ↔ p`, whose decision is stuck on whether `p` holds, or has no
/// procedure at all: each side gives itself. Only for sides that are the same
/// as they stand; it solves no unknown.
///
/// The comparison has steps of its own ([`crate::assume::side_limits`], a
/// million): sides that take more to compare are not proved the same, which is
/// "no", not an error, and costs the declaration nothing. `auto` is often a
/// step on the way to another proof, which must still be reached.
fn same_propositions(cx: &mut Ctx, goal: &Value) -> Result<Option<Term>> {
    let Value::Data(iff, sides) = goal else {
        return Ok(None);
    };
    let g = cx.g();
    let [left, right] = &**sides else {
        return Ok(None);
    };
    if !g.env.registry().is_data(Builtin::Iff, *iff) {
        return Ok(None);
    }
    let same = (g.machine.budget).aside(crate::assume::side_limits(), || {
        attempt(cx, |cx| {
            let same = match conv(&cx.g(), cx.level(), left, right) {
                Err(
                    ResourceError::Work
                    | ResourceError::Depth
                    | ResourceError::Nesting(_)
                    | ResourceError::Size(_),
                ) => {
                    crate::undo::recovered(cx);
                    false
                }
                same => same?,
            };
            Ok(same.then_some(()))
        })
    })?;
    if same.is_none() {
        return Ok(None);
    }
    let itself = Term::Lam(
        "x".into(),
        Icit::Explicit,
        Rc::new(Term::Var(0)),
        ProofMark::Proof,
    );
    Ok(Some(Term::ctor(*iff, 0, vec![itself.clone(), itself])))
}

/// For a goal about a text put together from parts with a variable of the
/// context among them (`"… '" ++ postcode ++ "'"`, which `"… '${postcode}'"`
/// is too), the variable as it is shown: the first one in the outermost such
/// text of the goal as written. A check of a text computes on its
/// characters, so on this one it is stuck however it is written.
///
/// `None` if the goal has a variable of the context anywhere else
/// (`fits limit "hello ${name}"`): the check may be stuck on that one, and
/// a text written out in full would then not pass it either.
fn text_with_variable(cx: &Ctx, written: &Value) -> Option<String> {
    let g = cx.g();
    let append = g.env.registry().loaded_def(Builtin::TextAppend)?;
    let term = stitchwort_core::value::quote_as_written_shown(&g, cx.level(), written).ok()?;
    // The variables of the context in `term`, itself under `under` binders
    // of the goal: each as its index outside the goal.
    let outside = |term: &Term, under: usize| -> Vec<usize> {
        (term.subterms())
            .filter_map(|(t, inner)| match t {
                Term::Var(i) if *i >= inner + under => Some(i - inner - under),
                _ => None,
            })
            .collect()
    };
    let mut in_texts: Vec<usize> = Vec::new();
    for (t, under) in term.subterms() {
        if matches!(t.spine(), (Term::Def(id), args) if *id == append && args.len() == 2) {
            in_texts.extend(outside(t, under));
        }
    }
    // The first variable of the outermost text; a text inside another
    // only repeats what the outer one gave.
    let first = *in_texts.first()?;
    (outside(&term, 0).iter())
        .all(|i| in_texts.contains(i))
        .then(|| cx.show_term(&Term::Var(first)))
}

/// For a goal shown with a generated helper's name, `(helper 1 of
/// Packet.size)` (what `Packet.size (Packets items)` computes to: the call
/// takes its step at once, so the goal can't be shown as written), a note
/// saying what it is: a helper generated for nested type `Packet`
/// (`derive_induct.rs`), which can't be written in source.
pub(crate) fn hidden_name_note(shown: &str) -> Option<String> {
    let start = shown.find("(helper ")?;
    let inner = &shown[start + 1..start + shown[start..].find(')')?];
    let function = inner.split_once(" of ")?.1;
    let owner = function.rsplit_once('.')?.0;
    Some(format!(
        "`({inner})` is a helper the compiler generates for `{owner}` \
         (part of `{owner}.size`, `{owner}.induct` or their lemmas); it can't be written in source"
    ))
}

/// `Decidable.sound [p := goal] decision byComputing`: the proof from a decision
/// whose test computes to `True`, which the kernel checks by running the
/// test, not the proofs. (`cases`' decision closer writes it too,
/// `cases.rs`.)
pub(crate) fn from_yes(cx: &mut Ctx, goal: &Value, decision: Term) -> Result<Term> {
    from_test(cx, goal, decision, Term::Refl)
}

/// `Decidable.sound [p := goal] decision fact`, where `fact` proves that the
/// decision's test is `True`.
pub(crate) fn from_test(cx: &mut Ctx, goal: &Value, decision: Term, fact: Term) -> Result<Term> {
    let sound = crate::check::decidable_field(cx, 1)?;
    let goal_term = cx.quote_folded(goal)?;
    Ok(Term::app(
        Term::app(
            Term::app_icit(Term::Def(sound), goal_term, Icit::Implicit),
            decision,
        ),
        fact,
    ))
}

/// What a decision says, run now: `Some(true)` when its test computes to
/// `True`, `Some(false)` for `False`, `None` when it's stuck.
pub(crate) fn verdict(cx: &mut Ctx, decision: &Term) -> Result<Option<bool>> {
    crate::trace::decide_verdict(cx, |cx| run_decision(cx, decision))
}

/// The test of a decision, if the decision computes to one.
pub(crate) fn test_of(cx: &Ctx, decision: &Term) -> Result<Option<Value>> {
    let Value::Ctor(_, 0, fields) = force(&cx.g(), cx.eval(decision)?)? else {
        return Ok(None);
    };
    Ok(fields.first().cloned())
}

#[inline(always)]
fn run_decision(cx: &mut Ctx, decision: &Term) -> Result<Option<bool>> {
    let Some(holds) = test_of(cx, decision)? else {
        return Ok(None);
    };
    let (bool, true_) = builtin_ctor(cx, Builtin::True)?;
    Ok(match force(&cx.g(), holds)? {
        Value::Ctor(d, c, _) if d == bool => Some(c == true_),
        _ => None,
    })
}

/// A proof of a goal that computing doesn't decide, by a decision procedure
/// matched against the goal as written, its calls not yet computed: the one
/// for `Nat.pow (Succ b) e ≠ 0` decides `Nat.pow 2 (Succ k) ≠ 0`, which
/// computes to `Nat.pow 2 k * 2 ≠ 0`, which it doesn't fit.
///
/// A procedure that fits but whose test is stuck is tried again with its
/// parts matched as written too ([`Ctx::parts_as_written`]): `Decidable.andThen`
/// fits `Nat.pow 2 (Succ k) ≠ 0 ∧ 1 < 2`, but its first part, decided as
/// computed, is stuck. Only then, so no goal proved the first way changes
/// its proof; and only that second try may find the goal false.
fn decide_as_written(cx: &mut Ctx, goal: &Value, depth: usize) -> Result<AsWritten> {
    if !cx.g().machine.glue.get() || depth > MAX_DEPTH {
        return Ok(AsWritten::Unknown);
    }
    let decidable = decidable(cx)?;
    let procedures = decision_procedures(cx, decidable)?;
    let (found, stuck) = settled_as_written(
        cx,
        goal,
        depth,
        &procedures,
        Some(&|holds| holds == Some(true)),
    )?;
    if let Some(decision) = found {
        return from_yes(cx, goal, decision).map(AsWritten::Yes);
    }
    if stuck.is_empty() {
        return Ok(AsWritten::Unknown);
    }
    // Matching parts may solve unknowns, and an unknown of the goal's own (a
    // `?` in the call) is the program's to solve, not this search's. A
    // lifted proof's call is frozen, so matching can't solve it.
    if interfaces::has_unsolved(cx, goal)? {
        let lifted = cx.e.lifted_proofs();
        if interfaces::unsolved_besides(cx, goal, &|m| lifted.contains(&m))?.is_some() {
            return Ok(AsWritten::Unknown);
        }
    }
    let outer = std::mem::replace(&mut cx.parts_as_written, true);
    let mut no = false;
    let found = attempt(cx, |cx| {
        let settled = |holds: Option<bool>| holds.is_some();
        let Some(decision) = settled_as_written(cx, goal, depth, &stuck, Some(&settled))?.0 else {
            return Ok(None);
        };
        if verdict(cx, &decision)? == Some(true) {
            return Ok(Some(decision));
        }
        no = true;
        Ok(None)
    });
    cx.parts_as_written = outer;
    Ok(match found? {
        Some(decision) => AsWritten::Yes(from_yes(cx, goal, decision)?),
        None if no => AsWritten::No,
        None => AsWritten::Unknown,
    })
}

/// What [`decide_as_written`] found.
enum AsWritten {
    /// A proof.
    Yes(Term),
    /// That the goal is false.
    No,
    /// Nothing.
    Unknown,
}

/// The first decision of `prop` from one of `procedures` matched against it
/// as written whose verdict `accept` takes (any, with no `accept`, the
/// verdict not run), and the procedures that fit but whose verdict it
/// didn't take.
fn settled_as_written(
    cx: &mut Ctx,
    prop: &Value,
    depth: usize,
    procedures: &[DefId],
    accept: Option<&dyn Fn(Option<bool>) -> bool>,
) -> Result<(Option<Term>, Vec<DefId>)> {
    let decidable = decidable(cx)?;
    let mut refused = Vec::new();
    let what = |cx: &Ctx| format!("`{}`, as written", cx.show(prop));
    let goal = Goal::new(prop);
    let found = crate::trace::decide_way(cx, what, |cx| {
        let mut others = crate::trace::Others::default();
        for &id in procedures {
            let found = crate::trace::decide_procedure(cx, id, &mut others, |cx| {
                attempt(cx, |cx| {
                    let Some(decision) = instantiate(cx, id, decidable, &goal, depth, true)? else {
                        return Ok(None);
                    };
                    let Some(accept) = accept else {
                        return Ok(Some(decision));
                    };
                    if accept(verdict(cx, &decision)?) {
                        return Ok(Some(decision));
                    }
                    refused.push(id);
                    Ok(None)
                })
            })?;
            if found.is_some() {
                return Ok(found);
            }
        }
        crate::trace::decide_others(&others);
        Ok(None)
    })?;
    Ok((found, refused))
}

/// A decision of `prop` from a procedure matched against it as written, its
/// calls not yet computed, for [`decide`] where the computed form has no
/// procedure that fits: `∀ x => x ∈ xs → x ∈ ys` over two literal lists
/// computes to a `∀` over disjunctions, which `List.decSubset`'s statement (a
/// `∀` over `List.Mem x xs → List.Mem x ys`, its lists unknowns) doesn't fit.
fn decision_as_written(cx: &mut Ctx, prop: &Value, depth: usize) -> Result<Option<Term>> {
    if !cx.g().machine.glue.get() || depth > MAX_DEPTH {
        return Ok(None);
    }
    let decidable = decidable(cx)?;
    let procedures = decision_procedures(cx, decidable)?;
    Ok(settled_as_written(cx, prop, depth, &procedures, None)?.0)
}

/// A decision of a membership `List.Mem x xs` written as such, by
/// `List.decMem` (a test, `xs.contains x`, run to `True`), for [`prove`]:
/// the proof is one call, whatever the list's length. Computed, the
/// membership is the disjunction `y1 = x ∨ y2 = x ∨ …`, whose decision
/// (`Decidable.orElse` nested once per item) carries, in each level's implicit
/// arguments, the whole rest of the disjunction, so it grows with the
/// square of the list (SW-6572). `None` for any other goal, for a
/// membership `List.decMem` doesn't decide as true (a false one, or one with
/// an unknown in it: the search goes on as for any goal, and a false one is
/// reported from the disjunction, `not_in_list`).
fn decide_listed_membership(cx: &mut Ctx, written: &Value, depth: usize) -> Result<Option<Term>> {
    // `byDecision`'s goal is its unknown `p`, solved with the membership.
    let written = &force_solved(&cx.g(), written.clone())?;
    let Value::Call(id, ..) = written else {
        return Ok(None);
    };
    if depth > MAX_DEPTH || !cx.g().machine.glue.get() {
        return Ok(None);
    }
    let named = |name: &str| match cx.e.named(name) {
        Some((Global::Def(id), _)) => Some(*id),
        _ => None,
    };
    if named("Std.List.Mem") != Some(*id) {
        return Ok(None);
    }
    let Some(dec_mem) = named("Std.List.decMem") else {
        return Ok(None);
    };
    let decidable = decidable(cx)?;
    if !decision_procedures(cx, decidable)?.contains(&dec_mem) {
        return Ok(None);
    }
    let holds = |holds: Option<bool>| holds == Some(true);
    Ok(settled_as_written(cx, written, depth, &[dec_mem], Some(&holds))?.0)
}

/// Lemmas that `auto` may apply to facts in scope, with the number of
/// arguments before their one premise: `Nat.nonzeroOfSuccLe k d h` has two,
/// and `Nat.toIntNeZero d ok` one. The arguments are found by unification,
/// the premise from a fact, and the result must be the goal.
const FACT_LEMMAS: &[(&str, usize)] = &[("Std.Nat.nonzeroOfSuccLe", 2), ("Std.Nat.toIntNeZero", 1)];

/// A proof of a goal that computing doesn't decide, from the facts in scope:
/// `d ≠ 0` from a fact `Succ k ≤ d` (`0 < d`, `1 ≤ d`, `2 ≤ d`, …) or from
/// `Nat.toInt d ≠ 0`'s `d ≠ 0`, or, in a module that loads `arithmetic`'s library,
/// an arithmetic goal `arithmetic` proves from them within a small budget
/// (`left` says if it gave up at that), with what a membership says
/// about sizes ([`crate::size_measure`]) if it can't without.
fn from_facts(cx: &mut Ctx, goal: &Value, left: &mut crate::omega::Left) -> Result<Option<Term>> {
    if let Some(proof) = attempt(cx, |cx| nonzero_from_positive(cx, goal))? {
        return Ok(Some(proof));
    }
    let members = list_members(cx)?;
    if let Some(proof) = size_from_member(cx, goal, &members)? {
        return Ok(Some(proof));
    }
    if cx.e.arithmetic_for_auto() != AutoArithmetic::Yes {
        return Ok(None);
    }
    if let Some(proof) = crate::omega::prove_for_auto(cx, goal, cx.span, Vec::new(), false, left)? {
        return Ok(Some(proof));
    }
    from_member_sizes(cx, goal, &members, left)
}

/// `goal` by `arithmetic` with what the memberships `members` say about sizes.
fn from_member_sizes(
    cx: &mut Ctx,
    goal: &Value,
    members: &[(DataId, Term, Value)],
    left: &mut crate::omega::Left,
) -> Result<Option<Term>> {
    if members.is_empty() {
        return Ok(None);
    }
    if let Some(proof) = from_sizes(cx, goal, members, false, left)? {
        return Ok(Some(proof));
    }
    from_sizes(cx, goal, members, true, left)
}

/// The most steps that `arithmetic` may take for `auto` where it reads ranges.
const RANGE_STEPS: u64 = 2_000_000;

/// `goal`, as written, by `arithmetic` where it reads a membership in a range
/// as its bounds, and what isn't in one too, within `steps`.
fn from_bounds(cx: &mut Ctx, goal: &Value, steps: u64) -> Result<Option<Term>> {
    if interfaces::has_unsolved(cx, goal)? {
        return Ok(None);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let tried = crate::omega::within_try(cx, crate::omega::try_limits(steps), |cx| {
        let mut left = crate::omega::Left::default();
        crate::omega::prove_for_auto(cx, goal, cx.span, Vec::new(), true, &mut left)
    });
    tried.unwrap_or_else(|| {
        snapshot.restore(cx);
        cx.e.decl.further.ran_out();
        Ok(None)
    })
}

/// `goal`, as written, by `arithmetic` where the rest of the search failed, in
/// the second check of a body or a statement ([`crate::further`]): the first
/// only notes that there is more to try. That is:
/// - a goal or a fact about a range (`range`) by its bounds, unless `tried`;
/// - any goal of `arithmetic`'s, where its library is loaded but the module
///   writes nothing that uses it ([`AutoArithmetic::Further`]);
/// - a goal with an `if` in it, `(if b then 5 else 80) ∈ 0 ..< 100`, by the
///   cases of its test.
#[inline(never)]
fn by_arithmetic_further(
    cx: &mut Ctx,
    goal: &Value,
    range: bool,
    tried: bool,
) -> Result<Option<Term>> {
    let further = match cx.e.arithmetic_for_auto() {
        AutoArithmetic::No => return Ok(None),
        AutoArithmetic::Further => crate::omega::tries_for_auto(cx, goal, cx.span)?,
        AutoArithmetic::Yes => false,
    };
    let bounds = further || range && !tried;
    // `cases` splits the test itself, and its `match` is made a definition,
    // which only a body can have.
    let splits = cx.cases.is_none()
        && cx.e.unit.module.phase == Phase::Body
        && holds_open_if(cx, goal)?
        && crate::omega::tries_for_auto(cx, goal, cx.span)?;
    if !bounds && !splits {
        return Ok(None);
    }
    let (at, total) = (cx.span, crate::known_arms::steps(cx.e));
    let Some(steps) = (cx.e.decl.further).allowed(at, total, RANGE_STEPS) else {
        return Ok(None);
    };
    let before = cx.g().machine.budget.total_work();
    let mut found = None;
    if bounds {
        found = from_bounds(cx, goal, steps)?;
    }
    if found.is_none() && further {
        let members = list_members(cx)?;
        found = from_member_sizes(cx, goal, &members, &mut crate::omega::Left::default())?;
    }
    if found.is_none() && splits {
        let took = cx.g().machine.budget.total_work() - before;
        found = by_cases_of_ifs(cx, goal, steps.saturating_sub(took))?;
    }
    let took = cx.g().machine.budget.total_work() - before;
    (cx.e.decl.further).tried(at, found.is_some(), took);
    Ok(found)
}

/// Whether `goal`, a comparison of numbers or a membership in a range
/// (`range`), may be stuck only for want of `arithmetic`'s library: it isn't
/// loaded, and a comparison in scope is about a variable of the goal's.
fn lacks_arithmetic(cx: &Ctx, goal: &Value, range: bool) -> Result<bool> {
    if cx.e.arithmetic_for_auto() != AutoArithmetic::No {
        return Ok(false);
    }
    let g = cx.g();
    let compares = |v: &Value| -> Result<bool> {
        let Value::Eq(_, l, _) = force(&g, v.clone())? else {
            return Ok(false);
        };
        let registry = g.env.registry();
        Ok(
            matches!(force(&g, (*l).clone())?, Value::Neutral(Head::Def(id), _)
            if [Builtin::Leq, Builtin::IntLeq, Builtin::IntLess]
                .iter()
                .any(|&b| registry.is_def(b, id))),
        )
    };
    if !range && !compares(goal)? {
        return Ok(false);
    }
    let goal = cx.quote_folded(goal)?;
    for level in 0..cx.level() {
        if compares(&cx.types[level])? {
            let fact = cx.quote_folded(&cx.types[level])?;
            if (0..cx.level()).any(|x| goal.mentions(x) && fact.mentions(x)) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Whether `goal`, as written, has an `if` in it, outside every binder, whose
/// test isn't known.
fn holds_open_if(cx: &Ctx, goal: &Value) -> Result<bool> {
    let g = cx.g();
    let ite = builtin_def(cx, Builtin::IfThenElse)?;
    let decided = builtin_def(cx, Builtin::ElimDec)?;
    let helper = crate::carry::elim_helper(&g);
    let written = cx.quote_folded(goal)?;
    Ok(written.subterms().any(|(t, under)| {
        under == 0
            && matches!(t.spine().0.strip_loc(),
                Term::Def(id) if *id == ite || *id == decided || Some(*id) == helper)
    }))
}

/// `goal` as `cases then arithmetic` proves it, or the bounds of the range that
/// it is about, within `steps`.
fn by_cases_of_ifs(cx: &mut Ctx, goal: &Value, steps: u64) -> Result<Option<Term>> {
    if interfaces::has_unsolved(cx, goal)? {
        return Ok(None);
    }
    let span = cx.span;
    let proof = Expr::Cases {
        targets: Vec::new(),
        body: Some(Box::new(Expr::Omega {
            facts: Vec::new(),
            span,
        })),
        span,
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let errors = cx.e.attempt.branch_errors.borrow().len();
    let warnings = cx.e.attempt.lambda_warnings.borrow().len();
    let tried = crate::omega::within_try(cx, crate::omega::try_limits(steps), |cx| {
        let cases = |cx: &mut Ctx, goal: &Value| {
            crate::undo::attempt(cx, |cx| crate::check::check(cx, &proof, goal))
        };
        if crate::omega::is_range_member(cx, goal)? {
            return crate::omega::prove_by_bounds(cx, goal, span, cases);
        }
        cases(cx, goal)
    });
    if !matches!(tried, Some(Ok(Some(_)))) {
        (cx.e.attempt.branch_errors.borrow_mut()).truncate(errors);
        (cx.e.attempt.lambda_warnings.borrow_mut()).truncate(warnings);
    }
    tried.unwrap_or_else(|| {
        snapshot.restore(cx);
        cx.e.decl.further.ran_out();
        Ok(None)
    })
}

/// A decision of a membership in a long range, or of its negation, by the test
/// of membership (`List.decMem`) rather than one test for each number.
fn decide_range(
    cx: &mut Ctx,
    long: &crate::omega::LongRange,
    depth: usize,
) -> Result<Option<Term>> {
    let named = |cx: &Ctx, name: &str| match cx.e.named(name) {
        Some((Global::Def(id), _)) => Some(*id),
        _ => None,
    };
    let (Some(dec_mem), Some(not)) = (named(cx, "Std.List.decMem"), named(cx, "Std.Decidable.not"))
    else {
        return Ok(None);
    };
    let Some(decision) = settled_as_written(cx, &long.member, depth, &[dec_mem], None)?.0 else {
        return Ok(None);
    };
    Ok(Some(match long.refuted {
        true => {
            let member = cx.quote_folded(&long.member)?;
            let not = Term::app_icit(Term::Def(not), member, Icit::Implicit);
            Term::app(not, decision)
        }
        false => decision,
    }))
}

/// `goal` by `arithmetic` with the sizes of the lists' `members`, and with
/// `apart` also those of the values the lists are read from by their fields
/// (`node.kids`), which a pattern hasn't taken apart
/// ([`crate::size_measure::taken_apart`]); `None` at once if there are none.
///
/// Within limits of its own, so that this try never makes a goal that
/// isn't proved one that ran out of resources, which stops what asked.
fn from_sizes(
    cx: &mut Ctx,
    goal: &Value,
    members: &[(DataId, Term, Value)],
    apart: bool,
    left: &mut crate::omega::Left,
) -> Result<Option<Term>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let tried = crate::omega::within_try(cx, crate::omega::try_limits(SIZES_TRY), |cx| {
        let mut sizes = Vec::new();
        if apart {
            for (t, _, ty) in members {
                sizes.extend(crate::size_measure::taken_apart(cx, *t, ty)?);
            }
            if sizes.is_empty() {
                return Ok(None);
            }
        }
        for (t, proof, ty) in members {
            sizes.extend(crate::size_measure::facts(cx, *t, proof, ty)?);
        }
        if sizes.is_empty() {
            return Ok(None);
        }
        crate::omega::prove_for_auto(cx, goal, cx.span, sizes, false, left)
    });
    tried.unwrap_or_else(|| {
        snapshot.restore(cx);
        Ok(None)
    })
}

/// The steps that each later try of a goal may take, with the sizes of the members
/// of lists among the facts.
const SIZES_TRY: u64 = 500_000;

/// A proof of `goal` from a lemma in [`FACT_LEMMAS`] and the hypotheses in
/// scope.
fn nonzero_from_positive(cx: &mut Ctx, goal: &Value) -> Result<Option<Term>> {
    let hypotheses: Vec<(Term, Value)> = (0..cx.level())
        .rev()
        .map(|level| (Term::Var(cx.level() - 1 - level), cx.types[level].clone()))
        .collect();
    nonzero_from(cx, goal, &hypotheses)
}

/// [`nonzero_from_positive`] with the first of `facts`, proofs with their
/// types, whose type fits.
fn nonzero_from(cx: &mut Ctx, goal: &Value, facts: &[(Term, Value)]) -> Result<Option<Term>> {
    for &(name, arguments) in FACT_LEMMAS {
        if let Some(proof) = attempt(cx, |cx| apply_fact_lemma(cx, name, arguments, goal, facts))? {
            return Ok(Some(proof));
        }
    }
    Ok(None)
}

/// The lemma `name` applied to unknowns for its first `arguments` parameters
/// and to the first of `facts` whose type fits its premise, if the result is
/// `goal`.
fn apply_fact_lemma(
    cx: &mut Ctx,
    name: &str,
    arguments: usize,
    goal: &Value,
    facts: &[(Term, Value)],
) -> Result<Option<Term>> {
    let Some((Global::Def(lemma), _)) = cx.e.named(name) else {
        return Ok(None);
    };
    let lemma = *lemma;
    let g = cx.g();
    let mut term = Term::Def(lemma);
    let mut ty = g.def(lemma).ty_value().clone();
    for _ in 0..arguments {
        let Value::Pi(_, icit, dom, cod, _) = force(&g, ty)? else {
            return Ok(None);
        };
        let meta = cx.fresh_meta_of(&dom);
        let value = cx.eval(&meta)?;
        term = Term::app_icit(term, meta, icit);
        ty = cod.apply(&g, value)?;
    }
    let Value::Pi(_, icit, fact, cod, _) = force(&g, ty)? else {
        return Ok(None);
    };
    for (proof, ty) in facts {
        let found = attempt(cx, |cx| {
            if !cx.unify(ty, &fact)? {
                return Ok(None);
            }
            let conclusion = cod.apply(&g, cx.eval(proof)?)?;
            if !cx.unify(&conclusion, goal)? {
                return Ok(None);
            }
            Ok(Some(Term::app_icit(term.clone(), proof.clone(), icit)))
        })?;
        if found.is_some() {
            return Ok(found);
        }
    }
    Ok(None)
}

/// How deep a fact in scope is taken apart: `p ∧ (q ∧ r)` is two, and so
/// is `(a && b) = True` read as `a ∧ b` and then split.
const MAX_PART_DEPTH: usize = 8;

/// How many test facts one collection of parts reads that give a part (each
/// reading may unfold its test up to eight steps, `reading.rs`), latest
/// hypotheses first, so that a large context costs a bounded amount of
/// reading. A fact whose reading gives nothing, such as a leaf at `True`, or
/// one whose reading yields no part, doesn't count ([`MAX_VISITED_FACTS`]
/// bounds the total visited).
const MAX_READS: usize = 64;

/// How many test facts one collection of parts visits, including those whose
/// reading gives nothing, so that a context full of leaves is still bounded
/// work.
const MAX_VISITED_FACTS: usize = 1024;

/// The declaration with an error ([`Elaborator::has_error`]) that `goal`, as
/// written, mentions, if any: the first, reading left to right.
fn mentioned_failure(cx: &Ctx, goal: &Value) -> Result<Option<DefId>> {
    let term = cx.quote_folded(goal)?;
    Ok(term.subterms().find_map(|(t, _)| match t {
        Term::Def(d) if cx.e.has_error(*d) => Some(*d),
        _ => None,
    }))
}

/// How many facts whose reading failed `E-AUTO-STUCK` names; the rest are
/// counted.
const MAX_FAILED_NOTES: usize = 3;

/// A proof of `goal` from `parts`, the parts of the facts in scope
/// ([`hypothesis_parts`]): one whose type is `goal`, or `d ≠ 0` from one
/// that is `Succ k ≤ d`.
fn from_hypothesis_parts(
    cx: &mut Ctx,
    goal: &Value,
    parts: &[(Term, Value)],
) -> Result<Option<Term>> {
    if parts.is_empty() {
        return Ok(None);
    }
    for (proof, ty) in parts {
        if attempt(cx, |cx| Ok(cx.unify(ty, goal)?.then_some(())))?.is_some() {
            return Ok(Some(proof.clone()));
        }
    }
    attempt(cx, |cx| nonzero_from(cx, goal, parts))
}

/// What the hypotheses at `levels` give besides themselves, as proofs with
/// their types (docs/proposals/bool-as-proposition.md §9): each side of a
/// conjunction, `And.left h: p` and `And.right h: q`, each field of a
/// record of proofs, and what a test fact
/// reads as (`reading::hypothesis_reads`: `(a && b) = True` as `a ∧ b`,
/// `xs.all p = True` as `∀ x ∈ xs, p x`, `(a == b) = False` as `a ≠ b`),
/// each taken apart again in turn. The parts found without a reading come
/// first, in the order of `levels`, then those a reading gave: a goal a
/// conjunction proved before keeps that proof.
pub(crate) fn hypothesis_parts(cx: &Ctx, levels: &[usize]) -> Result<Vec<(Term, Value)>> {
    Ok(hypothesis_parts_cut(cx, levels)?.0)
}

/// The [`hypothesis_parts`] found without a reading: the sides of
/// conjunctions and the fields of records of proofs, taken apart in turn.
pub(crate) fn hypothesis_parts_unread(cx: &Ctx, levels: &[usize]) -> Result<Vec<(Term, Value)>> {
    let mut taking = Taking::default();
    for &level in levels {
        let proof = Term::Var(cx.level() - 1 - level);
        take_apart(cx, proof, &cx.types[level], 1, false, &mut taking)?;
    }
    Ok(taking
        .parts
        .into_iter()
        .filter(|(_, _, read)| !read)
        .map(|(proof, ty, _)| (proof, ty))
        .collect())
}

/// [`hypothesis_parts`], and whether taking them apart stopped at a bound
/// ([`MAX_PART_DEPTH`], [`MAX_READS`], [`MAX_VISITED_FACTS`]) with something
/// left.
pub(crate) fn hypothesis_parts_cut(
    cx: &Ctx,
    levels: &[usize],
) -> Result<(Vec<(Term, Value)>, bool)> {
    let found = collect_parts(cx, levels)?;
    Ok((found.parts, found.cut))
}

/// What [`hypothesis_parts_cut`] found, and the test facts it skipped because
/// their reading failed to check, as the reading and the fact shown (at most
/// once each), for `E-AUTO-STUCK`'s note.
#[derive(Clone)]
struct Collected {
    parts: Vec<(Term, Value)>,
    cut: bool,
    failed: Vec<(crate::reading::Pending, String)>,
}

/// [`hypothesis_parts_cut`], memoised, with the failed readings.
fn collect_parts(cx: &Ctx, levels: &[usize]) -> Result<Collected> {
    let store = cx.metas();
    let key = PartsKey {
        identity: cx.identity(),
        epoch: store.meta_epoch.get(),
        trail: store.meta_trail.borrow().len(),
        levels: levels.to_vec(),
    };
    if let Some(hit) = PARTS_MEMO.with(|memo| {
        memo.borrow()
            .iter()
            .find(|(k, _)| *k == key)
            .map(|(_, found)| found.clone())
    }) {
        return Ok(hit);
    }
    let found = hypothesis_parts_cut_unmemoised(cx, levels)?;
    PARTS_MEMO.with(|memo| {
        let mut memo = memo.borrow_mut();
        if memo.len() == PARTS_MEMO_SIZE {
            memo.remove(0);
        }
        memo.push((key, found.clone()));
    });
    Ok(found)
}

/// What [`hypothesis_parts_cut`] was asked: the context ([`Ctx::identity`]
/// names its variables, types and values), what the metavariables are
/// solved to (a solution is only added within a `meta_epoch`, and taking
/// one back starts a new one) and the levels read.
#[derive(PartialEq)]
struct PartsKey {
    identity: u64,
    epoch: u64,
    trail: usize,
    levels: Vec<usize>,
}

/// The answers of [`hypothesis_parts_cut`] last given, so the closers and
/// splits of one case, which each ask for the same hypotheses' parts of the
/// same context, read them once.
type PartsMemo = Vec<(PartsKey, Collected)>;

/// How many answers [`PARTS_MEMO`] keeps: the readings of one case (all
/// the hypotheses, and those that aren't equations).
const PARTS_MEMO_SIZE: usize = 4;

thread_local! {
    static PARTS_MEMO: std::cell::RefCell<PartsMemo> = const { std::cell::RefCell::new(Vec::new()) };
}

fn hypothesis_parts_cut_unmemoised(cx: &Ctx, levels: &[usize]) -> Result<Collected> {
    let mut taking = Taking::default();
    for &level in levels {
        let proof = Term::Var(cx.level() - 1 - level);
        // The parts found before one that is too large are parts still.
        let fact = (&cx.types[level], Named::Level(level));
        read_fact(cx, fact, Against::Nothing, |cx| {
            take_apart(cx, proof.clone(), fact.0, 1, false, &mut taking)
        })?;
    }
    // Stable: each kind keeps its order.
    taking.parts.sort_by_key(|(_, _, read)| *read);
    let parts = taking
        .parts
        .into_iter()
        .map(|(proof, ty, _)| (proof, ty))
        .collect();
    Ok(Collected {
        parts,
        cut: taking.cut,
        failed: taking.failed,
    })
}

/// The parts of the fact at `level`, which a `cases` leaves out as too costly to
/// read ([`crate::spared_facts`]), without those that make it so: `n = 1` of
/// `slow 22 = x ∧ n = 1`.
pub(crate) fn parts_not_costly(cx: &Ctx, level: usize) -> Result<Vec<(Term, Value)>> {
    let proof = Term::Var(cx.level() - 1 - level);
    let mut taking = Taking::default();
    let mut open = vec![(proof, cx.types[level].clone(), 1)];
    while let Some((proof, ty, depth)) = open.pop() {
        if !crate::spared_facts::too_costly(cx, &ty) {
            taking.parts.push((proof.clone(), ty.clone(), false));
            take_apart(cx, proof, &ty, depth, false, &mut taking)?;
            continue;
        }
        let Some(Value::Data(d, args)) = crate::guess::force(&cx.g(), &ty) else {
            continue;
        };
        if !cx.g().env.registry().is_data(Builtin::And, d)
            || args.len() != 2
            || depth > MAX_PART_DEPTH
        {
            continue;
        }
        let written = (
            &cx.quote_or_written(&args[0])?,
            &cx.quote_or_written(&args[1])?,
        );
        for (side, ty) in [(Builtin::AndRight, &args[1]), (Builtin::AndLeft, &args[0])] {
            let part = and_side(cx, side, written, &proof)?;
            open.push((part, ty.clone(), depth + 1));
        }
    }
    Ok((taking.parts.into_iter())
        .map(|(proof, ty, _)| (proof, ty))
        .collect())
}

/// The `side` of `proof`, a proof of `p ∧ q`.
fn and_side(cx: &Ctx, side: Builtin, (p, q): (&Term, &Term), proof: &Term) -> Result<Term> {
    let head = Term::Def(builtin_def(cx, side)?);
    let head = Term::app_icit(
        Term::app_icit(head, p.clone(), Icit::Implicit),
        q.clone(),
        Icit::Implicit,
    );
    Ok(Term::app(head, proof.clone()))
}

/// What [`take_apart`] collects over all the hypotheses.
#[derive(Default)]
struct Taking {
    /// Each part with its proof and whether a reading was used on the way.
    parts: Vec<(Term, Value, bool)>,
    /// How many test facts have been read that gave a part, up to
    /// [`MAX_READS`].
    reads: usize,
    /// How many test facts have been visited, including those that gave
    /// nothing, up to [`MAX_VISITED_FACTS`].
    visited: usize,
    /// Whether a bound stopped the search with something left.
    cut: bool,
    /// The test facts skipped because their reading failed to check.
    failed: Vec<(crate::reading::Pending, String)>,
}

/// `p`, if `ty` is `¬p`.
fn refuted(cx: &Ctx, ty: &Value) -> Result<Option<Value>> {
    let g = cx.g();
    let Value::Pi(_, Icit::Explicit, dom, cod, _) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    let void = builtin_data(cx, Builtin::Void)?;
    let result = force(&g, cod.apply(&g, cx.fresh_var(&dom))?)?;
    Ok(match result {
        Value::Data(d, _) if d == void => Some((*dom).clone()),
        _ => None,
    })
}

/// The sides of `ty`, if it is `¬(p ∨ q)`.
fn refuted_disjunction(cx: &Ctx, ty: &Value) -> Result<Option<[Value; 2]>> {
    let Some(p) = refuted(cx, ty)? else {
        return Ok(None);
    };
    let g = cx.g();
    Ok(match force(&g, p)? {
        Value::Data(d, args) if g.env.registry().is_data(Builtin::Or, d) && args.len() == 2 => {
            Some([args[0].clone(), args[1].clone()])
        }
        _ => None,
    })
}

/// Whether `goal` is proved once `assumption` is a fact in scope. Nothing
/// it does is kept.
fn settled_with(cx: &mut Ctx, goal: &Value, assumptions: &[Value]) -> Result<bool> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let beside = cx.auto_beside.take();
    let mark = cx.mark();
    for assumption in assumptions {
        cx.bind("_", assumption.clone());
    }
    // Not at depth 0, where a stuck goal would ask this again.
    let found = prove(cx, goal, LEVEL);
    cx.reset(mark);
    cx.auto_beside = beside;
    snapshot.restore(cx);
    match found {
        Ok(_) => Ok(true),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(false),
    }
}

/// For a stuck `goal` that a fact the user thought was in scope would
/// settle, the label and the note of `E-AUTO-STUCK` that say what to write
/// instead (docs/proposals/named-conditions.md §5.3):
///
/// - in the right side of a named condition's `&&` or `||`, or of a
///   statement's `∧`, where the left side (for `||`, its being false)
///   would settle it: each side is a proposition on its own;
/// - in the right side of `!(p) || …` or `!(p) && …`, where the test's
///   outcome would settle it: a negated test is a `Bool`, which tells the
///   right side nothing (SW-7691).
fn how_to_write(cx: &mut Ctx, goal: &Value) -> Result<Option<(String, String)>> {
    let Some(beside) = cx.auto_beside.clone() else {
        return Ok(None);
    };
    if let Some(outcome) = &beside.negated {
        if !settled_with(cx, goal, std::slice::from_ref(outcome))? {
            return Ok(None);
        }
        let label = "the left side would settle it, but a negated test is a `Bool`, which tells \
                     the right side nothing";
        return Ok(Some((label.to_string(), NEGATED_INSTEAD.to_string())));
    }
    if beside.named || beside.and {
        // What a right side would know of the side `left` before it.
        let known = |cx: &Ctx, left: &Value, and: bool| -> Result<Value> {
            if and {
                return Ok(left.clone());
            }
            let not = cx.eval(&Term::Def(builtin_def(cx, Builtin::Not)?))?;
            Ok(stitchwort_core::value::apply(&cx.g(), not, left.clone())?)
        };
        let assumption = known(cx, &beside.left, beside.and)?;
        let nearest = settled_with(cx, goal, std::slice::from_ref(&assumption))?;
        if !nearest && !beside.outer.is_empty() {
            return earlier_sides(cx, goal, &beside, assumption, &known);
        }
        if nearest && !beside.outer.is_empty() {
            // The condition has sides before `left`, which a suggestion
            // that began at `left` would drop.
            let left = cx.show(&beside.left);
            let (symbol, would) = match beside.and {
                true => (
                    "&&",
                    format!("the side before it, `{left}`, would settle it"),
                ),
                false => (
                    "||",
                    format!("knowing that the side before it, `{left}`, is false would settle it"),
                ),
            };
            let label = match beside.named {
                true => format!(
                    "{would}, but each side of a named condition is a proposition on its own"
                ),
                false => format!("{would}, but each side is a proposition on its own"),
            };
            let note = match beside.named && beside.known_without_name {
                true => format!(
                    "leave out the name, where no branch uses it (`if … {left} {symbol} \
                     …`: each side then knows the ones before it), or test one side at a time, \
                     each in an `if` of its own, which keeps the names"
                ),
                false => sides_instead(beside.named, beside.known_without_name, every_and(&beside)),
            };
            return Ok(Some((label, note)));
        }
        if nearest {
            let left = cx.show(&beside.left);
            let (symbol, would) = match beside.and {
                true => ("∧", format!("the left side, `{left}`, would settle it")),
                false => (
                    "∨",
                    format!("knowing that the left side, `{left}`, is false would settle it"),
                ),
            };
            let label = match beside.named {
                true => format!(
                    "{would}, but each side of a named condition is a proposition on its own"
                ),
                false => {
                    format!("{would}, but each side of `{symbol}` is a proposition on its own")
                }
            };
            let note = side_instead(beside.named, beside.known_without_name, beside.and, &left);
            return Ok(Some((label, note)));
        }
    }
    Ok(None)
}

/// The note for a statement of several sides, all joined by `∧`, one of
/// which needs another.
const SEPARATE_HYPOTHESES: &str =
    "state each side as a hypothesis of its own, `(h: …) (k: …)`, or as `… → …`";

/// The same where one of the sides is joined by an `∨`: hypotheses of their
/// own would say that every side holds.
const AS_IMPLICATION: &str = "state what this side needs as its premise, `… → …`: the sides of an \
                              `∨` can't be hypotheses of their own, which would say that each holds";

/// Whether every side of `beside`'s statement up to the goal's is joined by
/// an `∧`.
fn every_and(beside: &Beside) -> bool {
    beside.and && beside.outer.iter().all(|(_, and)| *and)
}

/// What to write for `!(p) && …` or `!(p) || …`, whose left side is a
/// comparison that tells the right side nothing.
pub(crate) const NEGATED_INSTEAD: &str =
    "write the left side as the opposite test, such as `a >= b` for `!(a < b)`";

/// What to write where the right side of `left ∧ …` (`and`) or `left ∨ …`
/// needs `left`: in a named condition, or in a statement. Leaving out the
/// name helps only if `known_without_name`.
pub(crate) fn side_instead(named: bool, known_without_name: bool, and: bool, left: &str) -> String {
    match (named, and) {
        (true, true) if !known_without_name => {
            format!("nest the tests: `if h: {left} then (if k: … then … else …) else …`")
        }
        (true, false) if !known_without_name => {
            format!("test one side at a time: `if h: {left} then … else if k: … then … else …`")
        }
        (true, true) => format!(
            "leave out the name, where no branch uses it (`if {left} && …`: the right side then \
             knows the left, and so does the `then` branch), or nest, which keeps the name: \
             `if h: {left} then (if k: … then … else …) else …`"
        ),
        (true, false) => format!(
            "leave out the name, where no branch uses it (`if {left} || …`: the right side then \
             knows that the left is false), or test one side at a time, which keeps the name: \
             `if h: {left} then … else if k: … then … else …`"
        ),
        (false, _) => {
            format!("state it as two hypotheses, `(h: {left}) (k: …)`, or as `{left} → …`")
        }
    }
}

/// [`side_instead`] where several sides come before the one that needs
/// them. `every_and` says whether each is joined by an `∧`.
pub(crate) fn sides_instead(named: bool, known_without_name: bool, every_and: bool) -> String {
    match (named, every_and) {
        (true, _) if !known_without_name => {
            "test one side at a time, each in an `if` of its own, which keeps the names"
        }
        (true, _) => {
            "leave out the name, where no branch uses it (each side then knows the ones before \
             it), or test one side at a time, each in an `if` of its own, which keeps the names"
        }
        (false, true) => SEPARATE_HYPOTHESES,
        (false, false) => AS_IMPLICATION,
    }
    .to_string()
}

/// [`how_to_write`] where the side just before the goal's (`nearest`, as
/// the goal's side would know it) doesn't settle it, and the condition has
/// sides before that one (`beside.outer`): the first of them that would
/// settle it alone, or else all of them together.
fn earlier_sides(
    cx: &mut Ctx,
    goal: &Value,
    beside: &Beside,
    nearest: Value,
    known: &dyn Fn(&Ctx, &Value, bool) -> Result<Value>,
) -> Result<Option<(String, String)>> {
    let mut all = vec![nearest];
    let mut alone = None;
    for (left, and) in &beside.outer {
        let assumption = known(cx, left, *and)?;
        if alone.is_none() && settled_with(cx, goal, std::slice::from_ref(&assumption))? {
            alone = Some((left, *and));
        }
        all.push(assumption);
    }
    let would = match alone {
        Some((left, true)) => {
            format!("an earlier side, `{}`, would settle it", cx.show(left))
        }
        Some((left, false)) => format!(
            "knowing that an earlier side, `{}`, is false would settle it",
            cx.show(left)
        ),
        None if settled_with(cx, goal, &all)? => {
            "what the sides before it say, together, would settle it".to_string()
        }
        None => return Ok(None),
    };
    let label = match beside.named {
        true => format!("{would}, but each side of a named condition is a proposition on its own"),
        false => format!("{would}, but each side is a proposition on its own"),
    };
    let note = sides_instead(beside.named, beside.known_without_name, every_and(beside));
    Ok(Some((label, note)))
}

/// Adds to `taking.parts` those of `proof: ty`: if `ty` is a conjunction
/// `p ∧ q`, `And.left proof: p` and `And.right proof: q`; if it is `¬(p ∨
/// q)`, `¬p` and `¬q` (`held => proof (Inl held)`, and `Inr`), so that the
/// `else` branch of `if p || q` knows each; if it is a record
/// of proofs, its fields ([`crate::facts::record_field_proofs`]); if it is a test
/// fact with a reading, `proof` read as it; each followed by its own.
/// `read` says whether a reading was used on the way to `proof`.
fn take_apart(
    cx: &Ctx,
    proof: Term,
    ty: &Value,
    depth: usize,
    read: bool,
    taking: &mut Taking,
) -> Result<()> {
    let g = cx.g();
    let conjunction = match force(&g, ty.clone())? {
        Value::Data(d, args) if g.env.registry().is_data(Builtin::And, d) && args.len() == 2 => {
            Some(args)
        }
        _ => None,
    };
    let neither = match conjunction {
        None => refuted_disjunction(cx, ty)?,
        Some(_) => None,
    };
    let fields = if conjunction.is_none() && neither.is_none() {
        crate::facts::record_field_proofs(cx, &proof, ty)?
    } else {
        None
    };
    if depth > MAX_PART_DEPTH {
        // Only a part with something left to take apart is a cut.
        taking.cut = conjunction.is_some()
            || neither.is_some()
            || fields.as_ref().is_some_and(|f| !f.is_empty())
            || crate::reading::test_fact(cx, ty)?.is_some();
        return Ok(());
    }
    if let Some(fields) = fields {
        for (_, part, part_ty) in fields {
            taking.parts.push((part.clone(), part_ty.clone(), read));
            take_apart(cx, part, &part_ty, depth + 1, read, taking)?;
        }
        return Ok(());
    }
    if let Some(args) = conjunction {
        let (p, q) = (
            cx.quote_or_written(&args[0])?,
            cx.quote_or_written(&args[1])?,
        );
        for (side, part_ty) in [(Builtin::AndLeft, &args[0]), (Builtin::AndRight, &args[1])] {
            let part = and_side(cx, side, (&p, &q), &proof)?;
            taking.parts.push((part.clone(), part_ty.clone(), read));
            take_apart(cx, part, part_ty, depth + 1, read, taking)?;
        }
        return Ok(());
    }
    if let Some(sides) = neither {
        let or = builtin_data(cx, Builtin::Or)?;
        let not = cx.eval(&Term::Def(builtin_def(cx, Builtin::Not)?))?;
        for (c, side) in sides.into_iter().enumerate() {
            // `x => proof (Inl x)`; a `proof` made here, a lambda, takes
            // its argument by substitution, so that no redex is left for
            // the kernel to type.
            let held = Term::Ctor(or, c, vec![Rc::new(Term::Var(0))]);
            let body = match proof.strip_loc() {
                Term::Lam(_, Icit::Explicit, body, _) => {
                    body.shift(&g, 1, 1)?.instantiate(&g, &held)?
                }
                _ => Term::app(proof.shift(&g, 1, 0)?, held),
            };
            let unknown = stitchwort_core::ProofMark::Unknown;
            let part = Term::Lam("held".into(), Icit::Explicit, Rc::new(body), unknown);
            let part_ty = stitchwort_core::value::apply(&g, not.clone(), side)?;
            taking.parts.push((part.clone(), part_ty.clone(), read));
            take_apart(cx, part, &part_ty, depth + 1, read, taking)?;
        }
        return Ok(());
    }
    if crate::reading::test_fact(cx, ty)?.is_none() {
        return Ok(());
    }
    if taking.visited >= MAX_VISITED_FACTS {
        taking.cut = true;
        return Ok(());
    }
    taking.visited += 1;
    if taking.reads >= MAX_READS {
        taking.cut = true;
        return Ok(());
    }
    // A hypothesis is read by its type as written; a part of one already
    // has the type a conjunction or a reading gave it.
    let ty = if depth == 1 {
        crate::reading::term_as_written(cx, &proof, ty)?
    } else {
        ty.clone()
    };
    // `all` and `any` of a cons read as `∧` and `∨`; the quantifier they
    // read as on any other list is a fact too, which `from_rules` applies to
    // a member.
    let readings = [
        crate::reading::hypothesis_reads(cx, &proof, &ty)?,
        crate::reading::hypothesis_quantifier_reads(cx, &proof, &ty)?,
    ];
    if readings.iter().all(Option::is_none) {
        if let Some(p) = crate::reading::pending_of_type(&cx.g(), cx.e, &ty)? {
            let shown = cx.show(&ty);
            if !taking.failed.iter().any(|(q, s)| *q == p && *s == shown) {
                taking.failed.push((p, shown));
            }
        }
        return Ok(());
    }
    taking.reads += 1;
    for (part, part_ty) in readings.into_iter().flatten() {
        taking.parts.push((part.clone(), part_ty.clone(), true));
        take_apart(cx, part, &part_ty, depth + 1, true, taking)?;
    }
    Ok(())
}

/// The library lemmas [`AndSides`] proves sides with, as names. A module
/// with an `auto` parameter loads their file whether or not it names them
/// (`module::AND_SIDES_MARKER`).
pub(crate) static AND_SIDES_LEMMAS: std::sync::LazyLock<[stitchwort_syntax::ast::Name; 2]> =
    std::sync::LazyLock::new(|| {
        ["Std.Bool.andLeft", "Std.Bool.andRight"].map(|text| stitchwort_syntax::ast::Name {
            text: text.to_string(),
            span: stitchwort_syntax::Span::NOWHERE,
        })
    });

/// The most `&&`s [`AndSides::collect`] takes apart, over all the
/// hypotheses. Once they are spent it stops looking and keeps the sides
/// found so far, so a side past them is not found.
const AND_SIDES: usize = 256;

/// The sides of the hypotheses `(a && b) = True` in scope, and sides of
/// sides, as goals `t = True` they prove by `Bool.andLeft` and
/// `Bool.andRight`. Only the `&&`s are followed, unfolding a call only to
/// see whether it is one, so a long conjunction of tests costs a step per
/// `&&`: reading every test in it as [`hypothesis_parts`] does stops at its
/// bound well before the end of `(a && b && c && d && e) = True` when each
/// of `a` to `e` is a call with tests of its own, and the goal `e = True`
/// would then go to splitting (a `cases` given as an argument took 9 s to
/// fail so, SW-4485). Collected once, then searched for each goal.
pub(crate) struct AndSides {
    /// `Std.Bool.andLeft` and `andRight`; `None` where the library file
    /// that has them isn't loaded.
    lemmas: Option<(DefId, DefId)>,
    /// In the order a search finds them: left before right.
    sides: Vec<AndSide>,
}

/// One side of a `&&`, as a test.
struct AndSide {
    test: Value,
    /// The level of the hypothesis it is in.
    level: usize,
    /// The way down to it: at each `&&`, its two sides and whether the
    /// left was taken.
    way: Vec<(bool, Value, Value)>,
}

impl AndSides {
    /// The sides of the hypotheses at `levels`.
    pub(crate) fn collect(cx: &Ctx, levels: &[usize]) -> Result<AndSides> {
        let lemmas = match (
            cx.e.named("Std.Bool.andLeft"),
            cx.e.named("Std.Bool.andRight"),
        ) {
            (Some((Global::Def(left), _)), Some((Global::Def(right), _))) => Some((*left, *right)),
            _ => None,
        };
        let mut found = AndSides {
            lemmas,
            sides: Vec::new(),
        };
        if lemmas.is_none() {
            return Ok(found);
        }
        let g = cx.g();
        let mut budget = AND_SIDES;
        for &level in levels {
            let Some((test, true)) = crate::reading::test_fact(cx, &cx.types[level])? else {
                continue;
            };
            let mut stack = vec![(test, Vec::new())];
            while let Some((test, way)) = stack.pop() {
                let mut test = force(&g, test)?;
                if is_folded(&g, &test)
                    && let Some(unfolded) = unfold_folded(&g, &test)?
                {
                    test = force(&g, unfolded)?;
                }
                let Some((a, b)) = crate::facts::and_sides(cx, &test)? else {
                    continue;
                };
                if budget == 0 {
                    return Ok(found);
                }
                budget -= 1;
                let mut left_way = way.clone();
                left_way.push((true, a.clone(), b.clone()));
                let mut right_way = way;
                right_way.push((false, a.clone(), b.clone()));
                for (test, way) in [(&a, &left_way), (&b, &right_way)] {
                    found.sides.push(AndSide {
                        test: test.clone(),
                        level,
                        way: way.clone(),
                    });
                }
                // The left side is searched first, as it is written first.
                stack.push((b, right_way));
                stack.push((a, left_way));
            }
        }
        Ok(found)
    }

    /// A proof of `goal`, if it is `t = True` for one of the sides.
    pub(crate) fn find(&self, cx: &Ctx, goal: &Value) -> Result<Option<Term>> {
        let Some((left, right)) = self.lemmas else {
            return Ok(None);
        };
        let Some((target, true)) = crate::reading::test_fact(cx, goal)? else {
            return Ok(None);
        };
        let g = cx.g();
        for side in &self.sides {
            if !conv(&g, cx.level(), &side.test, &target)? {
                continue;
            }
            let mut proof = Term::Var(cx.level() - 1 - side.level);
            for (is_left, a, b) in &side.way {
                let f = if *is_left { left } else { right };
                let head = Term::app_icit(
                    Term::app_icit(Term::Def(f), cx.quote_or_written(a)?, Icit::Implicit),
                    cx.quote_or_written(b)?,
                    Icit::Implicit,
                );
                proof = Term::app(head, proof);
            }
            return Ok(Some(proof));
        }
        Ok(None)
    }
}

/// How many binders a `∀` fact may have for [`from_rules`] to apply it.
const MAX_RULE_BINDERS: usize = 8;

/// A proof of `goal` by applying a `∀` fact in scope once: a hypothesis, or
/// one of `parts` ([`hypothesis_parts`]), such as what `xs.all p = True`
/// reads as, `∀ (x: a) => x ∈ xs → p x`. Its leading binders become
/// unknowns, as few as make the rest unify with `goal` (`apply_rule`), and
/// each premise left unknown after that (a proposition, such as `y ∈ xs`)
/// must be a hypothesis or a part of one exactly. Nothing is searched
/// deeper: a premise is never proved by applying another fact, and a
/// conclusion that is a test fact isn't read (`(y != 0) = True` doesn't
/// match a goal `y ≠ 0`).
fn from_rules(cx: &mut Ctx, goal: &Value, parts: &[(Term, Value)]) -> Result<Option<Term>> {
    let mut facts: Vec<(Term, Value)> = (0..cx.level())
        .rev()
        .map(|level| (Term::Var(cx.level() - 1 - level), cx.types[level].clone()))
        .collect();
    facts.extend_from_slice(parts);
    let g = cx.g();
    for (proof, ty) in &facts {
        if !matches!(force(&g, ty.clone())?, Value::Pi(..)) {
            continue;
        }
        if let Some(term) = attempt(cx, |cx| apply_rule(cx, proof, ty, goal, &facts))? {
            return Ok(Some(term));
        }
    }
    Ok(None)
}

/// `proof: ty`, a `∀`, applied to an unknown for each of its first binders,
/// as few as make what is left unify with `goal`, if each premise that
/// leaves unknown is one of `facts`. The goal is tried before each binder
/// is taken off, not only at the end: a conclusion `x ≠ 0` is itself a
/// function type (`x = 0 → Void`), whose binder must stay.
fn apply_rule(
    cx: &mut Ctx,
    proof: &Term,
    ty: &Value,
    goal: &Value,
    facts: &[(Term, Value)],
) -> Result<Option<Term>> {
    let g = cx.g();
    let mut term = proof.clone();
    let mut ty = ty.clone();
    let mut binders = Vec::new();
    loop {
        if !binders.is_empty()
            && let Some(()) = attempt(cx, |cx| premises_filled(cx, &ty, goal, &binders, facts))?
        {
            return Ok(Some(term));
        }
        let Value::Pi(_, icit, dom, cod, _) = force(&g, ty.clone())? else {
            return Ok(None);
        };
        if binders.len() == MAX_RULE_BINDERS {
            return Ok(None);
        }
        let meta = cx.fresh_meta_of(&dom);
        let value = cx.eval(&meta)?;
        term = Term::app_icit(term, meta, icit);
        binders.push((value.clone(), (**dom.rc()).clone()));
        ty = cod.apply(&g, value)?;
    }
}

/// Whether `conclusion` unifies with `goal` and then each of `binders`
/// (unknowns with their types) still unknown is a proposition that one of
/// `facts` proves exactly, leaving no unknown.
fn premises_filled(
    cx: &mut Ctx,
    conclusion: &Value,
    goal: &Value,
    binders: &[(Value, Value)],
    facts: &[(Term, Value)],
) -> Result<Option<()>> {
    let g = cx.g();
    if !cx.unify(conclusion, goal)? {
        return Ok(None);
    }
    let unknown = |v: &Value| -> Result<bool> {
        Ok(matches!(
            force(&g, v.clone())?,
            Value::Neutral(Head::Meta(_), _)
        ))
    };
    for (value, dom) in binders {
        if !unknown(value)? {
            continue;
        }
        if !crate::cases::is_proposition(cx, dom)? {
            return Ok(None);
        }
        let mut proved = false;
        for (fact, fact_ty) in facts {
            let fits = attempt(cx, |cx| {
                Ok((cx.unify(fact_ty, dom)? && cx.unify(value, &cx.eval(fact)?)?).then_some(()))
            })?;
            if fits.is_some() {
                proved = true;
                break;
            }
        }
        if !proved {
            return Ok(None);
        }
    }
    for (value, _) in binders {
        if unknown(value)? {
            return Ok(None);
        }
    }
    Ok(Some(()))
}

/// For a nested type `T` (`derive_induct.rs`), a goal `T.size y < T.size
/// (C … xs …)` (computed: `Succ` of the sizes of `C`'s fields that hold `T`)
/// from a membership `List.Mem y xs` in scope: a hypothesis, or a field of a
/// record in scope, such as an `attach`ed element's `isIn`. It's what a
/// recursive call on an element of a list in a node needs under `decreasing
/// T.size x`. The proof is `T.%C%i%sizeMem` (generated for each field `i` of
/// `C` that's a `List T`), its arguments found by unification. Where a
/// pattern has taken more of the measure apart, or the list is inside
/// something else, or nothing has taken the value apart, the list's own
/// lemma is a fact for `arithmetic` instead
/// ([`crate::size_measure`]).
fn size_from_member(
    cx: &mut Ctx,
    goal: &Value,
    members: &[(DataId, Term, Value)],
) -> Result<Option<Term>> {
    for (t, proof, ty) in members {
        for (_, _, lemma) in size_lemmas(cx.e, *t) {
            let found = attempt(cx, |cx| {
                let g = cx.g();
                let mut term = Term::Def(lemma);
                let mut lemma_ty = g.def(lemma).ty_value().clone();
                let mut metas = Vec::new();
                // Every parameter but the last, the membership, is unknown.
                loop {
                    let Value::Pi(_, icit, dom, cod, _) = force(&g, lemma_ty)? else {
                        return Ok(None);
                    };
                    if !matches!(
                        force(&g, cod.apply(&g, cx.fresh_var(&dom))?)?,
                        Value::Pi(..)
                    ) {
                        if !cx.unify(&dom, ty)? {
                            return Ok(None);
                        }
                        let conclusion = cod.apply(&g, cx.eval(proof)?)?;
                        if !cx.unify(&conclusion, goal)? {
                            return Ok(None);
                        }
                        term = Term::app_icit(term, proof.clone(), icit);
                        break;
                    }
                    let meta = cx.fresh_meta_of(&dom);
                    let value = cx.eval(&meta)?;
                    metas.push(value.clone());
                    term = Term::app_icit(term, meta, icit);
                    lemma_ty = cod.apply(&g, value)?;
                }
                for m in &metas {
                    if matches!(force(&g, m.clone())?, Value::Neutral(Head::Meta(_), _)) {
                        return Ok(None);
                    }
                }
                Ok(Some(term))
            })?;
            if found.is_some() {
                return Ok(found);
            }
        }
    }
    Ok(None)
}

/// The proofs in scope that a value is in a list, with their types and the
/// type of the list's elements, where that is one the program declares.
fn list_members(cx: &mut Ctx) -> Result<Vec<(DataId, Term, Value)>> {
    // A membership is a glued call of `List.Mem` (a hypothesis written `h:
    // List.Mem y xs` or `y ∈ xs`) or of `List.Any`, what that unfolds to
    // (the type of a field like `attach`'s `isIn`, stored computed). Either
    // way its first argument is the element type.
    let mut mems = Vec::new();
    for name in ["Std.List.Mem", "Std.List.Any"] {
        if let Some((Global::Def(id), _)) = cx.e.named(name) {
            mems.push(*id);
        }
    }
    if mems.is_empty() {
        return Ok(Vec::new());
    }
    let mut members = Vec::new();
    for (proof, ty) in membership_facts(cx, &mems)? {
        let Value::Call(_, spine, _) = &ty else {
            continue;
        };
        if stitchwort_core::value::is_call_field(spine) {
            continue;
        }
        let args = stitchwort_core::value::call_args(spine);
        let Some((elem, _)) = args.first() else {
            continue;
        };
        let Value::Data(t, _) = force(&cx.g(), elem.clone())? else {
            continue;
        };
        members.push((t, proof, ty));
    }
    Ok(members)
}

/// The memberships in scope, as proofs with their types: hypotheses `List.Mem
/// y xs`, and such fields of the records in scope (`e.isIn`), latest first:
/// those whose type is a glued call of one of `mems`.
fn membership_facts(cx: &mut Ctx, mems: &[DefId]) -> Result<Vec<(Term, Value)>> {
    let g = cx.g();
    let is_mem = |ty: &Value| matches!(ty, Value::Call(id, ..) if mems.contains(id));
    let mut facts = Vec::new();
    for level in (0..cx.level()).rev() {
        let ty = cx.types[level].clone();
        let here = Term::Var(cx.level() - 1 - level);
        if is_mem(&ty) {
            facts.push((here, ty));
            continue;
        }
        let Value::Data(r, params) = force(&g, ty)? else {
            continue;
        };
        let Some(info) = cx.e.tables.records.get(&r) else {
            continue;
        };
        for projection in info.projections.iter().flatten() {
            let mut term = Term::Def(*projection);
            let mut ty = g.def(*projection).ty_value().clone();
            let mut params = params.iter();
            loop {
                let Value::Pi(_, icit, dom, cod, _) = force(&g, ty.clone())? else {
                    break;
                };
                if icit == Icit::Explicit {
                    term = Term::app(term, here.clone());
                    ty = cod.apply(&g, cx.var_at(level, &dom))?;
                    break;
                }
                let Some(p) = params.next() else {
                    break;
                };
                term = Term::app_icit(term, cx.quote_or_written(p)?, icit);
                ty = cod.apply(&g, p.clone())?;
            }
            if is_mem(&ty) {
                facts.push((term, ty));
            }
        }
    }
    Ok(facts)
}

/// The lemmas `T.%C%i%sizeMem` generated for nested type `t`, by name: each
/// with the constructor and the field that is the list.
pub(crate) fn size_lemmas(e: &Elaborator, t: DataId) -> Vec<(usize, usize, DefId)> {
    let key = e.data_key(t);
    let mut found = Vec::new();
    for (c, ctor) in e.kernel.data(t).ctors().iter().enumerate() {
        for i in 0..ctor.fields.len() {
            let member = format!("%{}%{i}%sizeMem", ctor.name);
            if let Some((Global::Def(id), _)) = e.scope.get(&Elaborator::member_key(&key, &member))
            {
                found.push((c, i, id));
            }
        }
    }
    found
}

/// The fewest items a list written out has for a false membership in it to
/// be reported as such, not as the disjunction it computes to.
const LISTED_MEMBERSHIP: usize = 3;

/// The most items of that list the message shows.
const LISTED_SHOWN: usize = 10;

/// For a membership in a list written out, which computes to
/// `y1 = x ∨ y2 = x ∨ … ∨ Void`: "`x` is not in the list `[y1, y2, …]`".
/// `None` for any other goal, or a list shorter than [`LISTED_MEMBERSHIP`].
fn not_in_list(cx: &Ctx, goal: &Value) -> Result<Option<String>> {
    let (Some(or), Some(void)) = (
        cx.g().env.registry().data(Builtin::Or),
        cx.g().env.registry().data(Builtin::Void),
    ) else {
        return Ok(None);
    };
    let mut value: Option<String> = None;
    let mut items: Vec<String> = Vec::new();
    let mut rest = goal.clone();
    loop {
        match force(&cx.g(), rest)? {
            Value::Data(d, params) if d == void && params.is_empty() => break,
            Value::Data(d, params) if d == or && params.len() == 2 => {
                let Value::Eq(_, item, sought) = force(&cx.g(), params[0].clone())? else {
                    return Ok(None);
                };
                let sought = cx.show(&sought);
                if value.as_ref().is_some_and(|v| *v != sought) {
                    return Ok(None);
                }
                value = Some(sought);
                items.push(cx.show(&item));
                rest = params[1].clone();
            }
            _ => return Ok(None),
        }
    }
    let Some(value) = value.filter(|_| items.len() >= LISTED_MEMBERSHIP) else {
        return Ok(None);
    };
    let count = items.len();
    let mut shown: Vec<String> = items.into_iter().take(LISTED_SHOWN).collect();
    let mut size = String::new();
    if count > LISTED_SHOWN {
        shown.push("…".to_string());
        size = format!(" ({count} items)");
    }
    Ok(Some(format!(
        "`{value}` is not in the list `[{}]`{size}",
        shown.join(", ")
    )))
}

/// A proof of `Nat.LexLess a1 a2 b1 b2`, what a recursive call of a
/// definition with `decreasing (m1, m2)` needs
/// (docs/proposals/well-founded-recursion.md, stage 3d): `a1 < b1`, or else
/// `a1` the same as `b1` and `a2 < b2`, each found the way any goal is.
/// `None` for any other goal, or when neither is found.
fn lex_less(cx: &mut Ctx, goal: &Value, depth: usize) -> Result<Option<Term>> {
    let (lex, params, k) = match goal {
        Value::Data(d, params) => {
            match crate::decreasing::lex_parts_of(&cx.g(), *d, params.len()) {
                Some(k) => (*d, params.clone(), k),
                None => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    if k > 2 {
        return lex_less_long(cx, lex, &params, k, depth);
    }
    let (a1, a2, b1, b2) = (
        params[0].clone(),
        params[1].clone(),
        params[2].clone(),
        params[3].clone(),
    );
    let less = builtin_def(cx, Builtin::LessThan)?;
    let less_than = |cx: &mut Ctx, a: &Value, b: &Value| -> Result<Value> {
        let term = Term::app(
            Term::app(Term::Def(less), cx.quote_or_written(a)?),
            cx.quote_or_written(b)?,
        );
        cx.eval(&term)
    };
    let first = less_than(cx, &a1, &b1)?;
    let found = attempt(cx, |cx| match prove(cx, &first, depth + LEVEL) {
        Ok(proof) => Ok(Some(proof)),
        Err(e) => give_up_on(e),
    })?;
    if let Some(proof) = found {
        return Ok(Some(Term::ctor(lex, 0, vec![proof])));
    }
    let second = less_than(cx, &a2, &b2)?;
    let by_computing = attempt(cx, |cx| {
        if !cx.unify(&a1, &b1)? {
            return Ok(None);
        }
        match prove(cx, &second, depth + LEVEL) {
            Ok(proof) => Ok(Some(Term::ctor(lex, 1, vec![Term::Refl, proof]))),
            Err(e) => give_up_on(e),
        }
    })?;
    if by_computing.is_some() {
        return Ok(by_computing);
    }
    // The first part isn't the same by computation: a hypothesis in scope
    // (`same: a' = a`) may say so, found as any other goal is.
    let nat = Rc::new(Value::Data(
        builtin_data(cx, Builtin::Nat)?,
        Vec::new().into(),
    ));
    let same = Value::Eq(
        nat.into(),
        Rc::new(a1.clone()).into(),
        Rc::new(b1.clone()).into(),
    );
    attempt(cx, |cx| {
        let same_proof = match prove(cx, &same, depth + LEVEL) {
            Ok(proof) => proof,
            Err(e) => return give_up_on(e),
        };
        match prove(cx, &second, depth + LEVEL) {
            Ok(proof) => Ok(Some(Term::ctor(lex, 1, vec![same_proof, proof]))),
            Err(e) => give_up_on(e),
        }
    })
}

/// [`lex_less`] for three or four parts, `Nat.LexLess3 a1 a2 a3 b1 b2 b3`
/// and `Nat.LexLess4`: constructor `i` from each earlier part the same
/// (unified, or else proved) and part `i` smaller, trying each `i` in turn.
fn lex_less_long(
    cx: &mut Ctx,
    lex: DataId,
    params: &[Value],
    k: usize,
    depth: usize,
) -> Result<Option<Term>> {
    let less = builtin_def(cx, Builtin::LessThan)?;
    let nat = Rc::new(Value::Data(
        builtin_data(cx, Builtin::Nat)?,
        Vec::new().into(),
    ));
    for i in 0..k {
        let found = attempt(cx, |cx| {
            let mut fields = Vec::new();
            for j in 0..i {
                let (a, b) = (&params[j], &params[k + j]);
                if cx.unify(a, b)? {
                    fields.push(Term::Refl);
                    continue;
                }
                let same = Value::Eq(
                    nat.clone().into(),
                    Rc::new(a.clone()).into(),
                    Rc::new(b.clone()).into(),
                );
                match prove(cx, &same, depth + LEVEL) {
                    Ok(proof) => fields.push(proof),
                    Err(e) => return give_up_on(e),
                }
            }
            let term = Term::app(
                Term::app(Term::Def(less), cx.quote_or_written(&params[i])?),
                cx.quote_or_written(&params[k + i])?,
            );
            let smaller = cx.eval(&term)?;
            match prove(cx, &smaller, depth + LEVEL) {
                Ok(proof) => {
                    fields.push(proof);
                    Ok(Some(Term::ctor(lex, i, fields)))
                }
                Err(e) => give_up_on(e),
            }
        })?;
        if found.is_some() {
            return Ok(found);
        }
    }
    Ok(None)
}

/// A term of type `Decidable prop`, from the decision procedures in scope.
///
/// The search sees what the proposition computes to (D484, D2535,
/// docs/proposals/bounded-readback.md §2.6): it runs with gluing off, on
/// `prop` read back folded and computed again unglued. Unglued, evaluation
/// unfolds every call it meets, so procedures are matched against what the
/// proposition computes to (`y < 10` decided by `Nat.decLessEq y 9`, as
/// `y < 10` computes to `y <= 9`, not by `Nat.decLessThan y 10`), and the
/// decisions found, and so the elaborated terms, don't depend on gluing.
/// The folded read-back keeps the calls, so it stays small where the
/// unfolded one wouldn't.
///
/// With `STITCHWORT_DECIDE_BOTH` set, it also decides from the unfolded
/// read-back, undoes that, and reports on standard error where the two
/// decisions differ: a check that the folded read-back changes nothing.
///
/// `STITCHWORT_TRACE_DECIDE` prints what it tries, and what each try took.
pub fn decide(cx: &mut Ctx, prop: &Value, depth: usize) -> Result<Term> {
    let what = |cx: &Ctx| format!("`{}`", cx.show(prop));
    crate::trace::decide_way(cx, what, |cx| decide_in_turn(cx, prop, depth))
}

// Depth: a part of `decide`, as deep as that: at most MAX_DEPTH.
#[inline(always)]
fn decide_in_turn(cx: &mut Ctx, prop: &Value, depth: usize) -> Result<Term> {
    let g = cx.g();
    if !g.machine.glue.get() {
        return decide_unglued(cx, prop, None, depth);
    }
    let unfolded = if cx.e.options.decide_both {
        let snapshot = crate::undo::Snapshot::take(cx);
        let written = cx.quote_unfolded(prop);
        let found = decide_from(cx, written, depth);
        let shown = decided(cx, &found);
        snapshot.restore(cx);
        Some(shown)
    } else {
        None
    };
    let written = cx.quote_folded(prop);
    let drafts_before = cx.e.attempt.drafts.borrow().len();
    let mut found = decide_computed(cx, prop, written, depth);
    if matches!(&found, Err(e) if e.code == "E-AUTO-NONE")
        && let Some(term) = decision_as_written(cx, prop, depth)?
    {
        found = Ok(term);
    }
    // A part of a goal `auto` retries as written ([`decide_as_written`]):
    // `Nat.pow 2 (Succ k) ≠ 0` in a conjunction computes to `Nat.pow 2 k * 2
    // ≠ 0`, whose decision is stuck, while the one for the power as written
    // settles. Not when the decision drafted a helper (a `match` decided
    // arm by arm, `decide_match.rs`): replacing it would leave that helper
    // lifted with nothing calling it.
    if cx.parts_as_written
        && depth <= MAX_DEPTH
        && cx.e.attempt.drafts.borrow().len() == drafts_before
        && let Ok(term) = &found
        && verdict(cx, term)?.is_none()
    {
        let decidable = decidable(cx)?;
        let procedures = decision_procedures(cx, decidable)?;
        let settled = |holds: Option<bool>| holds.is_some();
        if let (Some(term), _) = settled_as_written(cx, prop, depth, &procedures, Some(&settled))? {
            found = Ok(term);
        }
    }
    if let Some(unfolded) = unfolded {
        let folded = decided(cx, &found);
        if folded != unfolded {
            eprintln!(
                "decide differs on `{}`:\n  unfolded: {unfolded}\n  folded:   {folded}",
                cx.show(prop)
            );
        }
    }
    found
}

/// [`decide_from`], unless that computes too large numbers: evaluated unglued,
/// `past 40 3 n = 4` heads for 3^(2^40) before anything asks for it. Then with
/// gluing on, where the sides stay calls, so that the decision found is run or
/// is stuck without computing them; and only if that finds none as at first,
/// however long it takes (SW-9203). Both are decisions of `prop`.
// Depth: not recursive itself; a decision inside this one is of a greater
// `depth`, bounded by MAX_DEPTH.
fn decide_computed(
    cx: &mut Ctx,
    prop: &Value,
    written: Result<Term>,
    depth: usize,
) -> Result<Term> {
    let written = written?;
    let before = crate::undo::Snapshot::take(cx);
    let allowance = (cx.g().machine.budget).start_words(stitchwort_core::budget::read_words());
    let found = decide_from(cx, Ok(written.clone()), depth);
    if !cx.g().machine.budget.end_words(allowance) {
        return found;
    }
    before.restore(cx);
    let calls_kept = |_: &Ctx| "too large to compute: with its calls kept".to_string();
    match crate::trace::decide_way(cx, calls_kept, |cx| {
        attempt(cx, |cx| decide_unglued(cx, prop, None, depth).map(Some))
    }) {
        Ok(Some(found)) => Ok(found),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        _ => {
            let whole = |_: &Ctx| "computed, however large".to_string();
            crate::trace::decide_way(cx, whole, |cx| decide_from(cx, Ok(written), depth))
        }
    }
}

/// [`decide`] from the proposition read back as `written`, evaluated
/// unglued.
fn decide_from(cx: &mut Ctx, written: Result<Term>, depth: usize) -> Result<Term> {
    let g = cx.g();
    let written = written?;
    let _unglued = crate::state::ScopedCell::set(&g.machine.glue, false);
    let prop = cx.eval(&written)?;
    decide_unglued(cx, &prop, Some(&written), depth)
}

/// A decision's term with its solved unknowns filled in, or its error's
/// code and message, for [`decide`]'s comparison.
fn decided(cx: &Ctx, found: &Result<Term>) -> String {
    match found {
        Ok(term) => match cx.e.zonk_keeping(term, cx.level(), &|_| true) {
            Ok(term) => format!("{term:?}"),
            Err(e) => format!("{term:?} (unzonked: {})", e.message),
        },
        Err(e) => format!("error {}: {}", e.code, e.message),
    }
}

/// [`decide`], with gluing off, or on for [`decide_computed`]. `written` is
/// `prop` with its calls as calls, where that is known.
fn decide_unglued(
    cx: &mut Ctx,
    prop: &Value,
    written: Option<&Term>,
    depth: usize,
) -> Result<Term> {
    let decidable = decidable(cx)?;
    // A relation from a dictionary: its paired decider, from the same one
    // (docs/proposals/interfaces.md §5.16 step 2).
    if let Some(term) = interfaces::relation_decider(cx, prop)? {
        return Ok(term);
    }
    if depth <= MAX_DEPTH {
        let goal = Goal::new(prop);
        let mut others = crate::trace::Others::default();
        for id in decision_procedures(cx, decidable)? {
            let found = crate::trace::decide_procedure(cx, id, &mut others, |cx| {
                attempt(cx, |cx| instantiate(cx, id, decidable, &goal, depth, false))
            })?;
            if let Some(term) = found {
                return Ok(term);
            }
        }
        crate::trace::decide_others(&others);
    }
    // An equation: through `DecEq`.
    if let Value::Eq(ty, x, y) = force(&cx.g(), prop.clone())?
        && interfaces::dec_eq(cx.e).is_some()
    {
        let what = |_: &Ctx| "by its type's `DecEq`".to_string();
        return crate::trace::decide_way(cx, what, |cx| {
            interfaces::decide_eq(cx, &ty, (&x, &y), written)
        });
    }
    // A `match` not lifted yet: decided arm by arm (`decide_match.rs`).
    if depth <= MAX_DEPTH
        && let Some(term) = crate::trace::decide_way(
            cx,
            |_| "as a `match`, arm by arm".to_string(),
            |cx| attempt(cx, |cx| crate::decide_match::decide_match(cx, prop, depth)),
        )?
    {
        return Ok(term);
    }
    let shown = cx.show(prop);
    // A type of data, such as a record of operations with their laws: there
    // is nothing to decide.
    if let Value::Data(d, _) = force(&cx.g(), prop.clone())?
        && cx.g().data(d).sort() != stitchwort_core::Sort::Prop
    {
        return Err(cx
            .error(
                "E-AUTO-NONE",
                format!("no value of type `{shown}` in scope"),
                "the compiler needs a value of this type",
            )
            .with_kind(Kind::NoInstance)
            .with_generic_note(
                "an `auto` argument whose type is neither a proposition nor an interface is a \
                 variable in scope that has the type: give the argument by name \
                 (`[name := value]`), or bind the value with a `let` first",
            ));
    }
    let mut error = cx
        .error(
            "E-AUTO-NONE",
            format!("no way to decide `{shown}`"),
            "the compiler needs a proof of this",
        )
        .with_kind(Kind::NoInstance)
        .with_generic_note("supply a proof by name, or write a decision procedure: an `instance` returning `Decidable …`");
    if let Some(test) = crate::membership::test_of_quantified(cx, prop) {
        error = error.with_note(test);
    }
    if mentions_match(cx, prop) {
        error = error.with_note(
            "the `match` is checked where it's written: hold it in a small helper definition, \
             and state the theorem about the helper (docs/proving-guide.md, \"A statement that \
             spells out a match\")",
        );
    }
    // A record of propositions whose decision couldn't be derived: why.
    let error = match force(&cx.g(), prop.clone())? {
        Value::Data(d, _) if cx.e.tables.no_decide.contains_key(&d) => error.with_note(format!(
            "`{}` has no derived decision: {}",
            cx.e.relative_to_root(cx.g().data(d).name()),
            cx.e.tables.no_decide[&d]
        )),
        _ => error,
    };
    let error =
        cx.e.auto_hints()
            .into_iter()
            .fold(error, Diagnostic::with_note);
    Err(unrelated_hints(cx, error, decidable, prop, depth)?)
}

/// Runs `f`, undoing what it did unless it succeeds (`undo.rs`).
/// `Ok(None)` means this way didn't work, so another may be tried. An error
/// (running out of resources, say) means stop.
fn attempt<T>(cx: &mut Ctx, f: impl FnOnce(&mut Ctx) -> Result<Option<T>>) -> Result<Option<T>> {
    crate::undo::transaction(cx, f)
}

/// A failed search for an argument means this candidate doesn't work, unless
/// it failed by running out of resources: then there's no answer, and the
/// search must stop rather than try something else.
fn give_up_on<T>(e: Diagnostic) -> Result<Option<T>> {
    if crate::undo::fatal(&e) {
        Err(e)
    } else {
        Ok(None)
    }
}

/// Whether `prop` mentions a `match` written in source, which the compiler
/// lifted to a helper (`owner.%matchN`): a statement that spells one out
/// needs a decision for the helper, which the search can't find. The
/// helper an `if` computes to (`carry::elim_helper`) isn't one the user wrote.
fn mentions_match(cx: &Ctx, prop: &Value) -> bool {
    let Ok(term) = cx.guess(|| cx.quote_folded(prop)) else {
        return false;
    };
    let g = cx.g();
    term.subterms()
        .any(|(t, _)| matches!(t, Term::Def(id) if crate::carry::is_user_match_helper(&g, *id)))
}

pub(crate) fn decidable(cx: &Ctx) -> Result<DataId> {
    builtin_data(cx, Builtin::Decidable)
}

/// Definitions whose result type is `Decidable …`, in the order `auto` tries
/// them. In file mode, every definition, most recent first, but of the
/// library files only those the module needs. In a project
/// (docs/proposals/multi-file.md §4.9.5): this module's, most recent first;
/// then each namespace it depends on, the last in canonical order first, by
/// name within it; then those of the library files the module needs (not
/// those another module loaded), by name; then the prelude's, most recent
/// first. No other namespace's.
///
/// The part after this module's own definitions is worked out once and
/// remembered (`DecisionOrder`): the search runs for every `auto` argument,
/// and sorting the library's definitions each time was most of its cost
/// (SW-913).
///
/// To the read recorder this is one question, [`Ask::Deciders`] of the
/// item being checked: the procedures declared before the component, by
/// path in this order (`Elaborator::deciders_before`). Working the list out
/// reads every candidate, and which of them a namespace's range holds
/// depends on the session (SW-6362), so it reads nothing else; each
/// procedure is read when it is tried.
fn decision_procedures(cx: &Ctx, decidable: DataId) -> Result<Vec<DefId>> {
    if crate::reads::on() {
        let module = &cx.e.unit.module;
        let item = module
            .item
            .map_or(String::new(), |i| module.items[i].name.clone());
        crate::reads::note(|| Ask::Deciders(item), || [0; 32]);
    }
    let paused = cx.e.kernel.env.pause_reads();
    let saved = crate::reads::take();
    let found = procedures_before(cx, decidable, cx.e.unit.module.item, usize::MAX);
    if let Some(saved) = saved {
        crate::reads::resume(saved);
    }
    cx.e.kernel.env.resume_reads(paused);
    found
}

/// [`decision_procedures`]' list as item `item` would see it, of the
/// definitions before `below` only. Records nothing: the caller has the
/// recorder off.
pub(crate) fn procedures_before(
    cx: &Ctx,
    decidable: DataId,
    item: Option<usize>,
    below: usize,
) -> Result<Vec<DefId>> {
    let g = cx.g();
    // Until the core has declared `DecEq`, every procedure is a candidate,
    // as before D163: the core's own uses of `==` come before it.
    let bootstrap = interfaces::dec_eq(cx.e).is_none();
    let count = g.env.def_count().min(below);
    let first_def = cx.e.unit.module.first_def.min(count);
    let earlier = earlier_candidates(cx.e, first_def, bootstrap);
    let own = (first_def..count).rev().map(DefId);
    let mut found = Vec::new();
    for id in own.chain(earlier.iter().copied()) {
        if !(g.def(id).instance() || bootstrap) || !cx.e.auto_eligible_from(id, item) {
            continue; // not marked, not checked yet, or below the use
        }
        if result_head(cx, id)? == Some(decidable) {
            found.push(id);
        }
    }
    Ok(found)
}

/// [`Ask::Deciders`]' answer: the procedures item `item` (by name, empty
/// for none) would try, of the definitions before `below`, by path in
/// order. The caller has the read recorder off.
pub(crate) fn deciders_before(e: &Elaborator, item: &str, below: usize) -> Vec<String> {
    let cx = Ctx::new(e, Span::NOWHERE);
    let item = match item {
        "" => None,
        name => e.unit.module.items.iter().position(|i| i.name == name),
    };
    let found = decidable(&cx).and_then(|d| procedures_before(&cx, d, item, below));
    match found {
        Ok(ids) => ids
            .iter()
            .map(|id| e.ev().def(*id).path().to_string())
            .collect(),
        Err(_) => vec!["%error".to_string()],
    }
}

/// Decision procedure `id` applied to make a decision of `prop`, with its
/// own arguments found as `auto` finds them, if it fits.
pub(crate) fn instance_for(cx: &mut Ctx, id: DefId, prop: &Value) -> Result<Option<Term>> {
    let decidable = decidable(cx)?;
    let goal = Goal::new(prop);
    attempt(cx, |cx| instantiate(cx, id, decidable, &goal, 0, false))
}

/// Whether definition `id` is one the current module can see, by the rule
/// `auto` uses for its candidates ([`earlier_candidates`]): the module's
/// own, those of the namespaces it depends on, the library files it needs,
/// and the prelude. Never one only because the run happened to load it,
/// nor a library definition's generated equation that a check of the
/// module alone wouldn't make ([`library_equation_made`]).
///
/// A library definition's time function (`Std.List.reverse.time`), also
/// made on demand by whichever module names it first, needs no such test:
/// no caller can meet one (SW-6383). It is declared plain, never opaque,
/// an instance, a reading or a walk lemma, and isn't an equation; and the
/// searches by key skip helper keys, which every time function is.
pub(crate) fn visible(e: &Elaborator, id: DefId) -> bool {
    let first_def = e.unit.module.first_def;
    if id.0 >= first_def {
        return true;
    }
    if id.0 < e.tables.prelude_defs {
        return true;
    }
    reached(e, id) && library_equation_made(e, id)
}

/// [`visible`]'s test for a definition below the module's own and above
/// the prelude: its library file is in reach, or its namespace is one the
/// module depends on.
fn reached(e: &Elaborator, id: DefId) -> bool {
    let g = &e.ev();
    let reachable = match (e.library_index(), &e.unit.module.library_reach) {
        (Some(index), Some(reach)) => index
            .owner_of_path(g.def(id).path())
            .is_none_or(|f| f == 0 || reach.contains(&f)),
        _ => true,
    };
    match &e.unit.module.closure {
        None => reachable,
        Some(closure) => {
            let depended_on = closure
                .iter()
                .any(|n| (e.tables.namespace_defs.get(n)).is_some_and(|r| r.contains(&id.0)));
            if depended_on {
                return true;
            }
            let project = e.tables.namespace_defs.values().any(|r| r.contains(&id.0));
            !project && reachable
        }
    }
}

/// Whether `id`, unless it is a library definition's generated equation
/// made on demand (by whichever module names it first), is one a check of
/// the module alone makes too: one of the module's equation reach
/// (`ModuleState::equation_reach`), not only one that a namespace it
/// doesn't depend on happened to make first (SW-6380, SW-6382).
fn library_equation_made(e: &Elaborator, id: DefId) -> bool {
    let Some(reach) = &e.unit.module.equation_reach else {
        return true;
    };
    let path = e.kernel.def(id).path();
    let Some((owner, _)) = crate::equations::reserved_suffix(path) else {
        return true;
    };
    reach.contains(owner) || !e.tables.equations_done.iter().any(|k| k == owner)
}

/// What `decision_procedures` tries after the current module's own
/// definitions, in its order, with what that was worked out from
/// (`Elaborator::decision_order`).
///
/// The order depends only on the fields here and on the definitions below
/// `first_def`: earlier modules', library files' and the prelude's. So it is
/// reused while the fields are the same. Those definitions are never changed
/// once declared, and only a rewind removes them, which forgets the order.
/// (The check cache's undo of a failed replay also removes definitions, but
/// only ones declared during that replay, past every `first_def` seen
/// before it.) The current module's own definitions, which grow as it's
/// checked, aren't part of it.
///
/// It leaves out only what can never be a candidate: a checked or failed
/// definition not marked `instance` (outside the bootstrap, which is one of
/// the fields). A mark is only ever set while a definition is pending
/// (`kernel::mark_instance`), so pending ones stay in; everything else
/// (checked yet, written above the use, its result type) is still asked on
/// every call, as before.
pub(crate) struct DecisionOrder {
    first_def: usize,
    prelude_defs: usize,
    closure: Option<Vec<String>>,
    library_reach: Option<Rc<BTreeSet<usize>>>,
    namespace_defs: BTreeMap<String, Range<usize>>,
    bootstrap: bool,
    candidates: Rc<[DefId]>,
}

impl DecisionOrder {
    fn matches(&self, e: &Elaborator, first_def: usize, bootstrap: bool) -> bool {
        self.first_def == first_def
            && self.bootstrap == bootstrap
            && self.prelude_defs == e.tables.prelude_defs
            && self.closure == e.unit.module.closure
            && self.library_reach == e.unit.module.library_reach
            && self.namespace_defs == e.tables.namespace_defs
    }
}

/// `DecisionOrder::candidates` for the elaborator as it is now, remembered.
/// Its callers have the read recorder off ([`decision_procedures`]).
fn earlier_candidates(e: &Elaborator, first_def: usize, bootstrap: bool) -> Rc<[DefId]> {
    if let Some(order) = &*e.caches.decision_order.borrow()
        && order.matches(e, first_def, bootstrap)
    {
        return order.candidates.clone();
    }
    earlier_candidates_unrecorded(e, first_def, bootstrap)
}

fn earlier_candidates_unrecorded(e: &Elaborator, first_def: usize, bootstrap: bool) -> Rc<[DefId]> {
    let g = &e.ev();
    // A library file's definition is a candidate only where the module
    // needs that file: what else the run loaded doesn't count (SW-1354).
    // The D58 exceptions decide only propositions that need their own file,
    // so leaving the others out loses nothing.
    let index = e.library_index();
    let reachable = |id: DefId| match (&index, &e.unit.module.library_reach) {
        (Some(index), Some(reach)) if id.0 >= e.tables.prelude_defs => index
            .owner_of_path(g.def(id).path())
            .is_none_or(|f| f == 0 || reach.contains(&f)),
        _ => true,
    };
    let ordered: Vec<DefId> = match &e.unit.module.closure {
        None => (0..first_def)
            .rev()
            .map(DefId)
            .filter(|id| reachable(*id))
            .collect(),
        Some(closure) => {
            let mut all = Vec::new();
            for namespace in closure.iter().rev() {
                let Some(range) = e.tables.namespace_defs.get(namespace) else {
                    continue;
                };
                let mut ids: Vec<DefId> = range.clone().map(DefId).collect();
                ids.sort_by(|a, b| g.def(*a).path().cmp(g.def(*b).path()));
                all.extend(ids);
            }
            // The library files' few procedures (`List.decMem`, the
            // equality of `Map`, `Set` and `Float`: the D58 exceptions,
            // each deciding only propositions that can't be written
            // without its file loaded), by name: every definition
            // outside the core that no namespace of the project made.
            // File mode sees them as it sees everything.
            let project: Vec<Range<usize>> = e.tables.namespace_defs.values().cloned().collect();
            let mut library: Vec<DefId> = (e.tables.prelude_defs..first_def)
                .filter(|id| !project.iter().any(|range| range.contains(id)))
                .map(DefId)
                .filter(|id| reachable(*id))
                .collect();
            library.sort_by(|a, b| g.def(*a).path().cmp(g.def(*b).path()));
            all.extend(library);
            all.extend((0..e.tables.prelude_defs).rev().map(DefId));
            all
        }
    };
    let candidates: Rc<[DefId]> = ordered
        .into_iter()
        .filter(|id| {
            let def = g.def(*id);
            def.instance() || bootstrap || def.state() == State::Pending
        })
        .collect();
    *e.caches.decision_order.borrow_mut() = Some(DecisionOrder {
        first_def,
        prelude_defs: e.tables.prelude_defs,
        closure: e.unit.module.closure.clone(),
        library_reach: e.unit.module.library_reach.clone(),
        namespace_defs: e.tables.namespace_defs.clone(),
        bootstrap,
        candidates: candidates.clone(),
    });
    candidates
}

/// In a project, what the error says about decision procedures in
/// namespaces that were checked but that this one doesn't use: they'd
/// fit, but `auto` won't look there. At most three.
fn unrelated_hints(
    cx: &mut Ctx,
    error: Diagnostic,
    decidable: DataId,
    prop: &Value,
    depth: usize,
) -> Result<Diagnostic> {
    let Some(closure) = cx.e.unit.module.closure.clone() else {
        return Ok(error);
    };
    let current = cx.e.unit.module.namespace.clone().unwrap_or_default();
    let goal = Goal::new(prop);
    let mut error = error;
    let mut hints = 0;
    let namespaces: Vec<(String, std::ops::Range<usize>)> =
        cx.e.tables
            .namespace_defs
            .iter()
            .filter(|(name, _)| **name != current && !closure.contains(name))
            .map(|(name, range)| (name.clone(), range.clone()))
            .collect();
    for (namespace, range) in namespaces {
        let mut ids: Vec<DefId> = range.map(DefId).collect();
        ids.sort_by(|a, b| cx.g().def(*a).path().cmp(cx.g().def(*b).path()));
        for id in ids {
            if hints == 3 {
                return Ok(error);
            }
            if !cx.g().def(id).defined()
                || !cx.g().def(id).instance()
                || result_head(cx, id)? != Some(decidable)
            {
                continue;
            }
            let mut fits = false;
            attempt(cx, |cx| {
                fits = instantiate(cx, id, decidable, &goal, depth, false)?.is_some();
                Ok(None::<()>)
            })?;
            if fits {
                let name = cx.g().def(id).name().to_string();
                let short = name
                    .strip_prefix(&format!("{namespace}."))
                    .unwrap_or(&name)
                    .to_string();
                error = error.with_note(format!(
                    "`{short}` is in `{namespace}`, which `{current}` doesn't use"
                ));
                hints += 1;
            }
        }
    }
    Ok(error)
}

/// The data type that definition `id`'s result type is, after all its
/// parameters, if it is one; remembered (`Elaborator::result_heads`). `id`
/// must be final (`auto_eligible`), so the answer never changes.
fn result_head(cx: &Ctx, id: DefId) -> Result<Option<DataId>> {
    let e = cx.e;
    // A memo keyed by a declaration: a hit is a read of it, and so is a
    // miss, whose answer the declaration's interface hash covers. What
    // working it out reads (the definitions its type unfolds to reach the
    // head) isn't recorded, or a read list would depend on whether this
    // session had worked it out before (SW-6364).
    crate::reads::note_row(stitchwort_core::globals::HashKey::Def(id));
    if let Some(Some(head)) = e.caches.result_heads.borrow().get(id.0) {
        return Ok(*head);
    }
    let paused = e.kernel.env.pause_reads();
    let saved = crate::reads::take();
    // As if it took no steps, for the first to ask has no fewer left than the
    // next (SW-8957).
    let budget = &e.kernel.machine.budget;
    let head = budget.unseen(budget.limits(), || result_head_unrecorded(cx, id));
    if let Some(saved) = saved {
        crate::reads::resume(saved);
    }
    e.kernel.env.resume_reads(paused);
    head
}

fn result_head_unrecorded(cx: &Ctx, id: DefId) -> Result<Option<DataId>> {
    let e = cx.e;
    let g = cx.g();
    // A kept type is glued, so a type written through a nickname is a call
    // until forced.
    let mut ty = force(&g, g.def(id).ty_value().clone())?;
    let mut level = 0;
    while let Value::Pi(_, _, _, cod, binder) = &ty {
        ty = force(&g, cod.open(&g, level, binder)?)?;
        level += 1;
    }
    let head = match ty {
        Value::Data(d, _) => Some(d),
        _ => None,
    };
    let mut heads = e.caches.result_heads.borrow_mut();
    if heads.len() <= id.0 {
        heads.resize(g.env.def_count(), None);
    }
    heads[id.0] = Some(head);
    Ok(head)
}

/// Applies decision procedure `id` to fresh unknowns, unifies its result with
/// `Decidable goal`, and fills in what's left: `Decidable` arguments by
/// recursive search, auto arguments by proof search. Nothing of that where the
/// outer forms of the two tell that they differ (`decided_form.rs`).
/// `as_written`: a call in `goal` matches the same call in the procedure's
/// result by its arguments, before either is computed.
fn instantiate(
    cx: &mut Ctx,
    id: DefId,
    decidable: DataId,
    goal: &Goal<'_>,
    depth: usize,
    as_written: bool,
) -> Result<Option<Term>> {
    if !goal.may_be_decided_by(cx, id)? {
        return Ok(None);
    }
    let prop = goal.prop;
    let g = &cx.u();
    let mut ty = g.def(id).ty_value().clone();
    // Whether each parameter is mentioned by the ones after it or the
    // result: one that isn't needs no solution for its unknown.
    let mut mentioned = Vec::new();
    // Whether each parameter is a function of `()` whose result type doesn't
    // mention it: a decision passed unevaluated.
    let mut delayed = Vec::new();
    let mut written = g.def(id).ty().clone();
    let unit = cx.g().env.registry().data(Builtin::Unit);
    while let Term::Pi(_, _, dom, cod, _) = written.strip_loc() {
        mentioned.push(cod.mentions(0));
        delayed.push(matches!(dom.strip_loc(), Term::Pi(_, _, of, result, _)
            if matches!(of.strip_loc(), Term::Data(d, _) if Some(*d) == unit)
                && !result.mentions(0)));
        written = (**cod).clone();
    }
    let mut args = Vec::new();
    let mut arg_terms = Vec::new();
    while let Value::Pi(_, icit, dom, cod, _) = force(g, ty.clone())? {
        // Typed, so unification's first-order rule won't pair it with a
        // value of another type: `?p Greater h` against `?x < ?y` would
        // solve `?x: Int` with `Greater`, and the test is run at once
        // ([`verdict`]), long before the kernel would refuse it (SW-2961).
        let meta = cx.fresh_meta_of(&dom);
        let value = cx.eval(&meta)?;
        args.push((value.clone(), icit, (*dom).clone()));
        arg_terms.push((meta, icit));
        ty = cod.apply(g, value)?;
    }
    let wanted = Value::Data(decidable, vec![prop.clone()].into());
    let fits = if as_written {
        // Retrying parts as written, an unknown for a part (`p` of
        // `Decidable.andThen`) holds it as written too.
        let _calls =
            crate::state::ScopedCell::set(&g.attempt.calls_as_written, cx.parts_as_written);
        crate::unify::unify_solving_arguments(g, cx.level(), &ty, &wanted)?
    } else {
        cx.unify(&ty, &wanted)?
    };
    if !fits {
        return Ok(None);
    }
    for (i, (value, icit, dom)) in args.into_iter().enumerate() {
        if !matches!(force(g, value.clone())?, Value::Neutral(Head::Meta(_), _)) {
            continue;
        }
        let found = match force(g, dom)? {
            Value::Data(d, params) if d == decidable => {
                decide(cx, &params[0], depth + premise_cost(g, &params[0], prop)?)
            }
            dom if icit == Icit::Auto => prove(cx, &dom, depth + LEVEL),
            dom @ Value::Pi(..) => {
                let delayed = delayed.get(i).copied().unwrap_or(false);
                match decide_under(cx, dom, decidable, prop, depth, delayed) {
                    Ok(Some(found)) => Ok(found),
                    Ok(None) => return Ok(None),
                    Err(e) => Err(e),
                }
            }
            _ => return Ok(None),
        };
        let found = match found {
            Ok(found) => found,
            Err(e) => return give_up_on(e),
        };
        // The decision as found goes in the term, not its unknown's
        // solution read back, and the unknown is solved only if something
        // after it depends on it: a decision is a record that computes to
        // its fields, each holding the decisions it was made from
        // (`Decidable.orElse dp dq`'s test and proofs all mention `dp` and
        // `dq`), so read back it grows with each level of nesting.
        if mentioned.get(i).copied().unwrap_or(true) && !cx.unify(&value, &cx.eval(&found)?)? {
            return Ok(None);
        }
        if icit == Icit::Auto {
            cx.e.solve_now(&found)?;
        }
        arg_terms[i].0 = found;
    }
    let term =
        (arg_terms.into_iter()).fold(Term::Def(id), |f, (arg, icit)| Term::app_icit(f, arg, icit));
    Ok(Some(term))
}

/// A family of decisions, for an instance's premise of type `ty`, a chain
/// of `∀`s ending in `Decidable X` (`Decidable.dite`'s `∀ (h: p) =>
/// Decidable (yes h)`): `X` decided with the binders bound as fresh
/// variables, abstracted over them as `h₁ … hₖ => decision`. `None` if the
/// chain ends in something else.
///
/// The decision is a term in the context with the binders, so wrapping it
/// in one lambda per binder makes it a term in the context without them:
/// the binders' de Bruijn indices are the lambdas' own. Nothing found under
/// them can escape them otherwise: an unknown made under them takes them as
/// arguments ([`Ctx::fresh_meta`]), and one made before can't be solved
/// with a value that mentions them, since its arguments don't cover them
/// (`unify.rs`, `rename`). The caller's transaction undoes the unknowns
/// made here if the instance fails.
///
/// `delayed`: the first binder is a `()` that `X` doesn't mention
/// (`Decidable.andThen`'s `Unit → Decidable q`). It is bound as a
/// definition, `()` itself, which unknowns don't take as an argument: a
/// conjunction of n parts nests n of them, and each part's unknowns would
/// otherwise be applied to all those outside it.
// Depth: not recursive itself; `decide` re-enters `instantiate` at a
// greater `depth`, bounded by MAX_DEPTH as for a `Decidable X` premise.
fn decide_under(
    cx: &mut Ctx,
    ty: Value,
    decidable: DataId,
    prop: &Value,
    depth: usize,
    delayed: bool,
) -> Result<Option<Term>> {
    let g = &cx.u();
    let mark = cx.mark();
    let mut binders = Vec::new();
    let under = |cx: &mut Ctx| -> Result<Option<Term>> {
        let mut ty = force(g, ty)?;
        while let Value::Pi(name, icit, dom, cod, _) = ty {
            // The variable's mark, as `bind_hidden` gives it, is the
            // lambda's too.
            let proof = cx.mark_of_type(&dom);
            let every_value = !delayed && proof != ProofMark::Proof;
            if every_value && cx.e.decl.no_quantified_tests.get() {
                return Ok(None);
            }
            let x = if delayed && binders.is_empty() {
                let (unit, trivial) = crate::check::builtin_ctor(cx, Builtin::Trivial)?;
                let value = Term::Ctor(unit, trivial, Vec::new());
                let ty = Term::Data(unit, Vec::new());
                cx.define(None, name.clone(), (*dom).clone(), ty, value)?;
                Value::Ctor(unit, trivial, Vec::new().into())
            } else {
                let x = cx.fresh_var(&dom);
                cx.bind_hidden(name.clone(), (*dom).clone());
                x
            };
            binders.push((name, icit, proof));
            ty = force(g, cod.apply(g, x)?)?;
        }
        let Value::Data(d, params) = ty else {
            return Ok(None);
        };
        if d != decidable {
            return Ok(None);
        }
        let cost = premise_cost(g, &params[0], prop)?;
        decide(cx, &params[0], depth + cost).map(Some)
    };
    let found = under(cx);
    cx.reset(mark);
    Ok(found?.map(|body| {
        (binders.into_iter().rev()).fold(body, |body, (name, icit, proof)| {
            Term::Lam(name, icit, Rc::new(body), proof)
        })
    }))
}

/// How much deeper deciding an instance's premise `part` goes than deciding
/// `prop`: a little for a smaller proposition, a whole level otherwise, so a
/// premise as large as the goal can't recurse far.
fn premise_cost(g: &crate::unify::Unifier<'_>, part: &Value, prop: &Value) -> Result<usize> {
    Ok(if size(&g.ev, part)? < size(&g.ev, prop)? {
        1
    } else {
        LEVEL
    })
}

/// The number of data types, constructors and equations in a proposition: a
/// measure of whether one is part of another. What it shares is walked once
/// and counted wherever it stands.
fn size(g: &Ev, value: &Value) -> Result<usize> {
    enum Step {
        Count(Value),
        /// The parts of this value are counted: the total was this before.
        Counted(Value, usize),
    }
    fn parts(value: &Value) -> &[Value] {
        match value {
            Value::Data(_, args) => args,
            Value::Ctor(_, _, fields) => fields,
            _ => &[],
        }
    }
    let mut total = 0usize;
    let mut met = Met::new();
    // A list on the heap: a proposition can hold a value as deep as a list
    // is long.
    let mut pending = vec![Step::Count(value.clone())];
    while let Some(step) = pending.pop() {
        let value = match step {
            Step::Count(value) => force(g, value)?,
            Step::Counted(value, before) => {
                met.keep(parts(&value), &value, total - before);
                continue;
            }
        };
        total = total.saturating_add(1);
        if let Value::Eq(ty, x, y) = &value {
            pending.extend([y, x, ty].map(|part| Step::Count((**part).clone())));
            continue;
        }
        let parts = parts(&value);
        if let Some(&counted) = met.kept(parts) {
            total = total.saturating_add(counted);
        } else if !parts.is_empty() {
            pending.push(Step::Counted(value.clone(), total));
            pending.extend(parts.iter().rev().cloned().map(Step::Count));
        }
    }
    Ok(total)
}

#[cfg(test)]
mod tests {
    use stitchwort_core::{DataId, Value};

    /// A proposition that holds a value a million constructors deep is
    /// measured without overflowing the stack (SW-5161).
    #[test]
    fn a_deep_proposition_is_measured() {
        let e = crate::Elaborator::test_elaborator();
        let mut deep = Value::var_unmarked(0);
        for _ in 0..1_000_000 {
            deep = Value::Ctor(DataId(0), 1, vec![Value::var_unmarked(1), deep].into());
        }
        let prop = Value::Data(DataId(0), vec![deep, Value::var_unmarked(2)].into());
        // The data type, each constructor with its first field, the innermost
        // variable and the second argument.
        assert_eq!(super::size(&e.ev(), &prop).unwrap(), 2_000_003);
    }

    /// A value that shares its parts is counted as the tree it stands for,
    /// in the time of what it holds (SW-2418).
    #[test]
    fn a_shared_value_is_measured_without_walking_its_tree() {
        let e = crate::Elaborator::test_elaborator();
        let measured = |depth| {
            let shared = crate::met::doubled(depth, Value::var_unmarked(0));
            let prop = Value::Data(DataId(0), vec![shared.clone(), shared].into());
            super::size(&e.ev(), &prop).unwrap()
        };
        // The data type, and twice a tree of 2^(depth + 1) - 1 nodes.
        assert_eq!(measured(3), 1 + 2 * 15);
        assert_eq!(measured(40), 1 + 2 * ((1 << 41) - 1));
        // Past what a count holds.
        assert_eq!(measured(100), usize::MAX);
    }
}
