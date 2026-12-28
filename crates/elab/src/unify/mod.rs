//! Pattern unification for metavariables, and zonking (substituting solutions
//! back into terms). Follows András Kovács' elaboration-zoo.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use crate::check::quote_internal;
use stitchwort_core::budget::{Phase, ResourceError, Result};
use stitchwort_core::collections::{HashMap, HashSet};
use stitchwort_core::proof_counts;
use stitchwort_core::value::{
    Closure, CompareAt, Elim, Head, Relation, ShapeKey, ShapeMemo, Spine, apply_icit, body_seen,
    cast_at, conv, eval, expand_step, fire_cast, force, force_solved, is_call_field, is_eta_type,
    is_folded, matches_at_once, opens_by_tree, project, project_call, proof_field, proof_param,
    quote_as_written, quote_at_most, quote_folded, same_closure_solved, same_stuck_trees, sealed,
    underapplied, unfold_folded, unfold_folded_head, unfold_once, unfolds_head,
};
use stitchwort_core::{BigUint, DefId, Ev, Icit, Term, Value};
use stitchwort_core::{nat_add, native};

use crate::state::{Attempt, Scoped, ScopedCell, Stats};

mod arguments;
mod calls;
mod fold;
/// Data types with proof positions, built in the kernel, for the unifier's
/// tests of proof irrelevance (docs/proposals/proof-irrelevance.md §8) here
/// and in `undo.rs`.
#[cfg(test)]
pub(crate) mod proof_fixture;
mod rules;
mod run;
mod solve;
mod structure;
#[cfg(test)]
pub(crate) mod tests;
mod zonk;

pub(crate) use self::arguments::*;
pub(crate) use self::calls::*;
pub(crate) use self::fold::*;
pub use self::rules::*;
pub(crate) use self::run::*;
pub(crate) use self::solve::*;
pub(crate) use self::structure::*;
pub use self::zonk::*;

/// What the unifier works on: the evaluator's context, the
/// metavariables (the attempt's store), and its own state, in the
/// [`Attempt`].
/// Derefs to the [`Ev`], so it is passed where one is wanted.
#[derive(Clone, Copy)]
pub(crate) struct Unifier<'a> {
    pub(crate) ev: Ev<'a>,
    pub(crate) store: &'a crate::state::MetaStore,
    pub(crate) attempt: &'a Attempt,
    pub(crate) stats: &'a Stats,
    /// The global instances, for working out a type constructor from the
    /// instance an obligation on it will take ([`by_instance`]); `None`
    /// where there are none to read (the unit tests).
    pub(crate) instances: Option<&'a crate::state::Instances>,
    /// The types of the context's variables, by level, when the unifier was
    /// made from a context ([`crate::check::Ctx::u_typed`]): where a variable's
    /// mark is read from once its own says "unknown" ([`is_proof`]).
    pub(crate) types: Option<&'a [Value]>,
}

impl<'a> std::ops::Deref for Unifier<'a> {
    type Target = Ev<'a>;

    fn deref(&self) -> &Ev<'a> {
        &self.ev
    }
}

/// Makes `a` and `b` equal by solving metavariables, with `level` variables in
/// scope. `Ok(false)` if they can't be made equal; an error if it ran out of
/// resources before finding out. A `false` may be followed by trying another
/// way; an error never is.
///
/// The pairs still to unify are kept on a work list, depth first and left to
/// right as a recursive version would take them, so metavariables are solved
/// in the same order; a function type's codomain is only evaluated once its
/// domain has been unified, so it sees the solutions.
///
/// **Precondition: homogeneous values**, as for `value::conv`: `a` and `b`
/// have the same type, since two proofs are equal unlooked at (rule I).
/// Unlike the kernel's, a wrong "equal" here can't be unsound, since the
/// kernel checks what the elaborator builds, but it can solve an unknown
/// with a value of the wrong type: the callers of
/// docs/proposals/full-proof-irrelevance-audit.md §5's third group, which
/// may compare values of different types, live with that. **The level**
/// is above every free variable of `a` and `b`, as fresh variables are
/// made from it. And it isn't atomic: a pair that fails part-way keeps
/// what was solved before it, a whole proof solved by rule I included, so
/// a caller that tries another way after a `false` runs the first inside
/// `undo::transaction`.
#[track_caller]
pub(crate) fn unify(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> Result<bool> {
    unify_at(g, level, a, b, std::panic::Location::caller())
}

/// [`unify`] with the location to count it at: for a wrapper that reaches
/// this through a closure, which would otherwise name the closure's line.
pub(crate) fn unify_at(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    at: &'static std::panic::Location<'static>,
) -> Result<bool> {
    let _scope = stitchwort_core::open_counts::scope("unify");
    let same = unify_in(g, level, a, b)?;
    if proof_counts::on() && both_proofs(g, a, b)? {
        proof_counts::record_caller(g, "unify", at, !same);
    }
    Ok(same)
}

/// Whether `v` is a proof (docs/core.md, "Proof marks"): the kernel's
/// marks ([`stitchwort_core::value::is_proof`]), and for an unsolved
/// unknown at the head, its type's sort, [`ProofMark::Unknown`] while that
/// isn't known.
pub(crate) fn is_proof(g: &Unifier<'_>, v: &Value) -> Result<ProofMark> {
    match stitchwort_core::value::is_proof(g, v) {
        ProofMark::Unknown => {}
        known => return Ok(known),
    }
    match v {
        Value::Neutral(Head::Meta(m), spine)
            if g.meta_solution(*m).is_none()
                && spine.iter().all(|e| matches!(e, Elim::App(..))) =>
        {
            meta_mark(g, *m)
        }
        Value::Neutral(Head::Var(level, _, ProofMark::Unknown), spine)
            if spine.iter().all(|e| matches!(e, Elim::App(..))) =>
        {
            late_mark(g, *level)
        }
        _ => Ok(ProofMark::Unknown),
    }
}

/// The mark of the context's variable `level`, read off its type as the
/// type now stands: for a variable bound while its type was an unknown (an
/// unannotated lambda's parameter), whose own mark stays "unknown" after
/// the type is solved to a proposition (docs/proposals/late-proof-marks.md).
/// Nothing is kept, so a solution taken back leaves no stale mark. Unknown
/// for a variable above the context (a binder opened here, which has its
/// binder's mark already) and where the unifier has no context.
///
/// The values compared must be the context's own. An unmarked variable
/// below the context's length that isn't the context's (one kept from a
/// binding since left, or from a walk that counts from 0) is read by the
/// type at its level. Rule I needs both sides to be proofs, so one side
/// misread changes nothing when the other really is a proof; with both
/// misread, two different values are called equal, which the kernel
/// refuses if it reaches a term, and which can pick another candidate if
/// it doesn't.
fn late_mark(g: &Unifier<'_>, level: usize) -> Result<ProofMark> {
    let Some(types) = g.types else {
        return Ok(ProofMark::Unknown);
    };
    let Some(ty) = types.get(level) else {
        return Ok(ProofMark::Unknown);
    };
    stitchwort_core::value::mark_of_type(g, ty, &|l| types.get(l).cloned(), types.len() + 1_000_000)
}

/// Whether unknown `m`, applied to anything, is a proof: whether its type
/// ends in a proposition, read through its function types. Unknown while
/// the type's sort isn't known (an unknown type, a type variable).
///
/// Worked out once and kept on the unknown (the SW-4671 review's F3): a
/// decided mark for as long as no solution is taken back (the store's
/// `meta_epoch`; within an epoch solutions are only added, and they only
/// decide more), an unknown one until anything more is solved. So taking
/// a solution back can't leave a stale mark (the audit's condition G),
/// and the answer never depends on the budget: running out is an error,
/// passed on, not "unknown". The codomains are applied to variables far
/// above any in scope; the type is only looked at, never read back or
/// compared, and a cast's test inside it compares at the reserved levels
/// above even those (`value::RESERVED_LEVELS`).
fn meta_mark(g: &Unifier<'_>, m: usize) -> Result<ProofMark> {
    let epoch = g.store.meta_epoch.get();
    let solved = g.store.meta_trail.borrow().len();
    let (ty, scope, kept) = {
        let metas = g.store.metas.borrow();
        let Some((ty, scope)) = metas[m].ty.clone() else {
            return Ok(ProofMark::Unknown);
        };
        (ty, scope, metas[m].mark.get())
    };
    match kept {
        Some((e, _, mark)) if e == epoch && mark != ProofMark::Unknown => return Ok(mark),
        Some((e, t, mark)) if e == epoch && t == solved => return Ok(mark),
        _ => {}
    }
    let mut ty = ty;
    let mut mark = ProofMark::Unknown;
    for depth in 0..32 {
        ty = match force(g, ty)? {
            Value::Eq(..) => {
                mark = ProofMark::Proof;
                break;
            }
            Value::Data(d, _) => {
                mark = ProofMark::of_sort(g.data(d).sort());
                break;
            }
            Value::Sort(_) => {
                mark = ProofMark::NotProof;
                break;
            }
            Value::Pi(_, _, _, cod, binder) => {
                cod.apply(g, Value::var_marked(scope + 1_000_000 + depth, binder))?
            }
            _ => break,
        };
    }
    g.store.metas.borrow()[m]
        .mark
        .set(Some((epoch, solved, mark)));
    Ok(mark)
}

/// Whether `a` and `b` are both marked proofs ([`is_proof`]).
fn both_proofs(g: &Unifier<'_>, a: &Value, b: &Value) -> Result<bool> {
    Ok(is_proof(g, a)?.is_proof() && is_proof(g, b)?.is_proof())
}

/// Rule I in the unifier (docs/core.md, "Proof irrelevance"): two values
/// both marked proofs are equal, and nothing inside either is looked at or
/// solved, except that a side that is itself a solvable unknown (applied,
/// perhaps) is solved with the other, as at a proof position
/// ([`proof_position`]). `None` when they aren't both proofs.
fn by_rule_i(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> Result<Option<bool>> {
    if !both_proofs(g, a, b)? {
        return Ok(None);
    }
    proof_counts::record(g, proof_counts::Kind::RuleI, 1);
    proof_position(g, level, a, b).map(Some)
}

/// An unsolved unknown at the head: a side the proof-position rule may
/// solve whole, which rule I keeps (docs/proposals/full-proof-irrelevance.md
/// §4.3).
fn flexible_head(g: &Unifier<'_>, v: &Value) -> bool {
    matches!(v, Value::Neutral(Head::Meta(m), _) if g.meta_solution(*m).is_none())
}

/// The proof counters' pairs of proofs open in [`run_tasks`]: how long the
/// work list was below the pair's own tasks, and the solution trail's
/// length before it.
fn close_proof_pairs(g: &Unifier<'_>, open: &mut Vec<(usize, usize)>, work_len: usize) {
    while let Some(&(base, trail)) = open.last()
        && work_len <= base
    {
        open.pop();
        let solved = g.store.meta_trail.borrow().len().saturating_sub(trail);
        if solved > 0 {
            proof_counts::record(g, proof_counts::Kind::SolvedInsideProofs, 1);
            proof_counts::record(g, proof_counts::Kind::SolvedUnknowns, solved as u64);
        }
    }
}

/// [`unify`] as a comparison of its own, inside another: no pair of it
/// waits ([`nested`]).
fn unify_in(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> Result<bool> {
    nested(g, || {
        run(g, vec![Task::Values(level, a.clone(), b.clone())])
    })
}

/// Runs `f` with no pair waiting: a comparison inside another, or for a
/// caller that wants `true` or `false`, answers for itself, so a pair stuck
/// on a pending unknown in it fails it, as it always has; the comparison
/// around it decides whether the whole pair waits ([`unify_waiting`]).
///
/// Inlined where it's called, under every level of a nested comparison, so
/// the trace's guard is in a copy of its own.
fn nested<T>(g: &Unifier<'_>, f: impl FnOnce() -> Result<T>) -> Result<T> {
    if crate::trace::unify_wanted() {
        return nested_traced(g, f);
    }
    let _waiting = Scoped::set(&g.attempt.waiting, None);
    let _open = ScopedCell::set(&g.attempt.nested_runs, g.attempt.nested_runs.get() + 1);
    f()
}

/// [`nested`] with `STITCHWORT_TRACE_UNIFY` set: the trace counts the
/// nesting.
#[cold]
#[inline(never)]
fn nested_traced<T>(g: &Unifier<'_>, f: impl FnOnce() -> Result<T>) -> Result<T> {
    let _traced = crate::trace::Nested::enter();
    let _waiting = Scoped::set(&g.attempt.waiting, None);
    let _open = ScopedCell::set(&g.attempt.nested_runs, g.attempt.nested_runs.get() + 1);
    f()
}

/// A pair that can't be decided yet ([`unify_waiting`]), with `level`
/// variables in scope.
#[derive(Clone)]
pub(crate) struct Waiting {
    pub(crate) level: usize,
    pub(crate) a: Value,
    pub(crate) b: Value,
}

/// What [`unify_waiting`] finds.
pub(crate) enum Answer {
    /// Equal, with what was solved to make them so.
    Yes,
    /// They can't be made equal.
    No,
    /// Equal but for these pairs, each failing only where a side is an
    /// unknown the queue still has to settle, or stuck on one: the rest is
    /// solved, and the pairs are decided once those unknowns are
    /// (docs/proposals/postponement.md, stage 6).
    Blocked(Vec<Waiting>),
}

/// Tri-state unification (docs/proposals/postponement.md, stage 6): as
/// [`unify`], except that a pair that fails where one side is an unknown
/// still pending in the queue ([`set_pending`]), or a neutral term mentioning
/// one, is set aside instead of failing the comparison, and the rest goes
/// on. Only the outer comparison sets pairs aside: one nested in it (a
/// call's arguments compared on their own) answers `true` or `false`, and
/// the pair it was part of is then the one set aside.
pub(crate) fn unify_waiting(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
    pending: &HashSet<usize>,
) -> Result<Answer> {
    let waiting = Scoped::set(&g.attempt.waiting, Some(Vec::new()));
    let saved_pending = Scoped::set(&g.attempt.pending, pending.clone());
    let memo = Scoped::set(&g.attempt.call_memo, None);
    let result = run(g, vec![Task::Values(level, a.clone(), b.clone())]);
    drop(memo);
    drop(saved_pending);
    let waiting = waiting.finish().unwrap_or_default();
    Ok(match result? {
        false => Answer::No,
        true if waiting.is_empty() => Answer::Yes,
        true => Answer::Blocked(waiting),
    })
}

/// [`unify`] that goes on past a pair that differs, keeping what the other
/// pairs solved: for a caller that is about to report an error and wants
/// the unknowns the parts that do agree fix known first (a spec given as
/// `_` beside a parser that differs). Each solution makes its own pair
/// equal, whatever the pairs around it do. Whether a pair differed where
/// neither side is an unknown, or stuck on one: a clash that no solution
/// of an unknown can mend; and whether such a pair was a type (a sort, a
/// function type, a data type), where a solution beside it may have the
/// wrong type.
pub(crate) fn unify_what_agrees(
    g: &Unifier<'_>,
    level: usize,
    a: &Value,
    b: &Value,
) -> Result<Clashes> {
    nested(g, || {
        let _memo = Scoped::set(&g.attempt.call_memo, Some(CallMemo::default()));
        let mut work = vec![Task::Values(level, a.clone(), b.clone())];
        let mut clashes = Clashes::default();
        while let Some(task) = work.pop() {
            g.machine.budget.step()?;
            match task {
                Task::Open(..) => {}
                Task::Values(level, a, b) => {
                    let (x, y) = (a.clone(), b.clone());
                    let same = unify_step(g, level, &a, &b, &mut work)?
                        || values_differ(g, level, a, b, &mut work)?;
                    if !same && !(flexible(g, &x)? || flexible(g, &y)?) {
                        clashes.any = true;
                        clashes.types |= is_type(g, &x)? || is_type(g, &y)?;
                    }
                }
                task => {
                    other_task(g, task, &mut work)?;
                }
            }
        }
        Ok(clashes)
    })
}

/// What [`unify_what_agrees`] found.
#[derive(Default)]
pub(crate) struct Clashes {
    pub(crate) any: bool,
    pub(crate) types: bool,
}

fn is_type(g: &Unifier<'_>, v: &Value) -> Result<bool> {
    Ok(matches!(
        force(g, v.clone())?,
        Value::Sort(_) | Value::Pi(..) | Value::Data(..)
    ))
}

/// Whether `v` is an unknown applied, or stuck on one.
fn flexible(g: &Unifier<'_>, v: &Value) -> Result<bool> {
    Ok(matches!(force(g, v.clone())?, Value::Neutral(Head::Meta(_), _)) || blocked(g, v)?)
}

/// Whether the failing pair `a`, `b` waits ([`unify_waiting`]); set aside
/// if so.
fn sets_aside(g: &Unifier<'_>, level: usize, a: &Value, b: &Value) -> Result<bool> {
    if g.attempt.waiting.borrow().is_none() || g.attempt.pending.borrow().is_empty() {
        return Ok(false);
    }
    if !(on_pending(g, level, a)?
        || on_pending(g, level, b)?
        || solved_once_filled(g, level, a, b)?
        || solved_once_filled(g, level, b, a)?)
    {
        return Ok(false);
    }
    if let Some(w) = g.attempt.waiting.borrow_mut().as_mut() {
        w.push(Waiting {
            level,
            a: a.clone(),
            b: b.clone(),
        });
    }
    Ok(true)
}

/// [`on_pending`], with `pending` as the unknowns the queue still has to
/// settle: for a check that needs `v`'s shape (`queue::headed_by_pending`).
pub(crate) fn on_pending_in(
    g: &Unifier<'_>,
    level: usize,
    v: &Value,
    pending: &HashSet<usize>,
) -> Result<bool> {
    let _pending = Scoped::set(&g.attempt.pending, pending.clone());
    on_pending(g, level, v)
}

/// Whether `v` may yet become something else once the queue settles a
/// pending unknown: it is a pending unknown applied to anything, or it is
/// flexible (another unknown applied, a stuck call, a sum on either) and
/// mentions one. A constructor, a type former or a variable applied is
/// rigid, and a pair failing there fails for good.
fn on_pending(g: &Unifier<'_>, level: usize, v: &Value) -> Result<bool> {
    let v = match force(g, v.clone())? {
        Value::NatAdd(_, base) => force(g, (*base).clone())?,
        v => v,
    };
    match &v {
        Value::Neutral(Head::Meta(m), _) if pending(g, *m) => return Ok(true),
        Value::Neutral(Head::Meta(_) | Head::Def(_), _) => {}
        _ => return Ok(false),
    }
    if let Some(t) = quote_at_most(g, level, &v, KNOWN_CAP)? {
        return Ok(t
            .subterms()
            .any(|(t, _)| matches!(t, Term::Meta(m) if pending(g, *m))));
    }
    // Too large to read back cheaply (a call unfolded into a whole
    // proof's statement): look for each pending unknown, as the occurs
    // check does. There are few.
    let pending: Vec<usize> = g.attempt.pending.borrow().iter().copied().collect();
    for m in pending {
        if mentions_meta(g, level, m, &v)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `unknown`, an unknown applied to distinct variables, fails to be
/// solved as `other` only for what the queue's placeholders are applied to:
/// `?b p a` against `(x: p) → a` whose `a` is written with the placeholder of
/// `{ proof = x }`, made under a `k => …` that `?b` is outside of
/// (`Eq.cong (k => ((x: p) => k { proof = x }))`). A placeholder is applied
/// to every variable in scope and is frozen, so it can't be pruned of `k`;
/// filled, it is a term that need not mention it (SW-6466).
///
/// Nothing else that keeps an unknown from being solved waits: `?f (?g x)`
/// against a value with a placeholder in it isn't decided by filling that,
/// and its failure tells the caller to look for `?f` elsewhere first, as an
/// argument that `byComputing` proves does (SW-6497).
fn solved_once_filled(
    g: &Unifier<'_>,
    level: usize,
    unknown: &Value,
    other: &Value,
) -> Result<bool> {
    let Value::Neutral(Head::Meta(m), spine) = force(g, unknown.clone())? else {
        return Ok(false);
    };
    if frozen(g, m) {
        return Ok(false);
    }
    let mut scope = Vec::new();
    for elim in &spine {
        let Elim::App(arg, _) = elim else {
            return Ok(false);
        };
        match force(g, arg.clone())? {
            Value::Neutral(Head::Var(l, _, _), s) if s.is_empty() && !scope.contains(&l) => {
                scope.push(l);
            }
            _ => return Ok(false),
        }
    }
    let Some(other) = quote_at_most(g, level, other, KNOWN_CAP)? else {
        return Ok(false);
    };
    // `subterms` visits a placeholder's arguments straight after it.
    let mut within_placeholders = false;
    let mut subterms = other.subterms();
    while let Some((t, under)) = subterms.next() {
        let escapes = |t: &Term, under: usize| match t {
            Term::Var(ix) | Term::Case(ix, ..) | Term::NumCase(ix, ..) if *ix >= under => {
                !scope.contains(&(level - 1 - (ix - under)))
            }
            _ => false,
        };
        match t.spine().0 {
            Term::Meta(p) if pending(g, *p) && frozen(g, *p) => {
                within_placeholders |= t.subterms().any(|(t, inner)| escapes(t, under + inner));
                for _ in 1..t.subterms().count() {
                    subterms.next();
                }
            }
            Term::Meta(n) if *n == m => return Ok(false),
            _ if escapes(t, under) => return Ok(false),
            _ => {}
        }
    }
    Ok(within_placeholders)
}

/// Whether `v` is a call stuck on an unknown the queue still has to
/// settle, in a comparison whose failing pairs may wait for it
/// ([`unify_waiting`]): [`sets_aside`] would put the pair aside.
fn stuck_on_pending(g: &Unifier<'_>, level: usize, v: &Value) -> Result<bool> {
    if g.attempt.waiting.borrow().is_none() || g.attempt.pending.borrow().is_empty() {
        return Ok(false);
    }
    on_pending(g, level, v)
}

/// Whether `m` is pending (`Attempt::pending`).
fn pending(g: &Unifier<'_>, m: usize) -> bool {
    g.attempt.pending.borrow().contains(&m)
}

/// Whether unknown `m` is frozen, equal only to itself: a helper's not
/// lifted yet (`MetaStore::meta_frozen`), or a placeholder its queued check
/// hasn't filled (D2016's end state, stage 6). Only the check fills a
/// placeholder (invariant 2); a comparison that meets one waits for it
/// ([`unify_waiting`]) or fails.
fn frozen(g: &Unifier<'_>, m: usize) -> bool {
    g.store.meta_frozen(m) || g.store.mirrors.is_unfilled(m)
}

/// If `m` is the placeholder of a number literal `k` waiting for its type
/// (`MetaStore::waiting_literals`) and `other` is the numeral `k` at a known
/// type, `Nat`'s `k` or `Int`'s `OfNat k`: the type the literal waits on,
/// and that type (D2110). Nothing else: not another numeral, not a value
/// that only computes to `k`, not a type the literal could have that
/// writes `k` differently (`Fin`, `Float`), so the literal's term at that
/// type is exactly `other`.
fn literal_seen_through(g: &Unifier<'_>, m: usize, other: &Value) -> Option<(Value, Value)> {
    // Only while it is frozen: its own fill solves it as any unknown.
    if !g.store.mirrors.is_unfilled(m) {
        return None;
    }
    let (k, waits_on) = g.store.mirrors.literal(m)?;
    let reg = &g.env.registry();
    let ty = match other {
        Value::Nat(n) if **n == *k => Value::Data(
            reg.data(stitchwort_core::registry::Builtin::Nat)?,
            Vec::new().into(),
        ),
        Value::Ctor(d, c, fields)
            if reg.ctor(stitchwort_core::registry::Builtin::OfNat) == Some((*d, *c))
                && matches!(&fields[..], [Value::Nat(n)] if **n == *k) =>
        {
            Value::Data(*d, Vec::new().into())
        }
        _ => return None,
    };
    Some((waits_on, ty))
}
