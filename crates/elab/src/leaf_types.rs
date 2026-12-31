//! The types that the unknowns of an arm's body turned out to be, written into
//! its term once it is checked ([`write_types`], SW-9274).
//!
//! An unknown stands in a term as a call of every variable in scope, and is
//! replaced by its solution only when the whole declaration is done. A `match`
//! inside another is checked once for each case of the outer one that reaches
//! it, and each check has a term of its own: with 25 cases outside and some
//! hundreds inside, of a body of a few lines with 40 variables in scope, those
//! calls took over 2 GB until the end. Nearly all stand for an implicit
//! argument such as `Nat`, or for the abilities of a call that has none.
//!
//! What the declaration comes to doesn't change: a type is written only if
//! replacing the unknown at the end would give the same term, and nothing in
//! between could tell. So it has only data types, sorts and variables, and
//! the empty row and the divergences count as types here:
//! - no unknown, whose solution may come later;
//! - no definition: which helpers a `match` may turn out to be is looked for
//!   among the definitions its body mentions (`Elaborator::reuse_helper`), and
//!   what a call computes to may change until the end;
//! - and none is written where a `let` in scope is itself a type
//!   (`let T := List Nat`), which would be folded back into it
//!   ([`crate::unify::refold`]; nothing else a `let` can be is part of such a
//!   type and is folded).
//!
//! The unknown must be the arm's own, so that taking its solution back takes
//! the arm's term too.

use std::cell::{Cell, RefCell};

use stitchwort_core::collections::HashMap;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, eval, force, quote_as_written};
use stitchwort_core::{DataId, Ev, Limits, Term, Value};

use crate::check::Ctx;
use crate::unify::{as_made, fold_back};

/// How many arguments the declaration's unknowns must have between them, if
/// each had the variables now in scope, before anything is written: some 2 MB.
/// Nearly every declaration ends with fewer, and is left as it was.
const WORTH_WRITING: usize = 20_000;

/// The walk's limits. It is no part of what the declaration may take: a walk
/// that runs out leaves the term as it was.
const LIMITS: Limits = Limits {
    work: 1_000_000,
    stack: 256 * 1024,
    size: 10_000,
    frames: 10_000,
    native_frames: 10_000,
};

/// `term`, an arm's body just checked in `cx`, with each of its unknowns made
/// since there were `from` that stands for a plain type replaced by it.
#[inline(never)]
pub(crate) fn write_types(cx: &Ctx, term: Term, from: usize) -> Term {
    let made = cx.metas().metas.borrow().len();
    if made == from || made.saturating_mul(cx.level()) < WORTH_WRITING {
        return term;
    }
    let g = cx.g();
    let written = g.machine.budget.unseen(LIMITS, || {
        // Reading a solution here decides nothing.
        let _unnoted = cx.metas().unnoted();
        if a_let_is_a_type(cx)? {
            return Ok(None);
        }
        written(cx, &term, from)
    });
    match written {
        Ok(Some(written)) => written,
        Ok(None) | Err(_) => term,
    }
}

type Result<T> = std::result::Result<T, stitchwort_core::ResourceError>;

fn a_let_is_a_type(cx: &Ctx) -> Result<bool> {
    for (level, def) in cx.lets.iter().enumerate() {
        if def.is_some() {
            match force(&cx.g(), cx.types[level].clone())? {
                // An unknown may turn out to be one.
                Value::Sort(_) | Value::Neutral(Head::Meta(_), _) => return Ok(true),
                Value::Data(d, _) if of_abilities(&cx.g(), d) => return Ok(true),
                _ => {}
            }
        }
    }
    Ok(false)
}

/// Whether `d` is the type of ability rows, or of divergences.
fn of_abilities(g: &Ev, d: DataId) -> bool {
    let registry = g.env.registry();
    registry.is_data(Builtin::Row, d) || registry.is_data(Builtin::Divergence, d)
}

fn written(cx: &Ctx, term: &Term, from: usize) -> Result<Option<Term>> {
    let g = cx.g();
    let level = cx.level();
    // As many of them as the deepest place looked at has in scope.
    let variables: RefCell<Vec<Value>> = RefCell::default();
    let closed: RefCell<HashMap<(usize, usize), Term>> = RefCell::default();
    let failed = Cell::new(None);
    let type_let = Cell::new(false);
    let solution = |t: &Term, under: usize| -> Result<Option<Term>> {
        let Some((m, args)) = as_made(t).filter(|(m, _)| *m >= from) else {
            return Ok(None);
        };
        if let Some(closed) = closed.borrow().get(&(m, args)) {
            return Ok(Some(closed.clone()));
        }
        // An operator's dictionary is looked for in the term by its unknown
        // (`Elaborator::specialise_operators`); a helper's call is no type; and
        // one that the queue filled is replaced by the term it was filled with
        // (`MetaStore::lifted_calls`), not by its solution read back.
        if cx.metas().meta_frozen(m)
            || cx.metas().lifted_calls.borrow().contains_key(&m)
            || cx.e.attempt.operator_dictionaries.borrow().contains_key(&m)
            || cx.metas().meta_solution(m).is_none()
        {
            return Ok(None);
        }
        let mut variables = variables.borrow_mut();
        let scope = level + under;
        for l in variables.len()..scope {
            variables.push(Value::var_unmarked(l));
        }
        let value = eval(&g, &variables[..scope], t)?;
        let ty = quote_as_written(&g, scope, &value)?;
        let Some(is_closed) = plain_type(&g, &ty) else {
            return Ok(None);
        };
        if is_closed {
            closed.borrow_mut().insert((m, args), ty.clone());
        }
        Ok(Some(ty))
    };
    let hook = |t: &Term, under: usize| -> Option<Term> {
        // Nothing more is looked at once the answer is known.
        if type_let.get() || failed.get().is_some() {
            return Some(Term::Refl);
        }
        let found = match t {
            Term::Let(_, ty, ..) => solution(ty, under).map(|solved| {
                let ty = solved.as_ref().unwrap_or(ty).strip_loc();
                type_let.set(match ty {
                    Term::Data(d, _) => of_abilities(&g, *d),
                    Term::Pi(..) | Term::Eq(..) => false,
                    _ => true,
                });
                None
            }),
            Term::App(..) | Term::Meta(_) => solution(t, under),
            _ => Ok(None),
        };
        found.unwrap_or_else(|e| {
            failed.set(Some(e));
            None
        })
    };
    let written = fold_back(&g, term, 0, &hook)?;
    match failed.take() {
        Some(e) => Err(e),
        None => Ok(written.filter(|_| !type_let.get())),
    }
}

/// Whether `ty` is made of data types, sorts, variables, the empty row and the
/// divergences alone, and if so whether it mentions no variable.
fn plain_type(g: &Ev, ty: &Term) -> Option<bool> {
    let mut closed = true;
    for (part, _) in ty.subterms() {
        match part {
            Term::Var(_) => closed = false,
            Term::Data(..) | Term::Sort(_) => {}
            Term::Ctor(d, _, args) if args.is_empty() && of_abilities(g, *d) => {}
            _ => return None,
        }
    }
    Some(closed)
}

/// Whether `solution` is made of data types, constructors and sorts alone,
/// such as `List Nat` or the empty row: the same whatever it is a function of.
pub(crate) fn plain_and_closed(solution: &Term) -> bool {
    let part = |t: &Term| matches!(t, Term::Data(..) | Term::Ctor(..) | Term::Sort(_));
    solution.subterms().all(|(t, _)| part(t))
}

/// How many arguments the solved unknowns in `term` are applied to, for
/// [`crate::work_counts`].
#[cfg(feature = "test-bypass")]
pub(crate) fn arguments_left(cx: &Ctx, term: &Term) -> usize {
    let metas = cx.metas();
    let _unnoted = metas.unnoted();
    let mut left = 0;
    let mut pending = vec![term];
    while let Some(t) = pending.pop() {
        match as_made(t) {
            Some((m, args)) if !metas.meta_frozen(m) && metas.meta_solution(m).is_some() => {
                left += args;
            }
            _ => t.for_each_child(|child, _| pending.push(child)),
        }
    }
    left
}
