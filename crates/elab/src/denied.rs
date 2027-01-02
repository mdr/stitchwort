//! A hypothesis that denies what holds as soon as it is computed: `'<' ∉ ['<',
//! ..rest]`, which is `¬('<' = '<' ∨ '<' ∈ rest)`, or `x ≠ x` (SW-9386).
//!
//! `arithmetic` refutes such a hypothesis about numbers, and nothing else did
//! about another type. What is denied is proved here by its shape alone: an
//! equation whose sides are equal by computing, a side of an `∨`, both of an
//! `∧`. So it is one rule for every type, and it looks for nothing.

use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{conv, force};
use stitchwort_core::{Icit, ProofMark, Term, Value};

use crate::check::{Ctx, Result, builtin_ctor};

/// The most `∨`s and `∧`s inside each other that are looked into: a list
/// written out is an `∨` for each item.
const NESTED: usize = 200;

/// The most steps one call takes, and the big-number work that takes about as
/// long: comparing the sides of an equation computes them, and a proof that
/// never looks at a fact about a huge number mustn't pay for it. A search asks
/// at each of its steps, so it is little.
const STEPS: u64 = 20_000;

/// A proof of `Void` from a hypothesis at one of `levels`, if one denies what
/// holds by computing.
pub(crate) fn void(cx: &Ctx, levels: impl Iterator<Item = usize>) -> Result<Option<Term>> {
    let g = cx.g();
    let Some(void) = g.env.registry().data(Builtin::Void) else {
        return Ok(None);
    };
    let mut levels = levels;
    let found = g.machine.budget.limited_work(STEPS, || -> Result<_> {
        for level in &mut levels {
            let Value::Pi(_, Icit::Explicit, denied, result, _) =
                force(&g, cx.types[level].clone())?
            else {
                continue;
            };
            let result = force(&g, result.apply(&g, cx.fresh_var(&denied))?)?;
            if !matches!(result, Value::Data(d, _) if d == void) {
                continue;
            }
            if let Some(proof) = by_shape(cx, &denied, 0)? {
                let hypothesis = Term::Var(cx.level() - 1 - level);
                return Ok(Some(Term::app(hypothesis, proof)));
            }
        }
        Ok(None)
    })?;
    Ok(found.flatten())
}

/// A proof of `goal`, a rule's premise, if it holds by its shape
/// ([`by_shape`]) or says that two different constructors differ
/// (`[b, ..rest] ≠ []`, SW-9389).
pub(crate) fn holds(cx: &mut Ctx, goal: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let found = g.machine.budget.limited_work(STEPS, || -> Result<_> {
        if let Some(proof) = by_shape(cx, goal, 0)? {
            return Ok(Some(proof));
        }
        let Value::Pi(name, Icit::Explicit, equation, result, _) = force(&g, goal.clone())? else {
            return Ok(None);
        };
        if !matches!(force(&g, (*equation).clone())?, Value::Eq(..)) {
            return Ok(None);
        }
        let mark = cx.mark();
        let level = cx.level();
        cx.bind_hidden(name.clone(), (*equation).clone());
        let refuted = match result.apply(&g, cx.env[level].clone()) {
            Ok(void) => crate::cases::refute_equation(cx, level, &void),
            Err(e) => Err(e.into()),
        };
        cx.reset(mark);
        Ok(refuted?.map(|body| Term::Lam(name, Icit::Explicit, Rc::new(body), ProofMark::Unknown)))
    })?;
    Ok(found.flatten())
}

/// A proof of the proposition `goal` by its shape.
///
/// Depth: one frame for each `∨` or `∧` inside another, at most [`NESTED`].
pub(crate) fn by_shape(cx: &Ctx, goal: &Value, depth: usize) -> Result<Option<Term>> {
    if depth >= NESTED {
        return Ok(None);
    }
    let g = cx.g();
    let registry = g.env.registry();
    Ok(match force(&g, goal.clone())? {
        Value::Eq(_, left, right) => conv(&g, cx.level(), &left, &right)?.then_some(Term::Refl),
        Value::Data(d, _) if registry.is_data(Builtin::Unit, d) => {
            let (d, c) = builtin_ctor(cx, Builtin::Trivial)?;
            Some(Term::ctor(d, c, Vec::new()))
        }
        Value::Data(d, sides) if registry.is_data(Builtin::Or, d) && sides.len() == 2 => {
            for (c, side) in sides.iter().enumerate() {
                if let Some(proof) = by_shape(cx, side, depth + 1)? {
                    return Ok(Some(Term::ctor(d, c, vec![proof])));
                }
            }
            None
        }
        Value::Data(d, sides) if registry.is_data(Builtin::And, d) && sides.len() == 2 => {
            let Some(first) = by_shape(cx, &sides[0], depth + 1)? else {
                return Ok(None);
            };
            by_shape(cx, &sides[1], depth + 1)?.map(|second| Term::ctor(d, 0, vec![first, second]))
        }
        _ => None,
    })
}
