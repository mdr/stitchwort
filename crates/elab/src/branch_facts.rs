//! What the branches of an unnamed condition know, where that isn't the
//! condition's proposition or its negation as the decision has them.
//!
//! - Where `x ∉ c` fails, `x ∈ c` is known, not `¬(x ∉ c)`.
//! - `x ∈ a ..< b` is decided as `List.inRange x a b = True`, two
//!   comparisons. `Decidable.elim` takes the proposition and the evaluator
//!   is strict, so with `List.Mem x (List.range a b)` there each test in a
//!   proof by computing would make the whole list. A branch knows the
//!   membership all the same, as under `if h: x ∈ a ..< b`: it is checked
//!   with that fact, whose proof is made from the decision's by
//!   `List.inRangeIff` (`Int.inRangeIff`). So too for a range among the
//!   parts of a conjunction.

use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::{DefId, Icit, ProofMark, Term};
use stitchwort_syntax::ast::Expr;

use crate::Ctx;
use crate::check::{Result, builtin_data, builtin_def};
use crate::logic::Logic;
use crate::membership;

/// What the branches know instead of the proposition (`holds`) and its
/// negation (`fails`), where they do.
#[derive(Clone, Default)]
pub(crate) struct Facts {
    pub(crate) holds: Option<Fact>,
    pub(crate) fails: Option<Fact>,
}

/// A fact a branch is checked under, and its proof from what the decision
/// gives the branch.
#[derive(Clone)]
pub(crate) struct Fact {
    pub(crate) prop: Term,
    /// Under one more variable than the condition, the decision's proof.
    proof: Term,
}

/// How a proposition differs from what is known of it.
enum Reading {
    Same,
    /// `inRange x a b = True`, known as `member`, by the proof `iff` of
    /// `inRange x a b = True ↔ member`.
    Range {
        member: Term,
        iff: Term,
    },
    And(Box<(Term, Reading)>, Box<(Term, Reading)>),
    Not(Box<(Term, Reading)>),
}

/// What the branches of `cond` know, `cond` read as `prop` with `decision`
/// (`None` while that waits).
pub(crate) fn facts(cx: &Ctx, cond: &Expr, prop: &Term, decision: Option<&Term>) -> Result<Facts> {
    let read = reading(cx, cond, prop)?;
    let holds = match &read {
        Reading::Same => None,
        read => Some(Fact {
            prop: known(cx, prop, read)?,
            proof: convert(cx, read, Term::Var(0), 1, true)?,
        }),
    };
    let fails = match (&read, denied(cx, cond, decision)) {
        (read, Some((member, decision))) => {
            let same = Reading::Same;
            let inner = match read {
                Reading::Not(inner) => &inner.1,
                _ => &same,
            };
            let proof = not_not(cx, member, decision)?;
            Some(Fact {
                prop: known(cx, member, inner)?,
                proof: convert(cx, inner, proof, 1, true)?,
            })
        }
        (Reading::Same, None) => None,
        (read, None) => {
            let tested = convert(cx, read, Term::Var(0), 2, false)?;
            Some(Fact {
                prop: not(cx, known(cx, prop, read)?)?,
                proof: assuming(Term::app(Term::Var(1), tested)),
            })
        }
    };
    Ok(Facts { holds, fails })
}

impl Fact {
    /// The fact's proof from `given`, the decision's; the fact and `given`
    /// being under `binders` more variables than the condition.
    pub(crate) fn proof(&self, cx: &Ctx, given: &Term, binders: usize) -> Result<Term> {
        let g = cx.g();
        Ok(self.proof.shift(&g, binders, 1)?.instantiate(&g, given)?)
    }

    /// `body`, checked under this fact, as it is under the decision's.
    pub(crate) fn under_given(&self, cx: &Ctx, body: &Term) -> Result<Term> {
        let g = cx.g();
        let inner = body.shift(&g, 1, 1)?;
        // A function or a pair is only checked against its type, so it
        // can't stand wherever the variable does.
        let needs_type = matches!(self.proof, Term::Lam(..) | Term::Ctor(..));
        if needs_type && body.mentions(0) {
            let ty = self.prop.shift(&g, 1, 0)?;
            return Ok(Term::let_("_".into(), ty, self.proof.clone(), inner));
        }
        Ok(inner.instantiate(&g, &self.proof)?)
    }
}

/// The `x ∈ c` that `cond` denies and its decision, when `cond` is `x ∉ c`
/// decided by `decision`.
fn denied<'t>(cx: &Ctx, cond: &Expr, decision: Option<&'t Term>) -> Option<(&'t Term, &'t Term)> {
    if !membership::is_denied_membership(cx, cond) {
        return None;
    }
    // As `membership::negation` makes it: `Decidable.not [p] d`.
    match decision?.spine().1[..] {
        [member, decision] => Some((member, decision)),
        _ => None,
    }
}

/// A proof of `member`, decided by `decision`, from one of `¬¬member`, the
/// variable the result is under.
fn not_not(cx: &Ctx, member: &Term, decision: &Term) -> Result<Term> {
    let not_not_of = membership::library_def(cx, "Std.Decidable.notNotOf")?;
    let g = cx.g();
    let head = Term::app_icit(
        Term::Def(not_not_of),
        member.shift(&g, 1, 0)?,
        Icit::Implicit,
    );
    Ok(Term::app(
        Term::app(head, decision.shift(&g, 1, 0)?),
        Term::Var(0),
    ))
}

/// How `prop`, which `cond` is read as, is known.
fn reading(cx: &Ctx, cond: &Expr, prop: &Term) -> Result<Reading> {
    let cond = membership::unbracketed(cond);
    if let Some((_, _, body)) = cond.as_chain_let() {
        return reading(cx, body, prop);
    }
    let prop = prop.strip_loc();
    match crate::logic::classify(cx, cond) {
        _ if membership::is_in_written_range(cond) => range(cx, prop),
        Some(Logic::Not(inner, _)) if membership::is_denied_membership(cx, cond) => {
            match prop.spine().1[..] {
                [inner_prop] => Ok(match reading(cx, inner, inner_prop)? {
                    Reading::Same => Reading::Same,
                    read => Reading::Not(Box::new((inner_prop.clone(), read))),
                }),
                _ => Ok(Reading::Same),
            }
        }
        Some(Logic::And(a, b)) => {
            let Term::Data(d, sides) = prop else {
                return Ok(Reading::Same);
            };
            let [p, q] = &sides[..] else {
                return Ok(Reading::Same);
            };
            if *d != builtin_data(cx, Builtin::And)? {
                return Ok(Reading::Same);
            }
            Ok(match (reading(cx, a, p)?, reading(cx, b, q)?) {
                (Reading::Same, Reading::Same) => Reading::Same,
                (left, right) => Reading::And(
                    Box::new((p.as_ref().clone(), left)),
                    Box::new((q.as_ref().clone(), right)),
                ),
            })
        }
        _ => Ok(Reading::Same),
    }
}

/// [`reading`] of `prop`, `inRange x a b = True` on `Nat` or `Int`.
fn range(cx: &Ctx, prop: &Term) -> Result<Reading> {
    let Term::Eq(_, test, _) = prop else {
        return Ok(Reading::Same);
    };
    let (head, args) = test.strip_loc().spine();
    let Term::Def(test) = head.strip_loc() else {
        return Ok(Reading::Same);
    };
    let g = cx.g();
    let iff = match g.def(*test).path().as_ref() {
        "Std.List.inRange" => "Std.List.inRangeIff",
        "Std.Int.inRange" => "Std.Int.inRangeIff",
        _ => return Ok(Reading::Same),
    };
    let iff: DefId = membership::library_def(cx, iff)?;
    let mut ty = g.def(iff).ty().clone();
    let mut proof = Term::Def(iff);
    for arg in args {
        let Term::Pi(_, _, _, result, _) = ty.strip_loc() else {
            unreachable!("`inRangeIff` takes what `inRange` does")
        };
        ty = result.instantiate(&g, arg)?;
        proof = Term::app(proof, arg.clone());
    }
    match ty.strip_loc() {
        Term::Data(_, sides) => Ok(Reading::Range {
            member: sides[1].as_ref().clone(),
            iff: proof,
        }),
        _ => unreachable!("`inRangeIff` states an `↔`"),
    }
}

/// What is known of `prop`, read as `read`.
fn known(cx: &Ctx, prop: &Term, read: &Reading) -> Result<Term> {
    Ok(match read {
        Reading::Same => prop.clone(),
        Reading::Range { member, .. } => member.clone(),
        Reading::And(a, b) => Term::data(
            builtin_data(cx, Builtin::And)?,
            vec![known(cx, &a.0, &a.1)?, known(cx, &b.0, &b.1)?],
        ),
        Reading::Not(inner) => not(cx, known(cx, &inner.0, &inner.1)?)?,
    })
}

fn not(cx: &Ctx, prop: Term) -> Result<Term> {
    Ok(Term::app(Term::Def(builtin_def(cx, Builtin::Not)?), prop))
}

/// `_ => body`, a proof of a negation.
fn assuming(body: Term) -> Term {
    Term::Lam(
        "_".into(),
        Icit::Explicit,
        Rc::new(body),
        ProofMark::Unknown,
    )
}

/// `proof`, of the proposition read as `read`, as a proof of what is known
/// of it, or the other way round (not `to_known`); `proof` is under
/// `binders` more variables than `read`.
fn convert(cx: &Ctx, read: &Reading, proof: Term, binders: usize, to_known: bool) -> Result<Term> {
    let g = cx.g();
    Ok(match read {
        Reading::Same => proof,
        Reading::Range { iff, .. } => {
            let side = if to_known { 0 } else { 1 };
            let iff = iff.shift(&g, binders, 0)?;
            let iff = Term::Proj(builtin_data(cx, Builtin::Iff)?, side, Rc::new(iff));
            Term::app(iff, proof)
        }
        Reading::And(a, b) => {
            let and = builtin_data(cx, Builtin::And)?;
            let side = |i, part: &(Term, Reading)| {
                let proof = Term::Proj(and, i, Rc::new(proof.clone()));
                convert(cx, &part.1, proof, binders, to_known)
            };
            Term::ctor(and, 0, vec![side(0, a)?, side(1, b)?])
        }
        Reading::Not(inner) => {
            let assumed = convert(cx, &inner.1, Term::Var(0), binders + 1, !to_known)?;
            assuming(Term::app(proof.shift(&g, 1, 0)?, assumed))
        }
    })
}
