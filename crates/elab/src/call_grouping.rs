//! What a message says of two computations that make the same calls in the
//! same order, and differ only in where a call's result is named.
//!
//! `f (g item())` is `bind (bind item() (x => Done (g x))) (y => Done (f y))`,
//! and with `let n := item()` first it is `bind item() (n => Done (f (g n)))`.
//! The two are equal by the associativity of `bind`, which is proved by
//! induction on the computation, and not by computing. For display alone.

use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::term::ProofMark;
use stitchwort_core::value::{conv, force};
use stitchwort_core::{Icit, Term, Value};

use crate::check::{Ctx, Result};

/// The most nodes looked at in one term, and the most definitions in it whose
/// bodies are looked at.
const NODES: usize = 20_000;
const DEFINITIONS: usize = 16;

/// The most layers of calls one inside another that are undone.
const LAYERS: usize = 24;

/// The note for `a` and `b`, two sides that aren't equal by computing, where
/// they are once every `bind` of a `bind` in them, and in the definitions they
/// name, is written the other way round.
pub(crate) fn note(cx: &Ctx, a: &Value, b: &Value) -> Option<String> {
    if cx.e.only_tested() || cx.e.decl.known_arms.failure_undone() {
        return None;
    }
    (cx.g().machine.budget)
        .aside(crate::assume::side_limits(), || grouped_apart(cx, a, b))
        .ok()
        .flatten()
}

fn grouped_apart(cx: &Ctx, a: &Value, b: &Value) -> Result<Option<String>> {
    let Some(bind) = cx.g().env.registry().def(Builtin::Bind) else {
        return Ok(None);
    };
    if makes_no_call(cx, a)? && makes_no_call(cx, b)? {
        return Ok(None);
    }
    let mut nested = Nested {
        bind,
        named: Vec::new(),
        here: false,
    };
    let mut sides = Vec::new();
    for side in [a, b] {
        let Some(shown) = cx.quote_shown_for_note(side) else {
            return Ok(None);
        };
        sides.push(nested.out_of(cx, &shown)?);
    }
    if nested.named.is_empty() && !nested.here {
        return Ok(None);
    }
    let (a, b) = (cx.eval(&sides[0])?, cx.eval(&sides[1])?);
    if !conv(&cx.g(), cx.level(), &a, &b)? {
        return Ok(None);
    }
    let place = match &nested.named[..] {
        [] => "one of them".to_string(),
        named => named.join(" and "),
    };
    Ok(Some(format!(
        "the two make the same calls in the same order, and differ only in where a call's result \
         is named: {place} has a call written inside a larger expression, which isn't equal by \
         computing to the same call named first. Give each such call a line of its own, `let x := \
         …`, and use `x` in the expression: written so on both sides, they are equal"
    )))
}

/// Whether `side` is a number or a text, or the statement that two of those are
/// equal, which has no computation in it. To write it out as a term takes again
/// the steps of each call in it, which comparing it has taken already.
fn makes_no_call(cx: &Ctx, side: &Value) -> Result<bool> {
    let g = cx.g();
    let plain = |side: &Value| {
        Ok::<_, stitchwort_syntax::Diagnostic>(matches!(
            force(&g, side.clone())?,
            Value::Nat(_) | Value::NatAdd(..) | Value::Chars(_)
        ))
    };
    match force(&g, side.clone())? {
        Value::Eq(_, a, b) => Ok(plain(&a)? && plain(&b)?),
        side => plain(&side),
    }
}

/// The `bind`s of a `bind` found so far: the definitions they were in, as
/// shown, and whether one was in a side itself.
struct Nested {
    bind: stitchwort_core::DefId,
    named: Vec<String>,
    here: bool,
}

impl Nested {
    /// `side` with no `bind` of a `bind` in it, nor in the definitions it
    /// names, which are written out where they had one.
    fn out_of(&mut self, cx: &Ctx, side: &Term) -> Result<Term> {
        let g = cx.g();
        let mut bodies = Vec::new();
        for (part, _) in side.subterms().take(NODES) {
            let Term::Def(id) = part else { continue };
            if bodies.len() == DEFINITIONS {
                break;
            }
            if *id == self.bind || bodies.iter().any(|(known, _)| known == id) {
                continue;
            }
            let body = match g.def(*id).computing_body() {
                Some(body) if body.subterms().take(NODES).any(|(t, _)| self.is_nested(t)) => {
                    let shown = format!("`{}`", cx.show_term(part));
                    if !self.named.contains(&shown) {
                        self.named.push(shown);
                    }
                    Some(self.regrouped(cx, body)?)
                }
                _ => None,
            };
            bodies.push((*id, body));
        }
        self.here |= side.subterms().take(NODES).any(|(t, _)| self.is_nested(t));
        let side = side.rewrite_up(&g, &mut |t| match t {
            Term::Def(id) => Ok((bodies.iter())
                .find(|(known, _)| known == id)
                .and_then(|(_, body)| body.clone())),
            _ => Ok(None),
        })?;
        self.regrouped(cx, &side)
    }

    /// The first computation and what follows it, if `t` is a `bind`, with its
    /// implicit arguments.
    fn parts<'t>(&self, t: &'t Term) -> Option<[&'t Term; 6]> {
        let (head, args) = t.spine();
        let is_bind = matches!(head, Term::Def(id) if *id == self.bind);
        is_bind.then(|| args.try_into().ok())?
    }

    fn is_nested(&self, t: &Term) -> bool {
        matches!(t, Term::App(..))
            && (self.parts(t)).is_some_and(|[_, _, _, _, comp, _]| self.parts(comp).is_some())
    }

    /// `t` with `bind (bind c f) g` written as `bind c (x => bind (f x) g)`
    /// throughout.
    fn regrouped(&self, cx: &Ctx, t: &Term) -> Result<Term> {
        let g = cx.g();
        let mut t = t.clone();
        for _ in 0..LAYERS {
            let mut changed = false;
            t = t.rewrite_up(&g, &mut |t| {
                let Some([op, res, _, result, comp, next]) = self.parts(t) else {
                    return Ok(None);
                };
                let Some([_, _, first, middle, comp, inner]) = self.parts(comp) else {
                    return Ok(None);
                };
                changed = true;
                let under = |t: &Term| t.shift(&g, 1, 0);
                let (name, inner) = match inner.strip_loc() {
                    Term::Lam(name, _, body, _) => (name.clone(), (**body).clone()),
                    inner => ("x".into(), Term::app(under(inner)?, Term::Var(0))),
                };
                let rest = self.bind_of(
                    [&under(op)?, &under(res)?, &under(middle)?, &under(result)?],
                    inner,
                    under(next)?,
                );
                let next = Term::Lam(name, Icit::Explicit, Rc::new(rest), ProofMark::Unknown);
                Ok(Some(self.bind_of(
                    [op, res, first, result],
                    comp.clone(),
                    next,
                )))
            })?;
            if !changed {
                break;
            }
        }
        Ok(t)
    }

    fn bind_of(&self, implicit: [&Term; 4], comp: Term, next: Term) -> Term {
        let head = (implicit.into_iter()).fold(Term::Def(self.bind), |f, a| {
            Term::app_icit(f, a.clone(), Icit::Implicit)
        });
        Term::app(Term::app(head, comp), next)
    }
}
