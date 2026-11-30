//! Arithmetic on a `new` type declared `with arithmetic`
//! (docs/proposals/microtypes-2.md §4 (b), stage 3): a group with a leaf of
//! such a type `T`, over `B` (`Nat`, `Int` or `Float`), isn't on one type.
//! Each part of it is either a `T` (a quantity) or a plain `B`:
//!
//! | Written | Parts | Result |
//! |---|---|---|
//! | `a + b`, `a - b`, `a % b` | `T`, `T` | `T` |
//! | `k * a`, `a * k` | `B`, `T` | `T` |
//! | `a / k` | `T`, `B` | `T` |
//! | `a / b` | `T`, `T` | `B` |
//! | `-a` | `T` | `T` |
//! | `a * b`, `k / a` | | an error |
//!
//! and on plain numbers as usual. A literal, which says neither, is what its
//! place needs: a `B` when it scales (`2 * a`, `a / 2`), a `T` beside one
//! (`a + 5`, which needs `with literals`, as `def x: T := 5` does).
//!
//! Each operation is the base's on the values, wrapped where the result is
//! a `T`: `a + b` is `T (a.value + b.value)`, `2 * a` is `T (2 * a.value)`,
//! `a / b` is `a.value / b.value`. So the terms are ordinary, and
//! `byComputing` and `arithmetic` see through them. Comparisons of these
//! parts are the type's own, as for any other type.

use std::rc::Rc;

use stitchwort_core::value::{eval, force};
use stitchwort_core::{DataId, Term, Value};
use stitchwort_syntax::ast::{BinOp, Expr};
use stitchwort_syntax::{Diagnostic, Span};

use super::{
    Class, Decider, Group, Kind, Node, PASS, State, builtin_def, check_leaf, classify, equation,
    float_def, num_type, op_text, operator, speculate, what,
};
use crate::check::{Ctx, Result};
use stitchwort_core::registry::Builtin;

/// A `new` type declared `with arithmetic`.
#[derive(Clone)]
pub(super) struct Quantity {
    /// The type, `T`.
    t: Value,
    d: DataId,
    /// Its field's type, `B`.
    base: Value,
    kind: Kind,
}

/// `ty` as a quantity, if it is one.
pub(super) fn quantity_of(cx: &Ctx, ty: &Value) -> Result<Option<Quantity>> {
    let g = cx.g();
    let Value::Data(d, args) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    let data = g.data(d);
    if !data.new_type() || !args.is_empty() || !cx.e.takes_arithmetic(d) {
        return Ok(None);
    }
    let base = eval(&g, &[], &data.ctors()[0].fields[0].1)?;
    let Class::Num(kind) = classify(cx, &base)? else {
        return Ok(None);
    };
    Ok(Some(Quantity {
        t: Value::Data(d, args),
        d,
        base: num_type(cx, kind)?,
        kind,
    }))
}

/// What a part of the group is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Dim {
    /// A `T`.
    Q,
    /// A plain `B`.
    B,
    /// Not said: a literal, or a part made only of them.
    U,
}

/// The group's tree with each part's [`Dim`], worked out from its leaves.
enum Part {
    Leaf(usize, Dim),
    Op(BinOp, Box<Part>, Box<Part>, Span, Dim),
    Neg(Box<Part>, Span, Dim),
}

impl Part {
    fn dim(&self) -> Dim {
        match self {
            Part::Leaf(_, d) | Part::Op(.., d) | Part::Neg(_, _, d) => *d,
        }
    }
}

/// The group `expr`, taken apart as `g`, `top` and `sides`, has a leaf
/// whose type is quantity `q` (or is expected to be one): its term and
/// type. `decider` says what
/// showed it (the expected type, or that leaf); leaves already checked at
/// a plain number type (`done`, the type they were checked at) are kept.
#[expect(
    clippy::too_many_arguments,
    reason = "the group's parts, as `group_with` has them"
)]
pub(super) fn group(
    cx: &mut Ctx,
    expr: &Expr,
    g: &mut Group,
    top: Option<BinOp>,
    sides: (Node, Option<Node>),
    expected: Option<&Value>,
    q: &Quantity,
    decider: Decider,
    done: Option<&Value>,
) -> Result<(Term, Value)> {
    let what = what(top);
    // Every leaf that isn't a bare literal is inferred, to say what it is.
    let mut dims = Vec::with_capacity(g.leaves.len());
    for i in 0..g.leaves.len() {
        let state = std::mem::replace(&mut g.leaves[i].state, State::Waiting);
        g.leaves[i].state = match state {
            State::Done(term) => match done {
                Some(ty) => State::Inferred(term, ty.clone()),
                None => State::Done(term),
            },
            State::Waiting | State::Failed(_) if !g.leaves[i].bare => {
                match speculate(cx, g.leaves[i].expr, g.leaves[i].passed)? {
                    Ok((term, ty)) => State::Inferred(term, ty),
                    Err(e) => State::Failed(e),
                }
            }
            state => state,
        };
        dims.push(match &g.leaves[i].state {
            State::Inferred(_, ty) => leaf_dim(cx, q, ty)?,
            _ => Dim::U,
        });
    }
    let a = parts(cx, g, sides.0, &dims, q)?;
    let b = match sides.1 {
        Some(side) => Some(parts(cx, g, side, &dims, q)?),
        None => None,
    };
    let want = |dim: Dim| if dim == Dim::B { Dim::B } else { Dim::Q };
    let want = match (expected, &b) {
        (Some(e), None) => match classify(cx, e)? {
            Class::Num(_) => Dim::B,
            _ => Dim::Q,
        },
        (None, None) => want(a.dim()),
        (_, Some(b)) => {
            if a.dim() == Dim::Q || b.dim() == Dim::Q {
                Dim::Q
            } else {
                want(if a.dim() == Dim::U { b.dim() } else { a.dim() })
            }
        }
    };
    let mut build = Build {
        g,
        q,
        decider,
        what,
    };
    // A part that isn't what it should be is reported against what said so:
    // the expected type, or the leaf that showed a quantity.
    let why = if expected.is_some() {
        Decider::Expected
    } else {
        decider
    };
    let left = build.part(cx, a, want, why)?;
    let ty = if want == Dim::Q {
        q.t.clone()
    } else {
        q.base.clone()
    };
    let Some(op) = top else {
        if let Some(e) = expected
            && !cx.unify(&ty, e)?
        {
            return Err(cx.mismatch(e, &ty));
        }
        return Ok((left, ty));
    };
    let right = build.part(cx, b.expect("a comparison has two sides"), want, why)?;
    let kind = (want == Dim::B).then_some(q.kind);
    crate::probe::record_sides(cx, expr, op, &left, &right);
    match op {
        BinOp::Lt | BinOp::Le => Ok((
            operator(cx, op, &ty, kind, left, right)?,
            Value::Sort(stitchwort_core::Sort::Prop),
        )),
        _ => equation(cx, op, left, right, &ty),
    }
}

/// What a leaf of type `ty` is: a `T`, a plain `B`, or, for anything else,
/// not said, so that it is checked where it is used and its mismatch
/// reported there.
fn leaf_dim(cx: &Ctx, q: &Quantity, ty: &Value) -> Result<Dim> {
    if let Value::Data(d, _) = force(&cx.g(), ty.clone())?
        && d == q.d
    {
        return Ok(Dim::Q);
    }
    Ok(match classify(cx, ty)? {
        Class::Num(kind) if kind == q.kind => Dim::B,
        _ => Dim::U,
    })
}

/// How a part is written, for a message: a name as itself, anything else
/// as `(…)`.
fn written(g: &Group, part: &Part) -> String {
    match part {
        Part::Leaf(i, _) => match g.leaves[*i].expr {
            Expr::Var(name) => name.text.clone(),
            _ => "(…)".into(),
        },
        _ => "(…)".into(),
    }
}

/// `node` with each part's [`Dim`], and the errors that the parts alone
/// show: a `T` times a `T`, and a plain number divided by a `T`.
fn parts(cx: &Ctx, g: &Group, node: Node, dims: &[Dim], q: &Quantity) -> Result<Part> {
    cx.g().machine.budget.nesting(PASS)?;
    Ok(match node {
        Node::Leaf(i) => Part::Leaf(i, dims[i]),
        Node::Neg(x, span) => {
            let x = parts(cx, g, *x, dims, q)?;
            let dim = x.dim();
            Part::Neg(Box::new(x), span, dim)
        }
        Node::Op(op, a, b, span) => {
            let a = parts(cx, g, *a, dims, q)?;
            let b = parts(cx, g, *b, dims, q)?;
            let t = cx.show(&q.t);
            let dim = match (op, a.dim(), b.dim()) {
                (BinOp::Mul, Dim::Q, Dim::Q) => {
                    return Err(Diagnostic::error(
                        "E-TYPE-MISMATCH",
                        format!(
                            "`{t}` times `{t}` isn't `{t}`: multiply the numbers, `{}.value * {}.value`",
                            written(g, &a),
                            written(g, &b)
                        ),
                    )
                    .with_label(span, format!("both sides of this `*` are `{t}`"))
                    .with_note(format!(
                        "a `{t}` can be scaled by a plain `{}`, as `2 * a`",
                        cx.show(&q.base)
                    )));
                }
                (BinOp::Div, Dim::B, Dim::Q) => {
                    let base = cx.show(&q.base);
                    return Err(Diagnostic::error(
                        "E-TYPE-MISMATCH",
                        format!(
                            "a plain `{base}` divided by a `{t}` isn't a `{t}` or a `{base}`: \
                             divide the numbers, `{} / {}.value`",
                            written(g, &a),
                            written(g, &b)
                        ),
                    )
                    .with_label(span, format!("this divides by a `{t}`")));
                }
                (BinOp::Mul, Dim::Q, _) | (BinOp::Mul, _, Dim::Q) => Dim::Q,
                (BinOp::Div, Dim::Q, Dim::Q) | (BinOp::Div, Dim::U, Dim::Q) => Dim::B,
                (BinOp::Div, Dim::Q, _) => Dim::Q,
                (BinOp::Mul | BinOp::Div, Dim::B, _) | (BinOp::Mul | BinOp::Div, _, Dim::B) => {
                    Dim::B
                }
                (BinOp::Mul | BinOp::Div, ..) => Dim::U,
                // `+`, `-` and `%`: both sides alike. Where they differ,
                // the side that isn't a `T` is reported when it's checked
                // as one.
                (_, Dim::Q, _) | (_, _, Dim::Q) => Dim::Q,
                (_, Dim::B, _) | (_, _, Dim::B) => Dim::B,
                _ => Dim::U,
            };
            Part::Op(op, Box::new(a), Box::new(b), span, dim)
        }
    })
}

struct Build<'g, 'a, 'q> {
    g: &'g mut Group<'a>,
    q: &'q Quantity,
    /// What showed the group has a `T` in it.
    decider: Decider,
    what: &'static str,
}

impl Build<'_, '_, '_> {
    /// `part`'s term, as a `T` or a plain `B` (`want`); `why` says what made
    /// it that, for a leaf that isn't.
    fn part(&mut self, cx: &mut Ctx, part: Part, want: Dim, why: Decider) -> Result<Term> {
        cx.g().machine.budget.nesting(PASS)?;
        let q = self.q;
        match part {
            Part::Leaf(i, _) => self.leaf(cx, i, want, why),
            Part::Neg(x, span, _) => {
                let x = self.part(cx, *x, want, why)?;
                let neg = match q.kind {
                    Kind::Float => float_def(cx, Builtin::FloatNeg)?,
                    Kind::Int => builtin_def(cx, Builtin::IntNeg)?,
                    Kind::Nat => {
                        return Err(super::negative_nat().with_label(
                            span,
                            format!(
                                "this `-` needs an `Int`, but `{}` counts in `Nat`",
                                cx.show(&q.t)
                            ),
                        ));
                    }
                };
                let value = Term::app(Term::Def(neg), self.value(x, want));
                Ok(Term::Loc(span, Rc::new(self.wrap(value, want))))
            }
            Part::Op(op, a, b, span, _) => {
                let scaled = Decider::Scale(span, op_text(op));
                let (wa, wb, ya, yb) = match (op, want) {
                    (BinOp::Mul, Dim::Q) if a.dim() == Dim::Q => (Dim::Q, Dim::B, why, scaled),
                    (BinOp::Mul, Dim::Q) => (Dim::B, Dim::Q, scaled, why),
                    (BinOp::Div, Dim::Q) => (Dim::Q, Dim::B, why, scaled),
                    (BinOp::Div, Dim::B) if a.dim() == Dim::Q || b.dim() == Dim::Q => {
                        (Dim::Q, Dim::Q, self.decider, self.decider)
                    }
                    (BinOp::Mul | BinOp::Div, Dim::B) => (Dim::B, Dim::B, why, why),
                    _ => (want, want, why, why),
                };
                let a = self.part(cx, *a, wa, ya)?;
                let b = self.part(cx, *b, wb, yb)?;
                let (a, b) = (self.value(a, wa), self.value(b, wb));
                // The obligation `d != 0` of `/` and `%` is reported at the
                // operation.
                let saved = std::mem::replace(&mut cx.span, span);
                let value = operator(cx, op, &q.base, Some(q.kind), a, b);
                cx.span = saved;
                Ok(Term::Loc(span, Rc::new(self.wrap(value?, want))))
            }
        }
    }

    /// Leaf `i`, checked as a `T` or a plain `B` (`want`).
    fn leaf(&mut self, cx: &mut Ctx, i: usize, want: Dim, why: Decider) -> Result<Term> {
        let ty = if want == Dim::Q {
            self.q.t.clone()
        } else {
            self.q.base.clone()
        };
        let state = std::mem::replace(&mut self.g.leaves[i].state, State::Waiting);
        if let State::Inferred(term, found) = state
            && cx.unify(&found, &ty)?
        {
            return Ok(term);
        }
        // Checked again, so that its mismatch is the usual one, with its
        // notes (`a + 1`, `a + m`).
        check_leaf(cx, self.g, i, &ty, why, self.what)
    }

    /// `x.value` if `x` is a `T`, else `x`.
    fn value(&self, x: Term, dim: Dim) -> Term {
        if dim == Dim::Q {
            Term::Proj(self.q.d, 0, Rc::new(x))
        } else {
            x
        }
    }

    /// `T x` if the result is a `T`, else `x`.
    fn wrap(&self, x: Term, dim: Dim) -> Term {
        if dim == Dim::Q {
            Term::ctor(self.q.d, 0, vec![x])
        } else {
            x
        }
    }
}
