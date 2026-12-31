//! `auto` for `x ≠ lit`, where `lit` is a number, character or text literal
//! (or a constructor tree of them) and `x` is known to differ from it
//! because a `match` above took its catch-all arm
//! (docs/proposals/catch-all-facts.md, B).
//!
//! The catch-all knows its argument is none of the arms' literals only as a
//! mark on the value (literal-match-facts.md), so there is no proof to find.
//! The proof is made from the mark: transport `h: x = lit` along a motive
//! that is `Unit` where a `match` on the literal takes its catch-all and
//! `Void` at the literal,
//!
//! ```text
//! h => J (y q => match y with | lit => Void | _ => Unit) Trivial h
//! ```
//!
//! which the kernel accepts exactly when `x` computes the motive to `Unit`,
//! that is, when `x` is marked apart from `lit`. The motive is evaluated
//! here first, so a goal the marks don't support gives no proof and `auto`
//! goes on to its other steps.
//!
//! The same proof refutes an equation of two literals, `"a" = "b"`, for the
//! absurd pattern `()` ([`refute`]): one computes the motive for the other to
//! `Unit` by its own value, with no marks.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::value::{apart_of, conv, force, force_ref};
use stitchwort_core::{DataId, Icit, Sort, Term, Value};

use crate::check::{Ctx, Result, builtin_ctor, builtin_data};
use crate::met::Met;

/// A goal `x ≠ lit` (or `lit ≠ x`) that `x`'s marks prove.
struct Marked {
    /// The equation refuted, as the goal has it.
    equation: Value,
    ty: Value,
    x: Value,
    lit: Value,
    /// The equation is `x = lit`; otherwise it's `lit = x`, and is turned
    /// round first.
    lit_on_right: bool,
    /// The motive's tree, in the context `.., h, y, q`: `y` is variable 1.
    tree: Term,
}

/// The most numbers, characters and constructors in a literal that [`refute`]
/// takes apart: the proof has a branch for each.
pub(crate) const REFUTED_LITERAL: usize = 500;

/// A proof of `goal` from the variable at `level`, where its type equates a
/// literal (a number, a character, a text, or constructors of them) and
/// something that computes to a different one.
pub(crate) fn refute(cx: &mut Ctx, level: usize, goal: &Value) -> Result<Option<Term>> {
    let g = cx.g();
    let equation = force(&g, cx.types[level].clone())?;
    let Value::Eq(ty, left, right) = &equation else {
        return Ok(None);
    };
    let (left, right) = (force(&g, (**left).clone())?, force(&g, (**right).clone())?);
    let (x, lit, lit_on_right) = if small_literal(&right) {
        (left, right, true)
    } else if small_literal(&left) {
        (right, left, false)
    } else {
        return Ok(None);
    };
    if differs(cx, &x, &lit)? != Some(true) {
        return Ok(None);
    }
    let Some(tree) = tree(cx, vec![(1, lit.clone())])? else {
        return Ok(None);
    };
    let marked = Marked {
        equation: equation.clone(),
        ty: (**ty).clone(),
        x,
        lit,
        lit_on_right,
        tree,
    };
    let differ = proof_of(cx, marked)?;
    let void = builtin_data(cx, Builtin::Void)?;
    let refuted = Term::Pi(
        "h".into(),
        Icit::Explicit,
        Rc::new(cx.quote_folded(&equation)?),
        Rc::new(Term::data(void, Vec::new())),
        ProofMark::Unknown,
    );
    let differ = Term::Ann(Rc::new(differ), Rc::new(refuted));
    let h = Term::Var(cx.level() - 1 - level);
    crate::cases::absurd(cx, Term::app(differ, h), goal).map(Some)
}

/// Whether the type of the variable at `level` equates two different literals,
/// small enough for [`refute`], as it computes.
pub(crate) fn equates_different(cx: &Ctx, level: usize) -> Result<bool> {
    let g = cx.g();
    let equation = force_ref(&g, &cx.types[level])?;
    let Value::Eq(_, left, right) = &*equation else {
        return Ok(false);
    };
    let left = force_ref(&g, left)?;
    if !small_literal(&left) {
        return Ok(false);
    }
    let right = force_ref(&g, right)?;
    Ok(small_literal(&right) && differs(cx, &left, &right)? == Some(true))
}

/// Whether the type of the variable at `level` equates two different literals
/// that [`refute`] doesn't take apart only because both are too large.
pub(crate) fn too_large(cx: &Ctx, level: usize) -> Result<bool> {
    let g = cx.g();
    let Value::Eq(_, left, right) = force(&g, cx.types[level].clone())? else {
        return Ok(false);
    };
    let (left, right) = (force(&g, (*left).clone())?, force(&g, (*right).clone())?);
    // [`tree`] matches on no type with indices.
    let large =
        |side: &Value| !small_literal(side) && literal_of(side, |d| g.data(d).indices().is_empty());
    Ok(large(&left) && large(&right) && !conv(&g, cx.level(), &left, &right)?)
}

/// Whether [`prove`] has a proof of `goal`. It only reads: nothing is noted or
/// solved, so there is nothing to undo.
pub(crate) fn proves(cx: &Ctx, goal: &Value) -> Result<bool> {
    Ok(marked(cx, goal)?.is_some())
}

fn marked(cx: &Ctx, goal: &Value) -> Result<Option<Marked>> {
    let g = cx.g();
    let Value::Pi(_, Icit::Explicit, dom, closure, _) = force(&g, goal.clone())? else {
        return Ok(None);
    };
    if closure.body.mentions(0) {
        return Ok(None);
    }
    let void = builtin_data(cx, Builtin::Void)?;
    if !matches!(force(&g, closure.apply(&g, Value::Refl)?)?, Value::Data(d, p) if d == void && p.is_empty())
    {
        return Ok(None);
    }
    let Value::Eq(ty, left, right) = force(&g, (*dom).clone())? else {
        return Ok(None);
    };
    let (left, right) = (force(&g, (*left).clone())?, force(&g, (*right).clone())?);
    let (x, lit, lit_on_right) = if closed_literal(&right) && !closed_literal(&left) {
        (left, right, true)
    } else if closed_literal(&left) && !closed_literal(&right) {
        (right, left, false)
    } else {
        return Ok(None);
    };
    let Some(tree) = tree(cx, vec![(1, lit.clone())])? else {
        return Ok(None);
    };
    if differs(cx, &x, &lit)? != Some(true) {
        return Ok(None);
    }
    Ok(Some(Marked {
        equation: (*dom).clone(),
        ty: (*ty).clone(),
        x,
        lit,
        lit_on_right,
        tree,
    }))
}

/// A proof of `x ≠ lit` (or `lit ≠ x`) from what `x`'s marks say, or `None`.
pub(crate) fn prove(cx: &mut Ctx, goal: &Value) -> Result<Option<Term>> {
    match marked(cx, goal)? {
        Some(found) => proof_of(cx, found).map(Some),
        None => Ok(None),
    }
}

/// The proof that `found`'s two sides differ, a function of the equation.
fn proof_of(cx: &mut Ctx, found: Marked) -> Result<Term> {
    let Marked {
        equation,
        ty,
        x,
        lit,
        lit_on_right,
        tree,
    } = found;
    let g = cx.g();
    let mark = cx.mark();
    cx.bind_hidden("h".into(), equation);
    let y = cx.level();
    cx.bind_hidden("y".into(), ty.clone());
    cx.bind_hidden(
        "q".into(),
        Value::Eq(
            Rc::new(ty.clone()).into(),
            Rc::new(x).into(),
            Rc::new(cx.env[y].clone()).into(),
        ),
    );
    let call = crate::lift::draft(
        cx,
        cx.level(),
        Vec::new(),
        tree,
        &Value::Sort(Sort::Prop),
        cx.span,
    );
    cx.reset(mark);
    let motive = Term::Lam(
        "y".into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            "q".into(),
            Icit::Explicit,
            Rc::new(call?),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    );
    let trivial = builtin_ctor(cx, Builtin::Trivial)?;
    let mut h = Term::Var(0);
    if !lit_on_right {
        // `h: lit = x` turned into `x = lit` by `J (y q => y = lit) byComputing h`.
        let ty_term = cx.quote_or_written(&ty)?.shift(&g, 3, 0)?;
        let lit_term = cx.quote_or_written(&lit)?.shift(&g, 3, 0)?;
        let body = Term::Eq(
            Some(Rc::new(ty_term)),
            Rc::new(Term::Var(1)),
            Rc::new(lit_term),
        );
        let flip = Term::Lam(
            "y".into(),
            Icit::Explicit,
            Rc::new(Term::Lam(
                "q".into(),
                Icit::Explicit,
                Rc::new(body),
                ProofMark::Unknown,
            )),
            ProofMark::Unknown,
        );
        h = Term::transport(
            Rc::new(flip),
            Rc::new(Term::Refl),
            Rc::new(h),
            ProofMark::Unknown,
        );
    }
    let transport = Term::transport(
        Rc::new(motive),
        Rc::new(Term::ctor(trivial.0, trivial.1, Vec::new())),
        Rc::new(h),
        ProofMark::Unknown,
    );
    Ok(Term::Lam(
        "h".into(),
        Icit::Explicit,
        Rc::new(transport),
        ProofMark::Unknown,
    ))
}

/// Whether `value` is a [`closed_literal`] of at most [`REFUTED_LITERAL`]
/// parts, a part shared counted each time it is met: [`tree`] writes it out.
fn small_literal(value: &Value) -> bool {
    let mut left = REFUTED_LITERAL;
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        let parts = match value {
            Value::Nat(_) | Value::Refl => 1,
            Value::Chars(chars) => chars.len(),
            Value::Ctor(_, _, fields) => {
                pending.extend(fields.iter());
                1
            }
            _ => return false,
        };
        match left.checked_sub(parts) {
            Some(rest) => left = rest,
            None => return false,
        }
    }
    true
}

/// A value built only from numbers, characters, texts and constructors
/// applied to such (and erased proofs).
fn closed_literal(value: &Value) -> bool {
    literal_of(value, |_| true)
}

/// Whether `value` is a [`closed_literal`] whose constructors are all of types
/// that are `among` some. The fields still to look at are on the heap, as a
/// literal can be as deep as a list is long.
fn literal_of(value: &Value, among: impl Fn(DataId) -> bool) -> bool {
    let mut met = Met::new();
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            Value::Nat(_) | Value::Chars(_) | Value::Refl => {}
            Value::Ctor(d, _, fields) if among(*d) => {
                if met.first(fields, value) {
                    pending.extend(fields.iter().rev());
                }
            }
            _ => return false,
        }
    }
    true
}

/// The case tree that is `Void` where every `(variable, literal)` in
/// `todo` matches (variables as de Bruijn indices at that point) and `Unit`
/// where one doesn't, or `None` for a literal it can't match on.
fn tree(cx: &Ctx, mut todo: Vec<(usize, Value)>) -> Result<Option<Term>> {
    let g = cx.g();
    g.machine.budget.nesting("elaborator")?;
    let unit = Term::data(builtin_data(cx, Builtin::Unit)?, Vec::new());
    let Some((ix, lit)) = todo.pop() else {
        return Ok(Some(Term::data(
            builtin_data(cx, Builtin::Void)?,
            Vec::new(),
        )));
    };
    let (d, ctor, fields): (DataId, usize, Vec<Value>) = match force(&g, lit)? {
        Value::Nat(n) => {
            let Some(rest) = tree(cx, todo)? else {
                return Ok(None);
            };
            let arm = NumArm {
                value: n,
                body: Rc::new(rest),
            };
            return Ok(Some(Term::NumCase(ix, Rc::from(vec![arm]), Rc::new(unit))));
        }
        Value::Ctor(d, c, fields) => (d, c, fields.iter().cloned().collect()),
        Value::Chars(chars) => {
            let Some(text) = g.env.builtins().text.as_ref() else {
                return Ok(None);
            };
            let (c, fields) = stitchwort_core::chars::split(text, &chars);
            (text.list, c, fields)
        }
        _ => return Ok(None),
    };
    let data = g.data(d);
    if !data.indices().is_empty() {
        return Ok(None);
    }
    let mut branches = Vec::new();
    for (k, c) in data.ctors().iter().enumerate() {
        let names = c.fields.iter().map(|(n, _)| n.clone()).collect();
        if k != ctor {
            branches.push(Branch {
                names,
                body: Some(Rc::new(unit.clone())),
            });
            continue;
        }
        let n = fields.len();
        // Pending matches move under this branch's `n` field binders; the
        // fields' own come first.
        let mut inner: Vec<(usize, Value)> = todo.iter().map(|(i, v)| (i + n, v.clone())).collect();
        for (i, field) in fields.iter().enumerate().rev() {
            if !c.field_erased[i] {
                inner.push((n - 1 - i, field.clone()));
            }
        }
        let Some(body) = tree(cx, inner)? else {
            return Ok(None);
        };
        branches.push(Branch {
            names,
            body: Some(Rc::new(body)),
        });
    }
    Ok(Some(Term::Case(ix, d, branches.into())))
}

/// What the case tree [`tree`] makes of `lit` computes to at `x`: `Some(true)`
/// for `Unit` (`x` is not `lit`), `Some(false)` for `Void` (it is), `None`
/// where it would be stuck. The same steps as the evaluator's case nodes,
/// since a case outside a definition's tree can't be run to find out.
fn differs(cx: &Ctx, x: &Value, lit: &Value) -> Result<Option<bool>> {
    let g = cx.g();
    g.machine.budget.nesting("elaborator")?;
    let (x, lit) = (force(&g, x.clone())?, force(&g, lit.clone())?);
    if let Value::Nat(n) = &lit {
        return Ok(match stitchwort_core::native::view(&g, &x)? {
            (k, None) => Some(k != **n),
            (k, Some(base)) => {
                if **n < k
                    || apart_of(&base)
                        .numbers(&g)
                        .binary_search(&(&**n - &k))
                        .is_ok()
                {
                    Some(true)
                } else {
                    None
                }
            }
        });
    }
    let text = g.env.builtins().text.as_ref();
    let expand = |v: &Value| match (v, text) {
        (Value::Chars(chars), Some(text)) => {
            let (c, fields) = stitchwort_core::chars::split(text, chars);
            Some((text.list, c, fields))
        }
        (Value::Ctor(d, c, fields), _) => Some((*d, *c, fields.iter().cloned().collect())),
        _ => None,
    };
    let (Some((d, c, fields)), Some((d2, c2, fields2))) = (expand(&lit), expand(&x)) else {
        return Ok(None);
    };
    if d != d2 {
        return Ok(None);
    }
    if c != c2 {
        return Ok(Some(true));
    }
    let ctor = &g.data(d).ctors()[c];
    for (i, (a, b)) in fields2.iter().zip(&fields).enumerate() {
        if ctor.field_erased[i] {
            continue;
        }
        match differs(cx, a, b)? {
            Some(false) => {}
            other => return Ok(other),
        }
    }
    Ok(Some(false))
}

/// Whether `proof` holds a transport [`prove`] made: a `J` from `Trivial`
/// along a motive written as `y q => …`. Its kernel check depends on the
/// marks of the value it is about, which a theorem lifted out of the proof
/// (`Elaborator::inline_proof`) would see as a plain variable.
pub(crate) fn uses_marks(g: &stitchwort_core::Ev<'_>, proof: &Term) -> bool {
    let Some((d, c)) = g.env.registry().ctor(Builtin::Trivial) else {
        return false;
    };
    proof.subterms().any(|(t, _)| {
        matches!(t.strip_loc(), Term::J(motive, base, _, _)
            if matches!(motive.strip_loc(), Term::Lam(..))
                && matches!(base.strip_loc(), Term::Ctor(bd, bc, f) if (*bd, *bc) == (d, c) && f.is_empty()))
    })
}

#[cfg(test)]
mod tests {
    use stitchwort_core::{DataId, Value};

    use super::closed_literal;

    /// Fields a literal shares are looked at once, not once for each place in
    /// the tree they stand for (SW-2418).
    #[test]
    fn a_shared_literal_is_recognised() {
        assert!(closed_literal(&crate::met::doubled(60, Value::Refl)));
        let open = Value::var_unmarked(0);
        assert!(!closed_literal(&crate::met::doubled(60, open)));
    }

    /// A literal a million constructors deep takes no stack to recognise
    /// (SW-3143).
    #[test]
    fn a_deep_literal_is_recognised() {
        let mut deep = Value::Refl;
        for _ in 0..1_000_000 {
            deep = Value::Ctor(DataId(0), 1, vec![Value::Refl, deep].into());
        }
        assert!(closed_literal(&deep));
    }
}
