//! Cost bounds, `t ∈ O(g)` (docs/proposals/cost-bounds.md, D3876).
//!
//! `t ∈ O(g) where n := xs.length` is a statement about a function `t`
//! (usually a time function, `f.time`): some constants `c` and `d` make
//! `t xs ≤ c * g + d` for every argument, with `n` standing for
//! `xs.length` in `g`. The lowering has made each size a `let` around `g`
//! (`O(let n := xs.length; n * n)`); this module names `t`'s parameters so
//! the sizes can mention them, and builds `Cost.O` (std/Cost) applied to
//! two functions of the arguments: the bound and `t`. With one argument
//! that is `Cost.O (xs => let n := xs.length; n * n) (xs => t xs)`; with
//! several, both take them as nested pairs, so std's lemmas about one
//! domain cover every bound.
//!
//! - `t`'s leading implicit parameters (a list's element type) become
//!   implicit parameters of the whole statement, outside the constants:
//!   `∀ [a: Type] => Cost.O …`; except an effect row, which is the empty
//!   one, and a divergence index, `Total`: a time function is about a pure
//!   use.
//! - A leading `auto` parameter (`Set.fromList`'s `[auto ord: Ord k]`) is
//!   generalised the same way, as an `auto` parameter of the statement:
//!   the bound holds for every instance, and no instance is searched for.
//! - A size named as one of `t`'s parameters fixes it instead
//!   (`where fTime := x => k`), so a higher-order time function is bounded
//!   for a given cost of its function argument.
//! - A parameter whose type mentions an earlier one is refused: the pairs
//!   can't carry it.

use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{force, unused};
use stitchwort_core::{DataId, DefId, Icit, Name, ProofMark, Sort, Term, Value};
use stitchwort_syntax::ast::{Expr, Name as AstName};
use stitchwort_syntax::{Diagnostic, Span};

use crate::Global;
use crate::check::{Ctx, Result, check, infer};

/// The path of the definition `O(…)` must be.
const COST_O: &str = "Std.Cost.O";

/// `container` as `O(g)`: the definition `O` names, when it is std's
/// `Cost.O`, and `g`.
pub(crate) fn big_o<'a>(cx: &Ctx, container: &'a Expr) -> Option<(DefId, &'a Expr)> {
    let Expr::App(head, g) = container else {
        return None;
    };
    let Expr::Var(name) = &**head else {
        return None;
    };
    if cx.lookup(&name.text).is_some() || cx.has_local(&name.text) {
        return None;
    }
    let crate::scope::Resolved::Found {
        global: Global::Def(id),
        rest,
        ..
    } = cx.e.resolve(&name.text)
    else {
        return None;
    };
    (rest.is_empty() && &**cx.e.kernel.def(id).path() == COST_O).then_some((id, &**g))
}

/// One parameter of the bounded function.
struct Param {
    name: String,
    /// Its type, in the statement's context (the implicit parameters
    /// bound).
    ty: Term,
    ty_value: Value,
    /// The value a size of the same name fixes it to, in the same context.
    fixed: Option<Term>,
}

/// `t ∈ O(g)`, with `g`'s sizes as `let`s around it: a proposition.
pub(crate) fn infer_big_o(
    cx: &mut Ctx,
    op: Span,
    o: DefId,
    t: &Expr,
    bound: &Expr,
) -> Result<(Term, Value)> {
    // The sizes, in order, and the bound inside them.
    let mut sizes: Vec<(&AstName, &Expr, Span)> = Vec::new();
    let mut g = bound;
    while let Expr::Let {
        name,
        ty: None,
        value,
        body,
        span,
    } = g
    {
        sizes.push((name, value, *span));
        g = body;
    }
    let (t_term, t_ty) = infer(cx, t)?;
    let gv = cx.g();
    let mark = cx.mark();
    // Leading implicit and `auto` parameters: bound here, and around the
    // statement, each with its own kind, so that a size which needs an
    // instance (`xs.toSet.size`) finds the `auto` one in scope.
    let mut implicits: Vec<(Name, Icit, Term)> = Vec::new();
    let mut ty = force(&gv, t_ty)?;
    let mut t_term = t_term;
    while let Value::Pi(x, icit @ (Icit::Implicit | Icit::Auto), dom, cod, _) = &ty {
        let icit = *icit;
        let dom_term = cx.quote_folded(dom)?;
        // An effect row is the empty one, and a divergence index `Total`:
        // a time function is about a pure use (crates/elab/src/time.rs).
        if icit == Icit::Implicit
            && let Some(pure) = pure_constant(cx, &dom_term)
        {
            let value = cx.eval(&pure)?;
            t_term = Term::App(Rc::new(t_term), Rc::new(pure), Icit::Implicit);
            ty = force(&gv, cod.apply(&gv, value)?)?;
            continue;
        }
        let var = cx.fresh_var(dom);
        cx.bind(x, (**dom).clone());
        cx.set_kind(icit);
        implicits.push((x.clone(), icit, dom_term));
        t_term = Term::App(
            Rc::new(t_term.shift(&gv, 1, 0)?),
            Rc::new(Term::Var(0)),
            icit,
        );
        ty = force(&gv, cod.apply(&gv, var)?)?;
    }
    let result = bounded(cx, op, o, t, t_term, ty, &sizes, g);
    cx.reset(mark);
    let mut prop = result?;
    for (x, icit, dom) in implicits.into_iter().rev() {
        prop = Term::Pi(x, icit, Rc::new(dom), Rc::new(prop), ProofMark::NotProof);
    }
    Ok((prop, Value::Sort(Sort::Prop)))
}

/// The `Cost.O` statement, in the context with `t`'s leading implicit and
/// `auto` parameters bound: `t_term` is `t` applied to them, of type `ty`.
#[allow(clippy::too_many_arguments)]
fn bounded(
    cx: &mut Ctx,
    op: Span,
    o: DefId,
    t: &Expr,
    t_term: Term,
    mut ty: Value,
    sizes: &[(&AstName, &Expr, Span)],
    g: &Expr,
) -> Result<Term> {
    let gv = cx.g();
    let mut params: Vec<Param> = Vec::new();
    while let Value::Pi(x, icit, dom, cod, _) = &ty {
        if *icit != Icit::Explicit {
            return Err(error(
                cx,
                t.span(),
                "only its leading parameters may be implicit or `auto`",
            ));
        }
        if cod.body.mentions(0) {
            return Err(error(
                cx,
                t.span(),
                &format!("the type of what follows its parameter `{x}` depends on it"),
            ));
        }
        let name = x.to_string();
        let fixed = match sizes.iter().find(|(s, _, _)| s.text == name) {
            Some((_, value, _)) => Some(check(cx, value, dom)?),
            None => None,
        };
        params.push(Param {
            name,
            ty: cx.quote_folded(dom)?,
            ty_value: (**dom).clone(),
            fixed,
        });
        ty = force(&gv, cod.apply(&gv, unused())?)?;
    }
    let nat = nat(cx)?;
    let nat_value = cx.eval(&nat)?;
    if !cx.unify(&ty, &nat_value)? {
        return Err(error(
            cx,
            t.span(),
            &format!(
                "a bound is about a function to `Nat`, such as `f.time`; this one gives `{}`",
                cx.show(&ty)
            ),
        ));
    }
    let open: Vec<usize> = (0..params.len())
        .filter(|&k| params[k].fixed.is_none())
        .collect();
    if open.is_empty() {
        return Err(error(
            cx,
            t.span(),
            "a bound is about a function of some arguments; this has none left to bound",
        ));
    }
    // The domain: the open parameters' types, nested as pairs past one.
    let pair = pair(cx)?;
    let domain = nest(pair, open.iter().map(|&k| params[k].ty.clone()).collect());
    let domain_value = cx.eval(&domain)?;
    // Under `args`, each open parameter is a `let` of its projection
    // (none for one parameter, which is `args` itself, under its name).
    let mark = cx.mark();
    let k = open.len();
    let args_name = if k == 1 {
        params[open[0]].name.clone()
    } else {
        "args".to_string()
    };
    cx.bind(&args_name, domain_value);
    let projections = projections(pair, k);
    let lets = if k == 1 { 0 } else { k };
    let mut defined: Vec<(Name, Term, Term)> = Vec::new();
    let inner = (|| -> Result<(Term, Term)> {
        if lets > 0 {
            for (j, &p) in open.iter().enumerate() {
                let name: Name = params[p].name.as_str().into();
                let ty = params[p].ty.shift(&gv, 1 + j, 0)?;
                let value = projections[j].shift(&gv, j, 0)?;
                cx.define(
                    Some(&params[p].name),
                    name.clone(),
                    params[p].ty_value.clone(),
                    ty.clone(),
                    value.clone(),
                )?;
                defined.push((name, ty, value));
            }
        }
        // `t` on the arguments.
        let depth = 1 + lets;
        let mut call = t_term.shift(&gv, depth, 0)?;
        let mut j = 0;
        for p in &params {
            let arg = match &p.fixed {
                Some(v) => v.shift(&gv, depth, 0)?,
                None if lets == 0 => Term::Var(0),
                None => {
                    j += 1;
                    Term::Var(lets - j)
                }
            };
            call = Term::App(Rc::new(call), Rc::new(arg), Icit::Explicit);
        }
        // The bound, inside the sizes that aren't parameters.
        let sized = sizes
            .iter()
            .filter(|(s, _, _)| !params.iter().any(|p| p.name == s.text))
            .rev()
            .fold(g.clone(), |body, (name, value, span)| Expr::Let {
                name: (*name).clone(),
                ty: None,
                value: Box::new((*value).clone()),
                body: Box::new(body),
                span: *span,
            });
        let bound = check(cx, &sized, &nat_value).map_err(|d| {
            // An arrow type's parameter (`Nat → Nat`) is `_`.
            if d.code == "E-UNKNOWN-NAME" && params.iter().any(|p| p.name == "_") {
                d.with_note(
                    "the function bounded has a parameter with no name for a size to \
                     mention: name it in the definition's type, `def f: (xs: List a) → Nat \
                     := …`",
                )
            } else {
                d
            }
        })?;
        Ok((call, bound))
    })();
    cx.reset(mark);
    let (mut call, mut bound) = inner?;
    for (name, ty, value) in defined.into_iter().rev() {
        call = Term::let_(name.clone(), ty.clone(), value.clone(), call);
        bound = Term::let_(name, ty, value, bound);
    }
    let x: Name = args_name.as_str().into();
    let lam = |body: Term| {
        Term::Lam(
            x.clone(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::NotProof,
        )
    };
    let _ = op;
    Ok(Term::App(
        Rc::new(Term::App(
            Rc::new(Term::App(
                Rc::new(Term::Def(o)),
                Rc::new(domain),
                Icit::Implicit,
            )),
            Rc::new(lam(bound)),
            Icit::Explicit,
        )),
        Rc::new(lam(call)),
        Icit::Explicit,
    ))
}

/// The constant a pure use gives a parameter of type `ty`: the empty row
/// for an effect row, `Total` for a divergence index.
fn pure_constant(cx: &Ctx, ty: &Term) -> Option<Term> {
    let registry = cx.e.kernel.env.registry();
    let Term::Data(d, args) = ty.strip_loc() else {
        return None;
    };
    let ctor = if registry.data(Builtin::Row) == Some(*d) {
        Builtin::RowEmpty
    } else if registry.data(Builtin::Divergence) == Some(*d) {
        Builtin::DivTotal
    } else {
        return None;
    };
    let (cd, ci) = registry.ctor(ctor)?;
    args.is_empty().then(|| Term::Ctor(cd, ci, Vec::new()))
}

fn nat(cx: &Ctx) -> Result<Term> {
    let nat = cx.e.kernel.env.registry().data(Builtin::Nat);
    let nat = nat.ok_or_else(|| {
        Diagnostic::error(
            "E-COST-BOUND",
            "a cost bound needs `Nat`, which isn't loaded",
        )
    })?;
    Ok(Term::data(nat, Vec::new()))
}

fn pair(cx: &Ctx) -> Result<DataId> {
    (cx.e.kernel.env.registry().data(Builtin::Pair)).ok_or_else(|| {
        Diagnostic::error(
            "E-COST-BOUND",
            "a cost bound needs `Pair`, which isn't loaded",
        )
    })
}

/// `[a, b, c]` as `Pair a (Pair b c)`; one type as itself.
fn nest(pair: DataId, mut types: Vec<Term>) -> Term {
    let last = types.pop().expect("one type at least");
    types
        .into_iter()
        .rev()
        .fold(last, |rest, ty| Term::data(pair, vec![ty, rest]))
}

/// The `n` components of a value nested as [`nest`] does, the value being
/// the variable just bound: `args.fst`, `args.snd.fst`, …, `args.snd…snd`.
fn projections(pair: DataId, n: usize) -> Vec<Term> {
    let mut out = Vec::with_capacity(n);
    let mut rest = Term::Var(0);
    for k in 0..n {
        if k + 1 == n {
            out.push(rest.clone());
        } else {
            out.push(Term::Proj(pair, 0, Rc::new(rest.clone())));
            rest = Term::Proj(pair, 1, Rc::new(rest));
        }
    }
    out
}

fn error(cx: &Ctx, at: Span, why: &str) -> Diagnostic {
    let _ = cx;
    Diagnostic::error(
        "E-COST-BOUND",
        format!("this cost bound can't be stated: {why}"),
    )
    .with_label(at, "the function bounded")
    .with_note(
        "a bound reads `f.time ∈ O(n * n) where n := xs.length`, with `xs` a parameter of \
             `f.time` (docs/syntax.md, \"Time bounds\")",
    )
}
