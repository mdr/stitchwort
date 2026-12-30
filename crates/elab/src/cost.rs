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
//! - A cost, `where compare costs ≤ c`, is about `t`'s parameter
//!   `compareTime`, what a call of `compare` costs: the statement takes it
//!   and a proof that it is at most `c` on every argument, before
//!   `Cost.O`, `∀ (compareTime: k → k → Nat) (_: ∀ (a b: k) => compareTime
//!   a b ≤ c) => Cost.O …`. So the bound holds for any `compare` that costs no more
//!   (docs/proposals/readable-time-bounds.md §3.5). `c` is read outside
//!   `t`'s arguments: one number for every call.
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
    // The sizes and the costs, each in order, and the bound inside them.
    let mut sizes: Vec<(&AstName, &Expr, Span)> = Vec::new();
    let mut costs: Vec<(&AstName, &Expr)> = Vec::new();
    let mut g = bound;
    while let Expr::Let {
        name,
        ty,
        value,
        body,
        span,
    } = g
    {
        match ty.as_deref() {
            None => sizes.push((name, value, *span)),
            Some(Expr::Var(mark)) if mark.text == stitchwort_syntax::ast::COSTS => {
                costs.push((name, value));
            }
            Some(_) => break,
        }
        g = body;
    }
    let (t_term, t_ty) = infer(cx, t)?;
    let gv = cx.g();
    let mark = cx.mark();
    // Leading implicit and `auto` parameters: bound here, and around the
    // statement, each with its own kind, so that a size which needs an
    // instance (`xs.toSet.size`) finds the `auto` one in scope.
    let mut implicits: Vec<(Name, Icit, Term, ProofMark)> = Vec::new();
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
        implicits.push((x.clone(), icit, dom_term, cx.mark_of_type(dom)));
        t_term = Term::App(
            Rc::new(t_term.shift(&gv, 1, 0)?),
            Rc::new(Term::Var(0)),
            icit,
        );
        ty = force(&gv, cod.apply(&gv, var)?)?;
    }
    let result = bounded(cx, op, o, t, t_term, ty, &sizes, &costs, g);
    cx.reset(mark);
    let mut prop = result?;
    // Each binder's own mark: an `auto` parameter can be a proof
    // (`[auto pos: 0 < n]`).
    for (x, icit, dom, mark) in implicits.into_iter().rev() {
        prop = Term::Pi(x, icit, Rc::new(dom), Rc::new(prop), mark);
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
    costs: &[(&AstName, &Expr)],
    g: &Expr,
) -> Result<Term> {
    let gv = cx.g();
    let mut named: Vec<(String, Value)> = Vec::new();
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
        named.push((x.to_string(), (**dom).clone()));
        ty = force(&gv, cod.apply(&gv, unused())?)?;
    }
    let nat = nat(cx)?;
    let nat_value = cx.eval(&nat)?;
    // Each cost binds its parameter and the proof that it is cheap, around
    // the statement: `outer`, outermost first, each type in the context of
    // the ones before it. `bounded_at` is the level of a parameter so bound.
    let mut outer: Vec<(Name, Term, ProofMark)> = Vec::new();
    let mut bounded_at: Vec<Option<usize>> = vec![None; named.len()];
    for (of, cost) in costs {
        let param = format!("{}Time", of.text);
        let Some(k) = named.iter().position(|(name, _)| *name == param) else {
            return Err(no_such_cost(t, of, &named));
        };
        if bounded_at[k].is_some() || sizes.iter().any(|(s, _, _)| s.text == param) {
            return Err(cost_error(
                of,
                &format!("the cost of `{}` is stated twice", of.text),
                "stated here",
            ));
        }
        let dom = named[k].1.clone();
        let limit = check(cx, cost, &nat_value).map_err(|d| outside_arguments_note(d, &named))?;
        let dom_term = cx.quote_folded(&dom)?;
        bounded_at[k] = Some(cx.level());
        cx.bind(&param, dom.clone());
        let cheap = cheap(cx, of, &param, &dom, &nat_value, limit.shift(&gv, 1, 0)?)?;
        let cheap_value = cx.eval(&cheap)?;
        let mark = cx.mark_of_type(&cheap_value);
        cx.bind_hidden("_".into(), cheap_value);
        outer.push((param.as_str().into(), dom_term, ProofMark::NotProof));
        outer.push(("_".into(), cheap, mark));
    }
    let t_term = t_term.shift(&gv, outer.len(), 0)?;
    let mut params: Vec<Param> = Vec::new();
    for (k, (name, dom)) in named.into_iter().enumerate() {
        let fixed = match (bounded_at[k], sizes.iter().find(|(s, _, _)| s.text == name)) {
            (Some(level), _) => Some(Term::Var(cx.level() - 1 - level)),
            (None, Some((_, value, _))) => Some(check(cx, value, &dom)?),
            (None, None) => None,
        };
        params.push(Param {
            name,
            ty: cx.quote_folded(&dom)?,
            ty_value: dom,
            fixed,
        });
    }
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
            let d = function_bound_note(d, g, &params);
            // An arrow type's parameter (`Nat → Nat`) is `_`.
            if d.kind == stitchwort_syntax::Kind::UnknownName
                && params.iter().any(|p| p.name == "_")
            {
                d.with_note(
                    "the function bounded has a parameter with no name for a size to \
                     mention: name it in the definition's type, `def f: (xs: List a) → Nat \
                     := …`",
                )
            } else {
                d
            }
        })?;
        // An open cost parameter that neither the bound nor a size
        // mentions: the statement then claims the bound whatever that
        // function costs.
        let mentioned = crate::module::free_names_of(&sized);
        for &p in &open {
            let name = &params[p].name;
            let written = mentioned.iter().any(|r| match r {
                crate::module::Ref::Name(n) => {
                    n.text.split('.').next().is_some_and(|first| first == name)
                }
                crate::module::Ref::Dot(..) => false,
            });
            if let Some(of) = name.strip_suffix("Time")
                && !of.is_empty()
                && !written
                && matches!(force(&gv, params[p].ty_value.clone())?, Value::Pi(..))
                && is_cost(cx, &params[p].ty_value, &nat_value)?
            {
                warn_unbounded(cx, t.span(), of);
            }
        }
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
    let mut prop = Term::App(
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
    );
    for (x, ty, mark) in outer.into_iter().rev() {
        prop = Term::Pi(x, Icit::Explicit, Rc::new(ty), Rc::new(prop), mark);
    }
    Ok(prop)
}

/// A note on `d`, from checking the bound `g`, where `g` is written as a
/// function: it is a number, about the bounded function's parameters.
fn function_bound_note(d: Diagnostic, g: &Expr, params: &[Param]) -> Diagnostic {
    let g = crate::lint::strip_brackets(g);
    if d.code != "E-TYPE-MISMATCH" || !matches!(g, Expr::Lam(..)) {
        return d;
    }
    let names: Vec<String> = (params.iter())
        .filter(|p| p.name != "_")
        .map(|p| format!("`{}`", p.name))
        .collect();
    let names = if names.is_empty() {
        String::new()
    } else {
        format!(" ({})", names.join(", "))
    };
    d.with_note(format!(
        "in `… ∈ O (…)` the bound is a number written with the bounded function's \
         parameters{names}, not a function of them: leave out the `=>`, as in `O (1)`, and name \
         a size with `where`, as in `O (n) where n := xs.length`"
    ))
}

/// Whether `ty` is a cost's type: `Nat` after any parameters.
fn is_cost(cx: &mut Ctx, ty: &Value, nat: &Value) -> Result<bool> {
    let gv = cx.g();
    let mark = cx.mark();
    let mut ty = force(&gv, ty.clone())?;
    while let Value::Pi(x, _, dom, cod, _) = &ty {
        let var = cx.fresh_var(dom);
        cx.bind_hidden(x.clone(), (**dom).clone());
        ty = force(&gv, cod.apply(&gv, var)?)?;
    }
    let is = cx.unify(&ty, nat);
    cx.reset(mark);
    is
}

/// `∀ (a: A) (b: B) => xTime a b ≤ limit`, for the cost parameter `xTime:
/// A → B → Nat` just bound: every call of `x` costs at most `limit`, a
/// term in this context.
fn cheap(
    cx: &mut Ctx,
    of: &AstName,
    param: &str,
    dom: &Value,
    nat: &Value,
    limit: Term,
) -> Result<Term> {
    if !is_cost(cx, dom, nat)? {
        return Err(cost_error(
            of,
            &format!("`{param}` isn't a cost: its type is `{}`", cx.show(dom)),
            "not a function called for a cost",
        ));
    }
    let gv = cx.g();
    let mark = cx.mark();
    let mut binders: Vec<(Name, Icit, Term, ProofMark)> = Vec::new();
    let mut ty = force(&gv, dom.clone())?;
    let inner = (|| -> Result<()> {
        while let Value::Pi(x, icit, dom, cod, _) = &ty {
            // An arrow's parameter has no name: `a`, `b`, … to read by.
            let name: Name = if &**x == "_" {
                let letter = (b'a' + (binders.len() % 26) as u8) as char;
                letter.to_string().as_str().into()
            } else {
                x.clone()
            };
            let var = cx.fresh_var(dom);
            binders.push((
                name.clone(),
                *icit,
                cx.quote_folded(dom)?,
                cx.mark_of_type(dom),
            ));
            cx.bind_hidden(name, (**dom).clone());
            ty = force(&gv, cod.apply(&gv, var)?)?;
        }
        Ok(())
    })();
    cx.reset(mark);
    inner?;
    let n = binders.len();
    let mut call = Term::Var(n);
    for (j, (_, icit, _, _)) in binders.iter().enumerate() {
        call = Term::App(Rc::new(call), Rc::new(Term::Var(n - 1 - j)), *icit);
    }
    let le = crate::check::builtin_def(cx, Builtin::LessEq)?;
    let mut prop = Term::app(Term::app(Term::Def(le), call), limit.shift(&gv, n, 0)?);
    for (x, icit, dom, mark) in binders.into_iter().rev() {
        prop = Term::Pi(x, icit, Rc::new(dom), Rc::new(prop), mark);
    }
    Ok(prop)
}

/// `W-COST-UNBOUNDED`, once for a bound: its function's cost parameter
/// for `of` is left open and the bound doesn't mention it.
fn warn_unbounded(cx: &Ctx, at: Span, of: &str) {
    const CODE: &str = "W-COST-UNBOUNDED";
    let message = format!("this bound must hold whatever `{of}` costs");
    let mut seen = cx.e.attempt.lambda_warnings.borrow_mut();
    if seen.iter().any(|w| {
        w.code == CODE && w.message == message && w.labels.first().is_some_and(|l| l.span == at)
    }) {
        return;
    }
    seen.push(
        Diagnostic::warning(CODE, message)
            .with_label(
                at,
                format!("takes `{of}Time`, the cost of a call of `{of}`"),
            )
            .with_note(format!(
                "say what `{of}` costs after `where`: `{of} costs ≤ c`, with `c` a parameter \
                 of the theorem, `∀ (c: Nat)`. Left open, the bound is claimed for calls \
                 of any cost, which is only true of a function that never makes one \
                 (docs/syntax.md, \"Time bounds\")"
            )),
    );
}

/// `x costs ≤ e` where the function has no parameter `xTime`.
fn no_such_cost(t: &Expr, of: &AstName, params: &[(String, Value)]) -> Diagnostic {
    let function = match t {
        Expr::Var(name) => format!("`{}`", name.text),
        Expr::Field(of, field, _) => match &**of {
            Expr::Var(name) => format!("`{}.{}`", name.text, field.text),
            _ => "the function bounded".to_string(),
        },
        _ => "the function bounded".to_string(),
    };
    let d = cost_error(
        of,
        &format!(
            "{function} has no cost for `{}`: it never calls it",
            of.text
        ),
        "no parameter for this cost",
    );
    let costs: Vec<String> = params
        .iter()
        .filter_map(|(name, _)| name.strip_suffix("Time"))
        .filter(|of| !of.is_empty())
        .map(|of| format!("`{of}`"))
        .collect();
    if costs.is_empty() {
        d
    } else {
        d.with_note(format!("its costs are: {}", costs.join(", ")))
    }
}

/// The note for a name that isn't in scope in `e` of `x costs ≤ e`: an
/// argument of the function, or a number the theorem doesn't take.
fn outside_arguments_note(d: Diagnostic, params: &[(String, Value)]) -> Diagnostic {
    if d.kind != stitchwort_syntax::Kind::UnknownName {
        return d;
    }
    let unknown = d.unknown_name_data().unwrap_or_default();
    let first = unknown.split('.').next().unwrap_or_default();
    if params.iter().any(|(name, _)| name == first) {
        d.with_note(
            "a cost after `costs ≤` is one number for every call; for a cost that depends \
             on the arguments, use the function's `…AtMost` lemma",
        )
    } else {
        d.with_note("take it as a parameter of the theorem: `theorem name ∀ (c: Nat): …`")
    }
}

fn cost_error(of: &AstName, why: &str, label: &str) -> Diagnostic {
    Diagnostic::error(
        "E-COST-BOUND",
        format!("this cost bound can't be stated: {why}"),
    )
    .with_label(of.span, label)
    .with_note(
        "a cost reads `f.time ∈ O(n) where n := xs.length, compare costs ≤ c`: each call \
         of `compare`, a function `f` calls, costs at most `c` (docs/syntax.md, \"Time \
         bounds\")",
    )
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
