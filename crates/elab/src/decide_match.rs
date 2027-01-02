//! A proposition that is a `match` not lifted yet, decided arm by arm
//! (SW-6921): `let less := match | (a, b) => a < b` used as a test, in
//! `pairs.find less`, needs a decision of `less p`, which is the `match`'s
//! frozen call `?less p` while the owner's body is elaborated, so no
//! decision procedure's type matches it.
//!
//! When the `match`'s draft is a plain one (on variables of the context it
//! was written in, of types without indices), each leaf of its case tree is
//! decided in the leaf's own context, and the decision is a new `match` of
//! the same shape, drafted beside it:
//!
//! ```text
//! ?less p                          -- the proposition: draft D's call
//! D:  body  case p of (a, b) => a < b          goal  Prop
//! D': body  case p of (a, b) => Nat.decLess a b   goal  Decidable (?less p)
//! ```
//!
//! with the same context, captures order and case splits as `D`, and each
//! leaf the decision of `D`'s leaf there. The decision is `D'`'s call, `?D'
//! p`. Both are lifted together with the owner (`lift.rs`): `D'` becomes a
//! helper `owner.%matchN : (caps) → Decidable (owner.%matchM caps)` whose
//! case tree the kernel checks like any definition's. In each branch the
//! kernel has substituted the constructor for the matched variable, so the
//! goal `Decidable (owner.%matchM caps)` computes, by `D`'s own tree, to
//! `Decidable` of that branch's leaf, which is the type of the decision
//! found for it. Nothing here is trusted: a leaf decision the kernel doesn't
//! accept at the branch's goal fails the owner's check.
//!
//! An attempt at the body that fails admits the body's `match`es early
//! (`Elaborator::preadmit`), `D'` with `D`, and the next attempt meets the
//! proposition as the call `owner.%matchM p` of a definition. Whether a
//! test is decided mustn't depend on that (SW-6966), so the call is decided
//! too ([`decide_admitted`]): by `D'`, if the failed attempt got as far as
//! drafting it, and otherwise arm by arm from the helper's own case tree.

use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::value::{Head, eval, force};
use stitchwort_core::{Term, Value};
use stitchwort_syntax::Diagnostic;

use crate::check::{Ctx, builtin_data};
use crate::lift::Draft;

type Result<T> = std::result::Result<T, Diagnostic>;

/// A decision of `prop`, a `match` not lifted yet applied to variables, by
/// deciding each of its arms: `None` unless `prop` has that shape. An
/// error if an arm has no decision: that arm's, with the arm's proposition
/// in [`Detail::undecided_arm`](stitchwort_syntax::diagnostic::Detail).
pub(crate) fn decide_match(cx: &mut Ctx, prop: &Value, depth: usize) -> Result<Option<Term>> {
    let forced = force(&cx.g(), prop.clone())?;
    let m = match &forced {
        Value::Neutral(Head::Meta(m), _) => *m,
        Value::Neutral(Head::Def(id), _) => return decide_admitted(cx, *id, &forced, depth),
        _ => return Ok(None),
    };
    if cx.g().meta_solution(m).is_some() {
        return Ok(None);
    }
    let written = cx.quote_folded(&forced)?;
    let (Term::Meta(_), args) = written.spine_icit() else {
        return Ok(None);
    };
    let Some((draft, spine)) = plain_match_draft(cx, m, args.len()) else {
        return Ok(None);
    };
    let mut inner = Ctx::from_draft(cx.e, &draft, cx.span);
    let goal = inner.eval(&draft.goal)?;
    if !matches!(
        force(&cx.g(), goal)?,
        Value::Sort(stitchwort_core::Sort::Prop)
    ) {
        return Ok(None);
    }
    let args: Vec<(Term, stitchwort_core::Icit)> =
        args.into_iter().map(|(a, i)| (a.clone(), i)).collect();
    let decidable = builtin_data(cx, Builtin::Decidable)?;
    let span = cx.span;
    let Some(body) = decide_tree(&mut inner, &draft.body, depth)? else {
        return Ok(None);
    };
    // `D`'s own call in `D`'s context: its frozen metavariable applied to
    // the variables of its spine, as `lift::draft_with` makes it.
    let level = draft.env.len();
    let mut own_call = Term::Meta(m);
    for l in spine {
        own_call = Term::app(own_call, Term::Var(level - 1 - l));
    }
    let goal = Term::Data(decidable, vec![Rc::new(own_call)]);
    let meta = cx.metas().new_meta(span);
    cx.metas().freeze_meta(meta);
    cx.e.attempt.drafts.borrow_mut().push(Draft {
        meta,
        span,
        env: draft.env,
        types: draft.types,
        names: draft.names,
        base: draft.base,
        extra: Vec::new(),
        body,
        goal,
        kinds: draft.kinds,
        lets: draft.lets,
        order: draft.order,
        local: None,
        in_body: draft.in_body,
        update: None,
        motive_later: false,
        columns: None,
        unfolding: None,
        proof: false,
        in_scope: Vec::new(),
        decision: true,
    });
    // `D'` has `D`'s context and spine, so its call passes what `D`'s does.
    let mut call = Term::Meta(meta);
    for (arg, icit) in args {
        call = Term::app_icit(call, arg, icit);
    }
    Ok(Some(call))
}

/// [`decide_match`] for `prop`, a call of definition `id`, when that is a
/// `match` of the declaration's own body admitted early (`Preadmitted::matches`,
/// after an attempt at the body failed): the same `match` an attempt
/// without the failure meets as a draft, so that whether it is decided
/// doesn't depend on a failure elsewhere in the body (SW-6966). `None` for
/// any other definition.
///
/// The decision is drafted where the proposition is met: its case tree is
/// the helper's own, read from its kernel body, with each parameter the
/// variable the call passes for it, so a leaf is decided with everything in
/// scope at the use (which includes all that was in scope at the `match`).
/// An argument that isn't a variable of its own (a term, a variable a case
/// split has replaced, one passed twice) is a variable the draft adds, which
/// its call passes the argument for ([`Draft::extra`]).
fn decide_admitted(
    cx: &mut Ctx,
    id: stitchwort_core::DefId,
    prop: &Value,
    depth: usize,
) -> Result<Option<Term>> {
    let captures: Vec<(stitchwort_core::Icit, stitchwort_core::Name)> = {
        crate::pass_rules::note(crate::pass_rules::Rule::Helpers);
        let preadmitted = cx.e.decl.preadmitted.borrow();
        let Some(m) = preadmitted.matches.iter().find(|m| m.resolved.id == id) else {
            return Ok(None);
        };
        m.resolved
            .captures
            .iter()
            .map(|(_, icit, name)| (*icit, name.clone()))
            .collect()
    };
    if let Some(call) = admitted_decision(cx, prop)? {
        return Ok(Some(call));
    }
    let g = cx.g();
    let Some(body) = stitchwort_core::value::body_seen(&g, id) else {
        return Ok(None);
    };
    let params = captures.len();
    let written = cx.quote_folded(prop)?;
    let (Term::Def(_), args) = written.spine_icit() else {
        return Ok(None);
    };
    if args.len() != params || body.count_lams() < params {
        return Ok(None);
    }
    let tree = body.peel_lams(params);
    if !matches!(tree, Term::Case(..) | Term::NumCase(..)) {
        return Ok(None);
    }
    let args: Vec<Term> = args.into_iter().map(|(a, _)| a.clone()).collect();
    let base = cx.level();
    let mark = cx.mark();
    // Each parameter's level in the draft's context, and what the call
    // passes for the variables the draft adds.
    let mut levels: Vec<usize> = Vec::with_capacity(params);
    let mut extra: Vec<Term> = Vec::new();
    let mut ty = crate::kernel::def_ty(&g, id)?;
    let bound = (|| -> Result<bool> {
        for (arg, (_, name)) in args.iter().zip(&captures) {
            let Value::Pi(_, _, domain, codomain, _) = force(&g, ty.clone())? else {
                return Ok(false);
            };
            let own = match arg.strip_loc() {
                Term::Var(ix) => Some(base - 1 - ix).filter(|&level| {
                    crate::lift::is_var(&cx.env[level], level) && !levels.contains(&level)
                }),
                _ => None,
            };
            let level = match own {
                Some(level) => level,
                None => {
                    extra.push(arg.clone());
                    cx.bind_hidden(name.clone(), (**domain.rc()).clone());
                    cx.level() - 1
                }
            };
            levels.push(level);
            ty = codomain.apply(&g, cx.env[level].clone())?;
        }
        Ok(matches!(
            force(&g, ty.clone())?,
            Value::Sort(stitchwort_core::Sort::Prop)
        ))
    })();
    let decided = bound.and_then(|is_prop| {
        if !is_prop {
            return Ok(None);
        }
        // The helper's body is closed over its parameters: variable `ix`
        // under `depth` binders of the tree is parameter `params - 1 - ix`.
        let level = cx.level();
        let index = |ix: usize, depth: usize| match ix.checked_sub(depth) {
            Some(outer) if outer < params => level - 1 - levels[params - 1 - outer] + depth,
            _ => ix,
        };
        let tree =
            tree.map_vars_with(&g, 0, &|ix, depth| Ok(Term::Var(index(ix, depth))), &index)?;
        let Some(body) = decide_tree(cx, &tree, depth)? else {
            return Ok(None);
        };
        let mut own_call = Term::Def(id);
        for (&l, (icit, _)) in levels.iter().zip(&captures) {
            own_call = Term::app_icit(own_call, Term::Var(level - 1 - l), *icit);
        }
        let decidable = builtin_data(cx, Builtin::Decidable)?;
        let goal = Term::Data(decidable, vec![Rc::new(own_call)]);
        let span = cx.span;
        let meta = cx.metas().new_meta(span);
        cx.metas().freeze_meta(meta);
        cx.e.attempt.drafts.borrow_mut().push(Draft {
            meta,
            span,
            env: cx.env.clone(),
            types: cx.types.clone(),
            names: cx.names.clone(),
            base,
            extra: std::mem::take(&mut extra),
            body,
            goal,
            kinds: cx.kinds.clone(),
            lets: cx.lets.clone(),
            order: cx.order.clone(),
            local: None,
            in_body: cx.e.decl.owner.borrow().len() == 1,
            update: None,
            motive_later: false,
            columns: None,
            unfolding: None,
            proof: false,
            in_scope: Vec::new(),
            decision: true,
        });
        let mut call = Term::Meta(meta);
        for l in crate::lift::spine(&cx.env[..base], &cx.lets) {
            call = Term::app(call, Term::Var(base - 1 - l));
        }
        Ok(Some(call))
    });
    cx.reset(mark);
    decided
}

/// The decision of `prop` an earlier attempt at the body drafted and that
/// was admitted early with the `match` it decides
/// (`Preadmitted::decisions`), called: the first of them whose type is
/// `Decidable prop` for some arguments. Those `prop` doesn't settle (what
/// an arm's decision used beyond what the `match` does, a `DecEq a` of the
/// surroundings) are the variables it captured, where they are still in
/// scope under their names with their types.
fn admitted_decision(cx: &mut Ctx, prop: &Value) -> Result<Option<Term>> {
    type Capture = (usize, stitchwort_core::Icit, stitchwort_core::Name);
    let decisions: Vec<(stitchwort_core::DefId, Vec<Capture>)> = {
        crate::pass_rules::note(crate::pass_rules::Rule::Helpers);
        let preadmitted = cx.e.decl.preadmitted.borrow();
        preadmitted
            .decisions
            .iter()
            .map(|m| (m.resolved.id, m.resolved.captures.clone()))
            .collect()
    };
    let decidable = builtin_data(cx, Builtin::Decidable)?;
    let wanted = Value::Data(decidable, vec![prop.clone()].into());
    for (id, captures) in decisions {
        let found = crate::undo::transaction(cx, |cx| {
            let g = cx.g();
            let mut ty = crate::kernel::def_ty(&g, id)?;
            let mut call = Term::Def(id);
            let mut passed = Vec::with_capacity(captures.len());
            for (_, icit, _) in &captures {
                let Value::Pi(_, _, domain, codomain, _) = force(&g, ty)? else {
                    return Ok(None);
                };
                let meta = cx.fresh_meta_of(&domain);
                let value = cx.eval(&meta)?;
                call = Term::app_icit(call, meta, *icit);
                ty = codomain.apply(&g, value.clone())?;
                passed.push((value, (**domain.rc()).clone()));
            }
            if !cx.unify(&ty, &wanted)? {
                return Ok(None);
            }
            for ((value, domain), (level, _, name)) in passed.into_iter().zip(&captures) {
                if !matches!(force(&g, value.clone())?, Value::Neutral(Head::Meta(_), _)) {
                    continue;
                }
                let level = *level;
                let same = level < cx.level()
                    && cx.names[level] == *name
                    && crate::lift::is_var(&cx.env[level], level)
                    && cx.conv_now(&cx.types[level], &domain)?;
                if !same || !cx.unify(&value, &cx.env[level].clone())? {
                    return Ok(None);
                }
            }
            Ok(Some(call))
        })?;
        if found.is_some() {
            return Ok(found);
        }
    }
    Ok(None)
}

/// The parts of the draft of the `match` whose frozen metavariable is `m`,
/// if it is one this module decides: a `match` (not a local definition, a
/// lifted proof or a computation through sealed definitions) that adds no
/// variables of its own (no generalised scrutinee, whose call passes terms
/// rather than variables), and whose motive is settled; and whose call
/// passes exactly `arity` arguments, so that the `match` itself is the
/// proposition, not a function returning one applied further. With the
/// levels of its call's spine.
fn plain_match_draft(cx: &Ctx, m: usize, arity: usize) -> Option<(Draft, Vec<usize>)> {
    let drafts = cx.e.attempt.drafts.try_borrow().ok()?;
    let d = drafts.iter().find(|d| d.meta == m)?;
    let plain = d.local.is_none()
        && !d.proof
        && d.unfolding.is_none()
        && d.update.is_none()
        && !d.motive_later
        && d.extra.is_empty()
        && d.base == d.env.len();
    if !plain {
        return None;
    }
    let spine = crate::lift::spine(&d.env, &d.lets);
    if spine.len() != arity {
        return None;
    }
    let draft = Draft {
        meta: d.meta,
        span: d.span,
        env: d.env.clone(),
        types: d.types.clone(),
        names: d.names.clone(),
        base: d.base,
        extra: Vec::new(),
        body: d.body.clone(),
        goal: d.goal.clone(),
        kinds: d.kinds.clone(),
        lets: d.lets.clone(),
        order: d.order.clone(),
        local: None,
        in_body: d.in_body,
        update: None,
        motive_later: false,
        columns: None,
        unfolding: None,
        proof: false,
        in_scope: Vec::new(),
        decision: false,
    };
    Some((draft, spine))
}

/// `tree`, a case tree elaborated in `cx`, with each leaf replaced by its
/// decision, found in the leaf's context: under a split, the constructor's
/// fields bound and the matched variable replaced by the constructor in the
/// values and types of the context, as the kernel's check of the split does.
/// `None` if a split is on an indexed type (whose branches also refine its
/// indices, which this doesn't follow); an error if a leaf has no decision.
// Depth: one frame per split of the `match`'s case tree, so as deep as its
// patterns are nested; and each leaf's decision may come back here through
// `auto::decide` (a `match` inside an arm), one level deeper each time, so
// that recursion is bounded by `auto`'s `MAX_DEPTH`.
fn decide_tree(cx: &mut Ctx, tree: &Term, depth: usize) -> Result<Option<Term>> {
    match tree {
        Term::Loc(span, inner) => {
            Ok(decide_tree(cx, inner, depth)?.map(|t| Term::Loc(*span, Rc::new(t))))
        }
        Term::Case(ix, d, branches) => {
            let g = cx.g();
            let data = g.data(*d);
            let x = cx.level() - 1 - ix;
            let params = match force(&g, cx.types[x].clone())? {
                Value::Data(d2, params) if d2 == *d && data.indices().is_empty() => params,
                _ => return Ok(None),
            };
            let mut out = Vec::with_capacity(branches.len());
            for (c, branch) in branches.iter().enumerate() {
                let Some(body) = &branch.body else {
                    out.push(Branch {
                        names: branch.names.clone(),
                        body: None,
                    });
                    continue;
                };
                let ctor = &data.ctors()[c];
                let mark = cx.mark();
                let base = cx.level();
                let fields = ctor.field_vars(base);
                let value = Value::Ctor(*d, c, fields.clone().into());
                let mut env = crate::kernel::substitute_folded(&g, &cx.env, x, &value, &cx.env)?;
                env[x] = value.clone();
                let types = crate::kernel::substitute_folded(&g, &cx.env, x, &value, &cx.types)?;
                let saved = cx.narrow(env, types);
                let mut field_env = params.to_vec();
                let mut bound = Ok(());
                for ((_, field_ty), (name, field)) in
                    ctor.fields.iter().zip(branch.names.iter().zip(&fields))
                {
                    match eval(&g, &field_env, field_ty) {
                        Ok(ty) => {
                            field_env.push(field.clone());
                            cx.bind_hidden(name.clone(), ty);
                        }
                        Err(e) => {
                            bound = Err(e.into());
                            break;
                        }
                    }
                }
                let decided = bound.and_then(|()| decide_tree(cx, body, depth));
                cx.reset(mark);
                cx.restore_values(saved);
                let Some(decided) = decided? else {
                    return Ok(None);
                };
                out.push(Branch {
                    names: branch.names.clone(),
                    body: Some(Rc::new(decided)),
                });
            }
            Ok(Some(Term::Case(*ix, *d, out.into())))
        }
        // A number split replaces nothing in the context: each arm's leaf is
        // decided with the variable as it is, and the kernel's check of the
        // arm, which sees it as the number, computes the goal as far.
        Term::NumCase(ix, arms, default) => {
            let mut out = Vec::with_capacity(arms.len());
            for arm in arms.iter() {
                let Some(body) = decide_tree(cx, &arm.body, depth)? else {
                    return Ok(None);
                };
                out.push(NumArm {
                    value: arm.value.clone(),
                    body: Rc::new(body),
                });
            }
            let Some(default) = decide_tree(cx, default, depth)? else {
                return Ok(None);
            };
            Ok(Some(Term::NumCase(*ix, out.into(), Rc::new(default))))
        }
        leaf => {
            let prop = cx.eval(leaf)?;
            crate::auto::decide(cx, &prop, depth + 1)
                .map(Some)
                .map_err(|mut e| {
                    if !crate::undo::fatal(&e)
                        && e.code == "E-AUTO-NONE"
                        && e.undecided_arm().is_none()
                    {
                        e.detail_mut().undecided_arm = Some(cx.show(&prop));
                    }
                    e
                })
        }
    }
}
