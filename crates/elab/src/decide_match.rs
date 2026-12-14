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

use std::rc::Rc;

use stitchwort_core::registry::Builtin;
use stitchwort_core::term::{Branch, NumArm};
use stitchwort_core::value::{eval, force};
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
    let Value::Neutral(stitchwort_core::value::Head::Meta(m), _) = &forced else {
        return Ok(None);
    };
    let m = *m;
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
        in_body: false,
        update: None,
        motive_later: false,
        columns: None,
        unfolding: None,
        proof: false,
        in_scope: Vec::new(),
    });
    // `D'` has `D`'s context and spine, so its call passes what `D`'s does.
    let mut call = Term::Meta(meta);
    for (arg, icit) in args {
        call = Term::app_icit(call, arg, icit);
    }
    Ok(Some(call))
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
        in_body: false,
        update: None,
        motive_later: false,
        columns: None,
        unfolding: None,
        proof: false,
        in_scope: Vec::new(),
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
                let fields: Vec<Value> = (0..ctor.fields.len())
                    .map(|i| Value::var(base + i))
                    .collect();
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
