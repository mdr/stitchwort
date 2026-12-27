//! A call whose error is in one argument because an earlier one, which the
//! author wrote, isn't what the goal has in its place (SW-8600):
//!
//! ```text
//! testing (reason.trim == "") _ _ (_ => before) (_ => …)
//! ```
//!
//! against a goal in which the program tests `reason.trim.isEmpty`. The call's
//! type can't be compared with the goal, so nothing says what its `_`s and
//! implicits are, and `before` doesn't have a type that mentions them. That is
//! the error, though `before` is fine and the test is what to change.
//!
//! So for an error that shows an unknown, the call's type is compared with the
//! goal again, with an unknown for every argument. If that meets it, the first
//! argument as written that isn't what the goal gives for it is the error.
//!
//! It only words an error: it leaves nothing behind, its steps are not the
//! declaration's, and running out of them says nothing.

use super::*;
use stitchwort_core::Limits;

/// The most evaluation steps one look may take.
const STEPS: u64 = 300_000;

/// The error in place of `e`, that of the call `expr` checked against
/// `expected`, as it was before it was computed (`Keeps Small …`), if an argument written in the call isn't what
/// `expected` has in its place.
#[cold]
#[inline(never)]
pub(super) fn mistaken(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    e: &Diagnostic,
) -> Option<Diagnostic> {
    if !e.shows_unknown()
        || crate::undo::fatal(e)
        || cx.e.only_tested()
        || cx.e.decl.known_arms.failure_undone()
    {
        return None;
    }
    let (head, args) = spine(expr);
    // An argument before the one with the error, or any if the error is of
    // the whole call.
    let at = e.primary_span()?;
    let failed = (args.iter())
        .position(
            |arg| matches!(arg, Arg::Explicit(value) if crate::lift::within(value.span(), at)),
        )
        .unwrap_or(args.len());
    if !(args[..failed].iter()).any(|arg| matches!(arg, Arg::Explicit(value) if says(cx, value))) {
        return None;
    }
    let limits = Limits {
        work: STEPS,
        ..crate::assume::side_limits()
    };
    let e = cx.e;
    let snapshot = crate::undo::Snapshot::take(cx);
    let left = crate::undo::LeftForRetries::note(cx);
    let found = crate::known_arms::uncounted(cx, |cx| {
        only_tested(cx, |cx| {
            let budget = &e.kernel.machine.budget;
            budget.aside(limits, || look(cx, head, &args, failed, expected))
        })
    });
    snapshot.restore(cx);
    left.put_back(cx);
    crate::undo::recovered(cx);
    let (value, wanted) = found.ok()??;
    let written = crate::queue::syntax(value);
    let span = std::mem::replace(&mut cx.span, value.span());
    let error = cx
        .error(
            "E-TYPE-MISMATCH",
            format!("the goal has `{wanted}` here, not `{written}`"),
            format!("the goal has `{wanted}` in place of this argument"),
        )
        .with_note(
            "the call's other arguments can't be checked until this one fits the goal: write it \
             as the goal has it, or `_` to take it from there",
        );
    cx.span = span;
    Some(error)
}

/// Whether the argument `value` says what the author expects the goal to have
/// there: not `_`, a function (checked against what the goal says of it), or a
/// proof that is searched for.
fn says(cx: &Ctx, value: &Expr) -> bool {
    !matches!(
        value,
        Expr::Hole(_) | Expr::Goal(_) | Expr::Lam(..) | Expr::TypedLam(..)
    ) && !proof_search(cx, value)
}

/// The type of a call of `head`, of type `ty`, with an unknown for each
/// implicit parameter and for each of its `count` arguments, but with
/// `given`'s for those it has; and the arguments' types and values.
#[allow(clippy::type_complexity)]
fn applied(
    cx: &mut Ctx,
    ty: &Value,
    given: &[Option<Value>],
) -> Result<Option<(Value, Vec<(Value, Value)>)>> {
    let mut ty = ty.clone();
    let mut values = Vec::new();
    loop {
        let g = cx.g();
        let forced = force(&g, ty.clone())?;
        let Value::Pi(_, icit, dom, cod, _) = forced else {
            break;
        };
        if icit == Icit::Explicit && values.len() == given.len() {
            break;
        }
        let of_argument = (icit == Icit::Explicit)
            .then(|| given[values.len()].clone())
            .flatten();
        let value = match of_argument {
            Some(value) => value,
            None => {
                let unknown = cx.fresh_meta_of(&dom);
                cx.eval(&unknown)?
            }
        };
        if icit == Icit::Explicit {
            values.push(((*dom).clone(), value.clone()));
        }
        ty = cod.apply(&cx.g(), value)?;
    }
    Ok((values.len() == given.len()).then_some((ty, values)))
}

/// Whether the call's type `ty` meets `expected`, as the call's comparison
/// with its goal has it.
fn meets(cx: &mut Ctx, ty: &Value, expected: &Value) -> Result<bool> {
    Ok(crate::undo::unify(cx, ty, expected)?
        || crate::undo::unify_solving_arguments(cx, ty, expected)?)
}

/// The first of `args`, before the one that `failed`, that isn't what
/// `expected` has in its place, with that as shown.
fn look<'a>(
    cx: &mut Ctx,
    head: &Expr,
    args: &[Arg<'a>],
    failed: usize,
    expected: &Value,
) -> Result<Option<(&'a Expr, String)>> {
    // Compared with an unknown of the goal's own, an argument may differ only
    // from what this comparison made of it.
    if crate::interfaces::has_unsolved(cx, expected)? {
        return Ok(None);
    }
    let mut written = Vec::new();
    for arg in args {
        let Arg::Explicit(value) = arg else {
            return Ok(None);
        };
        written.push(*value);
    }
    let Some((_, ty)) = known_head(cx, head) else {
        return Ok(None);
    };
    let open = vec![None; written.len()];
    let Some((result, places)) = applied(cx, &ty, &open)? else {
        return Ok(None);
    };
    if !meets(cx, &result, expected)? {
        return Ok(None);
    }
    let mut differs = None;
    let mut given = open;
    for (i, value) in written[..failed].iter().enumerate() {
        let (dom, wanted) = &places[i];
        if !says(cx, value) || crate::patlet::proposition(cx, dom)? {
            continue;
        }
        let wanted = force(&cx.g(), wanted.clone())?;
        if crate::interfaces::has_unsolved(cx, &wanted)? {
            continue;
        }
        let snapshot = crate::undo::Snapshot::take(cx);
        let found = match check(cx, value, dom) {
            Ok(term) => cx.eval(&term)?,
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Err(_) => {
                snapshot.restore(cx);
                continue;
            }
        };
        if differs.is_none() && !crate::undo::unify(cx, &found, &wanted)? {
            differs = Some((*value, cx.show(&wanted)));
        }
        given[i] = Some(found);
    }
    let Some(differs) = differs else {
        return Ok(None);
    };
    // The arguments of the two calls needn't be the only way they meet: the
    // call as written mustn't.
    let Some((result, _)) = applied(cx, &ty, &given)? else {
        return Ok(None);
    };
    Ok((!meets(cx, &result, expected)?).then_some(differs))
}
