//! The note for a call whose `_` was taken from its facts, where what is
//! expected says another value that fits them too (SW-9416).
//!
//! Arguments are checked in order, and only then the call's type against what is
//! expected. So in `betterOf p _ _ one two`, with `one: a.kept = 0`, the first
//! `_` is `a`, and a goal about `a.skip x`, whose `kept` computes to `a.kept`,
//! doesn't fit. With `a.skip x` written it does. The error shows two types and
//! nothing of a `_`.

use stitchwort_core::value::force;
use stitchwort_core::{Icit, Term, Value};
use stitchwort_syntax::ast::Expr;

use crate::check::{Arg, Ctx, Result, check, infer, spine};
use crate::undo::{for_a_hint, only_to_say, unify, unify_solving_arguments};

/// The note for the call `expr`, whose type isn't `expected`, if its `_`s
/// solved from `expected` instead make it fit: found by checking it so.
#[cold]
#[inline(never)]
pub(crate) fn note(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<String>> {
    if cx.e.only_tested() || !matches!(expr, Expr::App(..)) {
        return Ok(None);
    }
    let (head, args) = spine(expr);
    let explicit = |a: &Arg| matches!(a, Arg::Explicit(_));
    if !args.iter().any(is_hole) || !args.iter().all(explicit) {
        return Ok(None);
    }
    let fits = only_to_say(cx, |cx| {
        for_a_hint(cx, |cx| from_expected(cx, head, &args, expected))
    });
    let values = match fits {
        Ok(values) => values.flatten().unwrap_or_default(),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => return Ok(None),
    };
    Ok((!values.is_empty()).then(|| {
        let (holes, them) = match values.len() {
            1 => ("the `_` here is", "it"),
            _ => ("the `_`s here are", "them"),
        };
        format!(
            "{holes} taken from the types of the arguments after {them}, before what is \
             expected is looked at. Write {them} out to have what is expected: {}",
            values.join(", ")
        )
    }))
}

fn is_hole(arg: &Arg) -> bool {
    matches!(arg, Arg::Explicit(Expr::Hole(_)))
}

/// What each `_` among `args` is, as `name := value`, if the call of `head`
/// has the type `expected` with its `_`s and its facts left unknown, and the
/// facts then fit.
fn from_expected(
    cx: &mut Ctx,
    head: &Expr,
    args: &[Arg],
    expected: &Value,
) -> Result<Option<Vec<String>>> {
    let g = cx.g();
    let (_, mut ty) = infer(cx, head)?;
    let mut holes: Vec<(String, Term)> = Vec::new();
    let mut facts: Vec<(&Expr, Value)> = Vec::new();
    for arg in args {
        let Arg::Explicit(arg) = arg else {
            return Ok(None);
        };
        loop {
            let Value::Pi(name, icit, domain, rest, _) = force(&g, ty)? else {
                return Ok(None);
            };
            let given = icit == Icit::Explicit;
            let term = if given && matches!(arg, Expr::Hole(_)) {
                let unknown = cx.fresh_meta_of(&domain);
                holes.push((name.to_string(), unknown.clone()));
                unknown
            } else if given && !crate::rewrite::is_proof_type(cx, &domain)? {
                check(cx, arg, &domain)?
            } else {
                if given {
                    facts.push((arg, (*domain).clone()));
                }
                cx.fresh_meta_of(&domain)
            };
            ty = rest.apply(&g, cx.eval(&term)?)?;
            if given {
                break;
            }
        }
    }
    if !unify(cx, &ty, expected)? && !unify_solving_arguments(cx, &ty, expected)? {
        return Ok(None);
    }
    for (fact, domain) in facts {
        check(cx, fact, &crate::interfaces::refresh(cx, &domain)?)?;
    }
    let mut values = Vec::new();
    for (name, unknown) in holes {
        let value = cx.eval(&unknown)?;
        let term = cx.quote_folded(&value)?;
        if term.subterms().any(|(t, _)| matches!(t, Term::Meta(_))) {
            return Ok(None);
        }
        values.push(format!("`{name} := {}`", cx.show(&value)));
    }
    Ok(Some(values))
}
