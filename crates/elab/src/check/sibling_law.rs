//! The note for an argument that doesn't fit the law it is given to, but fits
//! another law of the same family, one in the same namespace that proves the
//! same kind of thing (SW-8749).
//!
//! The library has such families where one fact is needed for programs with
//! different abilities: `Sql.StepsCalling.noCalls` takes a proof about a part
//! that reads the clock, `Sql.StepsCalling.noCallsOrClock` one about a part that
//! doesn't. The abilities aren't printed in the types that differ, so the
//! mismatch alone doesn't say which law to take. The family is read from the
//! laws' statements, and a law is named only once it has been checked in place
//! of the one written.
//!
//! And for a proof of the right kind about another program (`Sql.keeps` of
//! `Sql.outcomeAt`, where one of `Sql.outcomeCalling` is wanted), the law that
//! carries it over, `Sql.keepsAtWithCalls`: one with one argument, in the
//! namespace of what is to be proved (SW-8790).

use stitchwort_core::{DefId, Limits};

use super::*;

/// The most evaluation steps the search for one note may take.
const STEPS: u64 = 3_000_000;

/// `e`, the error of `expr` against `expected`, with a note if `expr` is a
/// law given one argument, `e` is about that argument, and another law of its
/// family proves `expected` from it, or from the one argument it is itself a
/// law of (`steps`, for `Sql.Steps.withClock steps`). Or, where `e` is about the
/// whole of `expr`, if such a law proves `expected` from `expr`.
pub(super) fn with_sibling_law(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    e: Diagnostic,
) -> Diagnostic {
    let (head, args) = spine(expr);
    let Expr::Var(law) = head else {
        return e;
    };
    let argument = match args.as_slice() {
        [Arg::Explicit(argument)] if e.primary_span() == Some(argument.span()) => Some(*argument),
        _ if e.primary_span() == Some(expr.span()) => None,
        _ => return e,
    };
    if e.kind != Kind::Other
        || e.has_method_note()
        || cx.e.only_tested()
        || cx.e.decl.known_arms.failure_undone()
    {
        return e;
    }
    let limits = Limits {
        work: STEPS,
        ..crate::assume::side_limits()
    };
    let elaborator = cx.e;
    let snapshot = crate::undo::Snapshot::take(cx);
    let found = crate::known_arms::uncounted(cx, |cx| {
        only_tested(cx, |cx| {
            let budget = &elaborator.kernel.machine.budget;
            budget.aside(limits, || match argument {
                Some(argument) => fitting(cx, law, argument, expected),
                None => carrying(cx, expr, expected),
            })
        })
    });
    snapshot.restore(cx);
    crate::undo::recovered(cx);
    match found {
        Ok(Some(note)) => e.with_method_note(note),
        _ => e,
    }
}

/// The note of [`with_sibling_law`] for a law that proves `expected` from the
/// proof `given`, in the namespace of the proposition `expected` is.
#[inline(never)]
fn carrying(cx: &mut Ctx, given: &Expr, expected: &Value) -> Result<Option<String>> {
    let Some(proves) = called(expected) else {
        return Ok(None);
    };
    let key = cx.e.def_key(proves);
    let Some((family, _)) = key.rsplit_once('.') else {
        return Ok(None);
    };
    let Some(says) = proof_of(cx, given)? else {
        return Ok(None);
    };
    for key in siblings(cx, family, None, (says, proves)) {
        let law = cx.e.shortest_written(&key);
        if fits(cx, &law, given, expected)? {
            return Ok(Some(format!(
                "this proves it of another program, and `{law}` carries it over: write \
                 `{law} {}`",
                shown(given)
            )));
        }
    }
    Ok(None)
}

/// What the proof `given` proves a call of.
fn proof_of(cx: &mut Ctx, given: &Expr) -> Result<Option<DefId>> {
    let says = undone(cx, |cx| {
        let (term, ty) = infer(cx, given)?;
        let (_, ty) = insert(cx, term, ty)?;
        Ok(called(&ty))
    })?;
    Ok(says.flatten())
}

/// Whether `law given` proves `expected`.
fn fits(cx: &mut Ctx, law: &str, given: &Expr, expected: &Value) -> Result<bool> {
    let name = AstName {
        text: law.to_string(),
        span: given.span(),
    };
    let call = Expr::App(Box::new(Expr::Var(name)), Box::new(given.clone()));
    Ok(undone(cx, |cx| check(cx, &call, expected))?.is_some())
}

/// The note of [`with_sibling_law`], where there is such a law.
#[inline(never)]
fn fitting(
    cx: &mut Ctx,
    law: &AstName,
    argument: &Expr,
    expected: &Value,
) -> Result<Option<String>> {
    if cx.lookup(&law.text).is_some() {
        return Ok(None);
    }
    let (id, key) = match cx.e.resolve(&law.text) {
        scope::Resolved::Found {
            global: Global::Def(id),
            key,
            rest,
            ..
        } if rest.is_empty() && cx.g().def(id).theorem() => (id, key.to_string()),
        _ => return Ok(None),
    };
    let Some((family, _)) = key.rsplit_once('.') else {
        return Ok(None);
    };
    let Some((_, proves)) = one_argument(cx.g().def(id).ty()) else {
        return Ok(None);
    };
    let (outer, inner) = spine(argument);
    let within = match inner.as_slice() {
        [Arg::Explicit(inner)] => Some(*inner),
        _ => None,
    };
    for given in [Some(argument), within].into_iter().flatten() {
        let Some(says) = proof_of(cx, given)? else {
            continue;
        };
        for key in siblings(cx, family, Some(id), (says, proves)) {
            let sibling = cx.e.shortest_written(&key);
            if !fits(cx, &sibling, given, expected)? {
                continue;
            }
            let instead = match (std::ptr::eq(given, argument), outer) {
                (false, Expr::Var(outer)) => format!(", without `{}`", outer.text),
                _ => String::new(),
            };
            return Ok(Some(format!(
                "`{sibling}` is the law that fits here: write `{sibling} {}`{instead}",
                shown(given)
            )));
        }
    }
    Ok(None)
}

/// The laws other than `law` directly in the namespace `family` with one explicit
/// argument, whose type is a call of the first of `shape`, that prove a call
/// of the second, by name.
fn siblings(cx: &Ctx, family: &str, law: Option<DefId>, shape: (DefId, DefId)) -> Vec<String> {
    crate::reads::for_diagnostic(|| {
        let prefix = format!("{family}.");
        let mut found: Vec<String> = (cx.e.scope.keys())
            .filter_map(|key| {
                let member = key.strip_prefix(&prefix)?;
                if member.contains(['.', '%']) {
                    return None;
                }
                let Some((Global::Def(id), _)) = cx.e.scope.get(key) else {
                    return None;
                };
                let paused = cx.e.kernel.env.pause_reads();
                let fits = Some(id) != law
                    && cx.g().def(id).theorem()
                    && one_argument(cx.g().def(id).ty()) == Some(shape)
                    && crate::auto::visible(cx.e, id);
                cx.e.kernel.env.resume_reads(paused);
                fits.then(|| key.to_string())
            })
            .collect();
        found.sort();
        found
    })
}

/// For the statement of a law with one explicit argument: what that
/// argument's type and what the law proves are calls of.
fn one_argument(statement: &Term) -> Option<(DefId, DefId)> {
    let mut argument = None;
    let mut rest = statement.strip_loc();
    while let Term::Pi(_, icit, dom, cod, _) = rest {
        if *icit == Icit::Explicit && argument.replace(dom).is_some() {
            return None;
        }
        rest = cod.strip_loc();
    }
    Some((called_by(argument?)?, called_by(rest)?))
}

/// The definition `term` is a call of.
fn called_by(term: &Term) -> Option<DefId> {
    let mut head = term.strip_loc();
    while let Term::App(f, ..) = head {
        head = f.strip_loc();
    }
    match head {
        Term::Def(id) => Some(*id),
        _ => None,
    }
}

/// The definition the type `ty` is a call of, as written.
fn called(ty: &Value) -> Option<DefId> {
    match ty {
        Value::Call(id, ..) | Value::Neutral(Head::Def(id), _) => Some(*id),
        _ => None,
    }
}

/// What `f` finds, everything it did undone; `None` if it fails.
fn undone<T>(cx: &mut Ctx, f: impl FnOnce(&mut Ctx) -> Result<T>) -> Result<Option<T>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let found = f(cx);
    snapshot.restore(cx);
    match found {
        Ok(found) => Ok(Some(found)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(None),
    }
}

/// A proof given to a law, for a message: its name, or its first name and `…`.
fn shown(given: &Expr) -> String {
    match spine(given) {
        (Expr::Var(name), args) if args.is_empty() => name.text.clone(),
        (Expr::Var(name), _) => format!("({} …)", name.text),
        _ => "(…)".to_string(),
    }
}
