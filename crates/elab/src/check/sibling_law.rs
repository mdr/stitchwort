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
//!
//! And for a call whose arguments all fit and whose conclusion is about another
//! program (`Sql.keepsThenCalling` for a handler that reads no clock), the law
//! of the family that proves what is wanted from the same arguments,
//! `Sql.keepsThenCallingNoClock` (SW-8794).
//!
//! None of these where the type expected is one that another branch of the same
//! `match` or `if` gave it ([`super::made_up`]): nobody asked for that type, so
//! a law that proves it may lead away from the mistake.

use stitchwort_core::{DefId, Limits};

use super::*;

/// The most evaluation steps the search for one note may take.
const STEPS: u64 = 3_000_000;

/// The most laws tried with the arguments of the one written.
const SAME_SHAPE: usize = 8;

/// `e`, the error of `expr` against `expected`, with a note if `expr` is a
/// law given one argument, `e` is about that argument, and another law of its
/// family proves `expected` from it, or from the one argument it is itself a
/// law of (`steps`, for `Sql.Steps.withClock steps`). Or, where `e` is about the
/// whole of `expr`, if such a law proves `expected` from `expr`, or another law
/// of the family does from the arguments of `expr`.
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
        || super::made_up::is(cx, expected)
    {
        return e;
    }
    let limits = Limits {
        work: STEPS,
        ..crate::assume::side_limits()
    };
    let elaborator = cx.e;
    let family = match argument {
        Some(_) => Vec::new(),
        None => same_shape(cx, law, expected),
    };
    let mut searched = |search: &mut dyn FnMut(&mut Ctx) -> Result<Option<String>>| {
        let snapshot = crate::undo::Snapshot::take(cx);
        let found = crate::known_arms::uncounted(cx, |cx| {
            only_tested(cx, |cx| {
                let budget = &elaborator.kernel.machine.budget;
                budget.aside(limits, || search(cx))
            })
        });
        snapshot.restore(cx);
        crate::undo::recovered(cx);
        found.ok().flatten()
    };
    // Each within its own steps: one that runs out says nothing of the next.
    let note = match argument {
        Some(argument) => searched(&mut |cx| fitting(cx, law, argument, expected)),
        None => searched(&mut |cx| carrying(cx, expr, expected)).or_else(|| {
            (family.iter().take(SAME_SHAPE))
                .find_map(|key| searched(&mut |cx| instead(cx, key, law, expr, expected)))
        }),
    };
    match note {
        Some(note) => e.with_method_note(note),
        None => e,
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

/// The laws beside `law` that take arguments of the same kinds and prove the
/// same kind of thing, if that is what `expected` is, by name.
fn same_shape(cx: &Ctx, law: &AstName, expected: &Value) -> Vec<String> {
    let Some((id, key)) = theorem_named(cx, law) else {
        return Vec::new();
    };
    let (Some((family, _)), Some(shape)) = (key.rsplit_once('.'), shape(cx.g().def(id).ty()))
    else {
        return Vec::new();
    };
    if shape.0.is_empty() || called(expected) != Some(shape.1) {
        return Vec::new();
    }
    laws_in(cx, family, Some(id), |statement| {
        self::shape(statement).as_ref() == Some(&shape)
    })
}

/// The note of [`with_sibling_law`] if the law `key`, in place of `law`, the
/// head of `expr`, proves `expected` from the same arguments.
#[inline(never)]
fn instead(
    cx: &mut Ctx,
    key: &str,
    law: &AstName,
    expr: &Expr,
    expected: &Value,
) -> Result<Option<String>> {
    let sibling = cx.e.shortest_written(key);
    let mut call = expr.clone();
    rename_head(&mut call, &sibling);
    let fits = undone(cx, |cx| check(cx, &call, expected))?.is_some();
    Ok(fits.then(|| {
        format!(
            "`{sibling}` is the law that fits here: write it in place of `{}`, with the same \
             arguments",
            law.text
        )
    }))
}

/// Puts `name` in place of the name that `call` applies.
fn rename_head(call: &mut Expr, name: &str) {
    let mut head = call;
    loop {
        match head {
            Expr::App(f, _) => head = f,
            Expr::Bracketed(inner, _) => head = inner,
            Expr::Var(law) => {
                law.text = name.to_string();
                return;
            }
            _ => return,
        }
    }
}

/// The theorem that `law` names, and its key, unless a local name hides it.
fn theorem_named(cx: &Ctx, law: &AstName) -> Option<(DefId, String)> {
    if cx.lookup(&law.text).is_some() {
        return None;
    }
    match cx.e.resolve(&law.text) {
        scope::Resolved::Found {
            global: Global::Def(id),
            key,
            rest,
            ..
        } if rest.is_empty() && cx.g().def(id).theorem() => Some((id, key.to_string())),
        _ => None,
    }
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
    let Some((id, key)) = theorem_named(cx, law) else {
        return Ok(None);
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
    laws_in(cx, family, law, |statement| {
        one_argument(statement) == Some(shape)
    })
}

/// The laws other than `law` directly in the namespace `family` whose statement
/// is one that `wanted` says yes to, by name.
fn laws_in(
    cx: &Ctx,
    family: &str,
    law: Option<DefId>,
    wanted: impl Fn(&Term) -> bool,
) -> Vec<String> {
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
                    && wanted(cx.g().def(id).ty())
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

/// For the statement of a law: what each explicit argument's type is a call of,
/// where it is one, and what the law proves a call of.
fn shape(statement: &Term) -> Option<(Vec<Option<DefId>>, DefId)> {
    let mut arguments = Vec::new();
    let mut rest = statement.strip_loc();
    while let Term::Pi(_, icit, dom, cod, _) = rest {
        if *icit == Icit::Explicit {
            arguments.push(called_by(dom));
        }
        rest = cod.strip_loc();
    }
    Some((arguments, called_by(rest)?))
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
