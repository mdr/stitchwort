//! What an enclosing unnamed `match` (a `let … else` among them) learned,
//! for an `arithmetic`, an `[auto]` argument or a `byFacts` that fails
//! without it: where the
//! goal would follow with it, the `match` is asked for its equation, and
//! checks its arms again with a hidden one (`matching::with_hidden_equation`).

use super::*;
use crate::check::ArmScrutinee;
use crate::matching::TESTED;

/// How trying with the equations went ([`with_unnamed_equations`]).
pub(super) enum Tried {
    /// No enclosing unnamed `match` is on a number or a test of numbers.
    Nothing,
    /// The goal follows with them, and they are noted as wanted.
    Proved,
    /// It doesn't follow with these, as shown, either.
    Failed(Vec<String>),
    /// Trying took too much work: these scrutinees, as shown.
    GaveUp(Vec<String>),
}

/// An unnamed enclosing scrutinee and what it is in this arm.
struct Equation {
    span: Span,
    ty: Value,
    scrutinee: Value,
    is: Value,
}

impl Equation {
    fn statement(&self) -> Value {
        Value::Eq(
            Rc::new(self.ty.clone()).into(),
            Rc::new(self.scrutinee.clone()).into(),
            Rc::new(self.is.clone()).into(),
        )
    }
}

/// Whether `prove`, which failed, succeeds with the equations of the
/// enclosing unnamed `match`es on numbers and tests of numbers as facts,
/// within `limits`. If so they are noted as wanted
/// ([`crate::state::Decl::equation_wanted`]). Asked of the search itself and
/// not of what the goal mentions: the equation may be about other values,
/// which only another fact joins to the goal, and arms checked again for
/// nothing would cost much more than this. `prove` is given `extra` moved
/// into the longer context, and all that it does is undone.
pub(super) fn with_unnamed_equations(
    cx: &mut Ctx,
    lib: &Lib,
    limits: Limits,
    extra: &[Extra],
    prove: impl FnOnce(&mut Ctx, &[Extra]) -> Result<Term>,
) -> Result<Tried> {
    let equations = unnamed_equations(cx, lib)?;
    let wanted = |cx: &Ctx, e: &Equation| cx.e.decl.equation_wanted.borrow().contains(&e.span);
    if equations.is_empty() {
        return Ok(Tried::Nothing);
    }
    if equations.iter().all(|e| wanted(cx, e)) {
        return Ok(Tried::Proved);
    }
    let mut moved = Vec::with_capacity(extra.len());
    for e in extra {
        moved.push(Extra {
            term: e.term.shift(&cx.g(), equations.len(), 0)?,
            ty: e.ty.clone(),
            name: e.name.clone(),
            written: e.written.clone(),
        });
    }
    let tried = undone_with(cx, limits, |cx| {
        for equation in &equations {
            cx.bind_hidden(TESTED.into(), equation.statement());
        }
        prove(cx, &moved)
    })?;
    let shown = |of: &dyn Fn(&Equation) -> Option<String>| -> Vec<String> {
        match cx.e.only_tested() {
            true => Vec::new(),
            false => equations.iter().filter_map(of).collect(),
        }
    };
    Ok(match tried {
        Some(Ok(_)) => {
            note_wanted(cx, equations.iter().map(|e| e.span));
            Tried::Proved
        }
        // In a catch-all arm the equation names a value the reader's code
        // doesn't: it says nothing to them.
        Some(Err(_)) => Tried::Failed(shown(&|e| {
            (!matches!(e.is, Value::Neutral(..)))
                .then(|| format!("`{}` being `{}`", cx.show(&e.scrutinee), cx.show(&e.is)))
        })),
        None => Tried::GaveUp(shown(&|e| Some(cx.show(&e.scrutinee)))),
    })
}

/// `f` within `limits`, with all that it does undone: `None` if that isn't
/// enough, and only a fatal error as this function's own.
fn undone_with<T>(
    cx: &mut Ctx,
    limits: Limits,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<Option<Result<T>>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let tried = within_try(cx, limits, f);
    if let Some(Err(e)) = &tried
        && crate::undo::fatal(e)
    {
        return Err(e.clone());
    }
    snapshot.restore(cx);
    Ok(tried)
}

/// Notes that the `match`es on the scrutinees at `spans` are asked for their
/// equations.
fn note_wanted(cx: &Ctx, spans: impl Iterator<Item = Span>) {
    let mut list = cx.e.decl.equation_wanted.borrow_mut();
    for span in spans {
        if !list.contains(&span) {
            list.push(span);
        }
    }
}

/// Whether `prove` finds a proof with the equations of `unnamed`, scrutinees
/// of unnamed `match`es around `cx`, bound as hidden facts, within `limits`.
/// Of values of any type but a proposition's, since `auto` and `byFacts`
/// match a fact as it stands. All that it does is undone.
pub(crate) fn proves_with_equations(
    cx: &mut Ctx,
    unnamed: &[ArmScrutinee],
    limits: Limits,
    prove: impl FnOnce(&mut Ctx) -> Result<bool>,
) -> Result<bool> {
    let proved = undone_with(cx, limits, |cx| {
        let mut equations = Vec::with_capacity(unnamed.len());
        for (base, term, span, var, _) in unnamed {
            let ty = cx.types[*var].clone();
            if crate::cases::is_proposition(cx, &ty)? {
                continue;
            }
            let Some(is) = cx.env.get(*var).cloned() else {
                continue;
            };
            let scrutinee = cx.eval(&term.shift(&cx.g(), cx.level() - base, 0)?)?;
            equations.push(Equation {
                span: *span,
                ty,
                scrutinee,
                is,
            });
        }
        if equations.is_empty() {
            return Ok(false);
        }
        for equation in &equations {
            cx.bind_hidden(TESTED.into(), equation.statement());
        }
        prove(cx)
    })?;
    Ok(matches!(proved, Some(Ok(true))))
}

/// [`proves_with_equations`] of every unnamed `match` around `cx`, which are
/// then asked for their equations.
pub(crate) fn wants_equations(
    cx: &mut Ctx,
    limits: Limits,
    prove: impl FnOnce(&mut Ctx) -> Result<bool>,
) -> Result<bool> {
    let unnamed = cx.unnamed_scrutinees();
    let proved = proves_with_equations(cx, &unnamed, limits, prove)?;
    if proved {
        note_wanted(cx, unnamed.iter().map(|u| u.2));
    }
    Ok(proved)
}

/// The equations of the enclosing `match`es that name none, for those on a `Nat`, an `Int`, a `new` type over one, or a `Bool` that
/// tests them.
fn unnamed_equations(cx: &Ctx, lib: &Lib) -> Result<Vec<Equation>> {
    let g = cx.g();
    let level = cx.level();
    let mut equations = Vec::new();
    for (base, term, span, var, equation) in cx.scrutinees.iter().chain(&cx.unread_scrutinees) {
        if equation.is_some() {
            continue;
        }
        let ty = force(&g, cx.types[*var].clone())?;
        let bool = is_data(cx, &ty, lib.bool)?;
        let number = is_data(cx, &ty, lib.nat)?
            || is_data(cx, &ty, lib.int)?
            || new_type_base(cx, lib, &ty)?.is_some();
        if !bool && !number {
            continue;
        }
        let scrutinee = cx.eval(&term.shift(&g, level - base, 0)?)?;
        if bool && bool_form(cx, lib, &scrutinee)?.is_none() {
            continue;
        }
        let Some(is) = cx.env.get(*var) else {
            continue;
        };
        equations.push(Equation {
            span: *span,
            ty,
            scrutinee,
            is: is.clone(),
        });
    }
    Ok(equations)
}

/// `error`, of an `arithmetic` that failed, with what came of trying it with
/// the enclosing `match`es' equations.
pub(super) fn unnamed_note(cx: &Ctx, error: Diagnostic, tried: Tried) -> Diagnostic {
    if cx.e.only_tested() {
        return error;
    }
    match tried {
        // Where the arms fail elsewhere with the equation, the `match` says
        // to name it.
        Tried::Nothing | Tried::Proved => error,
        Tried::Failed(shown) if shown.is_empty() => error,
        Tried::Failed(shown) => error.with_note(format!(
            "it doesn't follow with {} either, which the enclosing `match` or `let … else` says \
             here",
            shown.join(" and ")
        )),
        Tried::GaveUp(shown) => match shown.last() {
            None => error,
            Some(shown) => error.with_note(format!(
                "`arithmetic` also tried what the enclosing `match` on `{shown}` says here, and \
                 gave up: that took too much work; name it, with `match h: {shown} with`, and use \
                 `h` in a smaller step"
            )),
        },
    }
}
