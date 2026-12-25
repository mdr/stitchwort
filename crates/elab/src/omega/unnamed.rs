//! What an enclosing unnamed `match` (a `let … else` among them) learned
//! about numbers, for an `arithmetic` that fails without it: where the
//! goal would follow with it, the `match` is asked for its equation, and
//! checks its arms again with a hidden one (`matching::with_hidden_equation`).

use super::*;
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
    let snapshot = crate::undo::Snapshot::take(cx);
    let tried = within_try(cx, limits, |cx| {
        for equation in &equations {
            cx.bind_hidden(TESTED.into(), equation.statement());
        }
        prove(cx, &moved)
    });
    if let Some(Err(e)) = &tried
        && crate::undo::fatal(e)
    {
        return Err(e.clone());
    }
    snapshot.restore(cx);
    let shown = |of: &dyn Fn(&Equation) -> Option<String>| -> Vec<String> {
        match cx.e.only_tested() {
            true => Vec::new(),
            false => equations.iter().filter_map(of).collect(),
        }
    };
    Ok(match tried {
        Some(Ok(_)) => {
            let mut list = cx.e.decl.equation_wanted.borrow_mut();
            for equation in &equations {
                if !list.contains(&equation.span) {
                    list.push(equation.span);
                }
            }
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
