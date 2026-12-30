//! `E-NOT-EMPTY`: an absurd pattern, `()`, for an argument whose type the
//! checker doesn't show to have no values. That is no reason to say that it has
//! some: `n = Succ n` has none, and no rule for `()` finds that out. So the
//! error says so only where a value is sure to exist.

use std::rc::Rc;

use stitchwort_core::value::{conv, force};
use stitchwort_core::{Ev, Icit, ProofMark, Term, Value};
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{Ctx, Result, builtin_data};
use crate::registry::Builtin;
use crate::{literal_facts, undo};

/// How deep in one another [`sure_value`] looks at types. It starts at one, as
/// a constructor that needs little may come after one that needs much.
const DEPTH: usize = 5;

/// Whether `ty`, with `level` variables in scope, surely has a value.
pub(crate) fn sure_value(g: &Ev, level: usize, ty: &Value) -> Result<bool> {
    for depth in 1..=DEPTH {
        if crate::cases_says::has_value(g, level, ty, depth, None)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The error at `span` for a type shown as `shown`, with a value for `sure`.
pub(crate) fn refusal(span: Span, shown: &str, sure: bool) -> Diagnostic {
    let why = match sure {
        true => format!("`{shown}` has values"),
        false => format!("can't tell that `{shown}` has no values"),
    };
    crate::error(
        "E-NOT-EMPTY",
        span,
        format!("{why}, so this argument can't be `()`"),
    )
}

/// The error for the variable at `level`, matched by `()` where `goal` is wanted.
#[cold]
#[inline(never)]
pub(crate) fn refused(cx: &mut Ctx, level: usize, span: Span, goal: &Value) -> Result<Diagnostic> {
    let ty = force(&cx.g(), cx.types[level].clone())?;
    // As written, as a number of an index may compute to a call of a function
    // that no program names.
    let shown = cx.show_as_written(&ty);
    let sure = undo::for_a_hint(cx, |cx| has_values(cx, level, &ty))?.unwrap_or(false);
    let e = refusal(span, &shown, sure);
    if sure || !crate::cases::is_proposition(cx, &ty)? {
        return Ok(e);
    }
    let proved = undo::for_a_hint(cx, |cx| arithmetic_proves(cx, level, span, goal))?;
    if proved == Some(true) {
        return Ok(e.with_note(
            "`arithmetic` proves this case: name the argument and give the proof, as in \
             `| h => arithmetic`",
        ));
    }
    if undo::for_a_hint(cx, |cx| literal_facts::too_large(cx, level))? == Some(true) {
        let proved = undo::for_a_hint(cx, |cx| auto_proves_different(cx, &ty))?;
        return Ok(e.with_note(too_large_note(proved == Some(true))));
    }
    let Value::Eq(_, left, right) = &ty else {
        return Ok(e);
    };
    let longer = undo::for_a_hint(cx, |cx| {
        Ok(adds_items(cx, left, right)? || adds_items(cx, right, left)?)
    })?;
    Ok(e.with_note(match longer {
        Some(true) => {
            "one side is the other with items added, so `arithmetic` proves this case from the \
             lengths: name the argument and give the proof, as in \
             `| h => arithmetic [Std.Eq.cong .length h]`"
        }
        _ => {
            "`()` matches an equation only where computing shows that its sides are made by \
             different constructors, or are different literals"
        }
    }))
}

/// The note for an equation of two different literals that are too large for
/// `()` ([`literal_facts::too_large`]), with the way round it where that was
/// `tried`.
fn too_large_note(tried: bool) -> String {
    let why = format!(
        "the two sides are different literals, but both have over {} parts (numbers, characters \
         and constructors), more than `()` takes apart",
        literal_facts::REFUTED_LITERAL
    );
    match tried {
        true => format!(
            "{why}. `auto` proves that they differ: name the argument and use that, as in \
             `| h => match (Std.auto: … ≠ …) h with | ()`, with the two sides in place of `… ≠ …`"
        ),
        false => why,
    }
}

/// Whether `auto` proves that the sides of `equation` differ.
fn auto_proves_different(cx: &mut Ctx, equation: &Value) -> Result<bool> {
    undo::only_to_say(cx, |cx| {
        let void = Term::data(builtin_data(cx, Builtin::Void)?, Vec::new());
        let different = Term::Pi(
            "h".into(),
            Icit::Explicit,
            Rc::new(cx.quote_folded(equation)?),
            Rc::new(void),
            ProofMark::Unknown,
        );
        let goal = cx.eval(&different)?;
        match crate::auto::prove(cx, &goal, 0) {
            Ok(_) => Ok(true),
            Err(e) if undo::fatal(&e) => Err(e),
            Err(_) => Ok(false),
        }
    })
}

/// Whether the variable at `level`, of type `ty`, surely may have a value.
fn has_values(cx: &mut Ctx, level: usize, ty: &Value) -> Result<bool> {
    let g = cx.g();
    match ty {
        Value::Data(d, _) if !g.data(*d).indices().is_empty() => {
            crate::families::has_value(cx, level)
        }
        _ => sure_value(&g, cx.level(), ty),
    }
}

/// Whether `arithmetic` proves `goal` once the variable at `level` has a name.
fn arithmetic_proves(cx: &mut Ctx, level: usize, span: Span, goal: &Value) -> Result<bool> {
    undo::only_to_say(cx, |cx| {
        let names = cx.names.to_vec();
        cx.alias("h", level);
        let proof = crate::omega::prove_case(cx, goal, span);
        cx.set_shown_names(names);
        Ok(proof?.is_some())
    })
}

/// Whether the list `longer` is `list` with items put before it.
fn adds_items(cx: &Ctx, list: &Value, longer: &Value) -> Result<bool> {
    let g = cx.g();
    let lists = g.env.registry().data(Builtin::List);
    let mut rest = force(&g, longer.clone())?;
    loop {
        g.machine.budget.step()?;
        let Value::Ctor(d, _, fields) = &rest else {
            return Ok(false);
        };
        let Some(tail) = fields.last().filter(|_| Some(*d) == lists) else {
            return Ok(false);
        };
        let tail = force(&g, tail.clone())?;
        if conv(&g, cx.level(), &tail, list)? {
            return Ok(true);
        }
        rest = tail;
    }
}
