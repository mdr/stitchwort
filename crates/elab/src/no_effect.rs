//! `W-NO-EFFECT` (D1702, SW-889): a statement line that performs nothing.
//!
//! Every line of a block but the last, and the `a` of a sequence `a; b`, is
//! run for its effects and its value is dropped. A line that performs no
//! effects can't do anything, so it's a mistake: `shortNumber` missing its
//! `()`, `char` missing its argument, `x + 1`, or `list.map f` written as if
//! it changed `list` (docs/proposals/direct-style-grammars.md §2.5 (3)).
//!
//! A line performs nothing when:
//! - [`crate::effects::may_perform`] says it doesn't, so it's elaborated as
//!   a plain value, and its type is known and isn't a computation type (a
//!   type still unknown might become one, as a call of a parameter whose
//!   type isn't known yet may);
//! - it's a call in the empty row whose computation is a plain value made
//!   one (an effect-polymorphic call whose callbacks are pure, in a pure
//!   definition);
//! - it's a call that performs only through calls whose result is in a bare
//!   row (`List.map f xs`), and elaborated as plain calls, undone afterwards,
//!   its type isn't a computation: the callbacks are pure, so the row is
//!   empty whatever row the line is in.
//!
//! `let _ := [(if c then f else g) ()]` is one too: a list, a tuple or a
//! constructor takes a computation as it is, and nothing reads this one
//! (docs/proposals/bound-names-perform.md §8; [`warn_unread`], SW-9073).
//!
//! A `()` line, a `handle`, and lines whose type is still unknown never
//! warn. A dropped result of a call that performs (`shortNumber()` read
//! only to skip it) isn't this warning (D1713).

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, force};
use stitchwort_core::{Icit, Term, Value};
use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::{Diagnostic, Span};

use crate::check::{Ctx, Result, builtin_data};

pub(crate) const CODE: &str = "W-NO-EFFECT";

/// Whether a line like `expr` is one this warning looks at: `()` is written
/// on purpose, and a `handle`'s body performs, even when all of it is handled.
pub(crate) fn applies(expr: &Expr) -> bool {
    !matches!(expr, Expr::Unit(_) | Expr::Handle { .. })
}

/// Whether `expr` is a call this warning may judge by its elaborated
/// computation (a plain value made one): a variable, application, field or
/// pipe, not a compound whose parts perform.
pub(crate) fn call_like(expr: &Expr) -> bool {
    match expr {
        Expr::Var(_) | Expr::App(..) | Expr::Field(..) | Expr::Pipe(..) => true,
        Expr::Bracketed(e, _) | Expr::Interpolated(e, _) => call_like(e),
        _ => false,
    }
}

/// Records the warning for the statement line `expr`, a plain value `term`
/// of type `ty`, unless its type is unknown or a computation. A number
/// literal waiting for its type (K4, D2126) is pure whatever that type
/// turns out to be: a numeral is never a computation.
pub(crate) fn check_value(cx: &mut Ctx, expr: &Expr, term: &Term, ty: &Value) -> Result<()> {
    if !applies(expr) {
        return Ok(());
    }
    crate::undo::for_a_hint(cx, |cx| check_dropped(cx, expr, term, ty))?;
    Ok(())
}

/// [`check_value`] of a line it is for.
fn check_dropped(cx: &mut Ctx, expr: &Expr, term: &Term, ty: &Value) -> Result<()> {
    let forced = force(&cx.g(), ty.clone())?;
    if matches!(forced, Value::Neutral(Head::Meta(_), _)) {
        if crate::queue::waiting_literal(cx.e, term) {
            return warn_dropped(cx, expr, &forced);
        }
        return Ok(());
    }
    // A computation kept as a value isn't run by being a line: the line was
    // judged not to perform, so nothing runs what it made.
    if crate::effects::comp_parts(cx, &forced)?.is_some() {
        return warn_with(cx, expr, UNRUN.to_string());
    }
    warn_dropped(cx, expr, &forced)
}

/// Whether `expr`, which may perform only through calls whose result is in
/// a bare row, is pure: elaborated as plain calls, undone afterwards, its
/// type isn't a computation. That type, if so.
pub(crate) fn pure_as_plain_calls(cx: &mut Ctx, expr: &Expr) -> Result<Option<Value>> {
    if !applies(expr) || !call_like(expr) || !without_statements(expr) {
        return Ok(None);
    }
    Ok(crate::undo::for_a_hint(cx, |cx| type_as_plain_calls(cx, expr))?.flatten())
}

/// [`pure_as_plain_calls`] of a line it is for.
fn type_as_plain_calls(cx: &mut Ctx, expr: &Expr) -> Result<Option<Value>> {
    if !crate::effects::performs_only_in_bare_rows(cx, expr, None)? {
        return Ok(None);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let first_new = cx.e.attempt.row_constraints.borrow().len();
    let first_meta = cx.metas().metas.borrow().len();
    let found = crate::check::infer_value(cx, expr).and_then(|(_, ty)| {
        while cx.e.retry_rows_from(first_new)? {}
        let ty = force(&cx.g(), ty)?;
        let ty = match crate::effects::comp_parts(cx, &ty)? {
            None => ty,
            // A row nothing has settled: the callbacks performed nothing, so
            // it's the empty row, if it was made for this line. One made
            // before it (a callback whose type isn't known yet) may still
            // become an effectful one.
            Some((row, value))
                if row.labels.is_empty()
                    && !row.partial
                    && row.tail.iter().chain(row.div.iter()).all(|v| {
                        matches!(force(&cx.g(), v.clone()),
                            Ok(Value::Neutral(Head::Meta(m), _)) if m >= first_meta)
                    }) =>
            {
                force(&cx.g(), value)?
            }
            Some(_) => return Ok(None),
        };
        Ok((!matches!(ty, Value::Neutral(Head::Meta(_), _))).then_some(ty))
    });
    snapshot.restore(cx);
    match found {
        Ok(found) => Ok(found),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(None),
    }
}

/// Whether `expr` is made only of names, literals, calls, operators, lists,
/// tuples, `if`s and lambdas whose bodies are made the same way: no
/// statement lines (`a; b`, `let`), `handle`, `match` or anything else.
/// [`pure_as_plain_calls`] elaborates a line once more, undone; a line
/// with statement lines inside (in a callback) would have those elaborated
/// twice, each trying its own trial, so the work would double with each
/// level of nesting. Such a line isn't tried, and a pure one isn't warned
/// about (`list.map (x => (let y := x; y + 1))`): a missed warning, never a
/// wrong one. The walk is iterative, so a deep expression can't overflow it.
fn without_statements(expr: &Expr) -> bool {
    let mut pending = vec![expr];
    while let Some(e) = pending.pop() {
        match e {
            Expr::Var(_)
            | Expr::Num(..)
            | Expr::Float(..)
            | Expr::Char(..)
            | Expr::Str(..)
            | Expr::Unit(_)
            | Expr::Hole(_) => {}
            Expr::App(a, b)
            | Expr::Binary(_, a, b, _)
            | Expr::Pipe(a, b)
            | Expr::Tuple(a, b, _) => {
                pending.push(a);
                pending.push(b);
            }
            Expr::Ann(a, _, _) => pending.push(a),
            Expr::Bracketed(a, _)
            | Expr::Interpolated(a, _)
            | Expr::Neg(a, _, _)
            | Expr::NamedArg(_, a, _, _)
            | Expr::Lam(_, a, _)
            | Expr::Field(a, _, _) => pending.push(a),
            Expr::List(items, _) => pending.extend(items.iter()),
            Expr::Spread(e, _) => pending.push(e),
            Expr::If {
                cond,
                then,
                otherwise,
                ..
            } => {
                pending.push(cond);
                pending.push(then);
                pending.push(otherwise);
            }
            _ => return false,
        }
    }
    true
}

/// Records the warning for the statement line `expr`, whose value, of type
/// `ty` (forced), is dropped. Once per line.
pub(crate) fn warn(cx: &mut Ctx, expr: &Expr, ty: &Value) -> Result<()> {
    if !applies(expr) {
        return Ok(());
    }
    crate::undo::for_a_hint(cx, |cx| warn_dropped(cx, expr, ty))?;
    Ok(())
}

/// [`warn`] of a line it is for.
fn warn_dropped(cx: &mut Ctx, expr: &Expr, ty: &Value) -> Result<()> {
    if let Some(unrun) = unrun_part(cx, expr)? {
        return record(cx, expr, NOT_RUN.to_string(), Some(unrun));
    }
    let note = match ty {
        Value::Pi(_, Icit::Explicit, dom, _, _) => {
            let unit = builtin_data(cx, Builtin::UnitType).ok();
            let takes_unit = matches!(
                force(&cx.g(), (**dom).clone())?,
                Value::Data(d, ref params) if Some(d) == unit && params.is_empty()
            );
            match (named(expr), takes_unit) {
                (Some(name), true) => format!("call it: `{name}()`"),
                (Some(name), false) => {
                    format!("`{name}` is a function missing its arguments: give them to call it")
                }
                (None, true) => "it's a function: call it with `()`".to_string(),
                (None, false) => {
                    "it's a function missing its arguments: give them to call it".to_string()
                }
            }
        }
        // A step's nested form (`if_line.rs`): its `else ()` is the one
        // the compiler wrote, at no width.
        _ if crate::if_line::is_step(expr) => {
            "an `if` without `else` doesn't end the block: it does its branch and carries on, \
             and this branch performs nothing; remove the line"
                .to_string()
        }
        _ => "remove the line, or bind its value with `let` if it's meant for later".to_string(),
    };
    warn_with(cx, expr, note)
}

/// The computation left as written among the arguments and items of `expr`,
/// which performs nothing: `(if c then f else g) ()` in `ignore [(if c then f
/// else g) ()]`. The first, if there are several.
fn unrun_part(cx: &mut Ctx, expr: &Expr) -> Result<Option<Span>> {
    for part in crate::effects::unjudged_parts(cx, expr)? {
        let snapshot = crate::undo::Snapshot::take(cx);
        let performs = crate::check::infer_unrun(cx, part)
            .and_then(|(_, ty)| crate::effects::performs_something(cx, &ty));
        snapshot.restore(cx);
        match performs {
            Ok(true) => return Ok(Some(part.span())),
            Err(e) if crate::undo::fatal(&e) => return Err(e),
            Ok(false) | Err(_) => {}
        }
    }
    Ok(None)
}

/// Records the warning for `let _ := value`, where `value` is a literal that
/// has a computation in it: nothing reads it, so nothing runs that.
#[inline(never)]
pub(crate) fn warn_unread(cx: &mut Ctx, value: &Expr) -> Result<()> {
    crate::undo::for_a_hint(cx, |cx| match unrun_part(cx, value)? {
        Some(unrun) => record(cx, value, NOT_RUN.to_string(), Some(unrun)),
        None => Ok(()),
    })?;
    Ok(())
}

/// The note where a part of the line is a computation left as written.
const NOT_RUN: &str = "a place that takes a value of any type, such as an item of a list, takes \
                       the computation itself, and nothing runs it here. To run it, write it on \
                       a line of its own";

/// The note for a line whose value is a computation nothing runs.
/// A `let` of the line isn't advised: it would run the call.
const UNRUN: &str = "its value is a computation that is never run: the line only makes it. If it \
                     performs an ability that the enclosing function's type doesn't have, add \
                     that ability there to run it here; if it isn't wanted, remove the line";

/// Records the warning for the statement line `expr` with `note`.
fn warn_with(cx: &Ctx, expr: &Expr, note: String) -> Result<()> {
    record(cx, expr, note, None)
}

/// Records the warning for `expr` with `note`, and `unrun`, a computation in it
/// that is never run. Once per line.
fn record(cx: &Ctx, expr: &Expr, note: String, unrun: Option<Span>) -> Result<()> {
    if !applies(expr) {
        return Ok(());
    }
    let span = expr.span();
    let mut seen = cx.e.attempt.lambda_warnings.borrow_mut();
    if seen
        .iter()
        .any(|w| w.code == CODE && w.labels.first().is_some_and(|l| l.span == span))
    {
        return Ok(());
    }
    let warning = Diagnostic::warning(
        CODE,
        "this line does nothing: it performs no effects, and its value is dropped",
    )
    .with_label(span, "performs nothing");
    let warning = match unrun {
        Some(unrun) => warning.with_label(unrun, "this computation is never run"),
        None => warning,
    };
    seen.push(warning.with_note(note));
    Ok(())
}

/// Whether the statement line `expr`, of type `ty`, is a function missing
/// explicit arguments (a call that stops short, or a function named alone):
/// the line after it may be meant as its argument (SW-950).
pub(crate) fn missing_arguments(cx: &mut Ctx, expr: &Expr, ty: &Value) -> Result<bool> {
    if !applies(expr) || !call_like(expr) {
        return Ok(false);
    }
    let missing = crate::undo::for_a_hint(cx, |cx| {
        Ok(matches!(
            force(&cx.g(), ty.clone())?,
            Value::Pi(_, Icit::Explicit, ..)
        ))
    })?;
    Ok(missing.unwrap_or(false))
}

/// `e`, an error in the statement after the line `first`, which is a
/// function missing its arguments ([`missing_arguments`]): if it's in
/// `rest`'s first line, the likely cause is that line being an argument of
/// `first` written at the same indentation, which makes it a statement of
/// its own. The error then points at `first` first, saying so (SW-950).
pub(crate) fn argument_on_its_own_line(e: Diagnostic, first: &Expr, rest: &Expr) -> Diagnostic {
    if crate::undo::fatal(&e) || e.severity != stitchwort_syntax::Severity::Error {
        return e;
    }
    let next = match rest {
        Expr::Seq(next, _) => next.span(),
        Expr::IfLine { line, .. } => *line,
        _ => rest.span(),
    };
    let Some(at) = e.primary_span() else {
        return e;
    };
    if at.file != next.file || at.start < next.start || at.end > next.end {
        return e;
    }
    let mut e = e;
    let mut labels = vec![stitchwort_syntax::Label {
        span: first.span(),
        message: "this line is a function missing its arguments".into(),
    }];
    labels.append(&mut e.labels);
    e.labels = labels;
    e.with_note(
        "a line at the same indentation as the one before starts a new statement, so the line \
         after the call isn't its argument: to pass it as one, indent it further than the call \
         (or write it on the call's line)",
    )
}

/// How to write `expr` in a hint, if it's a name or a field of one.
fn named(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Var(name) => Some(name.text.clone()),
        Expr::Field(recv, field, _) => named(recv).map(|r| format!("{r}.{}", field.text)),
        Expr::Bracketed(e, _) => named(e),
        _ => None,
    }
}
