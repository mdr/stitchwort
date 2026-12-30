//! An `if` line: `if c then e` with no `else`, a line of a block followed by
//! the block's other lines, `rest` (docs/proposals/early-exit.md §5).
//!
//! It has two readings, chosen here by the branch's type:
//! - a **check**, `if c then e else rest`, when `e` can't return: it fits
//!   `Empty` with the block's abilities (§5.2), or the block is a proof
//!   (§5.5). The lines below know what an `else` knows;
//! - a **step**, `(if c then e else ()); rest`, otherwise: `e` is a `()`,
//!   and the lines below run whether `c` held or not.
//!
//! Each reading is elaborated as the nested form it names, built from the
//! line's parts, so its term is that form's term, hash included: the
//! callers hand [`nested`]'s expression to the path they would have taken
//! for it. The trial against `Empty` is undone whole, and elaborated with
//! nothing noted for navigation.

use stitchwort_core::registry::Builtin;
use stitchwort_core::{Sort, Term, Value};
use stitchwort_syntax::ast::{Expr, Name as AstName};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::both_branches;
use crate::check::{Ctx, Result, builtin_data, check, check_type};
use crate::effects::{Row, comp_check};

/// What an `if` line was read as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reading {
    /// `(if c then e else ()); rest`.
    Step,
    /// `if c then e else rest`; with `absurd`, `e` fits `Empty` but not a
    /// type it knows nothing about, so it is `Empty.absurd e`, checked at
    /// `Empty`: the block's type can't steer it into returning.
    Check { absurd: bool },
}

/// The parts of an `if` line.
struct Parts<'a> {
    binder: Option<&'a AstName>,
    cond: &'a Expr,
    then: &'a Expr,
    rest: &'a Expr,
    span: Span,
    line: Span,
}

fn parts(expr: &Expr) -> Parts<'_> {
    let Expr::IfLine {
        binder,
        cond,
        then,
        rest,
        span,
        line,
    } = expr
    else {
        unreachable!("called on an `if` line")
    };
    Parts {
        binder: binder.as_ref(),
        cond,
        then,
        rest,
        span: *span,
        line: *line,
    }
}

/// Elaborates the `if` line `expr`, in a block with abilities `row` (the
/// empty row in a pure context) whose value is a `expected`: `elaborate_nested`
/// is given the nested form of its reading, to elaborate as it would that
/// form written out. Below a step, an error that a fact or the binder is
/// missing gets a note saying why.
pub(crate) fn elaborate<T>(
    cx: &mut Ctx,
    expr: &Expr,
    row: &Row,
    expected: &Value,
    mut elaborate_nested: impl FnMut(&mut Ctx, &Expr) -> Result<T>,
) -> Result<T> {
    let before = both_branches::before_line(cx, Some(expected));
    let reading = match reading(cx, expr, row, expected) {
        Ok(reading) => reading,
        Err(e) => {
            let nested = &mut |cx: &mut Ctx, e: &Expr| elaborate_nested(cx, e).map(drop);
            return Err(behind_unread(cx, e, before, expr, row, expected, nested));
        }
    };
    drop(before);
    if reading == Reading::Step {
        let p = parts(expr);
        (cx.e.decl.step_lines.borrow_mut()).push((p.line, p.rest.span()));
    }
    let nested = nested(expr, reading);
    let result = elaborate_nested(cx, &nested);
    match reading {
        Reading::Step => result.map_err(|e| below_step(e, &parts(expr))),
        Reading::Check { .. } => result,
    }
}

/// `e`, the error of an `if` line that has no reading, with the errors beside
/// it of what wasn't checked for that, in the last look
/// ([`crate::both_branches`]): behind a wrong condition, the branch and the
/// lines below, read on a test nothing is known of; behind a wrong branch, the
/// lines below.
#[cold]
#[inline(never)]
fn behind_unread(
    cx: &mut Ctx,
    e: Diagnostic,
    before: Option<both_branches::Before>,
    expr: &Expr,
    row: &Row,
    expected: &Value,
    nested: &mut dyn FnMut(&mut Ctx, &Expr) -> Result<()>,
) -> Diagnostic {
    let p = parts(expr);
    // Its proof is of a proposition that isn't known, or isn't there below.
    let proof_used =
        |e: &Expr| (p.binder).is_some_and(|h| crate::lint::mentions_variable(e, &h.text));
    let unit = Term::Var(0);
    if !(e.primary_span()).is_some_and(|at| crate::lift::within(p.cond.span(), at)) {
        if proof_used(p.rest) {
            return e;
        }
        let line = both_branches::Line::of_effect(p.then, p.rest, row.performs_known());
        let check = &mut |cx: &mut Ctx| nested(cx, p.rest).map(|()| unit.clone());
        return both_branches::behind_line(cx, e, before, &line, Some(expected), check);
    }
    let left_out = |e: &Expr| match proof_used(e) {
        true => Expr::Hole(e.span()),
        false => e.clone(),
    };
    let unchecked = [p.then, p.rest].into_iter().filter(|e| !proof_used(e));
    let unchecked = unchecked.map(Expr::span).collect();
    let check = &mut |cx: &mut Ctx, test: &Expr| {
        let line = Expr::IfLine {
            binder: None,
            cond: Box::new(test.clone()),
            then: Box::new(left_out(p.then)),
            rest: Box::new(left_out(p.rest)),
            span: p.span,
            line: p.line,
        };
        elaborate(cx, &line, row, expected, |cx, e| nested(cx, e)).map(|()| unit.clone())
    };
    both_branches::behind_test(cx, e, before, p.cond.span(), unchecked, expected, check)
}

/// `e`, an error from the lines below a step: with a note where what it
/// misses is what a check would have given them (§5.6).
fn below_step(e: Diagnostic, p: &Parts) -> Diagnostic {
    if crate::undo::fatal(&e) || already_noted(&e) {
        return e;
    }
    let below = e
        .primary_span()
        .is_some_and(|at| at.file == p.rest.span().file && at.start >= p.rest.span().start);
    if !below {
        return e;
    }
    let binder = p.binder.map(|b| b.text.as_str());
    let missing_binder =
        binder.is_some_and(|h| e.kind == Kind::UnknownName && e.unknown_name_data() == Some(h));
    let missing_fact = matches!(
        e.code,
        "E-DECREASING" | "E-AUTO" | "E-AUTO-NONE" | "E-AUTO-STUCK" | "E-AUTO-FALSE"
    );
    if !missing_binder && !missing_fact {
        return e;
    }
    match binder {
        Some(h) if missing_binder => step_note(
            e,
            p.line,
            &format!(
                "`{h}` is in scope only in its branch; below a check (a branch that can't \
                 return) `{h}` would name the condition being false"
            ),
        ),
        _ => step_note(e, p.line, FACT_MISSING),
    }
}

const FACT_MISSING: &str =
    "the lines below don't know its condition is false; they would if the branch couldn't return";

const STEP_LABEL: &str = "this `if` does its branch and carries on";

/// Whether `e` already has a step's note: the innermost step adds it, and
/// the steps it is below leave it.
fn already_noted(e: &Diagnostic) -> bool {
    e.labels.iter().any(|l| l.message == STEP_LABEL)
}

/// `e` with a label on the step `line` above it and a note saying `what`.
fn step_note(e: Diagnostic, line: Span, what: &str) -> Diagnostic {
    e.with_label(line, STEP_LABEL).with_note(format!(
        "an `if` without `else` whose branch can return (as `Fail.fail` can't) does its branch \
         and then carries on with the lines below whether or not the condition held, so {what}"
    ))
}

/// `d`, an error at `at` found once the lines were elaborated (a recursive
/// call's `E-DECREASING`): if `at` is below an `if` line read as a step,
/// with the note that the line gave it no fact (§5.6).
pub(crate) fn note_below_step(cx: &Ctx, at: Span, d: Diagnostic) -> Diagnostic {
    if already_noted(&d) {
        return d;
    }
    let steps = cx.e.decl.step_lines.borrow();
    let above = steps
        .iter()
        .rev()
        .find(|(_, rest)| rest.file == at.file && rest.start <= at.start && at.end <= rest.end);
    match above {
        Some((line, _)) => step_note(d, *line, FACT_MISSING),
        None => d,
    }
}

/// The `if` line `expr`'s reading (§5.2, §5.5).
pub(crate) fn reading(cx: &mut Ctx, expr: &Expr, row: &Row, expected: &Value) -> Result<Reading> {
    let p = parts(expr);
    // In a proof there is nothing to carry on from: always the split, even
    // with its branch still a `?`.
    if crate::check::proof_expected(cx, expected)? {
        return Ok(Reading::Check { absurd: false });
    }
    // An unfinished branch is a step, so the goal display still shows the
    // lines below.
    if matches!(p.then, Expr::Goal(_)) {
        return Ok(Reading::Step);
    }
    // A branch that fits a type nothing is known about fits any type
    // without returning (`Fail.fail`): checked at the block's type, as the
    // nested form is. One that fits only `Empty` (`Fail.stop`, or a result
    // an instance picks by its type) is checked at `Empty`, so the block's
    // type can't make it a program that returns.
    let any_type = fits_any_type(cx, &p, row)?;
    // What the trial at `Empty` may decide about earlier unknowns: what the
    // condition decides, and what the branch decides whatever its type (the
    // abilities it performs). Not a type made `Empty`, as `x` would be in
    // `x => (if c then x; …)`.
    let mut allowed = condition_solves(cx, &p, row)?;
    allowed.extend(any_type.iter().flatten().copied());
    let empty = empty_type(cx, p.line)?;
    if fits(cx, &p, row, &empty, Some(&allowed))? {
        return Ok(Reading::Check {
            absurd: any_type.is_none(),
        });
    }
    let unit = Value::Data(builtin_data(cx, Builtin::UnitType)?, Vec::new().into());
    if !fits(cx, &p, row, &unit, None)? {
        return Err(value_exit(cx, &p, row, &unit));
    }
    Ok(Reading::Step)
}

/// The error for an `if` line whose branch neither can't return nor is a
/// `()`: the branch checked against `()` for its mismatch, with a note on
/// what the line means and how to end the block with the value (§5.6).
fn value_exit(cx: &mut Ctx, p: &Parts, row: &Row, unit: &Value) -> Diagnostic {
    let trial = if_with(p, Expr::Unit(Span::point(p.line.file, p.line.end)));
    let checked = if row.is_empty() {
        check(cx, &trial, unit).map(drop)
    } else {
        comp_check(cx, &trial, row, unit).map(drop)
    };
    let e = match checked {
        Err(e) => e,
        // Not expected: the trial said it doesn't fit.
        Ok(()) => cx.error(
            "E-TYPE-MISMATCH",
            "the branch of an `if` without `else` isn't a `()`",
            "here",
        ),
    };
    // An error inside the branch (or the condition) is its own; only the
    // branch's type not being `()` is this line's.
    let about_unit = e.labels.iter().any(|l| l.message.contains("expected `()`"));
    if crate::undo::fatal(&e) || !about_unit {
        return e;
    }
    let performs = crate::effects::may_perform(cx, p.then).unwrap_or(false);
    let second = if performs {
        "to run it only for what it does, drop its value: `let _ := …` and then `()`"
    } else {
        "to end the block with this value, give the `if` an `else` and put the lines below \
         under it"
    };
    e.with_note(format!(
        "an `if` without `else` does its branch and carries on with the lines below, so the \
         branch is a `()` (unless it can't return, as `Fail.fail` can't); {second}"
    ))
}

/// The `if` line's `if` with `otherwise` as its `else`, spanning the line.
fn if_with(p: &Parts, otherwise: Expr) -> Expr {
    Expr::If {
        binder: p.binder.cloned(),
        cond: Box::new(p.cond.clone()),
        then: Box::new(p.then.clone()),
        otherwise: Box::new(otherwise),
        span: p.line,
    }
}

/// The type `Empty`.
fn empty_type(cx: &mut Ctx, at: Span) -> Result<Value> {
    let name = library_name("Std.Empty", at);
    let (term, _) = crate::Elaborator::unnoted_in(cx, |cx| check_type(cx, &name))?;
    cx.eval(&term)
}

/// A library name the compiler writes: an empty span at `at`'s start.
fn library_name(path: &str, at: Span) -> Expr {
    Expr::Var(AstName {
        text: path.into(),
        span: Span::point(at.file, at.start),
    })
}

/// Whether the branch checks against `ty` in `row`, as the `then` branch of
/// the `if` (whose condition is part of the trial), its `else` left open.
/// Everything the trial did is undone. With `allowed`, a trial that solved an
/// unknown made before it doesn't count unless `allowed` has it, being what
/// the condition alone solves (§5.2): checking `x` against `Empty` would
/// make an `x` of unknown type an `Empty`.
fn fits(cx: &mut Ctx, p: &Parts, row: &Row, ty: &Value, allowed: Option<&[usize]>) -> Result<bool> {
    let hole = Expr::Hole(Span::point(p.line.file, p.line.end));
    let solved = trial(cx, &if_with(p, hole), row, ty, false)?;
    Ok(match (solved, allowed) {
        (None, _) => false,
        (Some(_), None) => true,
        (Some(solved), Some(allowed)) => solved.iter().all(|m| allowed.contains(m)),
    })
}

/// The unknowns made before the line that its condition solves: checked as
/// the `if`'s, both branches left open. The condition is elaborated the
/// same way in either reading, so what it solves isn't the branch's doing.
fn condition_solves(cx: &mut Ctx, p: &Parts, row: &Row) -> Result<Vec<usize>> {
    let hole = || Expr::Hole(Span::point(p.line.file, p.line.end));
    let open = Expr::If {
        binder: p.binder.cloned(),
        cond: Box::new(p.cond.clone()),
        then: Box::new(hole()),
        otherwise: Box::new(hole()),
        span: p.line,
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let ty = cx.fresh_meta();
    let ty = cx.eval(&ty);
    let solved = match ty {
        Ok(ty) => trial(cx, &open, row, &ty, false),
        Err(e) => Err(e),
    };
    snapshot.restore(cx);
    Ok(solved?.unwrap_or_default())
}

/// Whether the branch fits a type nothing is known about, a variable of
/// type `Type` bound for the trial, with no values and no instances: the
/// unknowns made before the line that the trial solved, if it fits. None
/// of them can be solved to that type, which is out of their scope.
fn fits_any_type(cx: &mut Ctx, p: &Parts, row: &Row) -> Result<Option<Vec<usize>>> {
    let mark = cx.mark();
    let opaque = cx.fresh_var(&Value::Sort(Sort::Type(0)));
    cx.bind_hidden("%result".into(), Value::Sort(Sort::Type(0)));
    let hole = Expr::Hole(Span::point(p.line.file, p.line.end));
    let solved = trial(cx, &if_with(p, hole), row, &opaque, true);
    cx.reset(mark);
    solved
}

/// Checks `trial` against `ty` in `row`, then undoes everything: the
/// unknowns made before it that it solved, if it checked. With `settled`,
/// it checked only if no instance it asked for is left waiting: one
/// waiting on the type the branch is checked at would be chosen by it.
fn trial(
    cx: &mut Ctx,
    trial: &Expr,
    row: &Row,
    ty: &Value,
    settled: bool,
) -> Result<Option<Vec<usize>>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let before = snapshot.metas();
    let checked = crate::Elaborator::unnoted_in(cx, |cx| {
        if row.is_empty() {
            check(cx, trial, ty).map(drop)
        } else {
            comp_check(cx, trial, row, ty).map(drop)
        }
    });
    let waiting = || {
        let store = cx.metas();
        let made = store.metas.borrow().len();
        (before..made).any(|m| store.meta_instance(m).is_some() && store.meta_solution(m).is_none())
    };
    let solved = match checked {
        Ok(()) if settled && waiting() => None,
        Ok(()) => Some(
            snapshot
                .solved_since(cx)
                .into_iter()
                .filter(|m| *m < before)
                .collect(),
        ),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => None,
    };
    snapshot.restore(cx);
    Ok(solved)
}

/// The nested form of `expr`'s `reading`, written at the line's spans.
pub(crate) fn nested(expr: &Expr, reading: Reading) -> Expr {
    let p = parts(expr);
    let then = match reading {
        Reading::Check { absurd: true } => Expr::App(
            Box::new(library_name("Std.Empty.absurd", p.then.span())),
            Box::new(p.then.clone()),
        ),
        _ => p.then.clone(),
    };
    match reading {
        Reading::Check { .. } => Expr::If {
            binder: p.binder.cloned(),
            cond: Box::new(p.cond.clone()),
            then: Box::new(then),
            otherwise: Box::new(p.rest.clone()),
            span: p.span,
        },
        Reading::Step => Expr::Seq(
            Box::new(Expr::If {
                binder: p.binder.cloned(),
                cond: Box::new(p.cond.clone()),
                then: Box::new(then),
                otherwise: Box::new(Expr::Unit(Span::point(p.line.file, p.line.end))),
                span: p.line,
            }),
            Box::new(p.rest.clone()),
        ),
    }
}

/// Whether `expr` is the `if` of a step's nested form: its `else ()` is
/// the compiler's, written at no width, as no `()` in a source can be.
pub(crate) fn is_step(expr: &Expr) -> bool {
    matches!(expr, Expr::If { otherwise, .. }
        if matches!(&**otherwise, Expr::Unit(at) if at.start == at.end))
}
