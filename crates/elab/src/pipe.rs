//! Pipe forward (docs/syntax.md): `x |> f a b` is `f x a b`, the value going
//! first, as with dot notation (D304): `x.f a`, `x |> .f a`, `x |> T.f a`
//! and `T.f x a` all put `x` in the same place.
//!
//! `x` is elaborated first, so its type can tell the call what the other
//! arguments are: in `people |> List.map (p => p.name)`, `p` is a `Person`.
//! Since `x` is the first explicit argument, that's ordinary application
//! order.
//!
//! Only a pure pipe comes here; `effects.rs` runs `x` first when something
//! performs operations, and comes back here if the call itself doesn't.

use std::rc::Rc;
use stitchwort_core::ProofMark;

use stitchwort_core::value::{Closure, Head};
use stitchwort_core::{Icit, Name, Term, Value};
use stitchwort_syntax::ast::{Expr, MatchKind, Scrutinee};
use stitchwort_syntax::{Diagnostic, Kind};

use crate::check::{
    Arg, Ctx, Piped, Result, apply_args, check, infer, infer_app, infer_head, insert, known_head,
};
use crate::lint::strip_brackets;

/// `value |> f` as the call it stands for, `f value …`: `value` goes before
/// the arguments written after `f`'s head. For a lambda (or anything else
/// that isn't a call), `f value`.
pub(crate) fn as_call(value: Expr, f: &Expr) -> Expr {
    if matches!(f, Expr::Lam(..) | Expr::TypedLam(..)) {
        return Expr::App(Box::new(f.clone()), Box::new(value));
    }
    let mut args: Vec<&Expr> = Vec::new();
    let mut head = f;
    while let Expr::App(g, a) = head {
        args.push(a);
        head = g;
    }
    let mut call = Expr::App(Box::new(head.clone()), Box::new(value));
    for arg in args.into_iter().rev() {
        call = Expr::App(Box::new(call), Box::new(arg.clone()));
    }
    call
}

/// What there was when a pipe began, before its value was elaborated: how
/// many unknowns, solutions, queued checks and row comparisons put aside.
#[derive(Clone, Copy)]
pub(crate) struct Began {
    metas: usize,
    trail: usize,
    queued: usize,
    rows: usize,
}

impl Began {
    pub(crate) fn now(cx: &Ctx) -> Began {
        Began {
            metas: cx.metas().metas.borrow().len(),
            trail: cx.metas().meta_trail.borrow().len(),
            queued: crate::queue::queued(cx),
            rows: cx.e.attempt.row_constraints.borrow().len(),
        }
    }
}

/// Whether `body`, of a pipe that `began` there with a value of type `ty`
/// named `name`, is a `match` on that value and nothing but its arms can say
/// what an unknown in `ty` is. A `match` that waited for that unknown would
/// wait for ever, so reading the arms first changes nothing that checks.
///
/// The unknown is one the value made, and nothing else can come to know it:
/// - no unknown from before the pipe has a solution that mentions it (a row
///   from outside that `State.get ()` performs in);
/// - nothing the value put aside still waits, a check or a row comparison,
///   except number literals, each for its own type (the `1` of `(1, read
///   text)`), which isn't the unknown;
/// - it isn't a row's or a divergence's, which is set where nothing says it;
/// - no obligation that could solve it mentions it. One for an interface at
///   the unknown itself (`Json ?a`, for `Json.decodeText text`) can't: it
///   waits until the type is known.
#[inline(never)]
pub(crate) fn only_arms_say(
    cx: &Ctx,
    began: &Began,
    name: &str,
    body: &Expr,
    ty: &Value,
) -> Result<bool> {
    match only_arms_say_in(cx, began, name, body, ty) {
        // Something too large to look for the unknown in: not known to be so.
        Err(e) if crate::undo::recoverable(cx, &e) => {
            crate::undo::recovered(cx);
            Ok(false)
        }
        result => result,
    }
}

fn only_arms_say_in(cx: &Ctx, began: &Began, name: &str, body: &Expr, ty: &Value) -> Result<bool> {
    let Expr::Match {
        scrutinees,
        kind:
            MatchKind::Match | MatchKind::Clause | MatchKind::ClauseSome | MatchKind::ClauseMatches,
        ..
    } = strip_brackets(body)
    else {
        return Ok(false);
    };
    let [
        Scrutinee {
            name: None,
            expr: Expr::Var(matched),
        },
    ] = scrutinees.as_slice()
    else {
        return Ok(false);
    };
    if matched.text != name {
        return Ok(false);
    }
    let g = cx.g();
    let unknowns = |depth: usize, v: &Value| -> Result<Vec<usize>> {
        let term = crate::check::quote_folded(&g, depth, v)?;
        let term = cx.e.zonk_keeping(&term, depth, &|_| true)?;
        Ok((term.subterms())
            .filter_map(|(t, _)| match t {
                Term::Meta(m) => Some(*m),
                _ => None,
            })
            .collect())
    };
    let mut own = unknowns(cx.level(), ty)?;
    own.retain(|&m| m >= began.metas && g.meta_solution(m).is_none() && !cx.metas().meta_frozen(m));
    if own.is_empty() || cx.e.attempt.row_constraints.borrow().len() > began.rows {
        return Ok(false);
    }
    let Some(literals) = crate::queue::literals_waiting_since(cx, began.queued)? else {
        return Ok(false);
    };
    let rows = crate::rows::unsolved_rows(cx)?;
    own.retain(|m| !literals.contains(m) && !rows.contains(m));
    let outside: Vec<Value> = cx.metas().meta_trail.borrow()[began.trail..]
        .iter()
        .filter(|(m, _)| *m < began.metas)
        .filter_map(|(m, _)| g.meta_solution(*m))
        .collect();
    for solution in outside {
        let known = unknowns(0, &solution)?;
        own.retain(|m| !known.contains(m));
    }
    for ob in cx.e.attempt.obligations.borrow().iter() {
        if own.is_empty() {
            return Ok(false);
        }
        let waits_on = match crate::interfaces::interface_goal(cx.e, &ob.goal)? {
            Some((_, at)) => match stitchwort_core::value::force(&g, at)? {
                Value::Neutral(Head::Meta(m), _) => Some(m),
                _ => None,
            },
            None => None,
        };
        let mentioned = unknowns(ob.env.len(), &ob.goal)?;
        own.retain(|m| waits_on == Some(*m) || !mentioned.contains(m));
    }
    Ok(!own.is_empty())
}

/// A note on `e`, the error from `expr` checked against `expected`, where
/// `expr` pipes a value into a clause lambda to prove a proposition, and the
/// `match` on that value proves it. A lambda's result has one type for every
/// arm, so the goal isn't refined by the value, as `match value with` refines
/// it.
#[inline(never)]
pub(crate) fn unrefined_note(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    e: Diagnostic,
) -> Diagnostic {
    let Expr::Pipe(value, f) = expr else {
        return e;
    };
    let Expr::Lam(_, body, _) = strip_brackets(f) else {
        return e;
    };
    let Expr::Match {
        alts,
        span,
        kind: MatchKind::Clause,
        ..
    } = &**body
    else {
        return e;
    };
    if alts.iter().any(|alt| alt.patterns.len() != 1)
        || crate::undo::fatal(&e)
        || !matches!(crate::patlet::proposition(cx, expected), Ok(true))
    {
        return e;
    }
    let matched = Expr::Match {
        scrutinees: vec![Scrutinee {
            name: None,
            expr: (**value).clone(),
        }],
        alts: alts.clone(),
        span: *span,
        kind: MatchKind::Match,
    };
    if !crate::undo::only_to_say(cx, |cx| check(cx, &matched, expected).is_ok()) {
        return e;
    }
    let written = match strip_brackets(value) {
        Expr::Var(name) => format!("write `match {} with | …`", name.text),
        _ => "write it as `match … with | …` on that value".to_string(),
    };
    e.with_note(format!(
        "a piped `match` doesn't refine the goal by the value matched: {written}, which does"
    ))
}

/// `value |> f`. Lambdas piped into nest here, so all else is out of line
/// (SW-9233).
pub(crate) fn infer_pipe(cx: &mut Ctx, value: &Expr, f: &Expr) -> Result<(Term, Value)> {
    match f {
        Expr::Lam(..) | Expr::TypedLam(..) => {
            let piped = piped_value(cx, value, f)?;
            lambda(cx, f, piped)
        }
        _ => infer_piped_call(cx, value, f),
    }
}

/// The value piped into `f`, elaborated.
#[inline(never)]
fn piped_value(cx: &mut Ctx, value: &Expr, f: &Expr) -> Result<Box<Piped>> {
    // A computation piped into a parameter of computation type is passed,
    // not run (stage 0 of docs/proposals/effect-polymorphism.md).
    let (term, ty) = if crate::effects::piped_passed(cx, f)? {
        crate::check::infer_unrun(cx, value)?
    } else {
        infer(cx, value)?
    };
    let (term, ty) = insert(cx, term, ty)?;
    Ok(Box::new(Piped {
        term,
        ty,
        span: f.span(),
        origin: crate::check::PipeOrigin::Pipe,
    }))
}

/// Whether `value |> f` is only elaborated as the call `f value`:
/// - a number literal takes its type from where it's used: `5 |> f` is `f 5`,
///   whatever number type `f` takes;
/// - `Quot.mk` and the others of `Quot` are written with their arguments;
/// - in a pipe tried again as a call ([`again_as_call`]), those inside are
///   calls too, so that none of them is tried twice.
pub(crate) fn only_as_call(cx: &Ctx, value: &Expr, f: &Expr) -> bool {
    cx.e.decl.pipes_as_calls.get()
        || crate::numbers::any_literal(value)
        || matches!(crate::check::spine(f).0, Expr::Var(name)
            if crate::quot::head_form(cx, &name.text).is_some())
}

/// Whether `value |> f`, which failed with `e` with `value` elaborated before
/// anything said what `f` takes, may do as the call `f value`. Not where the
/// mistake is inside `value`, or a chain of pipes would be tried again at
/// each of them; but a `value` that isn't a call or a pipe itself may have
/// lacked just the type that the call gives it (a list literal given to a
/// `NonEmptyList`, a lambda, a type without its arguments).
fn may_do_as_call(value: &Expr, e: &Diagnostic) -> bool {
    if crate::undo::fatal(e) || e.kind == Kind::OpenGoal {
        return false;
    }
    let whole = value.span();
    let inside = (e.labels.first()).is_some_and(|label| {
        let at = label.span;
        whole.file == at.file && whole.start <= at.start && at.end <= whole.end
    });
    !inside
        || matches!(
            strip_brackets(value),
            Expr::Var(_)
                | Expr::Lam(..)
                | Expr::TypedLam(..)
                | Expr::List(..)
                | Expr::Tuple(..)
                | Expr::Record { .. }
        )
}

/// `value |> f` elaborated by `first`, the pipe's own way, and once more by
/// `call`, as the call it stands for, if that fails for what may come of
/// `value` having been elaborated first ([`may_do_as_call`]). What the first
/// way accepts keeps its term, and if both fail the error is the first's,
/// which is about the pipe as it is written.
///
/// A pipe inside the second attempt is a call from the start, so pipes inside
/// each other are elaborated once more for each that fails around them, not
/// twice at every level.
#[inline(never)]
pub(crate) fn again_as_call<'e, T>(
    cx: &mut Ctx<'e>,
    (value, f): (&Expr, &Expr),
    first: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
    call: impl FnOnce(&mut Ctx<'e>) -> Result<T>,
) -> Result<T> {
    let before = crate::undo::Snapshot::boxed(cx);
    let failed = match first(cx) {
        Err(e) if may_do_as_call(value, &e) => e,
        result => return result,
    };
    crate::retries::once_more(
        cx,
        (crate::retries::Site::PipeAsCall, value.span().to(f.span())),
        |decl| &decl.pipes_as_calls,
        (before, failed),
        call,
    )
}

/// [`infer_pipe`] of an `f` that isn't a lambda.
#[inline(never)]
fn infer_piped_call(cx: &mut Ctx, value: &Expr, f: &Expr) -> Result<(Term, Value)> {
    let rewritten = crate::records::brace_arguments(cx, f)?;
    let f = rewritten.as_ref().unwrap_or(f);
    if only_as_call(cx, value, f) {
        return infer_as_call(cx, value, f);
    }
    again_as_call(
        cx,
        (value, f),
        |cx| infer_value_first(cx, value, f),
        |cx| infer_as_call(cx, value, f),
    )
}

/// `value |> f` as the call it stands for ([`as_call`]).
#[inline(never)]
fn infer_as_call(cx: &mut Ctx, value: &Expr, f: &Expr) -> Result<(Term, Value)> {
    let (head, mut args) = crate::check::spine(f);
    args.insert(0, Arg::Explicit(value));
    infer_app(cx, head, &args)
}

/// `value |> f` with `value` elaborated before `f` and its arguments.
#[inline(never)]
fn infer_value_first(cx: &mut Ctx, value: &Expr, f: &Expr) -> Result<(Term, Value)> {
    let (head, mut args) = crate::check::spine(f);
    let mut piped = piped_value(cx, value, f)?;
    // An explicit argument: as `f value` would elaborate it.
    piped.term = crate::check::without_inferred_annotation(value, piped.term);
    if let Some(known) = known_head(cx, head) {
        if let Expr::Var(name) = head {
            if let Some(level) = cx.lookup(&name.text) {
                cx.e.note_local(cx, name, &cx.types[level]);
            } else if let Ok(Some((_, ty))) = cx.local(&name.text) {
                cx.note_local_use(name, &ty);
            } else {
                cx.e.note_name(name);
            }
        }
        // The value piped in is the first positional argument: with named
        // arguments, it fills the first explicit parameter they don't
        // (docs/proposals/named-arguments.md §4.4).
        args.insert(0, Arg::Piped(&piped));
        if let Some(defaults) = crate::defaults::of_head(cx, &known.0) {
            if let Expr::Var(name) = head {
                crate::defaults::note_left_out(cx, name.span, &known, &args);
            }
            return crate::defaults::apply(cx, known, defaults, &args);
        }
        return apply_args(cx, known, &args);
    }
    // `x |> r.g a (p := b)`, with `p` a parameter that has a default, and one
    // that goes past the header's: the call `r.g x a (p := b)`.
    let method = match head {
        Expr::Var(name) => crate::dot::method_name(cx, name),
        _ => None,
    };
    let dotted = match head {
        Expr::Field(recv, field, _) => Some((&**recv, field)),
        _ => method.as_ref().map(|(recv, field)| (recv, field)),
    };
    if let Some((recv, field)) = dotted
        && crate::dot::says_of_a_default(cx, recv, field, &piped, &args)?
    {
        args.insert(0, Arg::Piped(&piped));
        return infer_app(cx, head, &args);
    }
    let call = match head {
        // `x |> r.g a`: `r.g` as dot notation makes it, then `x`, then `a`.
        Expr::Field(recv, field, _) => crate::dot::infer_dot(cx, recv, field, &[])?,
        _ => infer_head(cx, head)?,
    };
    args.insert(0, Arg::Piped(&piped));
    apply_args(cx, call, &args)
}

/// `x |> y => body`: the lambda is checked as a function from `x`'s type,
/// and applied to `x`.
fn lambda(cx: &mut Ctx, f: &Expr, piped: Box<Piped>) -> Result<(Term, Value)> {
    let pi = function_of(cx, f, &piped);
    let lam = check(cx, f, &pi)?;
    applied(cx, (lam, pi), piped)
}

/// The type a lambda `f` that `piped` is piped into is checked against: its
/// result is unknown.
#[inline(never)]
fn function_of(cx: &mut Ctx, f: &Expr, piped: &Piped) -> Value {
    let name: Name = match f {
        Expr::Lam(names, _, _) => names[0].text.as_str().into(),
        Expr::TypedLam(name, ..) => name.text.as_str().into(),
        _ => unreachable!("only called with a lambda"),
    };
    let mark = cx.mark();
    cx.bind_hidden(name.clone(), piped.ty.clone());
    let cod = cx.fresh_meta();
    cx.reset(mark);
    let cod = Closure {
        env: cx.env.as_slice().into(),
        body: Rc::new(cod),
    };
    Value::Pi(
        name,
        Icit::Explicit,
        Rc::new(piped.ty.clone()).into(),
        cod,
        ProofMark::Unknown,
    )
}

/// `lam`, of type `pi` ([`function_of`]), applied to `piped`.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn applied(cx: &mut Ctx, (lam, pi): (Term, Value), piped: Box<Piped>) -> Result<(Term, Value)> {
    let Value::Pi(_, _, _, cod, _) = &pi else {
        unreachable!("a function type")
    };
    let ty = cod.apply(&cx.g(), cx.eval(&piped.term)?)?;
    // Annotated for the kernel, which doesn't infer a lambda's type.
    let ann = Term::Ann(Rc::new(lam), Rc::new(cx.quote_or_written(&pi)?));
    Ok((Term::app(ann, piped.term), ty))
}
