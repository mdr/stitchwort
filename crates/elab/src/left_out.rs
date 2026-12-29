//! A call that leaves out a parameter before the last argument given, as
//! `Sql.overPostgres settings schema body` leaves out `tables`: the argument
//! after it takes its place, so the type error is at that argument, though
//! nothing is wrong with it. The message then names the parameter instead.
//!
//! It is said only where the call shows it: an argument doesn't fit the
//! parameter at its place, and with an unknown given there, and that argument
//! and those after it each one place further on, the call has no error and
//! fits what is expected of it. So an argument that is simply wrong keeps its
//! own message, as does a call with too many, which has no parameter left for
//! the last one.
//!
//! Two arguments beside each other in the wrong order, as in
//! `xs.foldLeft (acc x => acc + x) 0`, are the other mistake looked for here:
//! the error keeps its words and gets a note, only where the call with the two
//! exchanged has no error, and the parameters have different types.
//!
//! It only words an error: nothing it finds is kept, and it isn't charged to
//! the declaration.

use stitchwort_core::budget::Limits;
use stitchwort_core::{Icit, Term, Value};
use stitchwort_syntax::ast::{Expr, SECTION};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::Elaborator;
use crate::check::{Arg, Ctx, Mark, Result, check_value, infer_call, known_head, spine};
use crate::named::Signature;

/// The error `e` of the call `call`, or the one that names the parameter it
/// leaves out. `mark` is the context the call is in, and `elaborate`
/// elaborates another call as this one was.
#[cold]
#[inline(never)]
pub(crate) fn explained<T>(
    cx: &mut Ctx,
    (call, mark): (&Expr, Mark),
    e: Diagnostic,
    elaborate: impl Fn(&mut Ctx, &Expr) -> Result<T>,
) -> Diagnostic {
    if !matches!(e.kind, Kind::Other | Kind::CannotInfer)
        || crate::undo::fatal(&e)
        || cx.e.decl.in_left_out_trial.get()
        || cx.e.decl.only_tested.get() > 0
    {
        return e;
    }
    let Some(at) = e.labels.first().map(|label| label.span) else {
        return e;
    };
    let (head, args) = spine(call);
    if let Some(other) = swapped(cx, (call, mark), &args, at, &elaborate) {
        return e.without_generic_notes().with_note(format!(
            "this argument and the one {other} it fit in the other order"
        ));
    }
    let Expr::Var(function) = head else {
        return e;
    };
    let Some(place) = args.iter().position(|arg| is_at(arg, at)) else {
        return e;
    };
    // The call may have failed under a lambda of its own.
    cx.reset(mark);
    let after = crate::undo::Snapshot::take(cx);
    let found = Elaborator::unnoted_in(cx, |cx| {
        let mut left_out = LeftOut::of(cx, call, &args, place)?;
        let limits = cx.g().machine.budget.limits();
        if !fits(cx, &left_out.call, limits, &elaborate) {
            return None;
        }
        if let Some(ty) = unknown_type(cx, left_out.unknown) {
            left_out.ty = ty;
        }
        Some(left_out)
    });
    after.restore(cx);
    match found {
        Some(left_out) => left_out.error(&function.text, e),
        None => e,
    }
}

/// How many evaluation steps [`swapped`] may take for one order: far more than
/// a call whose arguments are short needs, and little beside a declaration's.
const SWAP_WORK: u64 = 1_000_000;

/// Whether the parameters that `args[places]` take in `call` have one type,
/// so that no order of the two fits better: exchanging them only changes what
/// is known when each is checked.
fn same_type(cx: &mut Ctx, call: &Expr, args: &[Arg], places: [usize; 2]) -> bool {
    let types = || -> Option<bool> {
        let (_, ty) = known_head(cx, spine(call).0)?;
        let signature = crate::named::signature(cx, &ty).ok()?;
        let given = crate::named::filled_by(cx, &signature, args)?;
        let of = |place: usize| {
            let at = given.iter().position(|by| *by == Some(place))?;
            signature.params[at].ty.as_ref()
        };
        let level = cx.level() + signature.params.len();
        let (one, other) = (of(places[0])?, of(places[1])?);
        stitchwort_core::value::conv(&cx.g(), level, one, other).ok()
    };
    types().unwrap_or(false)
}

/// The value of `arg`, an explicit argument, without its brackets. `None` for
/// a `_` or a `?`, which fits anywhere, so says nothing of the order.
fn written<'a>(arg: &Arg<'a>) -> Option<&'a Expr> {
    let Arg::Explicit(mut value) = *arg else {
        return None;
    };
    while let Expr::Bracketed(inner, _) = value {
        value = inner;
    }
    (!matches!(value, Expr::Hole(_) | Expr::Goal(_))).then_some(value)
}

/// Where the argument is that the one at `at` in `call` is to change places
/// with, "before" or "after", if the call then has no error.
fn swapped<T>(
    cx: &mut Ctx,
    (call, mark): (&Expr, Mark),
    args: &[Arg],
    at: Span,
    elaborate: &impl Fn(&mut Ctx, &Expr) -> Result<T>,
) -> Option<&'static str> {
    let place = args.iter().position(|arg| {
        written(arg).is_some_and(|value| value.span() == at)
            || crate::check::argument_span(arg) == Some(at)
    })?;
    written(&args[place])?;
    let mut limits = cx.g().machine.budget.limits();
    limits.work = limits.work.min(SWAP_WORK);
    [(place.checked_sub(1), "before"), (Some(place + 1), "after")]
        .into_iter()
        .find_map(|(other, word)| {
            let other = other?;
            written(args.get(other)?)?;
            let exchanged = with_exchanged(call, args.len() - 1 - place.max(other))?;
            cx.reset(mark);
            let after = crate::undo::Snapshot::take(cx);
            let goals = cx.e.pending_goals();
            let fits = Elaborator::unnoted_in(cx, |cx| {
                fits(cx, &exchanged, limits, elaborate) && cx.e.pending_goals() == goals
            });
            let fits = fits && !same_type(cx, call, args, [place, other]);
            after.restore(cx);
            fits.then_some(word)
        })
}

/// Whether an error at `at` says that `arg` doesn't fit its place: it is at
/// the argument, or in one whose own form is what is checked against the
/// parameter's type (a function, a list, a tuple or a record).
fn is_at(arg: &Arg, at: Span) -> bool {
    let Arg::Explicit(mut value) = *arg else {
        return false;
    };
    let whole = value.span();
    if whole == at {
        return true;
    }
    while let Expr::Bracketed(inner, _) = value {
        value = inner;
    }
    matches!(
        value,
        Expr::Lam(..) | Expr::TypedLam(..) | Expr::List(..) | Expr::Tuple(..) | Expr::Record { .. }
    ) && whole.file == at.file
        && whole.start <= at.start
        && at.end <= whole.end
}

/// A parameter a call leaves out.
struct LeftOut {
    name: String,
    ty: String,
    /// Whether what it wants is a proof.
    proof: bool,
    /// The parameter the argument in its place is for.
    next: String,
    /// The call with an unknown given for it.
    call: Expr,
    /// Where that unknown is.
    unknown: Span,
}

impl LeftOut {
    /// The parameter that `args[place]` takes in the call `call` of `args`,
    /// if the call may be one that leaves it out: it has a name, and the call
    /// gives one parameter fewer than the function has, those with a default
    /// aside. One that gives fewer still may be meant as a function.
    fn of(cx: &mut Ctx, call: &Expr, args: &[Arg], place: usize) -> Option<LeftOut> {
        let (head, _) = spine(call);
        let (term, ty) = known_head(cx, head)?;
        let mut signature = crate::named::signature(cx, &ty).ok()?;
        if let Some(defaults) = crate::defaults::of_head(cx, &term) {
            signature = signature.with_defaults(defaults);
        }
        let given = crate::named::filled_by(cx, &signature, args)?;
        let written = declared_parameters(cx, &term).unwrap_or(signature.params.len());
        let missing = (signature.params.iter().zip(&given).take(written))
            .filter(|(p, given)| p.icit == Icit::Explicit && !p.default && given.is_none())
            .count();
        if missing != 1 {
            return None;
        }
        let at = given.iter().position(|by| *by == Some(place))?;
        let named = |at: usize| {
            let name = &signature.params[at].name;
            (!name.starts_with(['_', '%'])).then(|| name.to_string())
        };
        let name = named(at)?;
        // Those after it that the call has to give. One without a name is what
        // the function's result takes (`compose f g: a → c`): a call without
        // it is whole.
        let mut after = (at + 1..signature.params.len()).filter(|after| {
            let p = &signature.params[*after];
            p.icit == Icit::Explicit && !p.default && given[*after].is_none_or(|by| by > place)
        });
        let next = named(after.next()?)?;
        if after.any(|after| named(after).is_none()) {
            return None;
        }
        let whole = crate::check::argument_span(&args[place])?;
        // Of no width, so that it is no `_` of the program's.
        let unknown = Span {
            end: whole.start,
            ..whole
        };
        let proof = crate::patlet::proposition(cx, signature.params[at].ty.as_ref()?).ok()?;
        // Nothing works a proof out from what is around it, as it may a
        // value, so it is taken as given.
        let hole = match proof {
            true => Expr::Goal(unknown),
            false => Expr::Hole(unknown),
        };
        Some(LeftOut {
            ty: parameter_type(cx, &signature, at)?,
            proof,
            next,
            call: with_unknown(call, args.len() - 1 - place, &hole),
            unknown,
            name,
        })
    }

    /// `e`, the error at the argument in the parameter's place, saying that
    /// the parameter is left out. Its code and place stay: what it's the
    /// error of is the same.
    fn error(self, function: &str, mut e: Diagnostic) -> Diagnostic {
        let LeftOut {
            name,
            ty,
            proof,
            next,
            ..
        } = self;
        e.message = format!("this call of `{function}` leaves out `{name}`");
        e.labels.truncate(1);
        e.labels[0].message = format!("this is in the place of `{name}: {ty}`, and fits `{next}`");
        let wanted = match proof {
            true => format!("a proof of `{ty}`"),
            false => format!("{} `{ty}`", crate::article(&ty)),
        };
        e.notes = vec![format!(
            "`{name}` has no default: give {wanted} before this argument, or by name, \
             `({name} := …)`"
        )];
        e
    }
}

/// The type of the parameter `at`, as the function's declaration names the
/// parameters before it.
fn parameter_type(cx: &mut Ctx, signature: &Signature, at: usize) -> Option<String> {
    let mark = cx.mark();
    for p in &signature.params[..at] {
        cx.bind_hidden(p.name.clone(), p.ty.clone()?);
    }
    let shown = cx.show(signature.params[at].ty.as_ref()?);
    cx.reset(mark);
    Some(shown)
}

/// How many parameters the definition `function` is declared with: its type
/// may be a function's past them, where its result is of a type that stands
/// for a function. `None` for one with none written, whose type itself stands
/// for a function's, and for a variable.
fn declared_parameters(cx: &Ctx, function: &Term) -> Option<usize> {
    let Term::Def(id) = function.strip_loc() else {
        return None;
    };
    let g = cx.g();
    let mut ty = g.def(*id).ty().strip_loc();
    let mut count = 0;
    while let Term::Pi(_, _, _, cod, _) = ty {
        count += 1;
        ty = cod.strip_loc();
    }
    (count > 0).then_some(count)
}

/// The type of the unknown written at `at`, if nothing in it is unknown.
fn unknown_type(cx: &Ctx, at: Span) -> Option<String> {
    let ty = {
        let metas = cx.metas().metas.borrow();
        let written = cx.e.attempt.written_holes.borrow();
        let found = (metas.iter().enumerate().rev())
            .find(|(m, meta)| meta.span == at && written.contains(m));
        found.and_then(|(_, meta)| meta.ty.clone())?.0
    };
    let known = !crate::interfaces::has_unsolved(cx, &ty).ok()?;
    known.then(|| cx.show(&ty))
}

/// The call `call` with `unknown` given before the argument that `after`
/// others follow.
///
/// Depth: one frame for each argument the call is written with.
fn with_unknown(call: &Expr, after: usize, unknown: &Expr) -> Expr {
    match call {
        Expr::Bracketed(inner, _) => with_unknown(inner, after, unknown),
        Expr::App(f, arg) if after == 0 => {
            let given = Expr::App(f.clone(), Box::new(unknown.clone()));
            Expr::App(Box::new(given), arg.clone())
        }
        Expr::App(f, arg) => Expr::App(Box::new(with_unknown(f, after - 1, unknown)), arg.clone()),
        _ => unreachable!("`after` counts the call's own arguments"),
    }
}

/// The call `call` with the argument that `after` others follow and the one
/// before it exchanged.
///
/// Depth: one frame for each argument the call is written with.
fn with_exchanged(call: &Expr, after: usize) -> Option<Expr> {
    match call {
        Expr::Bracketed(inner, _) => with_exchanged(inner, after),
        Expr::App(f, last) if after == 0 => match &**f {
            Expr::App(f, first) => {
                let given = Expr::App(f.clone(), last.clone());
                Some(Expr::App(Box::new(given), first.clone()))
            }
            _ => None,
        },
        Expr::App(f, arg) => {
            let f = with_exchanged(f, after - 1)?;
            Some(Expr::App(Box::new(f), arg.clone()))
        }
        _ => None,
    }
}

/// Whether `call` has no error, found within `limits`. What finding out leaves behind outside the
/// state a [`crate::undo::Snapshot`] keeps, which the caller restores, is put
/// back here: some of it says whether a failed body is tried another way.
fn fits<T>(
    cx: &mut Ctx,
    call: &Expr,
    limits: Limits,
    elaborate: &impl Fn(&mut Ctx, &Expr) -> Result<T>,
) -> bool {
    let left = crate::undo::LeftForRetries::note(cx);
    cx.e.decl.in_left_out_trial.set(true);
    let saved = cx.g().machine.budget.start_attempt(limits);
    let result = elaborate(cx, call);
    let stopped = cx.g().machine.budget.restore_attempt(saved);
    cx.e.decl.in_left_out_trial.set(false);
    left.put_back(cx);
    result.is_ok() && !stopped
}

/// Checks `call`, a call given all its parameters, against `expected`, named
/// `named`. Its result is compared where it performs something, as it may
/// though the call that left a parameter out, only a function, performed
/// nothing.
pub(crate) fn check_whole(
    cx: &mut Ctx,
    call: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<()> {
    if !crate::effects::may_perform(cx, call)? {
        return check_value(cx, call, expected, named).map(drop);
    }
    let (_, ty) = infer_call(cx, call)?;
    let ty = match crate::effects::comp_parts(cx, &ty)? {
        Some((_, result)) => result,
        None => ty,
    };
    match cx.unify(&ty, expected)? {
        true => Ok(()),
        false => Err(cx.mismatch(expected, &ty)),
    }
}

/// Whether a call's own error may be one that [`explained`] words: a function
/// applied by name or a method called on a value, not a section.
pub(crate) fn may_explain(call: &Expr) -> bool {
    matches!(call, Expr::App(..) | Expr::Bracketed(..))
        && match spine(call) {
            (Expr::Var(name), args) => !args.is_empty() && name.text != SECTION,
            (_, args) => args.len() > 1,
        }
}
