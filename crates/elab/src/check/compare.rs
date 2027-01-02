use super::*;

pub(super) fn fallback(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Term> {
    fallback_named(cx, expr, expected, expected)
}

/// [`fallback`], where `named` is `expected` before it was forced (`Counts`
/// for its `List Nat`): a result type not known yet is named with it
/// ([`name_unknown`]).
pub(super) fn fallback_named(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    // `[1, 2] |> List.map (x => x)` is the call `List.map [1, 2] (x => x)`
    // (D304), and checked as one, so a literal on the left takes its type
    // from the expected type and the other arguments as it would there.
    if let Expr::Pipe(value, f) = expr
        && !matches!(&**f, Expr::Lam(..) | Expr::TypedLam(..))
    {
        if literal_value(value) {
            return fallback_pipe(cx, value, f, expected, named);
        }
        if crate::pipe::only_as_call(cx, value, f) {
            return check_piped_call(cx, value, f, expected);
        }
        // Any other is tried so once its own way has failed: what the expected
        // type says of `f`'s other arguments, such as what a function given
        // there may perform, is known only to a call.
        return crate::pipe::again_as_call(
            cx,
            (value, f),
            |cx| fallback_as_written(cx, expr, expected, named),
            |cx| check_piped_call(cx, value, f, expected),
        );
    }
    fallback_as_written(cx, expr, expected, named)
}

/// [`fallback_named`], with a pipe elaborated as one.
fn fallback_as_written(cx: &mut Ctx, expr: &Expr, expected: &Value, named: &Value) -> Result<Term> {
    // The call's arguments stand on this frame: the retries and the notes are
    // out of line (SW-8575).
    let result = match crate::moved_loop::tries(cx, expr) {
        true => fallback_moving(cx, expr, (expected, named))?,
        false => match holes_retry_key(expr) {
            Some(key) => fallback_with_holes(cx, expr, (expected, named), key)?,
            None => fallback_once(cx, expr, expected, named).0,
        },
    };
    match result {
        Ok(term) => Ok(term),
        Err(e) => Err(fallback_notes(cx, expr, (expected, named), e)),
    }
}

/// [`fallback_named`] of what may be a law, tried again if it fails where its
/// goal has a loop that was moved whole ([`crate::moved_loop`]). The outer error
/// is as [`fallback_with_holes`]'s.
#[inline(never)]
fn fallback_moving(
    cx: &mut Ctx,
    expr: &Expr,
    (expected, named): (&Value, &Value),
) -> Result<Result<Term>> {
    let before = Box::new(crate::undo::Snapshot::take(cx));
    let warned = cx.e.attempt.lambda_warnings.borrow().len();
    let errors = cx.e.attempt.branch_errors.borrow().len();
    let result = match holes_retry_key(expr) {
        Some(key) => fallback_with_holes(cx, expr, (expected, named), key)?,
        None => fallback_once(cx, expr, expected, named).0,
    };
    Ok(match result {
        Err(first) => {
            crate::moved_loop::again_or(cx, expr, named, *before, (warned, errors), first)
        }
        result => result,
    })
}

/// [`fallback_named`], once, and whether that was [`fallback_inferred`]
/// alone, with nothing tried before it.
fn fallback_once(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> (Result<Term>, bool) {
    let propagated = match cx.e.decl.no_propagation.get() {
        0 => propagate(cx, expr, expected, named),
        _ => Ok(None),
    };
    match propagated {
        Ok(Some(found)) => (found, false),
        Err(e) => (Err(e), false),
        Ok(None) => (fallback_inferred(cx, expr, expected, named), true),
    }
}

/// [`fallback_named`] of a call with a `_` that a later argument may fix
/// ([`holes_retry_key`]): elaborated again if that fails. The outer error is
/// one to report as it is, without [`fallback_notes`].
#[inline(never)]
fn fallback_with_holes(
    cx: &mut Ctx,
    expr: &Expr,
    (expected, named): (&Value, &Value),
    key: usize,
) -> Result<Result<Term>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let from = watch_holes(cx, expr);
    let rescued = cx.e.decl.holes_rescued.get();
    let steps = crate::known_arms::steps(cx.e);
    let (result, inferred) = fallback_once(cx, expr, expected, named);
    let (fixed_later, compared) = unwatch_holes(cx, from);
    Ok(match result {
        Err(e)
            if fixed_later
                && !crate::undo::fatal(&e)
                && cx.e.decl.holes_by_arguments.get() == 0 =>
        {
            if cx.e.decl.holes_retry.get() == HolesRetry::Deferred {
                cx.e.decl.holes_retry_skipped.set(true);
                return Err(e);
            }
            // The same again, from the same state: not propagated then or
            // now, no argument to compare in another way, and nothing inside
            // that a retry the second attempt doesn't make had accepted
            // (docs/proposals/error-retry-cost.md §12).
            if inferred && !compared && cx.e.decl.holes_rescued.get() == rescued {
                let e = snapshot.restore_with(cx, e);
                crate::known_arms::count_again(cx.e, steps);
                return Ok(Err(e));
            }
            holes_by_arguments(cx, expr, (expected, named), key, snapshot, e)
        }
        result => result,
    })
}

/// What [`fallback_named`] adds to its error.
#[cold]
#[inline(never)]
fn fallback_notes(
    cx: &mut Ctx,
    expr: &Expr,
    (expected, named): (&Value, &Value),
    e: Diagnostic,
) -> Diagnostic {
    crate::moved_loop::note(cx, expr, named, &e);
    if let Some(mistaken) = super::written_argument::mistaken(cx, expr, named, &e) {
        return mistaken;
    }
    let e = crate::pipe::unrefined_note(cx, expr, expected, e);
    let e = crate::dot::with_other_method(cx, expr, e);
    let e = super::sibling_law::with_sibling_law(cx, expr, named, e);
    crate::field_value::step_left_out(cx, expr, e)
}

/// `E-UNIVERSE` for `Void.absurd v` or `Empty.absurd v` (or `v.absurd`)
/// where a proposition is expected, with a note that names `Void.impossible`
/// or `Empty.impossible`, the same eliminator for propositions. `absurd`'s
/// result type is a `Type`, and without universe polymorphism a proposition
/// can't be one. Unification solves the result's unknown with the
/// proposition without checking its sort, so the kernel would refuse it
/// later, with only a note about `Type: Type`.
#[inline(never)]
pub(super) fn absurd_for_proposition(
    cx: &Ctx,
    expr: &Expr,
    expected: &Value,
) -> Result<Option<Diagnostic>> {
    let (owner, nothing) = match expr {
        Expr::App(head, arg) => match &**head {
            Expr::Var(n)
                if n.text.ends_with("absurd")
                    && let Some(owner) = names_absurd(cx, &n.text) =>
            {
                (owner, &**arg)
            }
            _ => return Ok(None),
        },
        Expr::Var(n)
            if let Some(("absurd", local)) = n.text.rsplit_once('.').map(|(l, f)| (f, l))
                && let Some(owner) = local_of_no_values(cx, local)? =>
        {
            (owner, expr)
        }
        Expr::Field(recv, f, _)
            if f.text == "absurd"
                && let Expr::Var(n) = &**recv
                && let Some(owner) = local_of_no_values(cx, &n.text)? =>
        {
            (owner, &**recv)
        }
        _ => return Ok(None),
    };
    if !crate::patlet::proposition(cx, expected)? {
        return Ok(None);
    }
    let fix = match nothing {
        Expr::Var(n) if !n.text.starts_with('%') => {
            let local = n.text.strip_suffix(".absurd").unwrap_or(&n.text);
            format!("`{local}.impossible`")
        }
        _ => format!("`{owner}.impossible v`"),
    };
    Ok(Some(
        cx.error(
            "E-UNIVERSE",
            "universe mismatch",
            format!(
                "`{owner}.absurd` gives a value of a type of data, but `{}` is a proposition",
                cx.show(expected)
            ),
        )
        .with_note(format!(
            "for a proposition, write {fix} (`{owner}.impossible`)"
        )),
    ))
}

/// `Std.Empty`, the type of an operation that never returns. It is defined
/// with `Abort`, outside std core, so it has no [`Builtin`]; its full name
/// is its identity.
const EMPTY: &str = "Std.Empty";

/// The type (`Void` or `Empty`) whose library `absurd` `written` names
/// here, if it names one.
pub(super) fn names_absurd(cx: &Ctx, written: &str) -> Option<&'static str> {
    if cx.lookup(written).is_some() {
        return None;
    }
    match cx.e.resolve(written) {
        scope::Resolved::Found {
            global: Global::Def(id),
            key,
            rest,
            ..
        } => {
            if cx.g().env.registry().def(Builtin::VoidAbsurd) == Some(id) {
                Some("Void")
            } else if rest.is_empty() && key.strip_suffix(".absurd") == Some(EMPTY) {
                Some("Empty")
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `Void` or `Empty`, if `name` is a local variable of that type.
pub(super) fn local_of_no_values(cx: &Ctx, name: &str) -> Result<Option<&'static str>> {
    let Some(level) = cx.lookup(name) else {
        return Ok(None);
    };
    let g = cx.g();
    Ok(match force(&g, cx.types[level].clone())? {
        Value::Data(d, _) if g.env.registry().data(Builtin::Void) == Some(d) => Some("Void"),
        Value::Data(d, _) if &**g.data(d).path() == EMPTY => Some("Empty"),
        _ => None,
    })
}

/// The key [`holes_by_arguments`] would elaborate `expr` again under (the
/// address of its last written argument), if `expr` is an application with
/// an argument written `_` and an explicit argument after it that isn't.
pub(super) fn holes_retry_key(expr: &Expr) -> Option<usize> {
    if !matches!(expr, Expr::App(..)) {
        return None;
    }
    let (_, args) = spine(expr);
    let hole = args
        .iter()
        .position(|a| matches!(a, Arg::Explicit(Expr::Hole(_))))?;
    if !args[hole + 1..]
        .iter()
        .any(|a| matches!(a, Arg::Explicit(e) if !matches!(e, Expr::Hole(_))))
    {
        return None;
    }
    match args.last() {
        Some(Arg::Explicit(last) | Arg::NamedExplicit(_, last)) => {
            Some(std::ptr::from_ref(*last) as usize)
        }
        _ => None,
    }
}

/// `f` run with [`holes_by_arguments`]'s retries as `mode` says (`Deferred`
/// doesn't undo an `Always` around it), and whether a retry in it was put
/// off. A retry put off inside an argument held for later is put off for
/// the argument around it too, if that is also one.
pub(super) fn holes_retry_as<T>(
    cx: &mut Ctx,
    mode: HolesRetry,
    f: impl FnOnce(&mut Ctx) -> T,
) -> (T, bool) {
    let decl = &cx.e.decl;
    let mode = match (mode, decl.holes_retry.get()) {
        (HolesRetry::Deferred, HolesRetry::Always) => HolesRetry::Always,
        _ => mode,
    };
    let saved = decl.holes_retry.replace(mode);
    let put_off = decl.holds_put_off.replace(mode == HolesRetry::Deferred);
    let skipped_before = decl.holes_retry_skipped.replace(false);
    let result = f(cx);
    let decl = &cx.e.decl;
    decl.holes_retry.set(saved);
    decl.holds_put_off.set(put_off);
    let skipped = decl.holes_retry_skipped.get();
    decl.holes_retry_skipped
        .set(skipped_before || (skipped && saved == HolesRetry::Deferred));
    (result, skipped)
}

/// Watches the arguments of `expr` written `_` while it is elaborated
/// ([`note_fixed_later`]); the length of the watch list before, for
/// [`unwatch_holes`].
pub(super) fn watch_holes(cx: &Ctx, expr: &Expr) -> usize {
    let mut watched = cx.e.decl.holes_watched.borrow_mut();
    let from = watched.len();
    let (_, args) = spine(expr);
    watched.extend(args.iter().filter_map(|a| match a {
        Arg::Explicit(hole @ Expr::Hole(_)) => Some(crate::state::WatchedHole {
            at: std::ptr::from_ref(*hole) as usize,
            fixed_later: false,
            compared: false,
        }),
        _ => None,
    }));
    from
}

/// Ends the watch [`watch_holes`] began at `from`: whether a later
/// argument's parameter type mentioned one of the `_`s, and whether an
/// argument would be compared in another way by [`holes_by_arguments`].
pub(super) fn unwatch_holes(cx: &Ctx, from: usize) -> (bool, bool) {
    let mut watched = cx.e.decl.holes_watched.borrow_mut();
    let fixed = watched[from..].iter().any(|hole| hole.fixed_later);
    let compared = watched[from..].iter().any(|hole| hole.compared);
    watched.truncate(from);
    (fixed, compared)
}

/// Whether one of `args` is a `_` of the application [`watch_holes`] watches
/// the arguments of now.
pub(super) fn holes_watched(cx: &Ctx, args: &[Arg]) -> bool {
    cx.e.decl.holes_watched.borrow().last().is_some_and(|hole| {
        args.iter()
            .any(|a| matches!(a, Arg::Explicit(e) if std::ptr::from_ref(*e) as usize == hole.at))
    })
}

/// Notes, for the application watched now, an argument that
/// [`holes_by_arguments`] would compare in another way.
pub(super) fn note_compared(cx: &Ctx) {
    if let Some(hole) = cx.e.decl.holes_watched.borrow_mut().last_mut() {
        hole.compared = true;
    }
}

/// At the argument `value`, written `_`, of an application whose type after
/// it is `rest` (the parameter is its variable 0) and whose arguments after
/// it are `later`: if `value` is watched ([`watch_holes`]), notes whether a
/// later argument might fix it ([`written_later_mentions_it`]).
pub(super) fn note_fixed_later(cx: &Ctx, value: &Expr, rest: &Term, later: &[Arg]) {
    let at = std::ptr::from_ref(value) as usize;
    let mut watched = cx.e.decl.holes_watched.borrow_mut();
    if let Some(entry) = watched.iter_mut().rev().find(|hole| hole.at == at)
        && !entry.fixed_later
    {
        entry.fixed_later = written_later_mentions_it(rest, later);
    }
}

/// Whether an argument after a `_` that is written (not `_`, not a
/// default) has a parameter type in `rest` (the type after the `_`'s
/// parameter, its variable 0) that mentions the `_`'s parameter, or the
/// parameter of an implicit or `_` argument whose type does. Only such an
/// argument, compared with its parameter type by the arguments of the two
/// calls ([`by_arguments_first`]), can say what the `_` is as written;
/// without one, [`holes_by_arguments`] would elaborate the call the same way
/// again; so it would where that argument is a lambda, which is never compared
/// so ([`fallback_with_holes`] looks). True where the types can't tell: a later argument given by name,
/// or one the `∀`s written in `rest` don't reach.
pub(super) fn written_later_mentions_it(rest: &Term, later: &[Arg]) -> bool {
    if later
        .iter()
        .any(|a| matches!(a, Arg::Named(..) | Arg::NamedExplicit(..)))
    {
        return true;
    }
    let mut explicit = later
        .iter()
        .filter(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_) | Arg::Default(_)));
    // The parameters that depend on the `_`'s, by level: the `_`'s is 0, and
    // the `n`th `∀` of `rest` binds level `n + 1`.
    let mut depend = vec![0];
    let mut ty = rest;
    let mut under = 0;
    while let Term::Pi(_, icit, dom, cod, _) = ty.strip_loc() {
        let arg = (*icit == Icit::Explicit).then(|| explicit.next()).flatten();
        if depend.iter().any(|&level| dom.mentions(under - level)) {
            match arg {
                None | Some(Arg::Explicit(Expr::Hole(_)) | Arg::Default(_)) => {
                    depend.push(under + 1)
                }
                Some(_) => return true,
            }
        }
        ty = cod;
        under += 1;
    }
    explicit.next().is_some()
}

/// After the application `expr`, with an argument written `_` and an
/// explicit argument after it, failed against `expected` with `failed`,
/// everything put back as at `snapshot`: elaborated again, with each later
/// argument whose type mentions an unknown first inferred and compared
/// with its parameter's type by the arguments of the two calls
/// ([`by_arguments_first`]). The ordinary comparison may solve a `_` with
/// another value that only the definition's unfolding equates with what
/// the argument says: `Pass ?doc pre post` against `Pass (Doc.group x) pre
/// post`, both unfolding to `Joins`, which reads a group as its contents,
/// solves `?doc := x`, and a later comparison that sees the group then
/// fails. Only after a failure, so what was accepted before is elaborated
/// as it was; if this fails too, the error is the first one, and nothing is
/// kept. Not inside another such retry, so that nested failing calls aren't
/// tried twice at every level. Only where a later argument's parameter type
/// mentions a `_` ([`written_later_mentions_it`]), and not in an argument
/// checked in place that is checked again if it fails ([`HolesRetry`]): a
/// retry costs as much as the call, and almost every one fails again.
#[inline(never)]
pub(super) fn holes_by_arguments(
    cx: &mut Ctx,
    expr: &Expr,
    (expected, named): (&Value, &Value),
    key: usize,
    snapshot: crate::undo::Snapshot,
    failed: Diagnostic,
) -> Result<Term> {
    let said = snapshot.restore_saying(cx);
    let snapshot = crate::undo::Snapshot::take(cx);
    let fired = crate::retries::fire(
        crate::retries::Site::HolesByArguments,
        Some(expr.span()),
        &failed,
    );
    cx.e.decl.holes_by_arguments.set(key);
    let again = fallback_inferred(cx, expr, expected, named);
    cx.e.decl.holes_by_arguments.set(0);
    match fired.finish(again) {
        Ok(term) => {
            note_rescued(cx);
            Ok(term)
        }
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(second) => {
            let second = snapshot.restore_saying(cx).with(second);
            Err(said.again_after(cx, failed, &second))
        }
    }
}

/// Notes that something elaborated again was accepted
/// ([`Decl::holes_rescued`](crate::state::Decl::holes_rescued)).
pub(super) fn note_rescued(cx: &Ctx) {
    let rescued = &cx.e.decl.holes_rescued;
    rescued.set(rescued.get() + 1);
}

/// `value |> f` checked as the call it is ([`fallback_named`]).
///
/// Depth: one. The call that [`crate::pipe::as_call`] gives isn't a pipe.
#[inline(never)]
pub(super) fn fallback_pipe(
    cx: &mut Ctx,
    value: &Expr,
    f: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let call = crate::pipe::as_call(value.clone(), f);
    fallback_named(cx, &call, expected, named)
}

/// `value |> f` checked as the call it is from the start, for a call that only
/// checks in a way of its own (`Quot.sound related`).
///
/// Depth: one, as for [`fallback_pipe`].
#[inline(never)]
fn check_piped_call(cx: &mut Ctx, value: &Expr, f: &Expr, expected: &Value) -> Result<Term> {
    check(cx, &crate::pipe::as_call(value.clone(), f), expected)
}

/// [`fallback_named`] once its expected type hasn't been propagated into
/// `expr`: inferred, then compared. Out of line, so that the frame a
/// propagated application's arguments stand on doesn't hold its locals.
#[inline(never)]
pub(super) fn fallback_inferred(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    if cx.e.decl.lambda_waits.get() == LambdaWaits::Unasked {
        let checked = waiting_for_the_outermost(cx, expr, expected, named);
        return crate::retries::after_first(checked);
    }
    let (term, found) = infer_expecting(cx, expr, expected, named, false)?;
    inferred_against(cx, expr, (term, found), expected, named)
}

/// [`fallback_inferred`] of an application in no other: a lambda in it that
/// fails where it is, inside another that is tried so, fails that one, which
/// is checked again after its own application's expected type. Held at every
/// level instead, `n` nested lambdas are checked 2^n times: a handler's proof
/// by one law for each of its seven steps took 1,579 million steps (SW-8584).
///
/// An outer lambda whose trial succeeded by holding an inner one can have
/// told its application something, so if this fails after a lambda was put
/// off, the application is elaborated once more, holding at every level.
/// That second outcome stands. One more try however many are nested.
///
/// Depth: one. [`fallback_inferred`] calls this only while no lambda waits is
/// set, and it is until this returns.
#[inline(never)]
fn waiting_for_the_outermost(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let snapshot = Box::new(crate::undo::Snapshot::take(cx));
    cx.e.decl.lambda_waits.set(LambdaWaits::Allowed);
    let first = fallback_inferred(cx, expr, expected, named);
    let used = cx.e.decl.lambda_waits.replace(LambdaWaits::Unasked) == LambdaWaits::Used;
    let failed = match first {
        Err(e) if used && !crate::undo::fatal(&e) => e,
        first => return first,
    };
    let failed = snapshot.restore_with(cx, failed);
    let _noted = crate::progress::retrying(cx.e, &failed);
    let fired = crate::retries::fire(
        crate::retries::Site::LambdasHeld,
        Some(expr.span()),
        &failed,
    );
    cx.e.decl.lambda_waits.set(LambdaWaits::Never);
    let again = fallback_inferred(cx, expr, expected, named);
    cx.e.decl.lambda_waits.set(LambdaWaits::Unasked);
    fired.outcome(&again);
    again
}

/// [`fallback_inferred`] once `expr` is inferred as `term` of type `found`:
/// compared with `expected`. Out of line, so that the frame an inferred
/// application stands on doesn't hold the comparison's locals.
#[inline(never)]
pub(super) fn inferred_against(
    cx: &mut Ctx,
    expr: &Expr,
    (term, found): (Term, Value),
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let (term, found) = insert(cx, term, found)?;
    name_unknown(cx, &found, named)?;
    if let Some(term) = decide_to_bool(cx, expr, &term, &found, expected)? {
        return Ok(term);
    }
    if matches!(force(&cx.g(), expected.clone())?, Value::Sort(Sort::Prop))
        && let Some(prop) = bool_as_prop(cx, expr, &term, &found)?
    {
        return Ok(prop);
    }
    if as_named(cx, &found, expected, named)? {
        return Ok(term);
    }
    let compared = if matches!(expr, Expr::App(..)) {
        crate::queue::framed(
            cx,
            |cx| compare_named(cx, term, &found, expected, Some(named)),
            |_| CallFrame {
                expr: expr.clone(),
                found: found.clone(),
                expected: expected.clone(),
            },
        )
    } else {
        compare_named(cx, term, &found, expected, Some(named))
    };
    if compared.is_err() {
        crate::unavoidable::note_another_type(cx, expr, &found, expected);
    }
    compared
}

/// Whether `found` unifies with the expected type as written, `named`,
/// where it didn't with `expected`, `named` computed: `found` a call with
/// an unknown argument and `named` a call of another definition defined as
/// one of the same (`ReadsIn ?inv ?p ?spec` against `Reads starting
/// Written`), whose arguments say what the unknowns are, where the two
/// computed to `∀`s don't (`?inv.holds m` against `Unit`; SW-3534,
/// [`crate::unify::unify_abbreviation`]). Tried only in that case and
/// after `expected` failed, so a comparison that succeeded before solves
/// what it did.
pub(super) fn as_named(
    cx: &mut Ctx,
    found: &Value,
    expected: &Value,
    named: &Value,
) -> Result<bool> {
    if !matches!(named, Value::Call(..))
        || !crate::unify::abbreviation_meets(&cx.u(), found, named)?
        || crate::undo::unify(cx, found, expected)?
    {
        return Ok(false);
    }
    let met = crate::undo::transaction(cx, |cx| {
        let same = crate::unify::unify_abbreviation(&cx.u_typed(), cx.level(), found, named)?;
        Ok(same.unwrap_or(false).then_some(()))
    })?;
    Ok(met.is_some())
}

/// A call's last comparison with its expected type, as an error frame
/// (D2091): the awaiting and negative-argument notes of [`fallback`], also
/// for a comparison that waits and fails later.
pub(super) struct CallFrame {
    expr: Expr,
    found: Value,
    expected: Value,
}

impl crate::queue::ErrorFrame for CallFrame {
    fn map(&self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        if e.code != "E-TYPE-MISMATCH" {
            return e;
        }
        let (expr, found, expected) = (&self.expr, &self.found, &self.expected);
        let e = awaiting_note(cx, e, expr, found, expected);
        extra_negative_argument_note(cx, e, expr, found, expected)
    }
}

/// An application whose last argument is an unbracketed negative argument
/// (`k x -1`), checked against a function type, where the application itself
/// isn't a function: the `-1` was meant as a subtraction, or the function has
/// one parameter fewer than the call supposes (D1467). The error is a
/// mismatch at the result, not `E-NOT-A-FUNCTION`, so it gets the same note.
pub(super) fn extra_negative_argument_note(
    cx: &Ctx,
    e: Diagnostic,
    expr: &Expr,
    found: &Value,
    expected: &Value,
) -> Diagnostic {
    let g = cx.g();
    let is_function =
        |v: &Value| matches!(force(&g, v.clone()), Ok(Value::Pi(_, Icit::Explicit, ..)));
    if !is_function(expected) || is_function(found) {
        return e;
    }
    let Some(Arg::Explicit(last) | Arg::NamedExplicit(_, last)) = spine(expr).1.last().copied()
    else {
        return e;
    };
    match negative_argument_note(last) {
        Some(note) => e.with_note(note),
        None => e,
    }
}

/// [`infer`]s the application `expr`, which is checked against `expected`
/// afterwards: a lambda argument that fails where its type has unknowns is
/// checked again after the application's type is compared with `expected`
/// (`apply_args_postponing`). Its result type may depend on the arguments, so it
/// couldn't be compared first (`propagate`): `List.mapCong _ _ xs (x => …)`
/// against `List.map f xs = List.map g xs`.
///
/// With `hold_lambdas`, every lambda argument whose type still has unknowns
/// is checked after that comparison, not tried in place first: the call's
/// type couldn't be compared before its other arguments fixed the unknowns
/// applied in it ([`applies_unknown`]), and its lambdas need what the
/// comparison then fixes. A call whose last argument is an implicit given
/// by name is only inferred, so it holds nothing (`[j := …]` goes before
/// the explicit arguments).
pub(super) fn infer_expecting(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
    hold_lambdas: bool,
) -> Result<(Term, Value)> {
    let Some(outer) = expecting(cx, expr, expected, named, hold_lambdas)? else {
        return infer(cx, expr);
    };
    let result = infer(cx, expr);
    expected_before(cx, outer);
    result
}

/// Notes what is expected of the call `expr`, for [`infer_expecting`], where
/// that is of use, and gives what was noted before. Out of line, as is
/// [`expected_before`]: nested calls stand on the frame between them.
#[inline(never)]
fn expecting(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
    hold_lambdas: bool,
) -> Result<Option<Box<Option<AppExpected>>>> {
    let key = match spine(expr).1.last() {
        Some(Arg::Explicit(last) | Arg::NamedExplicit(_, last)) => {
            std::ptr::from_ref(*last) as usize
        }
        _ => return Ok(None),
    };
    if matches!(
        force(&cx.g(), expected.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(None);
    }
    // Keyed by address, which is safe because `expr` is borrowed for as
    // long as the key is set: no other syntax can be at that address
    // meanwhile (docs/proposals/syntax-node-ids.md §2).
    let outer = (cx.e.decl.app_expected).replace(Some(AppExpected {
        key,
        expected: expected.clone(),
        named: named.clone(),
        hold_lambdas,
    }));
    Ok(Some(Box::new(outer)))
}

/// What was noted before [`expecting`], noted again.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn expected_before(cx: &mut Ctx, outer: Box<Option<AppExpected>>) {
    *cx.e.decl.app_expected.borrow_mut() = *outer;
}

/// Whether what `found`, a proposition that is a function once its name is
/// opened (`after.Fits`, `a ≠ b`), gives in the end is evidently another kind
/// of thing than `expected`: then nobody forgot an argument.
fn proves_other(cx: &Ctx, found: &Value, expected: &Value) -> Result<bool> {
    #[derive(PartialEq)]
    enum Kind {
        Equation,
        Data(stitchwort_core::DataId),
        Call(stitchwort_core::DefId),
    }
    let g = cx.g();
    let kind = |value: &Value| match value {
        Value::Eq(..) => Some(Kind::Equation),
        Value::Data(d, _) => Some(Kind::Data(*d)),
        Value::Neutral(Head::Def(id), _) => Some(Kind::Call(*id)),
        _ => None,
    };
    let mut level = cx.level();
    let mut found = force(&g, found.clone())?;
    while let Value::Pi(_, _, _, cod, binder) = found {
        found = force(&g, cod.open(&g, level, binder)?)?;
        level += 1;
    }
    Ok(match (kind(&found), kind(&force(&g, expected.clone())?)) {
        (Some(found), Some(expected)) => found != expected,
        _ => false,
    })
}

/// A call that is still a function where something else is expected (a
/// partial application, or a call with parameters left out): the note
/// names what it's waiting for (docs/proposals/named-arguments.md §6.3).
pub(super) fn awaiting_note(
    cx: &Ctx,
    e: Diagnostic,
    expr: &Expr,
    found: &Value,
    expected: &Value,
) -> Diagnostic {
    let g = cx.g();
    let is_function =
        |v: &Value| matches!(force(&g, v.clone()), Ok(Value::Pi(_, Icit::Explicit, ..)));
    if !is_function(found)
        || (crate::goals::is_prop_call(&g, found)
            && proves_other(cx, found, expected).unwrap_or(false))
        || is_function(expected)
        || matches!(
            force(&g, expected.clone()),
            Ok(Value::Neutral(Head::Meta(_), _))
        )
    {
        return e;
    }
    let Ok(sig) = crate::named::signature(cx, found) else {
        return e;
    };
    let explicit: Vec<&crate::named::Param> = (sig.params.iter())
        .filter(|p| p.icit == Icit::Explicit)
        .collect();
    let named: Vec<String> = (explicit.iter())
        .filter(|p| !p.name.is_empty() && &*p.name != "_" && !p.name.starts_with('%'))
        .map(|p| format!("`{}`", p.name))
        .collect();
    let waiting = if named.len() == explicit.len() && !named.is_empty() {
        crate::named::list(named)
    } else if explicit.len() == 1 {
        "one more argument".to_string()
    } else {
        format!("{} more arguments", explicit.len())
    };
    let filled = crate::defaults::filled_by_call(cx, expr);
    let filled = if filled.is_empty() {
        String::new()
    } else {
        format!("; {}", filled.join("; "))
    };
    e.with_note(format!(
        "this expression is a function still waiting for {waiting}{filled}"
    ))
}

/// Where a `Bool` is expected, a proposition with a decision procedure is
/// decided, as Lean's `decide` coercion does: `term : Prop` becomes
/// `Decidable.holds {term} decision`, so `List.filter (n => n <= k) xs`
/// works. `None` (nothing done) unless `expected` is the library's `Bool`
/// and `found` is `Prop`, so other comparisons don't pay for it. A
/// condition (`if c`, `&&` …) whose `Bool` reading is being tried isn't
/// decided here: its proposition reading decides it (`logic::condition`).
///
/// A proposition that holds a queued check's placeholder not filled yet
/// isn't decided until it is (D2035): which procedure decides it depends on
/// what the placeholder turns out to be, so the choice waits, as instance
/// search waits for an unknown (invariant 8, docs/proposals/postponement.md
/// §5.10). In `let check := r => 3 ∈ r.items; check b`, the `.items` waits
/// for `r`'s type, which only `check b` fixes; then `check b` is decided.
pub(super) fn decide_to_bool(
    cx: &mut Ctx,
    expr: &Expr,
    term: &Term,
    found: &Value,
    expected: &Value,
) -> Result<Option<Term>> {
    if cx.e.decl.condition.get() == std::ptr::from_ref(expr) as usize
        || !matches!(force(&cx.g(), found.clone())?, Value::Sort(Sort::Prop))
    {
        return Ok(None);
    }
    if !matches!(force(&cx.g(), expected.clone())?,
        Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::Bool, d))
    {
        return Ok(None);
    }
    match decide_or_wait(cx, expr.span(), term, expected, Depth::Value) {
        Ok(term) => Ok(Some(term)),
        Err(error) => Err(effectful_equation_note(cx, expr, term, error)?),
    }
}

/// An error from deciding `a = b` (or `a != b`) where the sides are a
/// computation type: `=` compares values, but a computation performs an
/// effect, so the error points at the operator and says to bind it first
/// (SW-6191). Shared with an `if` condition's proposition reading
/// (`logic::decided`).
pub(crate) fn effectful_equation_note(
    cx: &Ctx,
    expr: &Expr,
    term: &Term,
    mut error: Diagnostic,
) -> Result<Diagnostic> {
    let Expr::Binary(op @ (BinOp::Eq | BinOp::Ne(_)), left, right, at) = expr else {
        return Ok(error);
    };
    // `a != b` is `Not (a = b)`, so the equation is under the `Not`.
    let eq = if let eq @ Term::Eq(..) = term.strip_loc() {
        eq
    } else {
        let (head, args) = term.spine();
        match (head, args.as_slice()) {
            (Term::Def(not), [eq]) if Some(*not) == cx.g().env.registry().def(Builtin::Not) => {
                eq.strip_loc()
            }
            _ => return Ok(error),
        }
    };
    let Term::Eq(Some(ty), ..) = eq else {
        return Ok(error);
    };
    let ty = cx.eval(ty)?;
    if !effects::is_comp_type(cx, &ty)? {
        return Ok(error);
    }
    let op = crate::numbers::op_text(*op);
    // The side written as a computation call, so the note can quote it.
    let note = if effects::passed_operand(cx, left)? {
        let side = crate::queue::syntax(left);
        let other = crate::queue::syntax(right);
        format!(
            "`{side}` is a computation (`{}`): it performs an effect, not a value to compare. \
             Bind it first, `let m := {side}`, then compare `m {op} {other}`",
            cx.show(&ty)
        )
    } else if effects::passed_operand(cx, right)? {
        let side = crate::queue::syntax(right);
        let other = crate::queue::syntax(left);
        format!(
            "`{side}` is a computation (`{}`): it performs an effect, not a value to compare. \
             Bind it first, `let m := {side}`, then compare `{other} {op} m`",
            cx.show(&ty)
        )
    } else {
        format!(
            "a side is a computation (`{}`): it performs an effect, not a value to compare. \
             Bind it first, `let m := …`, then compare the bound value",
            cx.show(&ty)
        )
    };
    error.labels.clear();
    let error = error
        .with_label(*at, format!("this `{op}` compares values"))
        .with_note(note);
    Ok(effects::marked_unrun(cx, &ty, error))
}

/// Where [`decision_blocker`] looks for a placeholder.
#[derive(Clone, Copy)]
pub(crate) enum Depth {
    /// In the proposition's value, through its variables and calls (D2035:
    /// `check b`, with `check := r => 3 ∈ r.items`).
    Value,
    /// In the proposition as written: an operand that is itself a
    /// placeholder (a literal waiting for its type). Computes nothing (an
    /// operand's value may be costly: `bananasBySequence 50 buyers`).
    Written,
}

/// The proposition `term`, written at `span`, decided as a `Bool`
/// (`expected`): at once, or, while it holds what its decision can't be
/// made from yet ([`decision_blocker`]), as a queued [`Decide`] that waits
/// for it (D2035; step 4.3).
pub(crate) fn decide_or_wait(
    cx: &mut Ctx,
    span: Span,
    term: &Term,
    expected: &Value,
    depth: Depth,
) -> Result<Term> {
    let Some(blocker) = decision_blocker(cx, term, depth)? else {
        return decided(cx, span, term);
    };
    // Reported only if it is what nothing unblocks, which it never is while
    // the check its placeholder stands for waits (§5.9).
    let error = Diagnostic::cannot_infer("can't decide this proposition yet")
        .with_label(span, "it holds a value whose type isn't known here");
    let decide = Decide {
        span,
        term: term.clone(),
        depth,
    };
    crate::queue::queue(
        cx,
        Rc::new(decide),
        crate::queue::on(blocker),
        expected.clone(),
        error,
    )
}

/// What the decision of the proposition `term` has to wait for, if
/// anything: a placeholder in it that its check hasn't filled (a `.field`
/// or a number literal waiting for its type), or the dictionary of an
/// operator in it that wasn't found where the operator was written and
/// can't be found yet (its type isn't known: a number group built at an
/// unknown type, K4). The decision is chosen from the proposition's form
/// (a relation through a dictionary is decided by its paired decider, a
/// call such as `Nat.lessThan` by the search, and the standard decisions
/// become their comparisons, `Nat.leq (Succ m) n`), so it is made only
/// once that form is the one the operator has when its type is known at
/// once (§5.10, invariant 8). Dictionaries whose types are known by now
/// are found here.
pub(crate) fn decision_blocker(cx: &Ctx, term: &Term, depth: Depth) -> Result<Option<usize>> {
    let placeholder = match depth {
        Depth::Value => crate::queue::unfilled_in(cx, &cx.eval(term)?)?,
        Depth::Written => crate::queue::unfilled_in_term(cx, term)?,
    };
    if let Some(placeholder) = placeholder {
        return Ok(Some(placeholder));
    }
    let e = cx.e;
    // The noted dictionaries are kept once found: none unfound, nothing to
    // look for (and nothing to read back).
    if (e.attempt.operator_dictionaries.borrow().keys()).all(|m| cx.g().meta_solution(*m).is_some())
    {
        return Ok(None);
    }
    // At `Depth::Value`, through the proposition's variables as for the
    // placeholders: in `let big := e => e.snd > 1; … (big x: Bool)`, the
    // `>`'s dictionary is in `big`'s value, not in `big x` as written, and a
    // decision made before it is found goes through it, unknown, as
    // `Ord.decLessThan [?d]`, which isn't the comparison the same `>`
    // written with its type known is decided as (SW-5238).
    let unsolved = || -> Result<Vec<usize>> {
        let zonked = match depth {
            Depth::Value => {
                let value = cx.quote_folded(&cx.eval(term)?)?;
                e.zonk_keeping(&value, cx.level(), &|_| true)?
            }
            Depth::Written => e.zonk_keeping(term, cx.level(), &|_| true)?,
        };
        let noted = e.attempt.operator_dictionaries.borrow();
        Ok(zonked
            .subterms()
            .filter_map(|(t, _)| match t {
                Term::Meta(m) if noted.contains_key(m) && cx.g().meta_solution(*m).is_none() => {
                    Some(*m)
                }
                _ => None,
            })
            .collect())
    };
    let waiting = unsolved()?;
    if waiting.is_empty() {
        return Ok(None);
    }
    e.solve_ready_instances_keeping(&[], Some(&waiting))?;
    Ok(unsolved()?.first().copied())
}

/// A proposition's decision into a `Bool`, waiting for a placeholder in it
/// ([`decide_to_bool`]). It keeps the proposition's term, elaborated before
/// it waited: the term doesn't change with what the placeholder becomes,
/// only the decision does, and the placeholder in it is written as its
/// check's term when the declaration is zonked (invariant 6).
pub(super) struct Decide {
    span: Span,
    term: Term,
    depth: Depth,
}

impl crate::queue::Check for Decide {
    fn display(&self, cx: &Ctx) -> Option<String> {
        // The proposition, as written where a `Bool` is expected.
        Some(cx.show(&cx.eval(&self.term).ok()?))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        // Something it still can't be decided from: wait on that.
        if let Some(blocker) = decision_blocker(cx, &self.term, self.depth)? {
            return Ok(crate::queue::Resumed::Waiting(crate::queue::on(blocker)));
        }
        // With what it waited for written in (a literal's number, not its
        // placeholder applied), so the decision sees the operands it would
        // have seen had nothing waited: `bind::decide` binds an operand
        // that isn't a literal or a variable. (After the operators are
        // specialised: that reads their dictionaries' unknowns.)
        let term = (cx.e.specialise_operators(&self.term, cx.level())?)
            .unwrap_or_else(|| self.term.clone());
        let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
        Ok(crate::queue::Resumed::Done(decided(cx, self.span, &term)?))
    }
}

/// A decision procedure for the proposition `prop`, written at `span`,
/// where the decision itself is needed as a term (`if`'s branches, or `b`
/// in `a && b`, using its proof): found at once, or, while the proposition
/// holds what its decision can't be made from yet ([`decision_blocker`]),
/// a placeholder of type `Decidable prop` that a queued [`DecideTerm`]
/// fills once it can be (step 4.3).
pub(crate) fn decision_or_wait(
    cx: &mut Ctx,
    span: Span,
    prop: &Term,
    depth: Depth,
) -> Result<crate::bind::Decision> {
    let Some(blocker) = decision_blocker(cx, prop, depth)? else {
        return crate::bind::decide(cx, prop);
    };
    let decidable = builtin_data(cx, Builtin::Decidable)?;
    let ty = Value::Data(decidable, vec![cx.eval(prop)?].into());
    let error = Diagnostic::cannot_infer("can't decide this proposition yet")
        .with_label(span, "it holds a value whose type isn't known here");
    let check = DecideTerm {
        term: prop.clone(),
        depth,
    };
    let placeholder =
        crate::queue::queue(cx, Rc::new(check), crate::queue::on(blocker), ty, error)?;
    Ok(crate::bind::Decision::Plain(placeholder))
}

/// A decision procedure waiting for what its proposition holds
/// ([`decision_or_wait`]), as [`Decide`] waits for its `Bool`.
pub(super) struct DecideTerm {
    term: Term,
    depth: Depth,
}

impl crate::queue::Check for DecideTerm {
    fn display(&self, cx: &Ctx) -> Option<String> {
        Some(format!(
            "(decision of {})",
            cx.show(&cx.eval(&self.term).ok()?)
        ))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        if let Some(blocker) = decision_blocker(cx, &self.term, self.depth)? {
            return Ok(crate::queue::Resumed::Waiting(crate::queue::on(blocker)));
        }
        let term = (cx.e.specialise_operators(&self.term, cx.level())?)
            .unwrap_or_else(|| self.term.clone());
        let term = cx.e.zonk_keeping(&term, cx.level(), &|_| true)?;
        let decision = crate::bind::decide(cx, &term)?.term(cx)?;
        Ok(crate::queue::Resumed::Done(decision))
    }
}

/// [`decide_to_bool`]'s decision of `term`, a proposition written at `span`,
/// as a `Bool`.
///
/// An `E-AUTO-NONE` from deciding it is adjusted for this position: its
/// labels are cleared and its first note overwritten with the one about a
/// `Bool` being expected here, keeping any notes after it (a variable's,
/// added below), and it gets the label at `span`.
pub(super) fn decided(cx: &mut Ctx, span: Span, term: &Term) -> Result<Term> {
    // Its operators as they are once their dictionaries are known
    // ([`decision_blocker`]).
    let specialised = cx.e.specialise_operators(term, cx.level())?;
    let term = specialised.as_ref().unwrap_or(term);
    let decision = match crate::bind::decide(cx, term) {
        Ok(decision) => decision,
        Err(mut e) if e.code == "E-AUTO-NONE" && !e.notes.is_empty() => {
            e.labels.clear();
            e.notes[0] = "a `Bool` is expected here, and a proposition is turned into one only \
                          if it has a decision procedure: an `instance` returning `Decidable …`"
                .into();
            if let Term::Var(ix) = term.strip_loc()
                && let Some(level) = cx.names.len().checked_sub(ix + 1)
            {
                if cx.names[level].starts_with('%') {
                    // A variable the compiler made (holding what an operation
                    // run first returned) has no name to show.
                    e.message = "no way to decide this proposition".into();
                } else {
                    // A written variable standing for a proposition where a
                    // `Bool` is wanted: usually a lambda's result, left a
                    // `Prop` because nothing annotated it.
                    e = e.with_note(
                        "if this variable comes from a comparison such as `<` in a lambda \
                         written without its result type, it is a `Prop`, since nothing asked \
                         for a `Bool`: annotate it, `n => (9 < n: Bool)`",
                    );
                }
            }
            return Err(e.with_label(span, "this is a proposition, and nothing decides it"));
        }
        Err(e) => return Err(e),
    };
    decision.into_bool(cx, term.clone())
}

/// `term`, of type `found`, where `expected` is expected.
pub(crate) fn compare(cx: &mut Ctx, term: Term, found: &Value, expected: &Value) -> Result<Term> {
    compare_named(cx, term, found, expected, None)
}

/// [`compare`], where `named` is `expected` as written, before it was
/// forced, if the caller has it. Then, when everything else has failed,
/// `found` and `named` that are calls of one definition are compared by
/// their arguments, solving the unknowns that stand for whole arguments
/// ([`crate::unify::unify_by_unknown_arguments`]): `Is ?doc shape`
/// against `Is (Nest 2 x) shape`, with `Is` a `∀` over a computation on
/// `doc`, where `?doc` blocks one unfolding while the other computes, so
/// comparing the unfoldings can't solve it.
pub(super) fn compare_named(
    cx: &mut Ctx,
    term: Term,
    found: &Value,
    expected: &Value,
    named: Option<&Value>,
) -> Result<Term> {
    let term = compare_as_is(cx, term, found, expected, named)?;
    // A computation given as it is, where one is expected: whatever its row
    // has may run there (`L-UNUSED-ABILITY`).
    effects::note_passed(cx, found, expected);
    Ok(term)
}

/// [`compare_named`], without noting anything for lints.
pub(super) fn compare_as_is(
    cx: &mut Ctx,
    term: Term,
    found: &Value,
    expected: &Value,
    named: Option<&Value>,
) -> Result<Term> {
    if unifies_with_instances(cx, found, expected)? {
        return Ok(term);
    }
    // An effectful function whose row lists the same abilities in a
    // different order, or a total one where a partial one is expected.
    if let Some(term) =
        crate::undo::transaction(cx, |cx| effects::coerce(cx, &term, found, expected))?
    {
        return Ok(term);
    }
    // A computation type over a row unknown, against a type that may yet
    // compute to a `Comp`: decided later (docs/proposals/effect-polymorphism.md
    // §5.C.1, step 5).
    if crate::rows::postpone(cx, found, expected)? {
        return Ok(term);
    }
    // A `match` not lifted yet, against the same `match` elsewhere (a
    // finished helper's call): compared again once it is lifted.
    if crate::lift::await_helpers(cx, found, expected, crate::lift::Failure::Mismatch)? {
        return Ok(term);
    }
    let with_hole = holds_written_hole(cx, found, expected);
    if with_hole
        && (cx.e.decl.last_check).by_arguments()
        && crate::undo::unify_solving_arguments(cx, found, named.unwrap_or(expected))?
    {
        crate::pass_rules::note(crate::pass_rules::Rule::LastCompared);
        return Ok(term);
    }
    // A comparison stuck only on what the postponement queue still has to
    // settle (a placeholder not filled yet, an unknown a queued check waits
    // on): it waits for it (docs/proposals/postponement.md, stage 6).
    if crate::queue::compare_waiting(cx, found, expected, crate::queue::Failure::Mismatch)? {
        if with_hole {
            cx.e.decl.last_check.note_compared(cx.span);
        }
        return Ok(term);
    }
    if let Some(term) = cx.along_match_equation(&term, found, expected)? {
        return Ok(term);
    }
    if let Some(named) = named
        && crate::undo::unify_by_unknown_arguments(cx, found, named)? == ByUnknown::Same
    {
        return Ok(term);
    }
    // A function left as `_` and applied in the expected type to a variable
    // that was in scope where it was written (`∀ (kk: k) => ?compareTime key
    // kk ≤ bound`, for a lemma's `cheap` argument): the call it is an
    // argument of (`≤`) is stuck on it, so unfolding the two calls never
    // says what it is, but their arguments do. Last, so that no comparison
    // that succeeded before is solved another way; and only for that shape,
    // which no pattern solves, so that a comparison that fails here and is
    // made again once more is known (a lambda held for later) still is.
    // The function is read off `found` as it computes, so it may be an
    // unfolding (`x => Some (x + 1)`) where the call's arguments as written
    // would have said `next` in a second pass ([`holes_by_arguments`]).
    if (applies_to_own_scope(cx, expected)? || applies_to_own_scope(cx, found)?)
        && crate::undo::unify_reading_arguments(cx, found, expected)?
    {
        return Ok(term);
    }
    if record_by_arguments(cx, found, expected)? {
        return Ok(term);
    }
    if let Some(named) = named
        && proof_by_thunks(cx, found, named)?
    {
        return Ok(term);
    }
    if container_by_value(cx, found, expected)? {
        return Ok(term);
    }
    if waits_for_repeated(cx, found, expected)? {
        return Ok(term);
    }
    if with_hole {
        cx.e.decl.last_check.note_compared(cx.span);
    }
    compare_failed(cx, term, found, expected)
}

/// Whether `found` or `expected` holds an argument written `_` with no solution
/// yet, for [`LastCheck::note_compared`](crate::last_check::LastCheck::note_compared).
fn holds_written_hole(cx: &Ctx, found: &Value, expected: &Value) -> bool {
    let written = cx.e.attempt.written_holes.borrow();
    !written.is_empty()
        && [found, expected].into_iter().any(|side| {
            super::unknowns_in(cx, side).is_some_and(|unknowns| {
                (unknowns.iter()).any(|(m, solution)| solution.is_none() && written.contains(m))
            })
        })
}

/// Whether `found` and `expected` differ only in what an unknown is applied
/// to on both sides (`Nat → ?r n` against `(x: Nat) → ?r x`), which is then
/// compared once the unknown is known: it may ignore its argument (`?r := _
/// => Nat`, SW-9270). Only where the definition has failed for good without,
/// since a comparison that fails here may be made again once more is known
/// ([`crate::last_check`]).
#[inline(never)]
fn waits_for_repeated(cx: &mut Ctx, found: &Value, expected: &Value) -> Result<bool> {
    let g = cx.g();
    let shared = within_read_steps(&g, || {
        crate::unify::applied_on_both_sides(&cx.u_typed(), cx.level(), found, expected)
    })?;
    let Some(shared) = shared.filter(|shared| !shared.is_empty()) else {
        return Ok(false);
    };
    if !cx.e.decl.last_check.waits_for_shared() {
        return Ok(false);
    }
    crate::queue::compare_waiting_for(cx, found, expected, &shared)
}

/// Whether `found` and `expected` are equal once an unknown container `?f`
/// applied to a type is the one type of the other side that takes one
/// ([`crate::unify::unify_container`]): only where the definition fails
/// without and has nothing else to try, since what is solved so may not be
/// what a later argument would say ([`crate::further`], SW-5313).
fn container_by_value(cx: &mut Ctx, found: &Value, expected: &Value) -> Result<bool> {
    let g = cx.g();
    let applied = |v: &Value| -> Result<bool> {
        Ok(
            matches!(force(&g, v.clone())?, Value::Neutral(Head::Meta(_), spine) if !spine.is_empty()),
        )
    };
    let one = |v: &Value| -> Result<bool> {
        Ok(matches!(force(&g, v.clone())?, Value::Data(_, args) if args.len() == 1))
    };
    if !(applied(expected)? && one(found)? || applied(found)? && one(expected)?) {
        return Ok(false);
    }
    let steps = crate::known_arms::steps(cx.e);
    let further = &cx.e.decl.further;
    if further.allowed_alone(cx.span, steps, u64::MAX).is_none() {
        return Ok(false);
    }
    let same = crate::undo::transaction(cx, |cx| {
        let same = crate::unify::unify_container(&cx.u_typed(), cx.level(), found, expected)?;
        Ok(same.then_some(()))
    })?
    .is_some();
    let took = crate::known_arms::steps(cx.e) - steps;
    cx.e.decl.further.tried(cx.span, same, took);
    Ok(same)
}

/// Whether `found` and `expected`, whose comparison failed, are equal once
/// an unknown record is read off the arguments of two calls of one
/// definition, solving it. `rows.filter (r => c.holds r)` with `c` unknown,
/// against the same with a condition written out: `holds` reads a field of
/// the record, `c.truth r`, which no pattern solves from what the field of
/// a record written out has computed to, and the calls `?c.holds r` and
/// `written.holds r` say what `c` is (SW-8473).
///
/// Another record may do as well (one with another `pieces`, which `holds`
/// doesn't read), so this is asked last, once nothing that waits can say
/// more, and not in an argument that is checked again with more known if it
/// fails here ([`HolesRetry::Deferred`]): what was accepted without it is
/// elaborated as it was. A dictionary still to be found is no such unknown:
/// its instance is searched for, not read off.
#[inline(never)]
fn record_by_arguments(cx: &mut Ctx, found: &Value, expected: &Value) -> Result<bool> {
    let mut records = unknown_records(cx, expected)?;
    records.extend(unknown_records(cx, found)?);
    if records.is_empty() {
        return Ok(false);
    }
    if cx.e.decl.holes_retry.get() == HolesRetry::Deferred {
        cx.e.decl.holes_retry_skipped.set(true);
        return Ok(false);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let same = compared_aside(cx, |cx| {
        crate::undo::unify_solving_arguments(cx, found, expected)
    })?;
    if same
        && records
            .iter()
            .any(|(m, _)| cx.g().meta_solution(*m).is_some())
    {
        return Ok(true);
    }
    snapshot.restore(cx);
    Ok(false)
}

/// `compare` on steps of its own: the comparison it is tried after has failed
/// already, so what a caller makes of that must not become running out.
pub(super) fn compared_aside(
    cx: &mut Ctx,
    compare: impl FnOnce(&mut Ctx) -> Result<bool>,
) -> Result<bool> {
    let g = cx.g();
    match within_read_steps(&g, || compare(cx)) {
        Err(e) if crate::undo::recoverable(cx, &e) => {
            crate::undo::recovered(cx);
            Ok(false)
        }
        same => Ok(same?.unwrap_or(false)),
    }
}

/// Whether `found` and `named`, whose comparison failed, are one proposition
/// about a program, an unknown one in one of them:
/// `Sql.Steps Any (() => counted id)` against `Sql.Steps ?rule ?service`, each
/// program moved into the row `Sql.Steps` takes
/// ([`crate::unify::unify_by_unknown_thunks`]). Where a program is followed to
/// its first step the two don't compute to anything alike, and the arguments
/// say what the program is (SW-8812).
///
/// Of propositions only, so that no program is worked out so, and asked last
/// and not in an argument checked again with more known, as
/// [`record_by_arguments`] is.
#[inline(never)]
fn proof_by_thunks(cx: &mut Ctx, found: &Value, named: &Value) -> Result<bool> {
    if !crate::goals::is_prop_call(&cx.g(), found) || !crate::goals::is_prop_call(&cx.g(), named) {
        return Ok(false);
    }
    if cx.e.decl.holes_retry.get() == HolesRetry::Deferred {
        cx.e.decl.holes_retry_skipped.set(true);
        return Ok(false);
    }
    compared_aside(cx, |cx| {
        crate::undo::unify_by_unknown_thunks(cx, found, named)
    })
}

/// The unsolved unknowns in `ty` that stand for a record of data and aren't
/// an `auto` argument still to be found, each as `ty` first has it, with what
/// it is applied to, unless that is under a binder.
pub(super) fn unknown_records(cx: &Ctx, ty: &Value) -> Result<Vec<(usize, Option<Term>)>> {
    // The read-back may compute a huge number until its allowance ends.
    if cx.metas().metas.borrow().is_empty() {
        return Ok(Vec::new());
    }
    let g = cx.g();
    let term = quote_folded(&g, cx.level(), ty)?;
    let mut records = Vec::new();
    for (t, under) in term.subterms() {
        let Term::Meta(m) = t.spine().0 else {
            continue;
        };
        if records.iter().any(|(r, _)| r == m) || g.meta_solution(*m).is_some() {
            continue;
        }
        let Some((ty, _)) = cx.metas().meta_type(*m) else {
            continue;
        };
        let record = matches!(force(&g, ty)?, Value::Data(d, _) if g.data(d).eta());
        let searched = (cx.e.attempt.obligations.borrow().iter())
            .any(|ob| matches!(ob.meta.spine().0, Term::Meta(o) if o == m));
        if record && !searched {
            records.push((*m, (under == 0).then(|| t.clone())));
        }
    }
    Ok(records)
}

/// Whether `ty` applies an unsolved unknown to a variable of the scope it
/// was made in, as an argument given after it was made (`?f key kk`, for a
/// `_` of function type written with `key` in scope, which is `?f … key …
/// key kk` in full).
pub(super) fn applies_to_own_scope(cx: &Ctx, ty: &Value) -> Result<bool> {
    // As in [`unknown_records`].
    if cx.metas().metas.borrow().is_empty() {
        return Ok(false);
    }
    let g = cx.g();
    let term = quote_folded(&g, cx.level(), ty)?;
    Ok(term.subterms().any(|(t, _)| {
        let (Term::Meta(m), args) = t.spine() else {
            return false;
        };
        if g.meta_solution(*m).is_some() {
            return false;
        }
        let Some((_, scope)) = cx.metas().meta_type(*m) else {
            return false;
        };
        let variable = |a: &&Term| match a.strip_loc() {
            Term::Var(ix) => Some(*ix),
            _ => None,
        };
        scope < args.len()
            && args[scope..].iter().filter_map(variable).any(|ix| {
                args[..scope]
                    .iter()
                    .filter_map(variable)
                    .any(|own| own == ix)
            })
    }))
}

/// [`compare`] once everything it tries has failed: a test fact built
/// from a proof of its reading, where an earlier attempt at the body
/// failed here (`build.rs`), or else the mismatch. Apart from `compare`,
/// whose frame every nested comparison pays for.
#[inline(never)]
pub(super) fn compare_failed(
    cx: &mut Ctx,
    term: Term,
    found: &Value,
    expected: &Value,
) -> Result<Term> {
    // Where a syntax error left a hole, a mismatch that involves it is no
    // error of the program's: the term becomes another error hole, of the
    // type expected, so what flows on stays well typed (the unifier never
    // solves an error hole; docs/proposals/syntax-error-recovery.md §4.2).
    if cx.e.has_error_holes()
        && (crate::Elaborator::mentions_error_hole(cx, found)
            || crate::Elaborator::mentions_error_hole(cx, expected))
    {
        return Ok(crate::goals::error_hole(cx, expected));
    }
    if let Some(term) = crate::build::build(cx, &term, found, expected)? {
        return Ok(term);
    }
    if let Some(term) = decide_results(cx, &term, found, expected)? {
        return Ok(term);
    }
    let site = crate::build::site(cx, found, expected)?;
    // The message shows the types as the failed comparison left them, as it
    // always has: repeat it, keeping what it solved before failing.
    cx.unify(found, expected)?;
    crate::row_joins::note(cx, expected, found)?;
    if let Some(d) = effects::partial_mismatch(cx, found, expected)? {
        return Err(d);
    }
    let d =
        crate::numbers::explain_default(cx, cx.mismatch_of(Some(&term), expected, found), &[found]);
    let d = match force(&cx.g(), expected.clone()) {
        Ok(Value::Sort(_)) => crate::autobind::type_wanted(cx, cx.with_hidden_type_note(&term, d)),
        _ => d,
    };
    let d = crate::hidden_use::noted(cx, &term, expected, d);
    Err(match site {
        crate::build::Site::At(at, fact) => d.with_build(at, fact),
        crate::build::Site::Note(note) => d.with_note(note),
        crate::build::Site::Nothing => d,
    })
}

/// Where a function returning `Bool` is expected, `term`, a function of the
/// same explicit parameters returning a proposition, is decided at each
/// argument: `x … => term x …`, with `term x …` decided as a `Bool` is
/// wherever one is expected ([`decide_or_wait`]), so a named `big := e =>
/// e.snd > 1` in `xs.filter big` gives the term `xs.filter (e => big e)`
/// does, which decides a `Nat` comparison as `Nat.leq` (D3816, Lean's
/// `Decidable.predToBool`, for any number of parameters). Only where the
/// comparison has failed otherwise, so no accepted program changes. `None`
/// unless the types have that shape, with nothing solved; an error if they
/// do but the proposition has no decision procedure.
#[inline(never)]
pub(super) fn decide_results(
    cx: &mut Ctx,
    term: &Term,
    found: &Value,
    expected: &Value,
) -> Result<Option<Term>> {
    let g = cx.g();
    if !matches!(
        (force(&g, found.clone())?, force(&g, expected.clone())?),
        (
            Value::Pi(_, Icit::Explicit, ..),
            Value::Pi(_, Icit::Explicit, ..)
        )
    ) {
        return Ok(None);
    }
    let span = cx.span;
    let mut undecidable = false;
    // The arm of a `match` decided arm by arm (`decide_match.rs`) that
    // nothing decides, as shown, if that is why the decision failed.
    let mut undecided_arm: Option<String> = None;
    let decided = crate::undo::transaction(cx, |cx| {
        let mark = cx.mark();
        let mut names: Vec<Name> = Vec::new();
        let result = (|| -> Result<Option<Term>> {
            let (mut found, mut expected) = (found.clone(), expected.clone());
            while let (
                Value::Pi(x, Icit::Explicit, d1, c1, _),
                Value::Pi(_, Icit::Explicit, d2, c2, _),
            ) = (force(&g, found.clone())?, force(&g, expected.clone())?)
            {
                if !cx.unify(&d1, &d2)? {
                    return Ok(None);
                }
                cx.bind_hidden(x.clone(), (*d1).clone());
                let v = cx.last_var();
                names.push(x);
                found = c1.apply(&g, v.clone())?;
                expected = c2.apply(&g, v)?;
            }
            if !matches!(force(&g, found.clone())?, Value::Sort(Sort::Prop)) {
                return Ok(None);
            }
            // A result `{e} Bool` whose row is still unknown (`List.filter`'s
            // `p`) is a pure `Bool`, as it is for a function that returns one.
            if let Some(result) = effects::unknown_bare_value(cx, &expected)? {
                effects::settle_empty(cx, &expected)?;
                expected = result;
            }
            if !matches!(force(&g, expected.clone())?,
                Value::Data(d, _) if g.env.registry().is_data(Builtin::Bool, d))
            {
                return Ok(None);
            }
            let n = names.len();
            let mut applied = term.shift(&g, n, 0)?;
            for i in (0..n).rev() {
                applied = Term::app(applied, Term::Var(i));
            }
            match decide_or_wait(cx, span, &applied, &expected, Depth::Value) {
                Ok(decided) => Ok(Some(decided)),
                Err(e) if e.code == "E-AUTO-NONE" => {
                    undecidable = true;
                    undecided_arm = e.undecided_arm().map(str::to_string);
                    Ok(None)
                }
                Err(e) => Err(e),
            }
        })();
        cx.reset(mark);
        let Some(mut decided) = result? else {
            return Ok(None);
        };
        for name in names.into_iter().rev() {
            decided = Term::Lam(name, Icit::Explicit, Rc::new(decided), ProofMark::Unknown);
        }
        Ok(Some(decided))
    })?;
    if undecidable {
        let shown = cx.show_term(term);
        let mut error = cx
            .error(
                "E-TYPE-MISMATCH",
                format!("`{shown}` can't be used as a `Bool` test"),
                format!(
                    "a function returning `Bool` is expected, and this has type `{}`: nothing \
                     decides its proposition",
                    cx.show(found)
                ),
            )
            .with_note(
                "where a function returning `Bool` is expected, one returning a proposition is \
                 decided at each argument, but only if the proposition has a decision \
                 procedure: an `instance` returning `Decidable …`",
            )
            .with_note("write the test as a function returning `Bool` instead");
        // A `match` taken apart arm by arm: annotating its result `Bool`
        // would meet the same arm, so the note names the arm instead. Else,
        // where the `match` itself wasn't taken apart, the annotation.
        if let Some(arm) = undecided_arm {
            error = error.with_note(format!(
                "its result is a `match`, decided arm by arm, and nothing decides one of its \
                 arms: `{arm}`"
            ));
        } else if let Some(note) = let_match_note(cx, term, found, expected) {
            error = error.with_note(note);
        }
        return Err(error);
    }
    Ok(decided)
}

/// A note for a transparent `let` whose value is a `match`, met where a
/// function returning `Bool` is expected: nothing annotated its result, so
/// the `match` — checked where it's written — reads as a proposition, which
/// nothing decides. `None` unless `term` is such a `let` and its value's
/// head, under its lambdas, is a `match`. The suggested type is the wanted
/// one, `expected`, with its result `Bool`; if that still has unknowns, one
/// worked out at this span by another attempt, or else the found type with
/// a `Bool` result, which is what the message shows.
pub(super) fn let_match_note(
    cx: &Ctx,
    term: &Term,
    found: &Value,
    expected: &Value,
) -> Option<String> {
    let Term::Var(ix) = term.strip_loc() else {
        return None;
    };
    let level = cx.names.len().checked_sub(ix + 1)?;
    let def = cx.lets[level].as_ref()?;
    if !let_value_heads_match(cx, &def.value) {
        return None;
    }
    let name = cx.show_term(term);
    let bool_ty = Term::Data(builtin_data(cx, Builtin::Bool).ok()?, Vec::new());
    let suggested = |ty: &Value| {
        let ty = cx.quote_folded(ty).ok()?;
        Some(with_bool_result(&ty, &bool_ty))
    };
    let good = suggested(expected)
        .filter(|ty| !mentions_unknown(ty))
        .map(|ty| cx.show_term(&ty));
    if let Some(shown) = &good {
        cx.e.decl
            .bool_result_hints
            .borrow_mut()
            .insert(cx.span, shown.clone());
    }
    let shown = good
        .or_else(|| cx.e.decl.bool_result_hints.borrow().get(&cx.span).cloned())
        .or_else(|| suggested(found).map(|ty| cx.show_term(&ty)))?;
    Some(format!(
        "annotate `{name}` with a `Bool` result, `let {name}: {shown} := …`: its result is a `match`, \
         which is checked where it's written, so it reads as a proposition here"
    ))
}

/// Whether `term` mentions an unknown still to be solved: such a type is no
/// use as the annotation a message suggests.
pub(super) fn mentions_unknown(term: &Term) -> bool {
    term.subterms()
        .any(|(term, _)| matches!(term, Term::Meta(_)))
}

/// A function type, `ty`, with its result `Bool`: what a `let` might be
/// annotated with to make it a test.
pub(super) fn with_bool_result(ty: &Term, bool_ty: &Term) -> Term {
    match ty.strip_loc() {
        Term::Pi(name, icit, dom, body, mark) => Term::Pi(
            name.clone(),
            *icit,
            dom.clone(),
            // Depth: one level per parameter of a function's type, which can
            // be computed (`arrows 5000`): checking the function against it
            // stops at the stack guard first, in larger frames.
            Rc::new(with_bool_result(body, bool_ty)),
            *mark,
        ),
        _ => bool_ty.clone(),
    }
}

/// Whether a `let`'s value, under its lambdas, is headed by a `match`: a
/// lifted helper, or the frozen metavariable standing for one before it is
/// lifted.
pub(super) fn let_value_heads_match(cx: &Ctx, value: &Term) -> bool {
    let mut term = value.strip_loc();
    while let Term::Ann(inner, _) | Term::Lam(_, _, inner, _) = term {
        term = inner.strip_loc();
    }
    let (head, _) = term.spine();
    match head.strip_loc() {
        Term::Def(id) => crate::carry::is_user_match_helper(&cx.g(), *id),
        Term::Meta(m) => {
            cx.e.attempt
                .drafts
                .try_borrow()
                .is_ok_and(|drafts| drafts.iter().any(|d| d.meta == *m && d.local.is_none()))
        }
        _ => false,
    }
}

/// Whether `found` and `expected` unify within [`READ_STEPS`] steps:
/// `None` if that ran out, with nothing solved (as when they don't).
pub(super) fn unify_within_read_steps(
    cx: &mut Ctx,
    found: &Value,
    expected: &Value,
) -> Result<Option<bool>> {
    let g = cx.g();
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut steps = READ_STEPS;
    match g
        .machine
        .budget
        .limited(&mut steps, || cx.unify(found, expected))
    {
        Ok(Some(true)) => Ok(Some(true)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        outcome => {
            snapshot.restore(cx);
            outcome
        }
    }
}

/// Whether `found` and `expected` unify once the dictionaries ready to find
/// are found: `false`, with nothing solved, if there are none or they then
/// don't.
pub(super) fn instances_first(cx: &mut Ctx, found: &Value, expected: &Value) -> Result<bool> {
    Ok(crate::undo::transaction(cx, |cx| {
        if !cx.e.solve_ready_instances()? {
            return Ok(None);
        }
        let found = crate::interfaces::refresh(cx, found)?;
        let expected = crate::interfaces::refresh(cx, expected)?;
        Ok(cx.unify(&found, &expected)?.then_some(()))
    })?
    .is_some())
}

/// Whether `found` and `expected` unify, once the dictionaries they need
/// are found, if that is what was in the way ([`compare`]'s first ways; and
/// a waiting comparison's, resumed, `queue::Comparison`). Nothing is solved
/// if they don't.
pub(crate) fn unifies_with_instances(
    cx: &mut Ctx,
    found: &Value,
    expected: &Value,
) -> Result<bool> {
    match unify_within_read_steps(cx, found, expected)? {
        Some(true) => return Ok(true),
        Some(false) => {}
        // Past the cap, the dictionaries ready to find are found first, if
        // there are any, then the two compared again: a dictionary still to
        // be found, which only search can find, leaves a side stuck on it,
        // and the comparison fails only after reading both sides to the
        // end (day 7's `equationHolds`, SW-6315: `Add.zero` in an
        // `Eq.cong` function, with its type known only by now, against the
        // expected equation computed in full to `Rat` records, 59 M steps
        // to fail, then 1 M with the dictionary found). Only if that fails
        // as well is the comparison done in full, as it was.
        None => {
            if instances_first(cx, found, expected)? {
                return Ok(true);
            }
            if crate::undo::unify(cx, found, expected)? {
                return Ok(true);
            }
        }
    }
    // A dictionary still to be found may be what's in the way (`List.sort xs`
    // against its value for `Nat`): find those whose type is known by now,
    // and compare again (docs/proposals/interfaces.md, "As built (stage 3)").
    // (Read back and computed again: a projection stuck on the dictionary's
    // metavariable takes its step now.)
    // (Or found already, by the application that made it: then a side may
    // still be stuck on it.)
    let ready = cx.e.solve_ready_instances()?;
    if ready
        || (!cx.e.tables.interfaces.is_empty()
            && (crate::interfaces::stuck_on_found(cx, found)?
                || crate::interfaces::stuck_on_found(cx, expected)?))
    {
        let found = crate::interfaces::refresh(cx, found)?;
        let expected = crate::interfaces::refresh(cx, expected)?;
        if crate::undo::unify(cx, &found, &expected)? {
            return Ok(true);
        }
    }
    // A dictionary whose type only this comparison fixes (`List.sumByZero xs`
    // against `List.sumBy xs (x => 0) = 0`: only the expected type says the
    // sum is of `Nat`s). Two calls of one definition are compared by their
    // arguments only if that solves nothing, so the dictionary is compared
    // inside its unfolding (`Add.zero ?add` against `0`), fails, and the
    // types it learnt are undone with the rest. Kept here, they make the
    // dictionary ready to find; all of it is undone unless the comparison
    // then succeeds.
    if !cx.e.tables.interfaces.is_empty()
        && crate::undo::transaction(cx, |cx| {
            cx.unify(found, expected)?;
            if !cx.e.solve_ready_instances()? {
                return Ok(None);
            }
            let found = crate::interfaces::refresh(cx, found)?;
            let expected = crate::interfaces::refresh(cx, expected)?;
            Ok(cx.unify(&found, &expected)?.then_some(()))
        })?
        .is_some()
    {
        return Ok(true);
    }
    Ok(false)
}

/// Checks the application `expr` against `expected`, comparing its result
/// type with `expected` first (§7.2); `None` if that doesn't apply: `expr`
/// isn't an application of a variable or a definition, or its result type
/// depends on the arguments written or isn't known, or doesn't match
/// `expected` (and then nothing has changed). If it applies but the
/// application then fails, everything is undone and the application is
/// elaborated again the old way, with no propagation inside, and that way's
/// result is the answer: so a program rejected before keeps its message
/// (§7.4).
/// `args`, applied to a function of type `ty`, in their parameters' places
/// (`named::plan`), if they match and leave no parameter out: for the
/// speculative walks that elaborate a call as its positional form would be.
pub(crate) fn ordered_args<'a>(
    cx: &Ctx,
    ty: &Value,
    args: &[Arg<'a>],
) -> Result<Option<Vec<Arg<'a>>>> {
    let sig = crate::named::signature(cx, ty)?;
    if crate::named::split(cx, &sig, args)?.is_some() {
        return Ok(None);
    }
    Ok(match crate::named::plan(cx, &sig, args, None) {
        Ok(slots) => crate::named::positional(&slots),
        Err(_) => None,
    })
}

#[inline(never)]
pub(super) fn propagate(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Option<Result<Term>>> {
    // Planned out of line, and applied out of line, so that this frame,
    // which the arguments' checks stand on, holds little more than a
    // pointer to the plan.
    let mut applies = false;
    let Some(mut plan) = propagation_plan(cx, expr, expected, named, &mut applies)? else {
        if applies {
            return Ok(Some(fallback_holding_lambdas(cx, expr, expected, named)));
        }
        return Ok(None);
    };
    let another_way = plan.by_variables || plan.by_arguments;
    match checked_again(cx, another_way, |cx| plan.apply(cx, expr.span(), expected)) {
        Ok(term) => Ok(Some(Ok(term))),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        // Without that rule the call has no plan: put back as it was, it is
        // elaborated exactly as it would be without the rule, inside too, so
        // the rule never rejects a call the ordinary order accepts. (Not
        // `propagate_failed`, which turns off propagation by `_`s inside,
        // which the ordinary order uses: AoC 2020 day 16's `Parse.runsBind
        // range _ secondRead [] _ after …`.)
        Err(first) if plan.by_variables => {
            let Propagation { snapshot, .. } = *plan;
            let first = snapshot.restore_with(cx, first);
            let fired =
                crate::retries::fire(crate::retries::Site::ByVariables, Some(expr.span()), &first);
            let off = &cx.e.decl.no_variable_propagation;
            off.set(off.get() + 1);
            // Depth: one level, as `no_variable_propagation` keeps the call
            // from being planned this way again.
            let result = match propagate(cx, expr, expected, named) {
                Ok(Some(result)) => result,
                Ok(None) => fallback_inferred(cx, expr, expected, named),
                Err(e) => Err(e),
            };
            let off = &cx.e.decl.no_variable_propagation;
            off.set(off.get() - 1);
            Ok(Some(fired.finish(result)))
        }
        Err(first) if plan.by_arguments => {
            let Propagation { snapshot, args, .. } = *plan;
            let first = snapshot.restore_with(cx, first);
            let fired = crate::retries::fire(
                crate::retries::Site::AfterArguments,
                Some(expr.span()),
                &first,
            );
            let noted = cx.e.attempt.branch_errors.borrow().len();
            let result = after_arguments_failed(cx, expr, expected, named);
            Ok(Some(match fired.finish(result) {
                Err(e) if only_reported(&e) && first_says_more(&args, &first, &e) => {
                    Err(crate::undo::wrong_too_noted(cx, first, &e, noted))
                }
                result => result,
            }))
        }
        Err(propagated) => {
            let Propagation {
                args,
                pipes,
                snapshot,
                by_holes,
                by_named,
                ..
            } = *plan;
            let propagated = snapshot.restore_with(cx, propagated);
            let args = with_pipes(&args, &pipes);
            Ok(Some(propagate_failed(
                cx,
                expr,
                (expected, named),
                &args,
                propagated,
                (by_holes, by_named),
            )))
        }
    }
}

/// [`propagate`] for an application whose result type applies one of its
/// unknowns to what another computes ([`applies_unknown`]): inferred, its
/// arguments other than lambdas checked first, then its type compared with
/// `expected`, then its lambdas checked
/// (docs/proposals/parse-proof-library.md §4).
///
/// If that fails, the application is elaborated again the ordinary way,
/// as [`propagate`] would without this rule, with no application inside
/// holding its lambdas: a call this rule doesn't help (a predicate a
/// lambda fixes) is accepted as it was. If both fail, the error is the
/// ordinary way's when the held way's is about the whole call: a first
/// lemma about another parser is then blamed, as it was, rather than the
/// `j` its mistake left unknown.
///
/// A proof whose own goal is about an unknown that the call's goal says waits
/// for it with the lambdas (`check::goal_awaited`, SW-9292). If the outermost
/// such call fails so both ways, it is checked once more with those proofs in
/// their places ([`proofs_in_place`]).
#[inline(never)]
pub(super) fn fallback_holding_lambdas(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let outermost = cx.e.decl.proof_waits.get() == LambdaWaits::Unasked;
    if outermost {
        cx.e.decl.proof_waits.set(LambdaWaits::Allowed);
    }
    let held = checked_again(cx, true, |cx| {
        let (term, found) = infer_expecting(cx, expr, expected, named, true)?;
        inferred_against(cx, expr, (term, found), expected, named)
    });
    let waited =
        outermost && cx.e.decl.proof_waits.replace(LambdaWaits::Unasked) == LambdaWaits::Used;
    let held_error = match held {
        Ok(term) => return Ok(term),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(e) => e,
    };
    let held_error = snapshot.restore_with(cx, held_error);
    let site = if crate::retries::enabled() {
        held_site(expr, &held_error)
    } else {
        crate::retries::Site::HeldWhole
    };
    let fired = crate::retries::fire(site, Some(expr.span()), &held_error);
    let before = waited.then(|| Box::new(crate::undo::Snapshot::take(cx)));
    let noted = cx.e.attempt.branch_errors.borrow().len();
    let off = &cx.e.decl.no_holding;
    off.set(off.get() + 1);
    let ordinary = match propagate(cx, expr, expected, named) {
        Ok(Some(result)) => result,
        Ok(None) => fallback_inferred(cx, expr, expected, named),
        Err(e) => Err(e),
    };
    let off = &cx.e.decl.no_holding;
    off.set(off.get() - 1);
    match (fired.finish(ordinary), before) {
        (Err(e), Some(before)) if !crate::undo::fatal(&e) => {
            let e = before.restore_with(cx, e);
            proofs_in_place(cx, expr, expected, named, e)
        }
        (Err(e), _) if !crate::undo::fatal(&e) && !about_whole(expr, &held_error) => {
            Err(crate::undo::wrong_too_noted(cx, held_error, &e, noted))
        }
        (ordinary, _) => ordinary,
    }
}

/// The last way of [`fallback_holding_lambdas`], after the ordinary one failed
/// with `ordinary` too and was undone: the lambdas held, and each proof checked
/// where it is, which can say what the call's goal doesn't. The error to report
/// is chosen as there.
///
/// Such proofs inside each other are each tried in about three ways, so a chain
/// of `n` costs 3ⁿ or more this way: it is the last one tried, and only by the
/// outermost call.
#[cold]
#[inline(never)]
fn proofs_in_place(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
    ordinary: Diagnostic,
) -> Result<Term> {
    let fired = crate::retries::fire(
        crate::retries::Site::ProofsInPlace,
        Some(expr.span()),
        &ordinary,
    );
    let snapshot = crate::undo::Snapshot::take(cx);
    cx.e.decl.proof_waits.set(LambdaWaits::Never);
    let held = checked_again(cx, true, |cx| {
        let (term, found) = infer_expecting(cx, expr, expected, named, true)?;
        inferred_against(cx, expr, (term, found), expected, named)
    });
    cx.e.decl.proof_waits.set(LambdaWaits::Unasked);
    match fired.finish(held) {
        Err(e) if !crate::undo::fatal(&e) => {
            let held_error = snapshot.restore_with(cx, e);
            Err(if about_whole(expr, &held_error) {
                ordinary
            } else {
                crate::undo::wrong_too(held_error, &ordinary)
            })
        }
        held => held,
    }
}

/// Where the held order of [`fallback_holding_lambdas`] failed, for the
/// retry counts: about the whole call, inside one of its lambda arguments,
/// or elsewhere (the first lemma, which is the call's other argument).
fn held_site(expr: &Expr, held_error: &Diagnostic) -> crate::retries::Site {
    use crate::retries::Site;
    if about_whole(expr, held_error) {
        return Site::HeldWhole;
    }
    let Some(at) = held_error.labels.first().map(|l| l.span) else {
        return Site::HeldWhole;
    };
    let in_lambda = spine(expr).1.iter().any(|arg| match arg {
        Arg::Explicit(lambda @ (Expr::Lam(..) | Expr::TypedLam(..)))
        | Arg::NamedExplicit(_, lambda @ (Expr::Lam(..) | Expr::TypedLam(..))) => {
            let whole = lambda.span();
            whole.file == at.file && whole.start <= at.start && at.end <= whole.end
        }
        _ => false,
    });
    if in_lambda {
        Site::HeldLambda
    } else {
        Site::HeldFirst
    }
}

/// Whether the error `e` is about the whole of `expr`, not a part of it.
pub(super) fn about_whole(expr: &Expr, e: &Diagnostic) -> bool {
    e.labels.first().is_none_or(|at| at.span == expr.span())
}

/// Whether `ty`, the result type of a call before its arguments are
/// checked, feeds what one of the unknowns made for it (those from
/// `metas_from` on) computes to another: an unknown applied to more than
/// the variables in scope (`?p ()`), as an argument of a call or of an
/// unknown that also has another of the call's unknowns among its
/// arguments, as `Parse.readsThen`'s `Parse.ReadsIn ?inv (() => ?j (?p
/// ())) ?spec`, which is `Effect.bind (?p ()) (x => ?j x)`. Compared with
/// the goal then, that is a problem with many solutions, and the
/// unifier's choice (by the arguments of two calls, after unfolding) need
/// not be the one the arguments mean: `afterMark`, which is `counted
/// (Parse.mark().left + 1)`, splits as `?p` the mark and the sum. Once the
/// arguments have fixed `?p`, it is an ordinary comparison. A predicate
/// applied to a value (`?holds 0`, `?holds ?n`) is not this shape: its
/// lambdas may be what fixes it, tried in place.
pub(super) fn applies_unknown(cx: &Ctx, ty: &Value, metas_from: usize) -> Result<bool> {
    let term = cx.quote_folded(ty)?;
    let g = cx.g();
    let unknown = |m: &usize| *m >= metas_from && g.meta_solution(*m).is_none();
    let mentions_unknown = |t: &Term, but: usize| {
        t.subterms()
            .any(|(t, _)| matches!(t, Term::Meta(m) if *m != but && unknown(m)))
    };
    // An unknown of the call applied to more than variables: its own.
    let applied = |t: &Term| {
        let (head, args) = t.spine();
        match head {
            Term::Meta(m) if unknown(m) => args
                .iter()
                .any(|a| !matches!(a.strip_loc(), Term::Var(_)))
                .then_some(*m),
            _ => None,
        }
    };
    Ok(term.subterms().any(|(t, _)| {
        if !matches!(t, Term::App(..)) {
            return false;
        }
        let (head, args) = t.spine();
        args.iter().any(|a| {
            let Some(inner) = applied(a.strip_loc()) else {
                return false;
            };
            matches!(head, Term::Meta(m) if *m != inner && unknown(m))
                || args
                    .iter()
                    .any(|b| !std::ptr::eq(*b, *a) && mentions_unknown(b, inner))
        })
    }))
}

/// Whether a function of type `ty` has an implicit parameter of function
/// type before its result: [`applies_unknown`] can only hold of a call of
/// one.
pub(super) fn has_implicit_function(cx: &Ctx, ty: &Value) -> Result<bool> {
    let g = cx.g();
    let mut ty = force(&g, ty.clone())?;
    let mut level = cx.level();
    while let Value::Pi(_, icit, dom, cod, binder) = ty {
        if icit == Icit::Implicit && matches!(force(&g, (*dom).clone())?, Value::Pi(..)) {
            return Ok(true);
        }
        ty = force(&g, cod.open(&g, level, binder)?)?;
        level += 1;
    }
    Ok(false)
}

/// The end of [`propagate`]'s application at `span`, `applied`, with the
/// implicit arguments its walk made left in `supply`: compared with
/// `expected`.
#[inline(never)]
pub(super) fn propagated(
    cx: &mut Ctx,
    (term, found): (Term, Value),
    span: Span,
    mut supply: Supply,
    expected: &Value,
) -> Result<Term> {
    let term = Term::Loc(span, Rc::new(term));
    let (term, found) = insert_with(cx, term, found, &mut supply)?;
    if !supply.is_empty() {
        // The types as elaborated didn't line up with the walk's.
        return Err(Diagnostic::error(
            "E-PROPAGATE",
            "unused implicit arguments",
        ));
    }
    compare(cx, term, &found, expected)
}

/// After [`propagate`] failed for the application `expr`, whose result type
/// matched `expected` only by the arguments of the two calls: put back as it
/// was, `expr` elaborated as it would have been had that comparison failed,
/// inferred and then compared ([`fallback_inferred`]). Inside, applications
/// still use their expected types first, all but by arguments.
#[inline(never)]
pub(super) fn after_arguments_failed(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    named: &Value,
) -> Result<Term> {
    let off = &cx.e.decl.no_argument_propagation;
    off.set(off.get() + 1);
    let result = fallback_inferred(cx, expr, expected, named);
    let off = &cx.e.decl.no_argument_propagation;
    off.set(off.get() - 1);
    result
}

/// After [`propagate`] failed with `propagated` for the application `expr`
/// of `args`, put back as it was: `expr` elaborated again as it would have
/// been without this propagation: its result, or the error to give if it
/// fails.
#[inline(never)]
pub(super) fn propagate_failed(
    cx: &mut Ctx,
    expr: &Expr,
    (expected, named): (&Value, &Value),
    args: &[Arg],
    propagated: Diagnostic,
    (by_holes, by_named): (bool, bool),
) -> Result<Term> {
    // Elaborated again as it would have been without this
    // propagation. After one by `_`s, the applications inside still
    // use their expected types, all but those by `_`s, so what was
    // accepted before still is, and a failure isn't tried twice at
    // every level.
    let fired = crate::retries::fire(
        crate::retries::Site::PropagateFailed,
        Some(expr.span()),
        &propagated,
    );
    let off = if by_holes {
        &cx.e.decl.no_hole_propagation
    } else {
        &cx.e.decl.no_propagation
    };
    off.set(off.get() + 1);
    let noted = cx.e.attempt.branch_errors.borrow().len();
    let old = (|| {
        let (term, found) = infer(cx, expr)?;
        let (term, found) = insert(cx, term, found)?;
        compare_named(cx, term, &found, expected, Some(named))
    })();
    let off = if by_holes {
        &cx.e.decl.no_hole_propagation
    } else {
        &cx.e.decl.no_propagation
    };
    off.set(off.get() - 1);
    let old = fired.finish(old);
    // Both fail inside the same argument: the first knew what the
    // argument must prove, where the second only had unknowns (a
    // `rewrite` in `Eq.trans (List.filterSkip _ _ _ (rewrite …)) e`
    // against a goal of `?p ?x = False`, SW-931). Or the call met its goal
    // only as written ([`as_named`]): the second, compared with the goal
    // computed, fails at the whole call with the implicits the goal's
    // arguments gave left unknown, where the first failed inside an
    // argument, knowing them (SW-3534). Or both blame one whole argument,
    // and only the second has an unknown in the type it expected, which the
    // goal said (SW-7687). Or the second fails in an argument the first got
    // past: what is wrong with that one is that the goal isn't known (a
    // lambda whose parameters have no type yet, before the one with a
    // `cases` that can't close, SW-8033). Or the second is of the whole call,
    // since its argument had said what the implicits are, and the first is of
    // what a lambda gives, which knew what they must be (`Builder.of (a => a)`
    // against `Builder Text`, SW-8066); not where a computation is needed, since
    // the lambda isn't to give one: the call is to be made one.
    match old {
        Err(old)
            if !crate::undo::fatal(&old)
                && (first_says_more(args, &propagated, &old)
                    || in_a_lambda(expr, &propagated, &old)
                        && !crate::effects::is_comp_type(cx, expected).unwrap_or(true)
                    || by_named && inside_argument(args, &propagated)) =>
        {
            Err(crate::undo::wrong_too_noted(cx, propagated, &old, noted))
        }
        old => old,
    }
}

/// An application [`propagate`] elaborates against its expected type,
/// planned by [`propagation_plan`]: the head, the arguments (those written
/// `_` checked first are in `pipes`), the implicit arguments the walk made,
/// and where to go back to if it fails.
pub(super) struct Propagation<'a> {
    /// Taken by [`Propagation::apply`].
    head: Option<(Term, Value)>,
    args: Vec<Arg<'a>>,
    pipes: Vec<(usize, Piped)>,
    supply: Supply,
    snapshot: crate::undo::Snapshot,
    by_holes: bool,
    /// Matched only against the expected type as written ([`as_named`], or
    /// by the unknown arguments of two calls of one definition).
    by_named: bool,
    /// Matched not by `_`s but by the arguments of the two calls, the plain
    /// comparison having failed.
    by_arguments: bool,
    /// Matched only because variables the result type mentions were checked
    /// first with the `_`s (SW-5220).
    by_variables: bool,
}

/// `args` with those at the positions in `pipes` (written `_`, and checked
/// first) replaced by their values.
pub(super) fn with_pipes<'a>(
    args: &'a [Arg<'a>],
    pipes: &'a [(usize, Piped)],
) -> std::borrow::Cow<'a, [Arg<'a>]> {
    if pipes.is_empty() {
        return std::borrow::Cow::Borrowed(args);
    }
    let with_pipes = (args.iter().enumerate())
        .map(|(i, arg)| match pipes.iter().find(|(at, _)| *at == i) {
            Some((_, piped)) => Arg::Piped(piped),
            None => *arg,
        })
        .collect();
    std::borrow::Cow::Owned(with_pipes)
}

impl Propagation<'_> {
    /// The application at `span`, elaborated as planned, as `infer` and
    /// then `insert` would, and compared with `expected`.
    #[inline(never)]
    pub(super) fn apply(&mut self, cx: &mut Ctx, span: Span, expected: &Value) -> Result<Term> {
        cx.g().machine.budget.nesting(PASS)?;
        let head = self.head.take().expect("applied once");
        let mut supply = std::mem::take(&mut self.supply);
        let args = with_pipes(&self.args, &self.pipes);
        let applied = apply_args_with(cx, head, &args, &mut supply)?;
        propagated(cx, applied, span, supply, expected)
    }
}

/// The first half of [`propagate`]: the application `expr` against
/// `expected` (named `named`), if its result type as written unifies with
/// it before the arguments are checked; `None`, with everything as it was,
/// if not.
///
/// `applies` is set, and `None` returned, if the result type applies an
/// unknown of the call to what another of its unknowns computes
/// ([`applies_unknown`]).
#[inline(never)]
pub(super) fn propagation_plan<'a>(
    cx: &mut Ctx,
    expr: &'a Expr,
    expected: &Value,
    named: &Value,
    applies: &mut bool,
) -> Result<Option<Box<Propagation<'a>>>> {
    if matches!(
        force(&cx.g(), expected.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        return Ok(None);
    }
    let (head, mut args) = spine(expr);
    if args.is_empty() && !matches!(head, Expr::Field(..)) {
        return Ok(None);
    }
    let (head, args) = if let Expr::Field(recv, field, id) = head {
        // `recv.f a` is `T.f … recv …` (SW-129).
        let Some((head, full)) = crate::dot::prefix_form(cx, recv, field, id, &args)? else {
            return Ok(None);
        };
        (head, full)
    } else {
        let Some(head) = known_head(cx, head) else {
            return Ok(None);
        };
        // A call that fills defaults is elaborated the ordinary way.
        if crate::defaults::of_head(cx, &head.0).is_some() {
            return Ok(None);
        }
        // Named arguments in their places; a call with a parameter left
        // out (a function) or arguments that don't match is elaborated
        // the ordinary way.
        if crate::named::any(&args) {
            let Some(ordered) = ordered_args(cx, &head.1, &args)? else {
                return Ok(None);
            };
            args = ordered;
        }
        (head, args)
    };
    let mut snapshot = crate::undo::Snapshot::take(cx);
    let metas_from = cx.metas().metas.borrow().len();
    let mut found = written_result(cx, &head.1, &args, false)?;
    // A result type that depends only on arguments written `_` (a lemma's
    // conclusion, as `Parse.readsBind _ _ _ _ reads (x => …)`'s), or on
    // those and variables (`List.countCongMem xs _ _ (x _ => …)`, SW-5220):
    // the unknowns the `_`s get stand for them, so the conclusion is compared
    // with the goal before the arguments are checked, and a lambda among
    // them is checked once, against a known type. Checked first, it would
    // be checked in place, fail, and be checked again after the
    // comparison, and so would every lambda nested in it: twice the work
    // at every level (proofs-about-definitions.md §1.2, D2342).
    let by_holes = found.is_none()
        && cx.e.decl.no_hole_propagation.get() == 0
        && args
            .iter()
            .any(|a| matches!(a, Arg::Explicit(Expr::Hole(_))));
    let mut by_variables = false;
    if by_holes {
        snapshot.restore(cx);
        snapshot = crate::undo::Snapshot::take(cx);
        let mut mentioned = Vec::new();
        found = written_result_with(cx, &head.1, &args, true, &[], &mut mentioned)?;
        // What it still mentions besides the `_`s are variables: checked
        // first too, they say what they are as a `_` would.
        if found.is_none()
            && !mentioned.is_empty()
            && cx.e.decl.no_variable_propagation.get() == 0
            && mentioned_variables(cx, &args, &mentioned)?
            && {
                let on = cx.e.decl.variable_propagation.get();
                // With it on, noted once something is found so.
                if !on {
                    crate::pass_rules::could(crate::pass_rules::Rule::Variables);
                }
                on
            }
        {
            snapshot.restore(cx);
            snapshot = crate::undo::Snapshot::take(cx);
            found = written_result_with(cx, &head.1, &args, true, &mentioned, &mut Vec::new())?;
            by_variables = found.is_some();
            if by_variables {
                crate::pass_rules::note(crate::pass_rules::Rule::Variables);
            }
            let plans = &cx.e.decl.variable_plans;
            plans.set(plans.get() + usize::from(by_variables));
        }
        // In the check made for it, what the goal says of the `_`s with every
        // other argument unknown too.
        if found.is_none()
            && !mentioned.is_empty()
            && (mentioned.iter()).all(|&i| matches!(args[i], Arg::Explicit(_)))
            && cx.e.decl.last_check.by_arguments()
        {
            snapshot.restore(cx);
            snapshot = crate::undo::Snapshot::take(cx);
            let unknown = Expr::Hole(expr.span());
            let mut unknowns = args.clone();
            for &i in &mentioned {
                unknowns[i] = Arg::Explicit(&unknown);
            }
            found = written_result(cx, &head.1, &unknowns, true)?;
            if let Some((.., checked)) = &mut found {
                crate::pass_rules::note(crate::pass_rules::Rule::LastCompared);
                // Those are checked as written, in their places.
                checked.retain(|(i, _)| !mentioned.contains(i));
            }
        }
    }
    let Some((written, supply, doms, checked)) = found else {
        // A result that mentions an implicit argument given by name (`[j :=
        // …]` of `Parse.readsThen`) still applies the others' unknowns.
        snapshot.restore(cx);
        if cx.e.decl.no_holding.get() == 0
            && args.iter().any(|a| matches!(a, Arg::Named(..)))
            && has_implicit_function(cx, &head.1)?
        {
            let unnamed: Vec<Arg> = (args.iter().copied())
                .filter(|a| !matches!(a, Arg::Named(..)))
                .collect();
            let snapshot = crate::undo::Snapshot::take(cx);
            let metas_from = cx.metas().metas.borrow().len();
            if let Some((written, ..)) = written_result(cx, &head.1, &unnamed, false)? {
                *applies = applies_unknown(cx, &written, metas_from)?;
            }
            snapshot.restore(cx);
        }
        return Ok(None);
    };
    // `applies_unknown` and `has_implicit_function` evaluate and quote, a
    // few steps a call: a call that made no unknown (`f x`, `f (f x)`, for
    // a `f` with no implicit parameters) has nothing for them to find.
    if cx.metas().metas.borrow().len() > metas_from
        && cx.e.decl.no_holding.get() == 0
        && has_implicit_function(cx, &head.1)?
        && applies_unknown(cx, &written, metas_from)?
    {
        snapshot.restore(cx);
        *applies = true;
        return Ok(None);
    }
    // The arguments written `_`, with the unknowns they got, and the
    // variables checked with them.
    let pipes: Vec<(usize, Piped)> = (checked.into_iter())
        .map(|(i, term)| {
            let span = match args[i] {
                Arg::Explicit(hole) => hole.span(),
                _ => unreachable!("only explicit `_`s and variables are checked first"),
            };
            let piped = Piped {
                term,
                ty: doms[i].clone(),
                span,
                origin: PipeOrigin::Made(|cx, piped, dom| {
                    made_mismatch(cx, piped, dom, "a call's `_` arguments")
                }),
            };
            (i, piped)
        })
        .collect();
    let written_args = with_pipes(&args, &pipes);
    // A result in a bare row not known yet (`List.map`'s `{e} (List b)`):
    // its value type is compared, and the row is left to the arguments, so a
    // callback with abilities makes it effectful (D1124) before the
    // comparison at the end settles it.
    let written = effects::unknown_bare_value(cx, &written)?.unwrap_or(written);
    name_unknown(cx, &written, named)?;
    // As the comparison after a lambda put off is (`finish_application`):
    // if the plain comparison fails, the unknowns may be solved from the
    // arguments of two calls of the same definition (`Reads (() => bind
    // (?p ()) ?j) …` against `Reads twoLetters …`), which only their
    // arguments can say. Left to that later comparison, they stay unknown
    // while the arguments are checked: a lemma's type parameters (an
    // ability's `t` in `Parse.readsThen`) among them, so each argument is
    // checked against a type that can't fail early, and a lambda is checked
    // in place, fails, and is checked again (SW-3281).
    // A call of the same definition as the goal as written, an unknown of
    // the call blocking what its type computes to, meets the goal by its
    // arguments: `lawfulOfPermits _ _ (…)` against `X.Lawful holds`, with
    // `X` a record, computes to a `?p.narrow s c` that no pattern solves
    // from what `X.narrow s c` computes to, but `?p` is `X`. Left to the
    // comparison at the end, the lambda would be checked with `?p` unknown,
    // where a `match` inside it can't refine what mentions `?p`, and `?p`
    // is left unsolved (SW-6253).
    let plain = crate::undo::unify(cx, &written, expected)?;
    let as_written = !plain && as_named(cx, &written, expected, named)?;
    let by_unknown = if plain || as_written {
        ByUnknown::Unasked
    } else {
        crate::undo::unify_by_unknown_arguments(cx, &written, named)?
    };
    let by_named = as_written || by_unknown == ByUnknown::Same;
    let plain = plain || by_named;
    // Calls that differ by their arguments and once unfolded differ from what
    // `named` unfolds to, which is `expected`.
    let by_arguments = !plain
        && by_unknown != ByUnknown::Different
        && (by_holes || cx.e.decl.no_argument_propagation.get() == 0)
        && crate::undo::unify_solving_arguments(cx, &written, expected)?;
    let matched = plain || by_arguments;
    if !matched {
        snapshot.restore(cx);
        return Ok(None);
    }
    // A variable passed where that unknown is expected (`counts` in `same
    // counts`) gets the name too: checked against the unknown's solution, it
    // couldn't tell the name from there.
    for (arg, dom) in written_args.iter().zip(&doms) {
        if let Arg::Explicit(Expr::Var(name)) = arg
            && cx.local(&name.text)?.is_none()
            && let Some(level) = cx.lookup(&name.text)
        {
            let found = cx.types[level].clone();
            name_unknown(cx, &found, dom)?;
        }
    }
    Ok(Some(Box::new(Propagation {
        head: Some(head),
        args,
        pipes,
        supply,
        snapshot,
        by_holes,
        by_named,
        by_arguments: by_arguments && !by_holes,
        by_variables,
    })))
}

/// Whether `first`, the error of a call with the arguments `args` whose
/// implicits its goal had said, is the one to report, and not `second`, that
/// of the same call elaborated without the goal: both are inside one argument,
/// or the second is at one that the first got past.
fn first_says_more(args: &[Arg], first: &Diagnostic, second: &Diagnostic) -> bool {
    in_same_argument(args, first, second)
        || knew_the_unknown(args, first, second)
        || in_earlier_argument(args, first, second)
}

/// Whether `second` is about the call `expr` as a whole, as where its type isn't
/// the one needed, and `first` about something in a lambda, given to `expr` or
/// to a call that is an argument of it, or what it is a dot call on (`Builder.of
/// (n => n) |> .with "x"`).
fn in_a_lambda(expr: &Expr, first: &Diagnostic, second: &Diagnostic) -> bool {
    let (Some(at), Some(whole)) = (first.primary_span(), second.primary_span()) else {
        return false;
    };
    if first.kind != Kind::Other || second.kind != Kind::Other || whole != expr.span() {
        return false;
    }
    let holds = |value: &&Expr| {
        let span = value.span();
        span.file == at.file && span.start <= at.start && at.end <= span.end
    };
    let mut around = expr;
    loop {
        let (head, args) = spine(around);
        let mut within = args.iter().filter_map(|arg| match arg {
            Arg::Explicit(value) | Arg::NamedExplicit(_, value) => Some(*value),
            _ => None,
        });
        let receiver = match head {
            Expr::Field(receiver, ..) => Some(&**receiver),
            _ => None,
        };
        let mut next = within.find(holds).or_else(|| receiver.filter(holds));
        while let Some(Expr::Bracketed(inner, _)) = next {
            next = Some(inner);
        }
        around = match next {
            Some(Expr::Lam(..) | Expr::TypedLam(..)) => return true,
            Some(inner @ (Expr::App(..) | Expr::Field(..))) => inner,
            _ => return false,
        };
    }
}

/// Whether the errors `first` and `second` both point inside the same
/// explicit argument among `args`: anywhere in a lambda, and strictly inside
/// any other argument, so in one of its parts (the `rewrite` in
/// `List.filterSkip _ _ _ (rewrite …)`). An error about a whole argument
/// that isn't a lambda (`True` in `chooseFirst 5 True` at `Int`) keeps the
/// second's message, which says how its type was fixed, unless the first
/// isn't a type mismatch: then the argument was checked against what it
/// must be and failed at that (`byComputing` in `Decidable.yes byComputing`, `E-REFL`), where
/// the second only had an unknown to check it against.
pub(super) fn in_same_argument(args: &[Arg], first: &Diagnostic, second: &Diagnostic) -> bool {
    let whole_ok = first.code != "E-TYPE-MISMATCH";
    let (Some(first), Some(second)) = (first.labels.first(), second.labels.first()) else {
        return false;
    };
    let inside = |outer: Span, inner: Span| {
        outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
    };
    args.iter().any(|arg| match arg {
        Arg::Explicit(lambda @ (Expr::Lam(..) | Expr::TypedLam(..))) => {
            inside(lambda.span(), first.span) && inside(lambda.span(), second.span)
        }
        Arg::Explicit(value) => {
            let whole = value.span();
            let part = |span: Span| inside(whole, span) && (whole_ok || span != whole);
            part(first.span) && part(second.span)
        }
        _ => false,
    })
}

/// Whether the errors `first` and `second` are about the same explicit
/// argument among `args`, and `second` prints an unknown in the types that
/// differ where `first` knew them.
pub(super) fn knew_the_unknown(args: &[Arg], first: &Diagnostic, second: &Diagnostic) -> bool {
    let (Some(a), Some(b)) = (first.labels.first(), second.labels.first()) else {
        return false;
    };
    a.span == b.span
        && second.shows_unknown()
        && !first.shows_unknown()
        && inside_argument(args, first)
}

/// Whether the error `e` points inside one of the explicit arguments
/// `args`.
pub(super) fn inside_argument(args: &[Arg], e: &Diagnostic) -> bool {
    argument_of(args, e).is_some()
}

/// Which of the explicit arguments `args` the error `e` points inside.
fn argument_of(args: &[Arg], e: &Diagnostic) -> Option<usize> {
    let at = e.labels.first()?.span;
    args.iter().position(|arg| match arg {
        Arg::Explicit(value) | Arg::NamedExplicit(_, value) => {
            let whole = value.span();
            whole.file == at.file && whole.start <= at.start && at.end <= whole.end
        }
        _ => false,
    })
}

/// Whether the error `second` is in an argument written before the one
/// `first` is in.
fn in_earlier_argument(args: &[Arg], first: &Diagnostic, second: &Diagnostic) -> bool {
    match (argument_of(args, first), argument_of(args, second)) {
        (Some(first), Some(second)) => second < first,
        _ => false,
    }
}

/// Whether nothing is done about `e` but to report it, so that another error
/// can take its place: one of any other kind has callers that wait or try
/// again because of it (`Kind::CannotInfer`), and would refuse the program if
/// they were given a plain mismatch.
fn only_reported(e: &Diagnostic) -> bool {
    e.kind == stitchwort_syntax::Kind::Other && !crate::undo::fatal(e)
}

/// The outcome `second` of a method call, tried again as dot notation after
/// its prefix form, with the arguments `args` and the receiver first, failed
/// with `first`. That is `first` if both failed and the second try got no
/// further: it stopped at an argument that the first got past, which fits with
/// what the first try knew (SW-8754), or at the same one. A receiver neither
/// got past is left to dot notation, which names the parameter it is for.
#[cold]
#[inline(never)]
pub(crate) fn dot_error<T>(args: &[Arg], first: Diagnostic, second: Result<T>) -> Result<T> {
    let no_further = |e: &Diagnostic| match (argument_of(args, &first), argument_of(args, e)) {
        (Some(first), Some(second)) => second <= first && first > 0,
        _ => false,
    };
    match second {
        Err(e) if only_reported(&e) && no_further(&e) => {
            crate::trace::error_replaced(&first, &e);
            Err(first)
        }
        second => {
            if let Err(e) = &second {
                crate::trace::error_replaced(e, &first);
            }
            second
        }
    }
}

/// [`propagate`] for an effectful call (`effects::comp_app`): `head`, a
/// function of type `ty`, applied to `args` (already free of operations,
/// and in parameter order), whose result is a computation expected to
/// return an `expected`. That value type is compared with `expected` before
/// the arguments are checked, as a pure call's whole result type is, so
/// `Abort.orElse 0 (() => …)` at `Int` checks the `0` as an `Int` (SW-223). The row isn't compared: the
/// caller fits it to its own by lifting. `None` if that doesn't apply (no
/// arguments, an unknown `expected`, a result type that depends on the
/// arguments or isn't a computation, or a value type that doesn't match), or
/// if the application then fails: everything is undone, and the caller
/// applies the arguments as before, so a rejected program keeps its message.
pub(crate) fn propagate_comp(
    cx: &mut Ctx,
    head: &(Term, Value),
    args: &[Arg],
    expected: &Value,
) -> Result<Option<(Term, Value)>> {
    // Out of line, and on the heap: the arguments' checks stand on this frame.
    let Some(mut start) = propagation_of_comp(cx, head, args, expected)? else {
        return Ok(None);
    };
    let applied = apply_args_with(cx, head.clone(), args, &mut start.supply);
    propagated_comp(cx, applied, start)
}

/// Where [`propagate_comp`] began, with the value types compared.
struct CompPropagation {
    snapshot: crate::undo::Snapshot,
    /// The implicit arguments that the comparison may have solved.
    supply: Supply,
}

/// Compares the value type for [`propagate_comp`]; `None`, with nothing
/// changed, where it doesn't apply.
#[inline(never)]
fn propagation_of_comp(
    cx: &mut Ctx,
    head: &(Term, Value),
    args: &[Arg],
    expected: &Value,
) -> Result<Option<Box<CompPropagation>>> {
    if args.is_empty()
        || cx.e.decl.no_propagation.get() != 0
        || matches!(
            force(&cx.g(), expected.clone())?,
            Value::Neutral(Head::Meta(_), _)
        )
    {
        return Ok(None);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let Some((written, supply, ..)) = written_result(cx, &head.1, args, false)? else {
        snapshot.restore(cx);
        return Ok(None);
    };
    let Some((_, value)) = effects::comp_parts(cx, &written)? else {
        snapshot.restore(cx);
        return Ok(None);
    };
    if !cx.unify(&value, expected)? {
        snapshot.restore(cx);
        return Ok(None);
    }
    Ok(Some(Box::new(CompPropagation { snapshot, supply })))
}

/// [`propagate_comp`]'s answer, from the application as elaborated.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn propagated_comp(
    cx: &mut Ctx,
    applied: Result<(Term, Value)>,
    start: Box<CompPropagation>,
) -> Result<Option<(Term, Value)>> {
    let CompPropagation {
        snapshot,
        mut supply,
    } = *start;
    let result = applied.and_then(|(term, found)| {
        let (term, found) = insert_with(cx, term, found, &mut supply)?;
        if !supply.is_empty() {
            // The types as elaborated didn't line up with the walk's.
            return Err(Diagnostic::error(
                "E-PROPAGATE",
                "unused implicit arguments",
            ));
        }
        Ok((term, found))
    });
    match result {
        Ok(found) => Ok(Some(found)),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            snapshot.restore(cx);
            Ok(None)
        }
    }
}

/// [`propagate_comp`] in the last check of a body ([`crate::last_check`]), for
/// a call with a lambda among its arguments in a place with the abilities of
/// `row`: the arguments of the abilities it performs are compared with the
/// row's before its own arguments are checked. Lifting the call into the row
/// compares them in any case, but after them, too late for the record pattern
/// in `Parse.one "a number" (match some | { value = Num n, .. } => n)`.
///
/// `None`, with nothing changed, if the row says nothing that isn't known, or
/// where [`propagate_comp`] doesn't apply. If the application fails, that is
/// its error: it isn't tried without, so that calls in each other's lambdas
/// aren't each checked twice.
#[inline(never)]
pub(crate) fn propagate_row(
    cx: &mut Ctx,
    head: &(Term, Value),
    args: &[Arg],
    expected: Option<&Value>,
    row: &effects::Row,
) -> Result<Option<(Term, Value)>> {
    let lambda =
        |arg: &Arg| matches!(arg, Arg::Explicit(value) if crate::numbers::has_lambda(value));
    if !cx.e.decl.last_check.rows_first() || !args.iter().any(lambda) {
        return Ok(None);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let applied = propagated_row(cx, head, args, expected, row)?;
    if applied.is_none() {
        snapshot.restore(cx);
    }
    Ok(applied)
}

/// [`propagate_row`], which undoes what this did where it gives `None`.
fn propagated_row(
    cx: &mut Ctx,
    head: &(Term, Value),
    args: &[Arg],
    expected: Option<&Value>,
    row: &effects::Row,
) -> Result<Option<(Term, Value)>> {
    let Some((written, mut supply, ..)) = written_result(cx, &head.1, args, false)? else {
        return Ok(None);
    };
    let Some((performed, value)) = effects::comp_parts(cx, &written)? else {
        return Ok(None);
    };
    if !effects::arguments_from_row(cx, &performed, row)? {
        return Ok(None);
    }
    if let Some(expected) = expected
        && !cx.unify(&value, expected)?
    {
        return Ok(None);
    }
    let (term, found) = apply_args_with(cx, head.clone(), args, &mut supply)?;
    let (term, found) = insert_with(cx, term, found, &mut supply)?;
    // Else the types as elaborated didn't line up with the walk's.
    Ok(supply.is_empty().then_some((term, found)))
}

/// `W-LAMBDA-SHADOW` (docs/proposals/lambda-syntax.md §7.2): a lambda with two
/// or more parameters whose first is a plain name that, in the scope around
/// the lambda, is a function: `map x => …` where `map (x => …)` was probably
/// meant. Returns the lambda's first two parameters then. Called for the
/// lambda as written, not for the rest of its parameters that checking
/// peels off one at a time. An error in the lambda gets the advice as a
/// note ([`shadow_note`]); one that checks gets the warning, unless
/// [`shadow_is_meant`].
pub(super) fn shadowing_lambda(
    cx: &mut Ctx,
    names: &[AstName],
    span: Span,
) -> Result<Option<(AstName, AstName)>> {
    let [first, second, ..] = names else {
        return Ok(None);
    };
    // A pattern parameter is named `%arg…`, and `_` hides nothing; the first
    // parameter is the lambda's first token, unless a typed parameter came
    // before it.
    if first.text.starts_with('%') || first.text == "_" || first.span.start != span.start {
        return Ok(None);
    }
    if !names_a_function(cx, &first.text)? {
        return Ok(None);
    }
    Ok(Some((first.clone(), second.clone())))
}

/// Whether the lambda with the first parameter `first` and the body `body`,
/// checked against `expected`, a function type from `dom`, can only mean a
/// parameter by that name, though a function has it too:
/// - the body uses it and it isn't a function (`next acc => next + acc`).
///   Were the call `next (acc => …)` meant, the body wouldn't use it, or
///   would call it, as `map x => map x` does;
/// - it has the name the type gives it (`next acc => …` for `∀ (next: Nat)
///   (acc: Nat) => …`).
///
/// Asked once the body is checked, when the parameter's type is known if it
/// ever is. One still unknown isn't taken for a function.
pub(super) fn shadow_is_meant(
    cx: &Ctx,
    first: &AstName,
    body: &Expr,
    dom: &Value,
    expected: &Value,
) -> Result<bool> {
    let g = cx.g();
    if matches!(&force(&g, expected.clone())?, Value::Pi(x, ..) if **x == *first.text) {
        return Ok(true);
    }
    Ok(crate::lint::mentions_variable(body, &first.text)
        && !matches!(force(&g, dom.clone())?, Value::Pi(..)))
}

/// Records `W-LAMBDA-SHADOW`, once per lambda, for one whose first two
/// parameters are `first` and `second`, as seen from around it.
pub(super) fn warn_lambda_shadow(cx: &Ctx, (first, second): &(AstName, AstName)) {
    let hidden = hidden_function_name(cx, &first.text);
    let mut seen = cx.e.attempt.lambda_warnings.borrow_mut();
    if seen
        .iter()
        .any(|w| w.labels.first().is_some_and(|l| l.span == first.span))
    {
        return;
    }
    seen.push(
        Diagnostic::warning(
            "W-LAMBDA-SHADOW",
            format!(
                "this lambda's first parameter `{}` hides the function `{hidden}`",
                first.text
            ),
        )
        .with_label(first.span, format!("`{}` is a parameter here", first.text))
        .with_note(shadow_advice(first, second)),
    );
}

/// The function `name` names, in full where it's declared outside the
/// module (`Parse.span` for `span`), so a name brought in unqualified says
/// where it's from.
pub(super) fn hidden_function_name(cx: &Ctx, name: &str) -> String {
    if cx.local(name).ok().flatten().is_some() || cx.lookup(name).is_some() {
        return name.to_string();
    }
    match cx.e.resolve(name) {
        scope::Resolved::Found { key, rest, .. }
            if rest.is_empty()
                && key.strip_prefix(cx.e.unit.namespace_root.as_str()) != Some(name) =>
        {
            scope::display(key).to_string()
        }
        _ => name.to_string(),
    }
}

pub(super) fn shadow_advice(first: &AstName, second: &AstName) -> String {
    format!(
        "if you meant to pass a lambda to `{0}`, put it in brackets: `{0} ({1} => …)`; \
         otherwise rename the parameter",
        first.text, second.text
    )
}

/// A lambda whose second parameter shadows a function, as an error frame
/// (D2091): `W-LAMBDA-SHADOW`'s advice on an error in its body, also from a
/// check that waits and fails later.
pub(super) struct ShadowFrame {
    pub(super) shadowed: (AstName, AstName),
}

impl crate::queue::ErrorFrame for ShadowFrame {
    fn map(&self, _cx: &mut Ctx, d: Diagnostic) -> Diagnostic {
        shadow_note(d, Some(&self.shadowed))
    }
}

/// `d`, with `W-LAMBDA-SHADOW`'s advice added if it was reported inside or at
/// a lambda that shadows a function.
pub(super) fn shadow_note(d: Diagnostic, shadowed: Option<&(AstName, AstName)>) -> Diagnostic {
    match shadowed {
        Some((first, second)) => {
            let advice = shadow_advice(first, second);
            if d.notes.contains(&advice) {
                d
            } else {
                d.with_note(advice)
            }
        }
        None => d,
    }
}

/// Whether `name`, as seen from where the lambda starts, is a function: a
/// local variable or local definition whose type is one, a definition, or a
/// definition of this module not checked yet that is declared with a function
/// type. An ability's operation counts when its first argument is itself a
/// function: `span (total => …)` could be meant, but `read value => …` can't
/// mean `read (value => …)` when `read` takes a `Path` (SW-3453).
pub(super) fn names_a_function(cx: &mut Ctx, name: &str) -> Result<bool> {
    let g = cx.g();
    let takes_argument = |ty: &Value| -> Result<bool> { takes_lambda_argument(&g, ty) };
    if let Some((_, ty)) = cx.local(name)? {
        return takes_argument(&ty);
    }
    if let Some(level) = cx.lookup(name) {
        return takes_argument(&cx.types[level]);
    }
    let named = cx.e.named(name).map(|(global, _)| *global);
    match named {
        Some(Global::Def(id)) => takes_argument(g.def(id).ty_value()),
        Some(Global::Op(a, i)) => {
            let (_, ty) = crate::effects::op_value(cx, a, i)?;
            takes_function_argument(&g, &ty)
        }
        Some(Global::Unchecked(item)) => Ok(cx.e.item_is_function(item)),
        // A library name whose file isn't loaded: the index knows its type's shape.
        Some(Global::Pending(file, _)) => Ok(cx.e.pending_is_function(name, file)),
        _ => Ok(false),
    }
}

/// Whether `ty`'s first explicit argument, after implicit and `auto` ones, is
/// itself a function type, so an unbracketed lambda could have been meant for
/// the argument.
pub(super) fn takes_function_argument(g: &Ev<'_>, ty: &Value) -> Result<bool> {
    let mut ty = force(g, ty.clone())?;
    loop {
        match ty {
            Value::Pi(_, Icit::Implicit | Icit::Auto, _, cod, _) => {
                ty = force(g, cod.apply(g, Value::dummy_var())?)?;
            }
            Value::Pi(_, Icit::Explicit, dom, _, _) => {
                return Ok(matches!(force(g, (*dom).clone())?, Value::Pi(..)));
            }
            _ => return Ok(false),
        }
    }
}

/// Whether `ty` is a function that has an explicit argument a lambda could
/// take: after its implicit and `auto` arguments, a first argument that
/// isn't `()` (`def entry(): T` takes none, so `entry x => …` can't mean
/// `entry (x => …)`).
pub(super) fn takes_lambda_argument(g: &Ev<'_>, ty: &Value) -> Result<bool> {
    let mut ty = force(g, ty.clone())?;
    loop {
        match ty {
            Value::Pi(_, Icit::Implicit | Icit::Auto, _, cod, _) => {
                // A stand-in for the binder: only the shape of the rest matters.
                ty = force(g, cod.apply(g, Value::dummy_var())?)?;
            }
            Value::Pi(_, Icit::Explicit, dom, _, _) => {
                return Ok(!matches!(force(g, (*dom).clone())?, Value::Data(d, _)
                    if &**g.data(d).path() == "Std.Builtin.UnitType"));
            }
            _ => return Ok(false),
        }
    }
}

/// The function at the head of an application, if it's a variable or a
/// definition, as `infer_app` finds it (without inserting implicit
/// arguments).
pub(crate) fn known_head(cx: &Ctx, head: &Expr) -> Option<(Term, Value)> {
    let Expr::Var(name) = head else {
        return None;
    };
    if let Ok(Some(local)) = cx.local(&name.text) {
        cx.note_local_use(name, &local.1);
        return Some(local);
    }
    if let Some(level) = cx.lookup(&name.text) {
        cx.e.note_local(cx, name, &cx.types[level]);
        return Some((Term::Var(cx.level() - 1 - level), cx.types[level].clone()));
    }
    if as_fields(cx, name).is_some()
        || matches!(name.text.as_str(), "byComputing" | "J")
        || crate::quot::head_form(cx, &name.text).is_some()
    {
        return None;
    }
    match cx.e.named(&name.text) {
        Some((Global::Def(id), _)) => {
            // Propagation elaborates the application from this head without
            // going through `infer_app`, which would note the name.
            cx.e.note_name(name);
            Some((Term::Def(*id), crate::kernel::def_ty(&cx.g(), *id).ok()?))
        }
        _ => None,
    }
}

/// The type of the application of a function of type `ty` to `args`, before
/// they're checked (§7.2): implicit parameters get metavariables, as
/// `apply_args` and then `insert` would give them, returned in order;
/// parameters given by `args` get fresh variables. `None` if the type
/// mentions those variables (it depends on the arguments' values), or isn't
/// known, or an auto parameter is met after an argument (its proposition
/// could mention it) or in the result.
///
/// With `holes`, an argument written `_` whose parameter type doesn't
/// mention the arguments before it is checked here, as it would be in its
/// place, and the type depends on the unknown it gets rather than on a fresh
/// variable; each such argument's place and term are returned
/// (proofs-about-definitions.md §5, option B).
pub(super) fn written_result(
    cx: &mut Ctx,
    ty: &Value,
    args: &[Arg],
    holes: bool,
) -> Result<Option<WrittenResult>> {
    written_result_with(cx, ty, args, holes, &[], &mut Vec::new())
}

/// [`written_result`], also checking first the arguments at `vars`, each a
/// variable in scope (SW-5220), as a `_` is; and where the result mentions
/// arguments, their places in `mentioned`.
pub(super) fn written_result_with(
    cx: &mut Ctx,
    ty: &Value,
    args: &[Arg],
    holes: bool,
    vars: &[usize],
    mentioned: &mut Vec<usize>,
) -> Result<Option<WrittenResult>> {
    let g = cx.g();
    let base = cx.level();
    let mut ty = ty.clone();
    let mut supply = Supply::new();
    let mut doms = Vec::new();
    let mut checked = Vec::new();
    let mut written = 0;
    for (i, arg) in args.iter().enumerate() {
        let stop = |x: &Name, icit: Icit| match arg {
            Arg::Named(name, _) => icit.is_implicit() && **x == *name.text,
            Arg::NamedExplicit(..) => icit == Icit::Explicit,
            Arg::Explicit(_) | Arg::Piped(_) | Arg::Default(_) => icit == Icit::Explicit,
        };
        let Some(Value::Pi(_, icit, dom, cod, binder)) =
            implicits(cx, &mut ty, &mut supply, written, stop)?
        else {
            return Ok(None);
        };
        if icit == Icit::Auto {
            return Ok(None);
        }
        doms.push((*dom).clone());
        let first = match (holes, arg) {
            (true, Arg::Explicit(hole @ Expr::Hole(_))) => Some(hole),
            (_, Arg::Explicit(var @ Expr::Var(_))) if vars.contains(&i) => Some(var),
            _ => None,
        };
        if let Some(early) = first
            && !mentions_any(&g, base + written, &dom, written)?
            && let Some(term) = checked_early(cx, early, &dom)?
        {
            let value = cx.eval(&term)?;
            checked.push((i, term));
            ty = cod.apply(&g, value)?;
        } else {
            ty = cod.open(&g, base + written, binder)?;
        }
        written += 1;
    }
    if implicits(cx, &mut ty, &mut supply, written, |_, _| false)?.is_none() {
        return Ok(None);
    }
    // What's left: an auto parameter anywhere in it rules propagation out.
    let mut rest = ty.clone();
    let mut level = base + written;
    loop {
        match force(&g, rest)? {
            Value::Pi(_, Icit::Auto, _, _, _) => return Ok(None),
            Value::Pi(_, _, _, cod, binder) => {
                rest = cod.open(&g, level, binder)?;
                level += 1;
            }
            _ => break,
        }
    }
    let term = quote_folded(&g, base + written, &ty)?;
    mentioned.extend((0..written).filter(|&i| term.mentions(written - 1 - i)));
    if !mentioned.is_empty() {
        return Ok(None);
    }
    Ok(Some((ty, supply, doms, checked)))
}

/// Whether the arguments at `places` among `args` are all variables in
/// scope (a parameter, a lambda's or a pattern's), not local definitions or
/// globals.
pub(super) fn mentioned_variables(cx: &Ctx, args: &[Arg], places: &[usize]) -> Result<bool> {
    for &i in places {
        let Some(Arg::Explicit(Expr::Var(name))) = args.get(i) else {
            return Ok(false);
        };
        if cx.lookup(&name.text).is_none() || cx.local(&name.text)?.is_some() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `arg`, a `_` or a variable, checked against `dom` before the other
/// arguments by [`written_result`]; `None`, with nothing changed, if a
/// variable doesn't check outright (it has another type, or its comparison
/// would wait for an unknown and could fail later, past the point where the
/// call can still be elaborated the ordinary way).
pub(super) fn checked_early(cx: &mut Ctx, arg: &Expr, dom: &Value) -> Result<Option<Term>> {
    if matches!(arg, Expr::Hole(_)) {
        return check(cx, arg, dom).map(Some);
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let queued = cx.e.attempt.queue.len();
    match check(cx, arg, dom) {
        Ok(term) if cx.e.attempt.queue.len() == queued => Ok(Some(term)),
        Ok(_) => {
            snapshot.restore(cx);
            Ok(None)
        }
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => {
            snapshot.restore(cx);
            Ok(None)
        }
    }
}

/// [`written_result`]'s answer: the result type, the implicit arguments, the
/// parameter types of `args`, and the arguments written `_` (and variables)
/// checked already.
pub(super) type WrittenResult = (Value, Supply, Vec<Value>, Vec<(usize, Term)>);

/// Whether `ty`, at `level`, mentions any of the `count` variables just
/// below it.
pub(super) fn mentions_any(g: &Ev, level: usize, ty: &Value, count: usize) -> Result<bool> {
    // Calls stay folded: reading back their unfoldings can be costly, and a
    // call mentions every variable its unfolding does.
    let term = quote_folded(g, level, ty)?;
    Ok((0..count).any(|i| term.mentions(i)))
}

/// Gives the implicit parameters at the front of `ty` metavariables, added
/// to `supply`, until `stop` says to stop at one: that parameter's function
/// type (or `ty`, forced, if it isn't a function type). An auto parameter
/// met before any argument is written (`Set.fromList [auto ord: Ord k] xs`)
/// gets a metavariable too, recorded as an obligation as `insert` would, so
/// the result type reaches the arguments first (its proposition can't
/// mention an argument). `None` at an auto parameter after `written`
/// arguments.
pub(super) fn implicits(
    cx: &mut Ctx,
    ty: &mut Value,
    supply: &mut Supply,
    written: usize,
    stop: impl Fn(&Name, Icit) -> bool,
) -> Result<Option<Value>> {
    let g = cx.g();
    loop {
        let forced = force(&g, ty.clone())?;
        match &forced {
            Value::Pi(x, icit, _, _, _) if stop(x, *icit) => return Ok(Some(forced)),
            Value::Pi(_, Icit::Auto, _, _, _) if written > 0 => return Ok(None),
            Value::Pi(_, icit @ (Icit::Implicit | Icit::Auto), dom, cod, _) => {
                let meta = implicit_arg(cx, *icit, dom);
                let value = cx.eval(&meta)?;
                supply.push_back(meta);
                *ty = cod.apply(&g, value)?;
            }
            _ => return Ok(Some(forced)),
        }
    }
}
