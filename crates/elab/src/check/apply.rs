use super::*;
use stitchwort_core::pretty::Declaration;
use stitchwort_core::value::{Elim, apply_icit, body_seen};

pub(super) fn ctor_args<'a>(args: &[Arg<'a>]) -> Vec<CtorArg<'a>> {
    args.iter()
        .map(|a| match a {
            Arg::Explicit(e) => CtorArg::Pos(e),
            Arg::Named(n, e) => CtorArg::Named(n, e),
            Arg::NamedExplicit(n, e) => CtorArg::NamedExplicit(n, e),
            Arg::Piped(_) => unreachable!("`|>` applies a constructor as a function"),
            Arg::Default(_) => unreachable!("a constructor's fields aren't filled by default"),
        })
        .collect()
}

/// The data type's parameters, then the fields of constructor `c` of `d`,
/// as a signature for named arguments: `Cons [a := Nat] 1 Nil` names
/// `List`'s parameter `a` (D3514). A parameter is implicit in the
/// constructor whatever its bracket in the type's header, and `auto` stays
/// `auto`. One that an implicit field of the same name shadows, as in the
/// declaration, can't be named, so `[n := …]` still means the field.
pub(super) fn ctor_signature(cx: &Ctx, d: DataId, c: usize) -> crate::named::Signature {
    let g = cx.g();
    let data = g.data(d);
    let ctor = &data.ctors()[c];
    let implicit = |i: usize| ctor.implicit.get(i).copied().unwrap_or(false);
    let shadowed =
        |name: &Name| (ctor.fields.iter().enumerate()).any(|(i, (f, _))| implicit(i) && f == name);
    let params = data.params().iter().enumerate().map(|(j, (name, _))| {
        let name = match shadowed(name) {
            true => Name::from("%shadowed"),
            false => name.clone(),
        };
        let icit = match data.auto_params().get(j).copied().unwrap_or(false) {
            true => Icit::Auto,
            false => Icit::Implicit,
        };
        (name, icit)
    });
    let fields = ctor.fields.iter().enumerate().map(|(i, (name, _))| {
        let icit = if implicit(i) {
            Icit::Implicit
        } else {
            Icit::Explicit
        };
        (name.clone(), icit)
    });
    crate::named::declared(params.chain(fields).collect::<Vec<_>>())
}

/// What a constructor's arguments give: the data type's parameters named,
/// and each field.
pub(super) struct CtorGiven<'a> {
    pub(super) params: Vec<Option<&'a Expr>>,
    pub(super) fields: Vec<Option<&'a Expr>>,
}

/// What `args` give each field of constructor `c` of `d`, and each of the
/// data type's parameters named (§4.2 rule 1, D1096, D3514), or an error if
/// they don't fit its signature.
pub(super) fn ctor_fill<'a>(
    cx: &Ctx,
    d: DataId,
    c: usize,
    args: &[CtorArg<'a>],
) -> Result<CtorGiven<'a>> {
    let ctor = &cx.g().data(d).ctors()[c];
    let as_args: Vec<Arg<'a>> = (args.iter())
        .map(|a| match a {
            CtorArg::Pos(e) => Arg::Explicit(e),
            CtorArg::Named(n, e) => Arg::Named(n, e),
            CtorArg::NamedExplicit(n, e) => Arg::NamedExplicit(n, e),
        })
        .collect();
    let sig = ctor_signature(cx, d, c);
    let (assigned, overflow) = crate::named::assign(cx, &sig, &as_args).map_err(|e| {
        // The constructor's own wording for a field it doesn't have.
        if e.kind == Kind::UnknownName {
            let mut e = e;
            let told = cx.e.ctor_told(d, c);
            e.message = format!("`{told}` has no such field or type parameter");
            if let Some(label) = e.labels.first_mut() {
                let data = cx.e.declared_told(Declaration::Data(d));
                label.message = format!("not a field of `{told}` or a parameter of `{data}`");
            }
            e
        } else {
            e
        }
    })?;
    if !overflow.is_empty() {
        let wanted = sig
            .params
            .iter()
            .filter(|p| p.icit == Icit::Explicit)
            .count();
        let given = (args.iter())
            .filter(|a| !matches!(a, CtorArg::Named(..)))
            .count();
        let told = cx.e.ctor_told(d, c);
        let mut error = match overflow.iter().find_map(argument_span) {
            Some(span) => {
                let plural = if wanted == 1 { "argument" } else { "arguments" };
                Diagnostic::error(
                    "E-NOT-A-FUNCTION",
                    format!("`{told}` takes {wanted} {plural}, but is given {given}"),
                )
                .with_label(span, "this argument is extra")
            }
            None => cx.error(
                "E-NOT-A-FUNCTION",
                format!("`{told}` takes {wanted} argument(s)"),
                format!("it's given {given}"),
            ),
        };
        if let Some(note) = args.iter().find_map(|a| match a {
            CtorArg::Pos(e) => negative_argument_note(e),
            _ => None,
        }) {
            error = error.with_note(note);
        }
        // `Nil Nat`, as if the type's parameters were explicit: an extra
        // argument that names a type.
        let names_a_type = |arg: &Arg| {
            let &Arg::Explicit(mut e) = arg else {
                return false;
            };
            while let Expr::App(f, _) = e {
                e = f;
            }
            matches!(e, Expr::Var(name)
                if cx.lookup(&name.text).is_none()
                    && matches!(cx.e.named(&name.text), Some((Global::Data(_), _))))
        };
        let data = cx.g().data(d);
        if overflow.iter().any(names_a_type)
            && let Some((param, _)) = (sig.params.iter().zip(data.params()))
                .find(|(p, _)| p.icit != Icit::Explicit && !p.name.starts_with('%'))
        {
            error = error.with_note(format!(
                "`{}`'s parameters are given by name, if at all: `{told} [{} := …]`",
                cx.e.declared_told(Declaration::Data(d)),
                param.name
            ));
        }
        return Err(match cx.e.hiding_note(&ctor.name) {
            Some(note) => error.with_note(note),
            None => error,
        });
    }
    let mut given: Vec<Option<&Expr>> = (assigned.into_iter())
        .map(|a| match a {
            Some(Arg::Explicit(e) | Arg::Named(_, e)) => Some(e),
            _ => None,
        })
        .collect();
    let fields = given.split_off(cx.g().data(d).params().len());
    Ok(CtorGiven {
        params: given,
        fields,
    })
}

/// The explicit fields of constructor `c` of `d` that `args` leave out: the
/// parameters of the function the application is.
pub(super) fn ctor_missing(cx: &Ctx, d: DataId, c: usize, args: &[CtorArg]) -> Result<Vec<Name>> {
    let given = ctor_fill(cx, d, c, args)?.fields;
    let ctor = &cx.g().data(d).ctors()[c];
    Ok((ctor.fields.iter().enumerate())
        .filter(|(i, _)| !ctor.implicit.get(*i).copied().unwrap_or(false) && given[*i].is_none())
        .map(|(_, (name, _))| name.clone())
        .collect())
}

/// Applies `head` to `args`, inserting implicit arguments where needed.
pub(crate) fn apply_args(cx: &mut Ctx, head: (Term, Value), args: &[Arg]) -> Result<(Term, Value)> {
    apply_args_with_at(cx, head, args, &mut Supply::new(), false)
}

/// [`apply_args`] for a call whose head is written as the function's name,
/// so that too many arguments can name it.
pub(super) fn apply_args_named(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
) -> Result<(Term, Value)> {
    apply_args_with_at(cx, head, args, &mut Supply::new(), true)
}

/// Implicit arguments made in advance, used in order before any new ones:
/// those [`written_result`] made, so the application is elaborated with the
/// metavariables its expected type has already been compared with.
pub(crate) type Supply = std::collections::VecDeque<Term>;

/// [`apply_args`], taking implicit arguments from `supply` first.
///
/// An argument that is a lambda (or a method section) whose parameter type
/// isn't known yet when it's reached is checked after the later arguments,
/// which may fix that type: `List.map (p => p.name) people`. Only the
/// checking order changes; the term's arguments stay in place. A section is
/// always postponed then, unless a later parameter's type depends on it; a
/// plain lambda, or a section with such a dependent, only if checking it in
/// place fails, so what already worked is elaborated as before. A dependent
/// parameter's type holds a placeholder for the lambda until it's checked,
/// which the argument given may solve, as in `memMapElim (e => e.fst) y xs
/// listed` with `listed: y ∈ xs.map (e => e.fst)`. If the application fails
/// anyway, the error is the one checking it in place gave.
pub(crate) fn apply_args_with(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    apply_args_with_at(cx, head, args, supply, false)
}

/// [`apply_args_with`], also saying whether the head is written as the
/// function's name: only then can too many arguments name it.
pub(super) fn apply_args_with_at(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    let _phase = step_phases().then(|| cx.g().machine.budget.phase(Phase::Apply));
    // The rarer cases are functions of their own, so that this one's frame,
    // which every nested application's argument stands on, holds only what
    // the common path needs.
    if crate::named::any(args) {
        return apply_named_args(cx, head, args, supply, named_head);
    }
    apply_args_in_place(cx, head, args, supply, named_head)
}

/// [`apply_args_with_at`] for arguments all in their parameters' places.
#[inline]
pub(super) fn apply_args_in_place(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    if (args.iter()).any(|a| matches!(a, Arg::Explicit(value) if numbers_in_list(value))) {
        return apply_args_retrying(cx, head, args, supply, named_head);
    }
    apply_args_once(cx, head, args, supply, named_head)
}

/// [`apply_args_with_at`] for arguments some of which are named: in their
/// parameters' places (`named.rs`).
#[inline(never)]
pub(super) fn apply_named_args(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    let sig = crate::named::signature(cx, &head.1)?;
    // Names behind a type that computes once the arguments are given:
    // `(pick 1) (count := 2)` for `pick 1 (count := 2)`.
    if let Some((first, rest)) = crate::named::split(cx, &sig, args)? {
        let head = apply_args_with_at(cx, head, &first, supply, named_head)?;
        return apply_args_with_at(cx, head, &rest, supply, named_head);
    }
    let slots = crate::named::plan(cx, &sig, args, None)?;
    match crate::named::positional(&slots) {
        Some(positional) => apply_args_in_place(cx, head, &positional, supply, named_head),
        None => crate::named::apply_slots(cx, head, &slots),
    }
}

/// The error of the first argument of an application that failed in place
/// and was held for after the expected type: boxed, as it is rare, and the
/// frames that pass it on are under every nested argument's check.
pub(super) type FirstError = Option<Box<Diagnostic>>;

/// One go at [`apply_args_postponing`], giving the first argument error kept
/// for after the expected type where one failed in place.
#[inline]
pub(super) fn apply_args_once(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    let mut first_error = None;
    let settled = cx.e.decl.settled.borrow().len();
    let called = called_definition(&head.0);
    match apply_args_postponing(cx, head, args, supply, &mut first_error, named_head) {
        Err(e) if !crate::undo::fatal(&e) => {
            if cx.e.decl.settled.borrow().len() > settled {
                settled_call_failed(cx, settled);
            }
            let e = first_error.map_or(e, |first| *first);
            Err(match called {
                Some((called, before)) => {
                    crate::field_value::part_made_argument(cx, called, before, args, e)
                }
                None => e,
            })
        }
        result => result,
    }
}

/// A list with number literals among the arguments: as written first, and
/// only if that fails with it checked last (`numbers_in_list`).
#[inline(never)]
pub(super) fn apply_args_retrying(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    supply: &mut Supply,
    named_head: bool,
) -> Result<(Term, Value)> {
    let saved = supply.clone();
    let (result, left) = retrying(cx, |cx| {
        let mut left = saved.clone();
        apply_args_once(cx, head.clone(), args, &mut left, named_head).map(|result| (result, left))
    })?;
    *supply = left;
    Ok(result)
}

/// Runs `f`, an application; if it fails, once more with an argument that
/// is a list of numbers whose element type isn't known checked after the
/// arguments after it ([`numbers_in_list`]), so what already elaborated is
/// elaborated as before. If that fails too, its error is the one given.
///
/// Kept by stage 5 (docs/proposals/postponement.md, "As built (stage 5)"):
/// two programs still need it, each a gap in what waits. A tuple checked
/// against an unknown infers its parts, so its literals are `Nat` at once
/// (2021 Day17's `[(7, 2), …].map (((dx, dy)) => …)`), and a lambda checked
/// against a type that is an unknown applied to variables fails rather
/// than waiting (`reject/decreasing-lambda-in-data.sw`).
pub(super) fn retrying<T>(cx: &mut Ctx, f: impl Fn(&mut Ctx) -> Result<T>) -> Result<T> {
    if cx.e.decl.late_literals.get() > 0 {
        return f(cx);
    }
    let first_try = crate::undo::Snapshot::take(cx);
    let result = f(cx);
    let first_error = match &result {
        Err(e) if !crate::undo::fatal(e) => e,
        _ => return result,
    };
    let fired = crate::retries::fire(crate::retries::Site::LateLiterals, None, first_error);
    first_try.restore(cx);
    crate::queue::note_retried(cx.e);
    let second_try = crate::undo::Snapshot::take(cx);
    cx.e.decl.late_literals.set(1);
    let again = f(cx);
    cx.e.decl.late_literals.set(0);
    fired.outcome(&again);
    match again {
        Err(e) if crate::undo::fatal(&e) => Err(e),
        // Its error blames the literal that doesn't fit the type its
        // siblings gave, where the first one blames the siblings for not
        // being the type the literal defaulted to.
        Err(e) => Err(second_try.restore_saying(cx).again_with(cx, e)),
        ok => ok,
    }
}

/// [`apply_args_with`], keeping the error of the first argument that failed
/// in place and was kept for after the expected type. Each kind of argument
/// is applied by a function of its own, so that this loop's frame, which
/// every nested argument's check stands on, holds only what they share.
#[inline(never)]
pub(super) fn apply_args_postponing<'a>(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg<'a>],
    supply: &mut Supply,
    first_error: &mut FirstError,
    named_head: bool,
) -> Result<(Term, Value)> {
    let mut applied = head;
    let mut held = Held::start(cx, args);
    if let Some(expected) = held.expecting_named.clone() {
        applied = settle_from_expected(cx, applied, args, &expected, supply)?;
    }
    // The argument just passed, when it was a name given as a function.
    let mut function_name: Option<&AstName> = None;
    for (i, arg) in args.iter().enumerate() {
        let previous_function_name = function_name.take();
        applied = match arg {
            Arg::Explicit(value @ Expr::Lam(..)) => {
                let later = &args[i + 1..];
                lambda_arg(cx, applied, value, later, supply, &mut held, first_error)?
            }
            Arg::Explicit(value @ Expr::Tuple(..)) if cx.e.decl.last_check.waits(value.span()) => {
                lambdas_in_tuple(cx, applied, value, &args[i + 1..], supply, &mut held)?
            }
            Arg::NamedExplicit(..) => {
                unreachable!("`apply_args_with` puts named arguments in their places")
            }
            Arg::Named(name, value) => named_arg(cx, applied, name, value, supply)?,
            Arg::Piped(piped) => piped_arg(cx, applied, piped, supply)?,
            Arg::Default(default) => default_arg(cx, applied, *default, supply)?,
            Arg::Explicit(value) => {
                let at = Position {
                    value,
                    later: &args[i + 1..],
                    previous_function_name,
                    named_head,
                    after_open: i > 0 && matches!(args[i - 1], Arg::Explicit(Expr::Goal(_))),
                };
                let (next, name) = explicit_arg(cx, applied, at, supply, &mut held, first_error)?;
                function_name = name;
                next
            }
        };
        note_argument(cx, &applied.0, arg);
    }
    let (term, ty) = applied;
    finish_application(cx, term, ty, held, first_error)
}

/// The application `term` of type `ty` to `args`, whose expected type
/// `expected` (unforced) is known, with its leading implicit type arguments
/// given before its arguments are checked. Where the result its type
/// promises is a call of the same definition as `expected`, an implicit
/// type parameter that is an argument of that call on its own (`t` and `b`
/// in `Parse.runsBind`'s `Parse.Runs [t] [b] …`) is given `expected`'s
/// argument there, as `[t := Char]` would give it, if it has the type the
/// definition's parameter there has; the other leading implicits get
/// unknowns, as the first argument would give them. Types mentioning such
/// a parameter (a parser's row, a lambda's result) are then known in
/// everything checked after, rather than holding an unknown solved later,
/// which every comparison reads through its solution: a nested chain of
/// such lemmas took 60% more steps with `t` unknown (SW-3282), and 2020
/// day 2's proofs 30% fewer once `b` was given too (SW-3307). The
/// comparison at the end still checks the whole type. Where the guess was
/// wrong (a call whose type matches `expected` only once unfolded: `Ph Nat
/// 0` against `Ph Char 0`, where `Ph` doesn't use its type parameter), the
/// declaration fails, and is elaborated once more with nothing settled
/// (`Elaborator::settle_retried`).
#[inline(never)]
pub(super) fn settle_from_expected(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    args: &[Arg],
    expected: &Value,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    if !cx.e.decl.settling.get()
        || !supply.is_empty()
        || !matches!(args.first(), Some(Arg::Explicit(_)))
        || args
            .iter()
            .any(|a| matches!(a, Arg::Named(..) | Arg::NamedExplicit(..)))
    {
        return Ok((term, ty));
    }
    let Some((want, want_spine)) = call_parts(expected) else {
        return Ok((term, ty));
    };
    let g = cx.g();
    let base = cx.level();
    // The leading implicit parameters, whether each is a type, and the
    // result past every parameter the type spells out, without unfolding a
    // call (the result itself may unfold to a function type).
    let mut types: Vec<Option<Value>> = Vec::new();
    let mut leading = true;
    let mut result = force(&g, ty.clone())?;
    let mut level = base;
    while let Value::Pi(_, icit, dom, cod, binder) = result {
        leading = leading && icit.is_implicit();
        if leading {
            let sort = force(&g, (*dom).clone())?;
            let is_type = icit == Icit::Implicit && matches!(sort, Value::Sort(_));
            types.push(is_type.then_some(sort));
        }
        result = cod.open(&g, level, binder)?;
        level += 1;
    }
    let implicit = types.len();
    let Some((found, found_spine)) = call_parts(&result) else {
        return Ok((term, ty));
    };
    // `expected` a call of another definition, defined as one of this
    // (`Reads p spec`, which is `ReadsIn any p spec`): that call's
    // arguments.
    let unfolded;
    let (want, want_spine) = if found != want
        && let Value::Call(..) = expected
        && let Value::Call(id, spine, _) =
            stitchwort_core::value::unfold_once(&g, want, want_spine.clone())?
        && id == found
    {
        unfolded = spine;
        (id, &unfolded)
    } else {
        (want, want_spine)
    };
    if found != want || found_spine.len() != want_spine.len() {
        return Ok((term, ty));
    }
    // For each leading implicit parameter, `expected`'s argument where the
    // result has that parameter alone.
    let mut given: Vec<Option<Term>> = vec![None; implicit];
    for (position, (a, b)) in found_spine.iter().zip(want_spine.iter()).enumerate() {
        let (stitchwort_core::value::Elim::App(a, _), stitchwort_core::value::Elim::App(b, _)) =
            (a, b)
        else {
            continue;
        };
        if let Value::Neutral(Head::Var(l, _, _), spine) = force(&g, a.clone())?
            && spine.is_empty()
            && (base..base + implicit).contains(&l)
            && let Some(sort) = &types[l - base]
            && given[l - base].is_none()
            && parameter_type_is(cx, want, want_spine, position, sort)?
        {
            given[l - base] = Some(quote_or_written(&g, base, b)?.0);
        }
    }
    if given.iter().all(Option::is_none) {
        return Ok((term, ty));
    }
    let mut noted = false;
    for value in given {
        let Value::Pi(x, icit, dom, cod, _) = force(&g, ty.clone())? else {
            unreachable!("the leading implicit parameters were counted above");
        };
        let settled = value.is_some();
        let arg = match value {
            Some(arg) => arg,
            None => {
                let call = next_argument(&term);
                let meta = supplied_arg(cx, icit, &dom, supply, call);
                note_origin(cx, &meta, &x, &term, Some((icit, &dom)));
                crate::lift::auto_proof_arg(cx, icit, meta, &dom)?
            }
        };
        let value = cx.eval(&arg)?;
        if settled && !std::mem::replace(&mut noted, true) {
            note_settled(cx, args, &x, &value);
        }
        term = Term::app_icit(term, arg, icit);
        ty = cod.apply(&g, value)?;
    }
    Ok((term, ty))
}

/// Notes that the call with `args` was given its type parameter `x` (and
/// perhaps others) the type `given` from its expected type
/// (`Decl::settled`), at the whole call if that is where elaboration is,
/// or else at its arguments.
pub(super) fn note_settled(cx: &Ctx, args: &[Arg], x: &Name, given: &Value) {
    cx.e.decl.known_arms.note_settled();
    let Some(at) = args
        .iter()
        .filter_map(|a| match a {
            Arg::Explicit(e) => Some(e.span()),
            _ => None,
        })
        .reduce(Span::to)
    else {
        return;
    };
    let at = if crate::lift::within(cx.span, at) {
        cx.span
    } else {
        at
    };
    cx.e.decl.settled.borrow_mut().push(crate::state::Settled {
        span: at,
        param: x.clone(),
        given: given.clone(),
        metas: cx.e.attempt.store.mark().metas,
        undone: false,
        given_shown: None,
        note: None,
    });
}

/// After an application given type arguments from its expected type failed
/// (its entry the `index`th of `Decl::settled`): the note its error gets if
/// the body fails with it, printed now, while the unknowns in it are solved.
/// Only the type given: printing the expected type at every failed call,
/// most of them speculative, cost 2020 day 2's proofs 0.4% more steps.
#[inline(never)]
pub(super) fn settled_call_failed(cx: &Ctx, index: usize) {
    let mut settled = cx.e.decl.settled.borrow_mut();
    let Some(entry) = settled.get_mut(index) else {
        return;
    };
    if entry.note.is_none() && !entry.undone {
        let given = cx.show(&entry.given);
        entry.note = Some(format!(
            "`{}` was taken as `{given}` from the expected type",
            entry.param,
        ));
        entry.given_shown = Some(given);
    }
}

/// Whether the parameter at `position` of the definition `id`, applied to
/// `spine`, has type `sort`: a goal's argument given to a type parameter
/// must be a type of that sort, not merely in the same place (`Dep (Type →
/// Type) (b => List b) 0` against a result `Dep Type t n`).
pub(super) fn parameter_type_is(
    cx: &Ctx,
    id: stitchwort_core::DefId,
    spine: &stitchwort_core::value::Spine,
    position: usize,
    sort: &Value,
) -> Result<bool> {
    let g = cx.g();
    let mut ty = crate::kernel::def_ty(&g, id)?;
    for (i, elim) in spine.iter().enumerate() {
        let (Value::Pi(_, _, dom, cod, _), stitchwort_core::value::Elim::App(arg, _)) =
            (force(&g, ty)?, elim)
        else {
            return Ok(false);
        };
        if i == position {
            return cx.conv_now(&dom, sort);
        }
        ty = cod.apply(&g, arg.clone())?;
    }
    Ok(false)
}

/// The definition `value` calls and the call's spine, if it is a call of a
/// definition, folded or not.
pub(super) fn call_parts(
    value: &Value,
) -> Option<(stitchwort_core::DefId, &stitchwort_core::value::Spine)> {
    match value {
        Value::Call(id, spine, _) | Value::Neutral(Head::Def(id), spine) => Some((*id, spine)),
        _ => None,
    }
}

/// Whether a lambda or a section where `ty` is expected is inferred, having
/// nothing to be checked against ([`lambda_of_unknown_type`]): `ty` is a
/// bare unknown.
///
/// Decided before anything is tried: a check of one against a bare unknown
/// has only one outcome, the refusal "this is a function, but …"
/// (`check_value_against`'s last lambda arm). The one check that does
/// otherwise is of a divergence case's body in the prelude, which infers by
/// its own rule (`check_special`), and is left to it.
///
/// Nor where an argument around this one is checked again if it fails
/// ([`Decl::checked_again`](crate::state::Decl::checked_again)): failing is
/// what has it checked with the type known.
pub(super) fn lambda_is_inferred(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(!cx.e.decl.checked_again.get()
        && !cx.e.divergence_case_body()
        && matches!(
            force(&cx.g(), ty.clone())?,
            Value::Neutral(Head::Meta(_), _)
        ))
}

/// The lambda or section `lambda`, an argument or a list's item whose
/// expected type `dom` is still an unknown ([`lambda_is_inferred`]), so that
/// there is nothing to check it against: inferred, as `let f := x => …` is,
/// and its type compared with `dom`, which that solves (or, for an unknown
/// that can't take it, reports as any inferred argument's mismatch).
#[inline(never)]
pub(super) fn lambda_of_unknown_type(cx: &mut Ctx, lambda: &Expr, dom: &Value) -> Result<Term> {
    let inferred = infer(cx, lambda)?;
    inferred_against(cx, lambda, inferred, dom, dom)
}

/// An application up to a lambda argument, with that parameter's type and
/// what follows it. On the heap, since the lambda's body stands on the frames
/// that hold it (SW-8575).
struct AtLambda {
    term: Term,
    ty: Value,
    dom: Value,
    cod: Closure,
}

impl AtLambda {
    /// The application of it to `value`, and its type.
    #[allow(clippy::boxed_local)]
    #[inline(never)]
    fn applied(self: Box<Self>, cx: &mut Ctx, value: Term) -> Result<(Term, Value)> {
        let ty = (self.cod).apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &value))?;
        Ok((Term::app(self.term, value), ty))
    }
}

/// A lambda argument `value` of the application `term` of type `ty`:
/// checked in place, or held for after the expected type.
#[inline(never)]
pub(super) fn lambda_arg<'a>(
    cx: &mut Ctx,
    head: (Term, Value),
    value: &'a Expr,
    later: &[Arg],
    supply: &mut Supply,
    held: &mut Held<'a>,
    first_error: &mut FirstError,
) -> Result<(Term, Value)> {
    // A lambda is checked in place: what in it needs a type
    // the later arguments give (a `.field`, a number, a record
    // literal, a `match`) waits in the queue and is resumed at
    // this application's end (W1). Where the application's
    // expected type is known, a lambda whose type has unknowns
    // that fails in place is checked again once the
    // application's type has been compared with it, if no
    // later parameter's type mentions it: a proof found from
    // its goal (postponement.md §5.11, kept).
    let (at, late_able) = lambda_parameter(cx, head, supply, held.expecting.is_some())?;
    if cx.e.decl.last_check.waits(value.span())
        && (late_able || lambda_may_wait(cx, (&at.dom, &at.cod), later)?)
    {
        return lambda_held(cx, at, value, held, None);
    }
    if late_able {
        return lambda_tried(cx, at, value, held, first_error);
    }
    // A lambda where nothing says yet what is expected (`f`'s `a` in
    // `f (x => …) |> g`, before `g` has said what `a` is) can't be
    // checked against it. It is elaborated as a lambda with no expected
    // type is, with unknowns for its parameters' and result's types
    // that what comes later settles, and what in its body needs them
    // waits in the queue as under any lambda (SW-7992). A section
    // (`f (.weight) |> g`) is one too, and is a function from then on:
    // only where a `FieldOf` is already expected is it a field.
    let waits = takes_apart_unknown(cx, &at, later, value.span())?;
    if lambda_is_inferred(cx, &at.dom)? {
        let value = lambda_of_unknown_type(cx, value, &at.dom)?;
        return at.applied(cx, value);
    }
    let snapshot = (waits || cx.e.decl.last_check.may_wait())
        .then(|| Box::new(crate::undo::Snapshot::take(cx)));
    match check_arg(cx, &at.term, value, &at.dom) {
        Ok(value) => at.applied(cx, value),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(e) if waits && e.kind == Kind::CannotInfer => {
            lambda_put_off(cx, at, value, held, snapshot, e)
        }
        Err(e) => lambda_failed(cx, at, (value, later), held, snapshot, e),
    }
}

/// A tuple argument `value` with a lambda in it, of the application `head`, in
/// the last check of a body ([`crate::last_check`]): it waits for the arguments
/// after it or the application's expected type, as a lambda does, if those may
/// say more of its type. In an earlier check it is inferred, and says itself
/// what its type is: `both (x => x + 1, 2) (p => p.fst p.snd)`.
#[inline(never)]
fn lambdas_in_tuple<'a>(
    cx: &mut Ctx,
    head: (Term, Value),
    value: &'a Expr,
    later: &[Arg],
    supply: &mut Supply,
    held: &mut Held<'a>,
) -> Result<(Term, Value)> {
    let (at, late_able) = lambda_parameter(cx, head, supply, held.expecting.is_some())?;
    if late_able || lambda_may_wait(cx, (&at.dom, &at.cod), later)? {
        return lambda_held(cx, at, value, held, None);
    }
    let value = check_arg(cx, &at.term, value, &at.dom)?;
    at.applied(cx, value)
}

/// Whether a lambda whose parameter's type is `dom`, before `cod`, with the
/// arguments `later` after it, can wait for them: there are some, its type has
/// unknowns that they may fix, and no type of theirs that isn't a lambda's
/// depends on it.
#[inline(never)]
fn lambda_may_wait(cx: &Ctx, (dom, cod): (&Value, &Closure), later: &[Arg]) -> Result<bool> {
    Ok(
        (later.iter()).any(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_)))
            && only_lambdas_depend_on_it(&cod.body, later)
            && crate::interfaces::has_unsolved(cx, dom)?,
    )
}

/// Notes the lambda `value`, which failed against `dom`, before `cod` and with
/// the arguments `later` after it, for the last check of the body
/// ([`crate::last_check`]) if that can know more of its type: there are unknowns
/// in it, and arguments after it that may fix them ([`lambda_may_wait`]), or a
/// computation is what the call gives, whose place has a row. For any other,
/// such as a wrong proof that is its call's one argument, a whole check more
/// would come to the same. The look is no part of the check: a failure is mostly
/// one of a try that something else saves.
#[cold]
#[inline(never)]
fn note_failed_lambda(cx: &Ctx, value: &Expr, (dom, cod): (&Value, &Closure), later: &[Arg]) {
    let budget = &cx.e.kernel.machine.budget;
    let helped: Result<bool> = budget.aside(crate::assume::side_limits(), || {
        Ok(lambda_may_wait(cx, (dom, cod), later)?
            || gives_computation(cx, &cod.body) && crate::interfaces::has_unsolved(cx, dom)?)
    });
    if helped.unwrap_or(false) {
        cx.e.decl.last_check.note_lambda(value.span());
    }
}

/// Whether `ty`, after its parameters, is written as a computation's type.
fn gives_computation(cx: &Ctx, ty: &Rc<Term>) -> bool {
    let mut ty = ty;
    while let Term::Pi(_, _, _, cod, _) = ty.strip_loc() {
        ty = cod;
    }
    effects::comp_result_term(cx, ty).is_some()
}

/// [`lambda_arg`]'s end for a lambda that failed in place with `e`, which that
/// is the application's error for: noted for the last check of the body
/// ([`crate::last_check`]) if its type has unknowns. In that check, one that
/// wasn't noted before waits for the arguments after it from here.
#[cold]
#[inline(never)]
fn lambda_failed<'a>(
    cx: &mut Ctx,
    at: Box<AtLambda>,
    (value, later): (&'a Expr, &[Arg]),
    held: &mut Held<'a>,
    snapshot: Option<Box<crate::undo::Snapshot>>,
    e: Diagnostic,
) -> Result<(Term, Value)> {
    if cx.e.decl.last_check.may_wait()
        && let Some(snapshot) = snapshot
    {
        let e = snapshot.restore_with(cx, e);
        if !lambda_may_wait(cx, (&at.dom, &at.cod), later)? {
            return Err(e);
        }
        cx.e.decl.last_check.note_lambda(value.span());
        return lambda_held(cx, at, value, held, None);
    }
    note_failed_lambda(cx, value, (&at.dom, &at.cod), later);
    Err(e)
}

/// [`lambda_arg`]'s parameter, and whether the lambda may be checked after
/// the application's expected type, if that is known (`expecting`).
#[inline(never)]
fn lambda_parameter(
    cx: &mut Ctx,
    (term, ty): (Term, Value),
    supply: &mut Supply,
    expecting: bool,
) -> Result<(Box<AtLambda>, bool)> {
    let (term, ty) = insert_with(cx, term, ty, supply)?;
    let (dom, cod) = function_parts(cx, &ty)?;
    let late_able = expecting
        && only_lambdas_depend_on_it(&cod.body, &[])
        && crate::interfaces::has_unsolved(cx, &dom)?;
    let at = AtLambda { term, ty, dom, cod };
    Ok((Box::new(at), late_able))
}

/// Whether a lambda's parameter is a proposition not yet known, which
/// it can't take apart (a tuple pattern can't tell `∧` from `∃`): it
/// is checked again after the arguments after it, which may say
/// what it is: `applyP ((a, b) => b) h` (proof-tuples.md §4.2).
#[inline(never)]
fn takes_apart_unknown(cx: &mut Ctx, function: &AtLambda, later: &[Arg], at: Span) -> Result<bool> {
    Ok(
        (later.iter()).any(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_)))
            && only_lambdas_depend_on_it(&function.cod.body, later)
            && matches!(force(&cx.g(), function.dom.clone())?, Value::Pi(_, _, ref param, _, _)
                if crate::prop_unknown(cx, &force(&cx.g(), (**param).clone())?, at)),
    )
}

/// [`lambda_arg`]'s end for a lambda that failed in place with `e`: put off
/// until the later arguments are checked, if there is a `snapshot` to go back
/// to.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn lambda_put_off<'a>(
    cx: &mut Ctx,
    at: Box<AtLambda>,
    value: &'a Expr,
    held: &mut Held<'a>,
    snapshot: Option<Box<crate::undo::Snapshot>>,
    e: Diagnostic,
) -> Result<(Term, Value)> {
    let Some(snapshot) = snapshot else {
        return Err(e);
    };
    snapshot.restore(cx);
    let AtLambda {
        mut term,
        mut ty,
        dom,
        cod,
    } = *at;
    let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
    held.deferred()
        .postponed
        .push((value, dom, placeholder, id));
    Ok((term, ty))
}

/// [`lambda_arg`] of a lambda that may be checked again after the
/// application's expected type: tried in place, or held.
#[inline(never)]
fn lambda_tried<'a>(
    cx: &mut Ctx,
    at: Box<AtLambda>,
    value: &'a Expr,
    held: &mut Held<'a>,
    first_error: &mut FirstError,
) -> Result<(Term, Value)> {
    // Inside another lambda's trial in place, in an application
    // elaborated again after a propagation by `_`s failed, it
    // waits for the expected type at once: tried in place and
    // again after it at every level, a failing proof of n
    // nested lambdas costs 2^n (SW-2638).
    let again = cx.e.decl.no_hole_propagation.get() > 0;
    if held.hold_lambdas || (again && cx.e.decl.in_place_trial.get() > 0) {
        return lambda_held(cx, at, value, held, None);
    }
    let snapshot = Box::new(crate::undo::Snapshot::take(cx));
    let trial = &cx.e.decl.in_place_trial;
    trial.set(trial.get() + usize::from(again));
    // Held if it fails, so a retry inside waits for the check after it.
    let (checked, _) = checked_again(cx, true, |cx| {
        holes_retry_as(cx, HolesRetry::Deferred, |cx| {
            check_arg(cx, &at.term, value, &at.dom)
        })
    });
    let trial = &cx.e.decl.in_place_trial;
    trial.set(trial.get() - usize::from(again));
    match checked {
        Ok(value) => at.applied(cx, value),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        // Inside a lambda tried in place itself, that one is checked again
        // with more known: held here too, each is checked twice at every
        // level (`waiting_for_the_outermost`).
        Err(e)
            if cx.e.decl.holds_put_off.get() && LambdaWaits::put_off(&cx.e.decl.lambda_waits) =>
        {
            cx.e.decl.holes_retry_skipped.set(true);
            Err(e)
        }
        Err(e) => {
            let e = snapshot.restore_with(cx, e);
            if cx.e.decl.last_check.may_wait() {
                // Held at once if the check around is made again.
                cx.e.decl.last_check.note_lambda(value.span());
            }
            let failed = crate::retries::enabled().then(|| e.clone());
            first_error.get_or_insert_with(|| Box::new(e));
            lambda_held(cx, at, value, held, failed)
        }
    }
}

/// Holds [`lambda_arg`]'s lambda for after the application's expected type;
/// `failed` is its error in place, if that is counted.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn lambda_held<'a>(
    cx: &mut Ctx,
    at: Box<AtLambda>,
    value: &'a Expr,
    held: &mut Held<'a>,
    failed: Option<Diagnostic>,
) -> Result<(Term, Value)> {
    let AtLambda {
        mut term,
        mut ty,
        dom,
        cod,
    } = *at;
    let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
    if let Some(e) = failed {
        held.failed_in_place.get_or_insert_default().push((id, e));
    }
    held.after_expected.push((value, dom, placeholder, id));
    Ok((term, ty))
}

/// `[name := value]`, an implicit or `auto` argument by name, of the
/// application `term` of type `ty`.
#[inline(never)]
pub(super) fn named_arg(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    name: &AstName,
    value: &Expr,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    (term, ty) = insert_until(cx, term, ty, name, supply)?;
    let Value::Pi(_, icit, dom, cod, _) = force(&cx.g(), ty.clone())? else {
        unreachable!("insert_until stops at the named implicit parameter");
    };
    let value_span = value.span();
    let redundant = icit == Icit::Auto && crate::decreasing::auto_finds_given(cx, name, &dom)?;
    let goals = cx.e.pending_goals();
    let value = crate::lift::inside_proof(cx, &dom, |cx| check(cx, value, &dom))?;
    // A `?` written in the proof is there to show its goal: not redundant.
    if redundant && cx.e.pending_goals() == goals {
        cx.e.note_lint_decreasing_redundant(value_span);
    }
    let value = crate::lift::lift_proof(cx, value, &dom)?;
    ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &value))?;
    term = Term::app_icit(term, value, icit);
    Ok((term, ty))
}

/// The value piped in by `|>`, an argument of the application `term` of
/// type `ty`.
#[inline(never)]
pub(super) fn piped_arg(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    piped: &Piped,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    (term, ty) = insert_with(cx, term, ty, supply)?;
    let (dom, cod) = function_parts(cx, &ty)?;
    if !cx.unify(&piped.ty, &dom)? {
        let e = piped_mismatch(cx, piped, &dom);
        return Err(effects::marked_awaiting(cx, &piped.ty, e));
    }
    ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &piped.term))?;
    term = Term::app(term, piped.term.clone());
    Ok((term, ty))
}

/// A parameter's default, the argument of the application `term` of type
/// `ty` where the call leaves it out.
#[inline(never)]
pub(super) fn default_arg(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    default: crate::defaults::DefaultRef,
    supply: &mut Supply,
) -> Result<(Term, Value)> {
    (term, ty) = insert_with(cx, term, ty, supply)?;
    let (_, cod) = function_parts(cx, &ty)?;
    let value = crate::defaults::helper_call(cx, default, &term)?;
    ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &value))?;
    term = Term::app(term, value);
    Ok((term, ty))
}

/// An explicit argument other than a lambda, of the application `term` of
/// type `ty`: checked in place, or held back. With the argument's name,
/// if it is a name given as a function.
///
/// Its check, which may recurse to any depth, runs from here; what comes
/// before and after it is out of line, so that this frame holds little more
/// than what they share.
#[inline(never)]
pub(super) fn explicit_arg<'a>(
    cx: &mut Ctx,
    applied: (Term, Value),
    at: Position<'a, '_>,
    supply: &mut Supply,
    held: &mut Held<'a>,
    first_error: &mut FirstError,
) -> Result<((Term, Value), Option<&'a AstName>)> {
    let (value, later) = (at.value, at.later);
    let ready = match explicit_arg_ready(cx, applied, at, supply, held)? {
        Ready::Held(applied) => return Ok((applied, None)),
        Ready::Check(ready) => ready,
    };
    if let Some(applied) = by_arguments_first(cx, &ready, value, held)? {
        return Ok((applied, None));
    }
    let given = ready.as_lambda.as_deref().unwrap_or(value);
    let (checked, deferred) = if ready.snapshot.is_some() {
        let again = held_if_it_fails(cx, given, &ready.dom)?;
        checked_again(cx, again, |cx| {
            holes_retry_as(cx, HolesRetry::Deferred, |cx| {
                check_arg(cx, &ready.term, given, &ready.dom)
            })
        })
    } else {
        (check_arg(cx, &ready.term, given, &ready.dom), false)
    };
    match checked {
        Ok(checked) => explicit_arg_checked(cx, ready, value, checked),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(e) => {
            let e = crate::unavoidable::argument(cx, &ready.term, value, &ready.dom, e)?;
            if ready.snapshot.is_none() && matches!(value, Expr::TypedLam(..)) {
                note_failed_lambda(cx, value, (&ready.dom, &ready.cod), later);
            }
            explicit_arg_failed(cx, ready, value, (e, deferred), held, first_error)
                .map(|applied| (applied, None))
        }
    }
}

/// `f` run where a failure isn't an error yet, if `again`
/// ([`Decl::checked_again`](crate::state::Decl::checked_again)).
pub(super) fn checked_again<T>(cx: &mut Ctx, again: bool, f: impl FnOnce(&mut Ctx) -> T) -> T {
    let flag = &cx.e.decl.checked_again;
    let around = flag.replace(flag.get() || again);
    let result = f(cx);
    cx.e.decl.checked_again.set(around);
    result
}

/// Whether the argument `value`, about to be checked in place against
/// `dom` with a snapshot taken, is held for after the expected type if it
/// fails, as [`explicit_arg_failed`] decides: whether `dom` has unknowns.
/// Asked only where the answer matters ([`lambda_arg`]): `value` has a
/// lambda in it, and nothing around it is checked again already.
#[inline(never)]
fn held_if_it_fails(cx: &Ctx, value: &Expr, dom: &Value) -> Result<bool> {
    Ok(!cx.e.decl.checked_again.get()
        && crate::numbers::has_lambda(value)
        && crate::interfaces::has_unsolved(cx, dom)?)
}

/// What [`explicit_arg_ready`] made of an explicit argument.
pub(super) enum Ready {
    /// Held back, with the application as it now is.
    Held((Term, Value)),
    /// To check in place.
    Check(Box<Checking>),
}

/// An explicit argument about to be checked in place, against `dom`, in
/// the application `term` of type `ty`, a function from `dom` to `cod`.
/// Boxed in [`Ready`]: the frame every nested argument's check stands on
/// holds a pointer.
pub(super) struct Checking {
    term: Term,
    ty: Value,
    dom: Value,
    cod: Closure,
    /// The parameter's name, if the argument is a `_`.
    hole_of: Option<Name>,
    /// Whether `()` follows it.
    next_is_unit: bool,
    /// The lambda to check in the place of a named function
    /// (`row_joins::named_first`).
    as_lambda: Option<Box<Expr>>,
    /// Where it was checked from, if it may be checked again after the
    /// expected type.
    snapshot: Option<crate::undo::Snapshot>,
}

/// [`explicit_arg`] up to the argument's check.
#[inline(never)]
pub(super) fn explicit_arg_ready<'a>(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    at: Position<'a, '_>,
    supply: &mut Supply,
    held: &mut Held<'a>,
) -> Result<Ready> {
    let Position {
        value,
        later,
        previous_function_name,
        named_head,
        after_open,
    } = at;
    (term, ty) = insert_with(cx, term, ty, supply)?;
    let hole_of = match (value, force(&cx.g(), ty.clone())?) {
        (Expr::Hole(_), Value::Pi(x, _, _, cod, _)) => {
            note_fixed_later(cx, value, &cod.body, later);
            Some(x)
        }
        _ => None,
    };
    let (dom, cod) = match function_parts(cx, &ty) {
        Ok(parts) => parts,
        Err(e) => {
            let e = not_a_function_hint(cx, &term, previous_function_name, value, named_head, e)?;
            let note = crate::records::type_update_note(cx, &term, value)
                .or_else(|| cx.type_as_function_note(&term, None, &ty));
            let note = match note {
                None if after_open => Some(OPEN_BEFORE.to_string()),
                None => either_way_note(cx, &term, &ty, value)?,
                note => note,
            };
            return Err(match note {
                Some(note) => e.with_note(note),
                None => e,
            });
        }
    };
    if let Some(e) = proof_for_data(cx, &term, value, &dom, named_head)? {
        return Err(e);
    }
    // A proof search (`arithmetic`, `cases`, `algebra`, `rewrite`, `byComputing`) is
    // checked last, once the other arguments, the application's
    // own waiting checks, the expected type and the instances
    // now findable have fixed its goal (stage 7, rule 1;
    // docs/proposals/postponement.md): checked here, it would
    // fail on the unknowns they fix, or solve them by a guess
    // (`P.ext _ _ cases cases` making the second `_` the first).
    if proof_search(cx, value) && only_lambdas_depend_on_it(&cod.body, later) {
        let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
        held.searches.push((value, dom, placeholder, id));
        return Ok(Ready::Held((term, ty)));
    }
    // As `lambda_arg` holds one without parameter types.
    if matches!(value, Expr::TypedLam(..))
        && cx.e.decl.last_check.waits(value.span())
        && lambda_may_wait(cx, (&dom, &cod), later)?
    {
        let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
        held.after_expected.push((value, dom, placeholder, id));
        return Ok(Ready::Held((term, ty)));
    }
    if goal_awaited(cx, value, (&dom, &cod), held)? {
        let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
        held.after_expected.push((value, dom, placeholder, id));
        return Ok(Ready::Held((term, ty)));
    }
    // When retrying, a list of numbers whose element type isn't
    // known is checked last: in `List.map [1, 2] (x => x): List
    // Int` the list comes first (D303), and only the lambda ties
    // its elements to `Int`.
    let more = (later.iter()).any(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_)));
    if more
        && cx.e.decl.late_literals.get() > 0
        && only_lambdas_depend_on_it(&cod.body, later)
        && numbers_in_list(value)
        && crate::interfaces::has_unsolved(cx, &dom)?
    {
        let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
        if crate::trace::rows_on() {
            crate::trace::row_value(
                &cx.g(),
                cx.level(),
                "argument held (postponed): its type has unknowns a later argument may fix; expected",
                &dom,
            );
        }
        held.deferred()
            .postponed
            .push((value, dom, placeholder, id));
        return Ok(Ready::Held((term, ty)));
    }
    // A pure function where a function into a row still unknown is
    // expected fits whatever row the later arguments need, so it doesn't
    // decide the row: in `compose double parse`, `parse` makes it `{Fail}`.
    // What it fixes of the types is fixed now; it is checked at the
    // application's end, where the row is the empty one if nothing else
    // settled it (SW-5435). Only when a later parameter's type has the
    // row, and no later lambda performs nothing: checked with the row
    // unknown, such a lambda's term would be built differently from the
    // one it has with the row settled first.
    let opens_row = more
        && only_lambdas_depend_on_it(&cod.body, later)
        && match unknown_row_of(cx, &dom)? {
            Some(row) => later_parameters_mention(cx, (&dom, &cod), later, row)?,
            None => false,
        };
    if opens_row && later_may_settle_row(cx, later)? && pure_into_unknown_row(cx, value, &dom)? {
        let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
        if crate::trace::rows_on() {
            crate::trace::row_value(
                &cx.g(),
                cx.level(),
                "argument held (open_rows): a pure function where the row is unknown; expected",
                &dom,
            );
        }
        held.deferred()
            .open_rows
            .push((value, dom, placeholder, id));
        return Ok(Ready::Held((term, ty)));
    }
    let as_lambda = if opens_row && matches!(value, Expr::Var(_) | Expr::Field(..)) {
        crate::row_joins::named_first(cx, value, &dom)?.map(Box::new)
    } else {
        None
    };
    let next_is_unit = matches!(later.first(), Some(Arg::Explicit(Expr::Unit(_))));
    // An argument that fails in place while its type has
    // unknowns is checked again once the application's type has
    // been compared with the type expected of it, as a lambda is
    // above: a proof found from its goal, as in
    // `Eq.cong Some (arithmetic)` against `Some a = Some b`, or a
    // proof about a `_` that only the expected type fixes, as in
    // `walk _ rest (snocStep moved)` against
    // `P (walk outcome (Cons x rest))`. Whether the type has
    // unknowns is only asked after a failure: it reads the whole
    // type back, which can be large.
    let snapshot = (held.expecting.is_some() && only_lambdas_depend_on_it(&cod.body, &[]))
        .then(|| crate::undo::Snapshot::take(cx));
    Ok(Ready::Check(Box::new(Checking {
        term,
        ty,
        dom,
        cod,
        hole_of,
        next_is_unit,
        as_lambda,
        snapshot,
    })))
}

/// The error for `value`, a theorem or a call of one, where `head` takes data
/// of type `dom`, as in `Nat.leTrans (List.sumByLe …) …` with the three numbers
/// before the proofs left out. A theorem gives a proof whatever its arguments
/// are, so they aren't looked at: in a wrong place a proof left to `cases`
/// among them has a goal nothing says, and searching for it took minutes, in
/// every way of checking the declaration (SW-9471).
///
/// Certain where `head` is called by its name (`named_head`) and its signature
/// says the parameter is of a data type ([`Signed`]): then it is so in all of
/// them.
///
/// [`Signed`]: crate::signature_types::Signed
#[inline(never)]
fn proof_for_data(
    cx: &Ctx,
    head: &Term,
    value: &Expr,
    dom: &Value,
    named_head: bool,
) -> Result<Option<Diagnostic>> {
    use crate::signature_types::{call, data_before, plain_name};
    if !matches!(value, Expr::Var(_) | Expr::App(..) | Expr::Bracketed(..)) {
        return Ok(None);
    }
    let Value::Data(d, _) = force(&cx.g(), dom.clone())? else {
        return Ok(None);
    };
    if ProofMark::of_sort(cx.g().data(d).sort()).is_proof() {
        return Ok(None);
    }
    let Expr::Var(name) = call(value).0 else {
        return Ok(None);
    };
    let theorem = match plain_name(cx, &name.text)? {
        Some(Global::Def(id)) if cx.g().def(id).proof() && !cx.e.has_error(id) => id,
        _ => return Ok(None),
    };
    let theorem = cx.e.declared_told(Declaration::Def(theorem));
    let says = format!("expected `{}`, but `{theorem}` gives a proof", cx.show(dom));
    let mut e =
        Diagnostic::error("E-TYPE-MISMATCH", "type mismatch").with_label(value.span(), says);
    let Some((id, given)) = called_definition(head) else {
        return Ok(Some(e));
    };
    let data = data_before(cx, id, given);
    if let [_, ..] = &data[..] {
        let function = cx.e.declared_told(Declaration::Def(id));
        let names: Vec<String> = data.iter().map(|x| format!("`{x}`")).collect();
        let (names, each) = match &names[..] {
            [name] => (name.clone(), "it"),
            names => (crate::opaque::join_and(names, "and"), "each"),
        };
        e = e.with_note(format!(
            "`{function}` takes {names} here, before any proof: write `_` for {each} if the rest \
             of the call says what it is"
        ));
        if named_head {
            e = e.with_certain();
        }
    }
    Ok(Some(e))
}

/// Whether `value`, a call given to a law whose lambdas are held for its goal
/// ([`infer_expecting`]), waits for that goal too, without a try in place: its
/// own goal `dom` is about an unknown of the law applied to something, which the
/// law's goal says and nothing before it does. `next` in
///
/// ```text
/// Parse.runsOnThen (first: RunsOn ?p …) (next: RunsOn (() => ?j ?v) …): RunsOn (() => ?j (?p ())) …
/// ```
///
/// is about `?j`, what the parser does after `?p`. In place, `next` can only
/// guess it from its own statement (that `[text, text]` doesn't come of the
/// first word read), and where `next` is such a call too, each is tried in every
/// way inside every way of the one around it: seven to twenty times the steps
/// for each two of them (SW-9292).
///
/// Not where `value` calls a hypothesis, `after x`: its type is written, so in
/// place it says at once what the unknown is.
#[inline(never)]
fn goal_awaited(
    cx: &Ctx,
    value: &Expr,
    (dom, cod): (&Value, &Closure),
    held: &Held<'_>,
) -> Result<bool> {
    if !held.hold_lambdas || !only_lambdas_depend_on_it(&cod.body, &[]) {
        return Ok(false);
    }
    let (Expr::Var(law), Some(1..)) = crate::signature_types::call(value) else {
        return Ok(false);
    };
    if !matches!(
        crate::signature_types::plain_name(cx, &law.text)?,
        Some(Global::Def(_))
    ) {
        return Ok(false);
    }
    let goal = cx.quote_folded(dom)?;
    let metas = cx.metas().metas.borrow();
    let applied = goal.subterms().any(|(part, _)| {
        let (Term::Meta(m), args) = part.spine() else {
            return false;
        };
        // Every unknown is applied to the variables in scope where it was made.
        *m >= held.metas_from
            && metas[*m].solution.is_none()
            && (metas[*m].ty.as_ref()).is_some_and(|(_, scope)| args.len() > *scope)
    });
    drop(metas);
    Ok(applied && LambdaWaits::put_off(&cx.e.decl.proof_waits))
}

/// Whether `value`, a name or a call, is a pure function that fits `dom`, a
/// function type into a bare row `{?e}` still unknown, with the types they
/// share compared ([`effects::pure_fits_unknown_row`]); if not, nothing is
/// changed.
pub(super) fn pure_into_unknown_row(cx: &mut Ctx, value: &Expr, dom: &Value) -> Result<bool> {
    if !matches!(value, Expr::Var(_) | Expr::Field(..) | Expr::App(..)) {
        return Ok(false);
    }
    let fits = crate::undo::attempt(cx, |cx| {
        crate::undo::transaction(cx, |cx| {
            let (term, found) = infer(cx, value)?;
            let (_, found) = insert(cx, term, found)?;
            Ok(effects::pure_fits_unknown_row(cx, &found, dom)?.then_some(()))
        })
    })?;
    let fits = matches!(fits, Some(Some(())));
    if crate::trace::rows_on() {
        crate::trace::row_value(
            &cx.g(),
            cx.level(),
            if fits {
                "pure_fits_unknown_row: yes, fits whatever the row turns out to be; expected"
            } else {
                "pure_fits_unknown_row: no; expected"
            },
            dom,
        );
    }
    Ok(fits)
}

/// Whether an argument among `later` may settle a row a pure function
/// before them leaves open: one that isn't a lambda, or a lambda whose body
/// may perform abilities; and none is a lambda whose body performs
/// nothing.
pub(super) fn later_may_settle_row(cx: &Ctx, later: &[Arg]) -> Result<bool> {
    let mut settles = false;
    for arg in later {
        match arg {
            Arg::Explicit(lambda @ (Expr::Lam(..) | Expr::TypedLam(..))) => {
                if !effects::lambda_body_performs(cx, lambda)? {
                    return Ok(false);
                }
                settles = true;
            }
            Arg::Explicit(_) | Arg::Piped(_) => settles = true,
            _ => {}
        }
    }
    Ok(settles)
}

/// The unknown `?e`, if `ty` is a function type whose result, after its
/// explicit parameters, is a computation in a bare row `{?e}` still
/// unknown.
pub(super) fn unknown_row_of(cx: &mut Ctx, ty: &Value) -> Result<Option<usize>> {
    let g = cx.g();
    let mark = cx.mark();
    let mut ty = force(&g, ty.clone())?;
    let mut any = false;
    let result = (|| -> Result<Option<usize>> {
        while let Value::Pi(x, Icit::Explicit, dom, cod, _) = ty {
            cx.bind_hidden(x, (*dom).clone());
            let v = cx.last_var();
            ty = force(&g, cod.apply(&g, v)?)?;
            any = true;
        }
        if !any || effects::unknown_bare_value(cx, &ty)?.is_none() {
            return Ok(None);
        }
        let tail = effects::comp_parts(cx, &ty)?.and_then(|(row, _)| row.tail);
        Ok(match tail.map(|t| force(&g, t)).transpose()? {
            Some(Value::Neutral(Head::Meta(m), _)) => Some(m),
            _ => None,
        })
    })();
    cx.reset(mark);
    result
}

/// Whether the type of a parameter that the explicit arguments `later`
/// go to, after the parameter of type `dom` before `cod`, mentions the unknown
/// `row`: only such an argument can settle it.
pub(super) fn later_parameters_mention(
    cx: &mut Ctx,
    (dom, cod): (&Value, &Closure),
    later: &[Arg],
    row: usize,
) -> Result<bool> {
    let mut left = (later.iter())
        .filter(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_)))
        .count();
    let g = cx.g();
    let mark = cx.mark();
    let result = (|| -> Result<bool> {
        cx.bind_hidden(Name::from("_"), dom.clone());
        let mut ty = force(&g, cod.apply(&g, cx.last_var())?)?;
        while left > 0
            && let Value::Pi(x, icit, dom, next, _) = ty
        {
            if icit == Icit::Explicit {
                let written = cx.quote_folded(&dom)?;
                if written
                    .subterms()
                    .any(|(t, _)| matches!(t, Term::Meta(m) if *m == row))
                {
                    return Ok(true);
                }
                left -= 1;
            }
            cx.bind_hidden(x, (*dom).clone());
            ty = force(&g, next.apply(&g, cx.last_var())?)?;
        }
        Ok(false)
    })();
    cx.reset(mark);
    result
}

/// [`explicit_arg`] after the argument `written` checked in place as
/// `value`.
#[inline(never)]
pub(super) fn explicit_arg_checked<'a>(
    cx: &mut Ctx,
    ready: Box<Checking>,
    written: &'a Expr,
    value: Term,
) -> Result<((Term, Value), Option<&'a AstName>)> {
    let Checking {
        term,
        dom,
        cod,
        hole_of,
        ..
    } = *ready;
    if let Some(x) = &hole_of {
        note_proof_hole_origin(cx, &value, x, &term, &dom);
        note_origin(cx, &value, x, &term, None);
        // A proof written `_` that no later parameter type nor the result
        // mentions is in no type the rest of the call or its expected type
        // compares, and a proof is never worked out otherwise (D641): it
        // stays unknown whatever else is elaborated, so report it now
        // instead of in each retry of the enclosing calls. Not in a
        // `rewrite`'s rule, whose `_` proofs are premises it goes on to
        // prove (`hole_log`).
        if !cod.body.mentions(0)
            && cx.e.decl.hole_log.borrow().is_none()
            && let Term::Meta(m) = value.strip_loc().spine().0
            && cx.e.attempt.proof_holes.borrow().contains(m)
        {
            return Err(cx.e.unsolved_error(*m).with_certain());
        }
    }
    let mut function_name = None;
    if let Expr::Var(name) = written
        && matches!(
            force(&cx.g(), dom.clone())?,
            Value::Pi(_, Icit::Explicit, ..)
        )
    {
        function_name = Some(name);
    }
    let ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &value))?;
    Ok(((Term::app(term, value), ty), function_name))
}

/// [`explicit_arg`] after the argument `value` failed in place with `e`, not
/// for lack of resources: held for after the expected type if it may be, or
/// the application's error; inside an argument checked again if it fails,
/// that argument's error ([`HolesRetry::Deferred`]). If it can't be held
/// and `deferred` (a [`holes_by_arguments`] retry or a held argument's check
/// inside was put off for the check after the expected type), it is
/// checked once more with nothing put off.
#[inline(never)]
pub(super) fn explicit_arg_failed<'a>(
    cx: &mut Ctx,
    ready: Box<Checking>,
    value: &'a Expr,
    (e, deferred): (Diagnostic, bool),
    held: &mut Held<'a>,
    first_error: &mut FirstError,
) -> Result<(Term, Value)> {
    let Checking {
        mut term,
        mut ty,
        dom,
        cod,
        next_is_unit,
        snapshot,
        ..
    } = *ready;
    let Some(snapshot) = snapshot else {
        return Err(unit_call_hint(cx, &term, value, &dom, next_is_unit, e));
    };
    let mut e = snapshot.restore_with(cx, e);
    if !crate::interfaces::has_unsolved(cx, &dom)? {
        if deferred {
            let snapshot = crate::undo::Snapshot::take(cx);
            match holes_retry_as(cx, HolesRetry::Always, |cx| {
                check_arg(cx, &term, value, &dom)
            })
            .0
            {
                Ok(checked) => {
                    super::compare::note_rescued(cx);
                    let ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &checked))?;
                    return Ok((Term::app(term, checked), ty));
                }
                Err(again) if crate::undo::fatal(&again) => return Err(again),
                Err(again) => {
                    let again = snapshot.restore_with(cx, again);
                    e = crate::undo::wrong_too(e, &again);
                }
            }
        }
        return Err(unit_call_hint(cx, &term, value, &dom, next_is_unit, e));
    }
    // Inside an argument that is itself checked again after its expected
    // type if it fails, the check of this one after its expected type is
    // put off with it, as a retry is: held and checked again at every level,
    // nested calls that each fail in place cost 2^n (AoC 2020 day 16's
    // `runsNotes` elaborated its innermost of nine `Parse.runsBind`s 192
    // times, SW-4582). Not inside a held argument's check after its own
    // expected type within it (`holds_put_off`, cleared there): that check
    // is the one that sees more known, and its success can be what fixes
    // an unknown of the argument around, which the expected type further
    // out can't (`Syntax.GoodItemProofs.readsAtFraction` in tools/fmt: the
    // `Inr` given to `Parse.readsAtDone` in the lambda given to
    // `readsAtThenMoved` waits for `readsAtDone`'s expected type, and only
    // the lambda's success fixes the outer `readsAtThenMoved`'s `j`;
    // SW-4595). If the argument around can't be held after all, it is
    // checked once more with nothing put off. A walk's leaf that waits for
    // an unknown the expected type fixes (`E-WALK`) is still held: put off
    // with the argument around, the walk stopped on `_weaker value valueTwin`
    // (`examples/reject/walk-nested-loop.sw`).
    if cx.e.decl.holds_put_off.get() && e.code != "E-WALK" {
        cx.e.decl.holes_retry_skipped.set(true);
        return Err(e);
    }
    first_error.get_or_insert_with(|| Box::new(e));
    let (placeholder, id) = hold_argument(cx, &mut term, &mut ty, &dom, &cod)?;
    held.after_expected.push((value, dom, placeholder, id));
    Ok((term, ty))
}

/// In an application whose lambdas wait for its expected type
/// ([`infer_expecting`]), the argument `value`, ready to be checked, by
/// [`by_arguments_in_place`] before it is checked in place: `None`, with
/// nothing changed, if that doesn't apply or doesn't match. Tried first
/// because the in-place check, comparing a lemma's `Parse.Reads (() =>
/// Parse.satisfy ?passes) …` with `Parse.Reads ?p ?first`, unfolds both
/// calls before it fails, which cost most of a `readsThen` chain's steps
/// (SW-3709); where it would fail, the result is the same.
///
/// Also in the application [`holes_by_arguments`] elaborates again, for an
/// argument not written `_`: its type as written says what the `_`s before
/// it are.
#[inline(never)]
pub(super) fn by_arguments_first(
    cx: &mut Ctx,
    ready: &Checking,
    value: &Expr,
    held: &Held<'_>,
) -> Result<Option<(Term, Value)>> {
    let waiting = held.hold_lambdas && ready.snapshot.is_some();
    let after_holes = (held.holes_by_arguments || held.holes_watched) && ready.hole_of.is_none();
    // A `_` inferred has an unknown type, which the comparison just sets
    // to `dom`: what checking it against `dom` makes, without the notes
    // [`hole_against`] keeps for its report (a proof left as `_`).
    if matches!(value, Expr::Hole(_))
        || !(waiting || after_holes)
        || !crate::interfaces::has_unsolved(cx, &ready.dom)?
        || tuple_against_stuck(cx, value, &ready.dom)?
    {
        return Ok(None);
    }
    if !waiting && !held.holes_by_arguments {
        super::compare::note_compared(cx);
        return Ok(None);
    }
    by_arguments_in_place(cx, &ready.term, &ready.cod, value, &ready.dom)
}

/// Whether `value` is a tuple and `dom` a call that can't be computed yet, as
/// `List.All p ?routes` is: a tuple's own type is a pair or an `∧`, never such a
/// call. Its parts, which may be long proofs, needn't be inferred to know that
/// the two don't match.
fn tuple_against_stuck(cx: &Ctx, value: &Expr, dom: &Value) -> Result<bool> {
    let mut value = value;
    while let Expr::Bracketed(inner, _) = value {
        value = inner;
    }
    Ok(matches!(value, Expr::Tuple(..))
        && matches!(
            force(&cx.g(), dom.clone())?,
            Value::Neutral(Head::Def(_), _)
        ))
}

/// The argument `value` of the application `term`, whose parameter type is
/// `dom` (with unknowns), inferred and compared with `dom` by the arguments
/// of the two calls ([`crate::unify::unify_solving_arguments`]); `None`,
/// with nothing changed, if they don't match so. In an application whose
/// lambdas wait for its expected type ([`infer_expecting`]), this is how an
/// argument fixes the unknowns the type applies: `Parse.readsMark`, of type
/// `Parse.ReadsIn ?inv (() => Parse.mark()) …`, against `Parse.ReadsIn ?inv
/// ?p ?first`, where the plain comparison unfolds both calls to a run stuck
/// on `?p ()`.
#[inline(never)]
pub(super) fn by_arguments_in_place(
    cx: &mut Ctx,
    term: &Term,
    cod: &Closure,
    value: &Expr,
    dom: &Value,
) -> Result<Option<(Term, Value)>> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let inferred = checked_again(cx, true, |cx| {
        let (arg, found) = infer(cx, value)?;
        insert(cx, arg, found)
    });
    let (arg, found) = match inferred {
        Ok(inferred) => inferred,
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => {
            snapshot.restore(cx);
            return Ok(None);
        }
    };
    if !crate::undo::unify_solving_arguments(cx, &found, dom)? {
        snapshot.restore(cx);
        return Ok(None);
    }
    let ty = cod.apply_lazy(&cx.g(), || eval(&cx.g(), &cx.env, &arg))?;
    Ok(Some((Term::app(term.clone(), arg), ty)))
}

/// Whether the call's type `ty` is `expected` with the unknown it applies to a
/// variable in scope read off there, every use of the variable being the
/// argument: `?p n` as `n ≤ 5 → n ≤ 6`, in `step n (h => …) (k before h => …)`
/// with `step [p: Nat → Prop] (n: Nat) …: p n` (SW-9153). It is one solution of
/// several, so only where the definition doesn't check otherwise
/// ([`crate::further`]).
#[inline(never)]
fn property_read_off(cx: &mut Ctx, ty: &Value, expected: &Value) -> Result<bool> {
    if !matches!(force(&cx.g(), ty.clone())?, Value::Neutral(Head::Meta(_), given) if !given.is_empty())
    {
        return Ok(false);
    }
    let steps = crate::known_arms::steps(cx.e);
    let further = &cx.e.decl.further;
    if (further.allowed_alone(cx.span, steps, u64::MAX)).is_none() {
        return Ok(false);
    }
    let found = crate::undo::unify_reading_arguments(cx, ty, expected)?;
    let took = crate::known_arms::steps(cx.e) - steps;
    cx.e.decl.further.tried(cx.span, found, took);
    Ok(found)
}

/// An explicit argument, where it is in its application.
pub(super) struct Position<'a, 'b> {
    value: &'a Expr,
    /// The arguments after it.
    later: &'b [Arg<'a>],
    /// The argument before it, when that was a name given as a function.
    previous_function_name: Option<&'a AstName>,
    /// The head of the call is written as the function's name.
    named_head: bool,
    /// The argument before it is a `?`.
    after_open: bool,
}

/// The arguments held to the end of the application, each checked there
/// once the arguments after it have had their say.
///
/// Boxed in [`Held`] and made at the first hold: `Held` sits in the frame of
/// every application on the way down, so a field's bytes are paid at every
/// level of nesting (SW-5453).
#[derive(Default)]
pub(super) struct Deferred<'a> {
    /// Those whose type a later argument may fix: a lambda whose parameter
    /// is a proposition still unknown (proof-tuples.md §4.2), a list whose
    /// element type is (D303).
    postponed: Vec<(&'a Expr, Value, Value, usize)>,
    /// Pure functions passed where the row is still unknown, checked once
    /// the other arguments have had their say on it (SW-5435).
    open_rows: Vec<(&'a Expr, Value, Value, usize)>,
}

/// The arguments [`apply_args_postponing`] held back, and where the
/// application began.
pub(super) struct Held<'a> {
    searches: Vec<(&'a Expr, Value, Value, usize)>,
    after_expected: Vec<(&'a Expr, Value, Value, usize)>,
    /// For the held lambdas (by placeholder id) that failed in place, the
    /// error, kept only under `STITCHWORT_RETRY_METRICS` to count the
    /// check after the expected type as a retry. Boxed, being metrics only:
    /// `held_size_is_bounded`.
    #[allow(clippy::box_collection)] // one pointer in Held, not a Vec's three words
    failed_in_place: Option<Box<Vec<(usize, Diagnostic)>>>,
    deferred: Option<Box<Deferred<'a>>>,
    expecting: Option<Value>,
    /// `expecting` before it was forced.
    expecting_named: Option<Value>,
    /// Whether lambdas are held for after `expecting` without a trial in
    /// place ([`infer_expecting`]).
    hold_lambdas: bool,
    /// Whether this is the application [`holes_by_arguments`] elaborates
    /// again.
    holes_by_arguments: bool,
    /// Whether it is one that would be elaborated so if it failed.
    holes_watched: bool,
    queued_from: usize,
    metas_from: usize,
}

impl<'a> Held<'a> {
    /// Nothing held yet, for an application of `args` that starts here.
    #[inline(never)]
    pub(super) fn start(cx: &Ctx, args: &[Arg<'a>]) -> Held<'a> {
        // The checks queued from here on are this application's
        // (`queue.rs`), and so are the unknowns made from here on.
        let queued_from = cx.e.attempt.queue.len();
        let metas_from = cx.metas().metas.borrow().len();
        // Lambdas to check after the application's type is compared with
        // the type expected of it, if `infer_expecting` says what that is.
        let (expecting, expecting_named, hold_lambdas) = match &*cx.e.decl.app_expected.borrow() {
            Some(AppExpected {
                key,
                expected,
                named,
                hold_lambdas,
            }) if args.iter().any(
                |a| matches!(a, Arg::Explicit(e) if std::ptr::from_ref(*e) as usize == *key),
            ) =>
            {
                (Some(expected.clone()), Some(named.clone()), *hold_lambdas)
            }
            _ => (None, None, false),
        };
        let again = cx.e.decl.holes_by_arguments.get();
        let holes_by_arguments = again != 0
            && args
                .iter()
                .any(|a| matches!(a, Arg::Explicit(e) if std::ptr::from_ref(*e) as usize == again));
        Held {
            // Proof searches, checked once the rest of the call has said
            // what their goals are (rule 1 of stage 7).
            searches: Vec::new(),
            after_expected: Vec::new(),
            failed_in_place: None,
            deferred: None,
            expecting,
            expecting_named,
            hold_lambdas,
            holes_by_arguments,
            holes_watched: super::compare::holes_watched(cx, args),
            queued_from,
            metas_from,
        }
    }

    /// The arguments held to this application's end, listed when the first
    /// one is.
    pub(super) fn deferred(&mut self) -> &mut Deferred<'a> {
        self.deferred.get_or_insert_with(Default::default)
    }
}

/// The end of [`apply_args_postponing`]: the held arguments, checked once
/// the others are. Its own function so that the frame of the loop over the
/// arguments, which each nested argument's check stands on, doesn't hold
/// this part's locals.
#[inline(never)]
pub(super) fn finish_application(
    cx: &mut Ctx,
    mut term: Term,
    mut ty: Value,
    held: Held<'_>,
    first_error: &mut FirstError,
) -> Result<(Term, Value)> {
    let Held {
        searches,
        mut after_expected,
        failed_in_place,
        deferred,
        expecting,
        expecting_named,
        queued_from,
        metas_from,
        ..
    } = held;
    let Deferred {
        postponed,
        open_rows,
    } = deferred.map_or_else(Deferred::default, |deferred| *deferred);
    for (value, dom, placeholder, id) in postponed {
        let checked = match check(cx, value, &dom) {
            Ok(checked) => checked,
            // An argument put last by `retrying` sees the types the later
            // arguments gave, so its error is the real one. An earlier
            // in-place error (an argument kept for after the expected
            // type) is kept only when both are can't-infers: then the
            // first names the unknown.
            Err(e) if !crate::undo::fatal(&e) => {
                if e.kind != Kind::CannotInfer
                    || first_error
                        .as_ref()
                        .is_none_or(|f| f.kind != Kind::CannotInfer)
                {
                    *first_error = None;
                }
                return Err(e);
            }
            Err(e) => return Err(e),
        };
        let evaluated = cx.eval(&checked)?;
        if !cx.unify(&evaluated, &placeholder)? {
            return Err(cx.mismatch(&placeholder, &evaluated));
        }
        // The types see the placeholder's solution, a value; the term gets
        // the lambda as it was checked. Reading the value back would write
        // out what its calls unfold to (`r.id == target` on `Text`, with
        // `r`'s type unknown until now, as `Text.decEqFrom … (List.decEq …)`
        // instead of the call `Text.decEq`, which extraction runs natively).
        term = fill_placeholder(&term, id, &checked).unwrap_or(term);
    }
    // Checked as they would have been in place: against the row the
    // other arguments settled (made to fit it by `compare`), or, if none
    // did, settling it as the empty one.
    for (value, dom, placeholder, id) in open_rows {
        if crate::trace::rows_on() {
            crate::trace::row_value(
                &cx.g(),
                cx.level(),
                "held pure argument checked now, against its row as settled (the empty row if nothing did)",
                &dom,
            );
        }
        let head = head_before_placeholder(&term, id).unwrap_or_else(|| term.clone());
        let checked = check_arg(cx, &head, value, &dom)?;
        let evaluated = cx.eval(&checked)?;
        if !cx.unify(&evaluated, &placeholder)? {
            return Err(cx.mismatch(&placeholder, &evaluated));
        }
        term = fill_placeholder(&term, id, &checked).unwrap_or(term);
    }
    // The application's end, before its type is compared with the type
    // expected of it: the checks queued while it was elaborated, and those
    // the values of the `let`s it uses left waiting, are resumed if they
    // can be (W1, scoped; D2014, D3819).
    cx.e.resume_adopting(cx, queued_from, &term)?;
    // What the proofs of equations say of an unknown record, for a message.
    let mut said = None;
    if !searches.is_empty() {
        // A search that waits for the proof of an equation, which says what a
        // record in its goal is.
        if let (false, Some(expected)) = (after_expected.is_empty(), &expecting) {
            equations_first(cx, &mut term, &ty, expected, &mut after_expected, &mut said)?;
        }
        let from = (queued_from, metas_from);
        check_searches_last(cx, (&mut term, &mut ty), searches, expecting.as_ref(), from)?;
    }
    if let (false, Some(expected)) = (after_expected.is_empty(), &expecting) {
        // The type as `fallback` will compare it: with no implicit
        // parameters left to insert (they'd be made again there).
        let implicit_next = matches!(
            force(&cx.g(), ty.clone())?,
            Value::Pi(_, Icit::Implicit | Icit::Auto, ..)
        );
        // Unknowns that only the arguments of a call can fix, as the
        // functions in `List.sumBy xs ?f` with its `Add` dictionary still
        // unknown, are solved from them if the plain comparison fails.
        // A comparison stuck only on a literal the queue still has to type
        // (`readsDone { first, second } _ …`, whose record waits for the
        // `Pair` the expected type names) holds what it can and waits for
        // the rest, so the unknowns it does fix reach the lambdas (SW-1406).
        // Last, a dictionary of this call whose type is unknown is chosen
        // from the expected type if exactly one instance makes them equal
        // (`unify_guessing_instance`): `(a + a != n)` has its instance's
        // method applied, so `decide ?d ?x ?y` can't be compared with it.
        if implicit_next
            || !(crate::undo::unify(cx, &ty, expected)?
                || crate::undo::unify_solving_arguments(cx, &ty, expected)?
                || crate::queue::compare_waiting(
                    cx,
                    &ty,
                    expected,
                    crate::queue::Failure::Mismatch,
                )?
                || crate::interfaces::unify_guessing_instance(
                    cx,
                    &ty,
                    expected,
                    &own_dictionaries(&term),
                )?
                || match &expecting_named {
                    Some(named) => crate::undo::unify_abstracting(cx, &ty, named)?,
                    None => false,
                }
                || property_read_off(cx, &ty, expected)?
                || proofs_first(cx, &mut term, &ty, expected, &mut after_expected)?
                || equations_first(cx, &mut term, &ty, expected, &mut after_expected, &mut said)?)
        {
            return Err(match first_error.take() {
                // The earlier error is the lambda's, found in place; the
                // call's own type failing to match what is expected is the
                // other half of the story, so say so (SW-4355 blamed the
                // order of elaboration for it). Only a type mismatch has this
                // other half: an arithmetic failure or unknown name is not
                // made clearer by it. Nor is a type whose every part is an
                // unknown (`_ _`) worth printing. No length limit: the
                // continuation cases it is for print types of 140 and 250
                // characters, longer than the `decEq` type of the case it
                // is noise in, so length cannot tell them apart.
                Some(first) => {
                    if let Some(moved) =
                        moved_apart(cx, &first, (expected, expecting_named.as_ref()), &ty)
                    {
                        moved
                    } else if first.code == "E-TYPE-MISMATCH"
                        && !crate::numbers::all_unknown(cx, &ty)?
                    {
                        if let Some(note) = said {
                            // Known to the second check alone.
                            if let Some(at) = first.primary_span() {
                                cx.e.decl.further.says_more(at);
                            }
                            return Err((*first).with_note(note));
                        }
                        (*first).with_note(format!(
                            "the call's own type `{}` also does not match the expected type `{}`",
                            cx.show(&ty),
                            cx.show_expected(expected)
                        ))
                    } else {
                        *first
                    }
                }
                None => cx.mismatch(expected, &ty),
            });
        }
    }
    // Where no type is expected, they are lambdas that only waited for the
    // arguments after them (`crate::last_check`).
    if !after_expected.is_empty() {
        // With the expected type compared, a lambda that still fails is
        // blamed against the goal as it now stands, not the in-place one.
        *first_error = None;
        for (value, dom, placeholder, id) in after_expected {
            let head = head_before_placeholder(&term, id).unwrap_or_else(|| term.clone());
            // Held arguments inside are held again, not put off
            // (`explicit_arg_failed`).
            let put_off = cx.e.decl.holds_put_off.replace(false);
            let first = failed_in_place
                .as_deref()
                .and_then(|f| f.iter().find(|(f, _)| *f == id));
            let fired = first.map(|(_, first)| {
                crate::retries::fire(crate::retries::Site::LambdaLate, Some(value.span()), first)
            });
            let checked = check_arg(cx, &head, value, &dom);
            cx.e.decl.holds_put_off.set(put_off);
            if let Some(fired) = fired {
                fired.outcome(&checked);
            }
            let checked = checked?;
            let evaluated = cx.eval(&checked)?;
            if !cx.unify(&evaluated, &placeholder)? {
                return Err(cx.mismatch(&placeholder, &evaluated));
            }
            term = fill_placeholder(&term, id, &checked).unwrap_or(term);
        }
    }
    let own = own_dictionaries(&term);
    Ok((term, found_dictionaries(cx, &own, ty)?))
}

/// The error where an application's own type `ty` isn't what is expected of it
/// because only one of the two moves the program to more abilities: then no
/// argument could have fitted, and `first`, the error of the first that failed,
/// is about unknowns that the move left open. `named` is what is expected before
/// it was unfolded.
///
/// A law's other unknowns may hide the move: `Sql.Stepping.Steps _failing _rule
/// _prog` computes to nothing until `_failing` is known, where the goal says
/// `False`. So those that fit the goal are worked out for the comparison
/// (SW-8886), unless `first` is of a kind that says what else to try.
#[cold]
#[inline(never)]
fn moved_apart(
    cx: &mut Ctx,
    first: &Diagnostic,
    (expected, named): (&Value, Option<&Value>),
    ty: &Value,
) -> Option<Diagnostic> {
    if cx.moved_on_one_side(expected, ty).is_some() {
        return Some(cx.mismatch(expected, ty));
    }
    let named = named.filter(|_| first.kind == Kind::Other)?;
    // Not where nobody reads the error.
    if cx.e.only_tested() || cx.e.decl.known_arms.failure_undone() {
        return None;
    }
    let limits = stitchwort_core::Limits {
        work: FITTING_STEPS,
        ..crate::assume::side_limits()
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let left = crate::undo::LeftForRetries::note(cx);
    let found = crate::known_arms::uncounted(cx, |cx| {
        let elaborator = cx.e;
        let budget = &elaborator.kernel.machine.budget;
        let fitted = only_tested(cx, |cx| {
            budget.aside(limits, || arguments_fitted(cx, named, ty))
        });
        if fitted.is_err() {
            crate::undo::recovered(cx);
        }
        (matches!(fitted, Ok(true)) && cx.moved_on_one_side(named, ty).is_some())
            .then(|| cx.mismatch(named, ty))
    });
    snapshot.restore(cx);
    left.put_back(cx);
    found
}

/// The most evaluation steps that [`arguments_fitted`] may take.
const FITTING_STEPS: u64 = 3_000_000;

/// The most names for one proposition that [`arguments_fitted`] opens.
const NICKNAMES: usize = 4;

/// Makes each argument of the proposition `ty` that can be the one that `named`
/// gives in its place, where the two are calls of one definition once the names
/// that `named` has for it are opened. Whether they are.
fn arguments_fitted(cx: &mut Ctx, named: &Value, ty: &Value) -> Result<bool> {
    let call = |value: &Value| match value {
        Value::Call(id, spine, _) | Value::Neutral(Head::Def(id), spine) => {
            Some((*id, spine.clone()))
        }
        _ => None,
    };
    let Some((law, proved)) = call(ty) else {
        return Ok(false);
    };
    let g = cx.g();
    let mut named = named.clone();
    for _ in 0..=NICKNAMES {
        let Some((id, wanted)) = call(&named) else {
            return Ok(false);
        };
        if id == law && wanted.len() == proved.len() {
            for pair in proved.iter().zip(wanted.iter()) {
                if let (Elim::App(a, _), Elim::App(b, _)) = pair {
                    crate::undo::unify(cx, a, b)?;
                }
            }
            return Ok(true);
        }
        // Only another name for a call: a case tree isn't run outside its
        // definition.
        let Some(body) = body_seen(&g, id).filter(|body| names_a_call(body)) else {
            return Ok(false);
        };
        named = eval(&g, &[], body)?;
        for elim in wanted.iter() {
            let Elim::App(arg, icit) = elim else {
                return Ok(false);
            };
            named = apply_icit(&g, named, arg.clone(), *icit)?;
        }
    }
    Ok(false)
}

/// Whether a definition's `body` is a call of another one, under the
/// definition's own parameters.
fn names_a_call(body: &Term) -> bool {
    let mut body = body.strip_loc();
    while let Term::Lam(_, _, inner, _) = body {
        body = inner.strip_loc();
    }
    matches!(body.spine().0.strip_loc(), Term::Def(_))
}

/// Whether `ty`, an application's own type, is `expected` once the proofs
/// about a program among its `held` arguments are checked, for where the two
/// weren't equal before. `Sql.Steps.keeps (countedSteps id)` says in its own
/// type what the unknown `service` does, which can't be compared with a
/// handler that is known, and its argument says which one it is; but the
/// argument waits for that comparison (SW-8812). Those checked leave `held`
/// and are put in `term`; if it fails, or takes more than the steps of its own
/// that it has, nothing is changed.
///
/// Not inside an argument that is checked again if it fails: it is put off
/// with that one, so that nested applications aren't each checked twice at
/// every level, and with nothing put off the argument was compared so in
/// place.
#[inline(never)]
fn proofs_first(
    cx: &mut Ctx,
    term: &mut Term,
    ty: &Value,
    expected: &Value,
    held: &mut Vec<(&Expr, Value, Value, usize)>,
) -> Result<bool> {
    let g = cx.g();
    let waits = |(value, dom, ..): &(&Expr, Value, Value, usize)| {
        !matches!(value, Expr::Lam(..) | Expr::TypedLam(..)) && crate::goals::is_prop_call(&g, dom)
    };
    if !held.iter().any(waits) {
        return Ok(false);
    }
    these_first(cx, term, ty, expected, held, waits, |_| ())
}

/// [`proofs_first`] for the proofs of equations, where `ty` has a record that
/// is still unknown: `"mine" = ?c.sql` can't be compared with `"mine" =
/// "mine"`, and the proof of `keep ?c rows = after` says what `c` is (SW-8485).
/// Only where the definition doesn't check otherwise ([`crate::further`]).
/// `said` is the note for the error if the types still differ
/// ([`record_by_proofs`]).
#[inline(never)]
fn equations_first(
    cx: &mut Ctx,
    term: &mut Term,
    ty: &Value,
    expected: &Value,
    held: &mut Vec<(&Expr, Value, Value, usize)>,
    said: &mut Option<String>,
) -> Result<bool> {
    let g = cx.g();
    let mut equations = Vec::new();
    for (value, dom, _, id) in held.iter() {
        if !matches!(value, Expr::Lam(..) | Expr::TypedLam(..))
            && matches!(force(&g, dom.clone())?, Value::Eq(..))
        {
            equations.push(*id);
        }
    }
    if equations.is_empty() {
        return Ok(false);
    }
    let records = super::compare::unknown_records(cx, ty)?;
    if records.is_empty() {
        return Ok(false);
    }
    let record = records.iter().find_map(|(_, record)| record.as_ref());
    if crate::undo::unify(cx, ty, expected)? {
        return Ok(false);
    }
    let steps = crate::known_arms::steps(cx.e);
    let further = &cx.e.decl.further;
    if (further.allowed_alone(cx.span, steps, u64::MAX)).is_none() {
        return Ok(false);
    }
    let mut is = None;
    let found = these_first(
        cx,
        term,
        ty,
        expected,
        held,
        |(.., id)| equations.contains(id),
        |cx| is = record.and_then(|record| record_by_proofs(cx, record, ty, expected)),
    )?;
    if let (Some(record), Some(is)) = (record, is) {
        *said = Some(format!("`{}` {is}", cx.show_term(record)));
    }
    let took = crate::known_arms::steps(cx.e) - steps;
    cx.e.decl.further.tried(cx.span, found, took);
    Ok(found)
}

/// The note for a call whose type `ty` isn't the one `expected` even when the
/// proofs of equations among its arguments, checked here, have said what
/// `record` is, an unknown in it: what it is by them, and the call's type with
/// it, which the message has with the unknown (SW-9180). `None` if they don't.
#[cold]
#[inline(never)]
fn record_by_proofs(cx: &Ctx, record: &Term, ty: &Value, expected: &Value) -> Option<String> {
    if cx.e.only_tested() {
        return None;
    }
    let value = cx.eval(record).ok()?;
    if matches!(
        force(&cx.g(), value.clone()),
        Ok(Value::Neutral(Head::Meta(_), _)) | Err(_)
    ) {
        return None;
    }
    Some(format!(
        "is `{}` by the proof given: the call's own type is then `{}`, which does not match the \
         expected type `{}`",
        cx.show(&value),
        cx.show(ty),
        cx.show_expected(expected)
    ))
}

/// [`proofs_first`] of the arguments in `held` that `waits` says. `differ` is
/// called where they check and the types still aren't equal, before all is
/// undone.
fn these_first<'a>(
    cx: &mut Ctx,
    term: &mut Term,
    ty: &Value,
    expected: &Value,
    held: &mut Vec<(&'a Expr, Value, Value, usize)>,
    waits: impl Fn(&(&'a Expr, Value, Value, usize)) -> bool,
    differ: impl FnOnce(&Ctx),
) -> Result<bool> {
    match cx.e.decl.holes_retry.get() {
        HolesRetry::Now => {}
        HolesRetry::Deferred => {
            cx.e.decl.holes_retry_skipped.set(true);
            return Ok(false);
        }
        HolesRetry::Always => return Ok(false),
    }
    let snapshot = crate::undo::Snapshot::take(cx);
    let mut filled = term.clone();
    let fits = super::compare::compared_aside(cx, |cx| {
        for (value, dom, placeholder, id) in held.iter().filter(|a| waits(a)) {
            let head = head_before_placeholder(&filled, *id).unwrap_or_else(|| filled.clone());
            let checked = holes_retry_as(cx, HolesRetry::Always, |cx| {
                check_arg(cx, &head, value, dom)
            })
            .0?;
            let evaluated = cx.eval(&checked)?;
            if !cx.unify(&evaluated, placeholder)? {
                return Ok(false);
            }
            filled = fill_placeholder(&filled, *id, &checked).unwrap_or_else(|| filled.clone());
        }
        let fits = cx.unify(ty, expected)?;
        if !fits {
            differ(cx);
        }
        Ok(fits)
    });
    match fits {
        Ok(true) => {
            super::compare::note_rescued(cx);
            *term = filled;
            held.retain(|a| !waits(a));
            return Ok(true);
        }
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Ok(false) | Err(_) => {}
    }
    snapshot.restore(cx);
    Ok(false)
}

/// Whether `value`, an argument, is a proof search that rule 1 of stage 7
/// checks after the rest of its application: `arithmetic`, `cases`, `algebra` or
/// `rewrite`, or the builtin `byComputing`, bracketed or not.
///
/// `byComputing` is a comparison, not a search, but checked early it chooses as a
/// search does: against a goal whose unknowns the call will fix, it can
/// only solve them by equating its sides, a guess (`Eq.cong (Call o) byComputing`
/// against `Call o f = Call o g` made `g` be `f`), and a goal computed
/// before a `_` was solved stays stuck (SW-1007).
pub(super) fn proof_search(cx: &Ctx, value: &Expr) -> bool {
    match value {
        Expr::Omega { .. }
        | Expr::Cases { .. }
        | Expr::Facts(..)
        | Expr::Ring { .. }
        | Expr::Rewrite { .. } => true,
        Expr::Var(name) => super::checking::by_computing(cx, name),
        Expr::Bracketed(inner, _) => proof_search(cx, inner),
        _ => false,
    }
}

/// An explicit argument held back: a placeholder in its place in `term`,
/// and `ty` the rest of the application's type with the placeholder for
/// it, of type `dom`. The placeholder's value and its unknown.
#[inline(never)]
pub(super) fn hold_argument(
    cx: &mut Ctx,
    term: &mut Term,
    ty: &mut Value,
    dom: &Value,
    cod: &Closure,
) -> Result<(Value, usize)> {
    let meta = cx.fresh_meta_of(dom);
    let placeholder = cx.eval(&meta)?;
    *ty = cod.apply(&cx.g(), placeholder.clone())?;
    let id = match meta.spine().0 {
        Term::Meta(m) => *m,
        _ => unreachable!("a fresh metavariable is headed by one"),
    };
    *term = Term::app(term.clone(), meta);
    Ok((placeholder, id))
}

/// Rule 1 of stage 7 (docs/proposals/postponement.md): the proof searches
/// `searches` of the application `term` of type `ty`, held back by
/// `apply_args_postponing`, checked now that the other arguments are and
/// the application's own waiting checks have been resumed (W1). First, if
/// something is expected of the call and no implicit parameter is left to
/// insert, its type is compared with it, as the after-expected path does
/// (a failure is left for the call's own last comparison to report); then
/// the instances whose types are now known are found and W1 runs again;
/// then each search, in written order, against its goal read afresh, so a
/// call stuck on an unknown solved since computes.
///
/// Only the application's own instances are found here, those made since
/// it began (`metas_from`), as W1 resumes only its own checks (invariant
/// 3). One of a call around it may belong to a lambda whose literal still
/// waits for that call's W1 (`Eq.cong (x => x + 5) (f (Succ k) (arithmetic))`):
/// found now, the outer call's type would compute through it to a value
/// stuck on the literal's placeholder (`Succ (k + ?5)`), which isn't
/// computed again once the literal is filled, and so no longer matches
/// its expected type (`std/Float/Theory.sw`'s `unitsRoundNonpos`).
///
/// If instances were found, `ty` is read afresh too: a value computed while
/// a dictionary was unknown stays stuck on it (`Add.%add [Nat] ?d x y`), and
/// whoever reads the type next may not compute it again. A `rewrite` rule
/// does so only if settling its own checks found something
/// (`rewrite.rs`), which these instances, found here first, no longer are
/// (`examples/accept/scan-layout.sw`).
pub(super) fn check_searches_last(
    cx: &mut Ctx,
    (term, ty): (&mut Term, &mut Value),
    searches: Vec<(&Expr, Value, Value, usize)>,
    expecting: Option<&Value>,
    (queued_from, metas_from): (usize, usize),
) -> Result<()> {
    if let Some(expected) = expecting {
        let implicit_next = matches!(
            force(&cx.g(), ty.clone())?,
            Value::Pi(_, Icit::Implicit | Icit::Auto, ..)
        );
        if !implicit_next
            && !(crate::undo::unify(cx, ty, expected)?
                || crate::undo::unify_solving_arguments(cx, ty, expected)?)
        {
            // A search's error names the spec, not an unknown, when only
            // another part of the call is wrong. Not if a type clashes: a
            // solution beside it may have the wrong type, and the search
            // would report on terms that can't exist.
            let mark = cx.e.attempt.mark();
            let clashes = crate::unify::unify_what_agrees(&cx.u(), cx.level(), ty, expected);
            if clashes.as_ref().map_or(true, |c| c.types) {
                cx.e.restore_attempt(mark);
            }
            clashes?;
        }
    }
    let own: Vec<usize> = (cx.e.attempt.obligations.borrow().iter())
        .filter_map(|ob| match ob.meta.spine().0 {
            Term::Meta(m) if *m >= metas_from => Some(*m),
            _ => None,
        })
        .collect();
    if !own.is_empty() && cx.e.solve_ready_instances_keeping(&[], Some(&own))? {
        *ty = cx.eval(&cx.quote_folded(ty)?)?;
    }
    cx.e.resume_application(queued_from)?;
    for (value, dom, placeholder, id) in searches {
        let dom = cx.eval(&cx.quote_folded(&dom)?)?;
        let head = head_before_placeholder(term, id).unwrap_or_else(|| term.clone());
        let checked = check_arg(cx, &head, value, &dom)?;
        let evaluated = cx.eval(&checked)?;
        if !cx.unify(&evaluated, &placeholder)? {
            return Err(cx.mismatch(&placeholder, &evaluated));
        }
        if let Some(filled) = fill_placeholder(term, id, &checked) {
            *term = filled;
        }
    }
    cx.e.resume_adopting(cx, queued_from, term)
}

/// Whether `expr` is a number literal or a list of numbers: what it is
/// depends on where it's used.
pub(crate) fn literal_value(expr: &Expr) -> bool {
    crate::numbers::any_literal(expr) || numbers_in_list(expr)
}

/// Whether `expr` is a list literal with a number literal in it: checked
/// against a list type whose element type isn't known yet, the number would
/// settle it as `Nat` before the arguments after it could say otherwise.
pub(super) fn numbers_in_list(expr: &Expr) -> bool {
    matches!(expr, Expr::List(..)) && crate::numbers::has_number(expr)
}

/// `term`, an application, with its argument that is the metavariable `id`
/// (applied to the variables in scope) replaced by `with`; `None` if it has
/// no such argument.
/// The application `term` up to the argument that is placeholder `id`
/// ([`fill_placeholder`]): the head that argument is passed to.
pub(super) fn head_before_placeholder(term: &Term, id: usize) -> Option<Term> {
    match term {
        Term::Loc(_, t) => head_before_placeholder(t, id),
        Term::App(f, a, _) => {
            if matches!(a.strip_loc().spine().0, Term::Meta(m) if *m == id) {
                return Some((**f).clone());
            }
            head_before_placeholder(f, id)
        }
        _ => None,
    }
}

pub(super) fn fill_placeholder(term: &Term, id: usize, with: &Term) -> Option<Term> {
    match term {
        Term::Loc(span, t) => fill_placeholder(t, id, with).map(|t| Term::Loc(*span, Rc::new(t))),
        Term::App(f, a, icit) => {
            if matches!(a.strip_loc().spine().0, Term::Meta(m) if *m == id) {
                return Some(Term::App(f.clone(), Rc::new(with.clone()), *icit));
            }
            fill_placeholder(f, id, with).map(|f| Term::App(Rc::new(f), a.clone(), *icit))
        }
        _ => None,
    }
}

/// The unknowns an application `term` has as `auto` arguments: its own
/// dictionaries (and proofs), not those of the applications in its
/// arguments.
pub(crate) fn own_dictionaries(mut term: &Term) -> Vec<usize> {
    let mut out = Vec::new();
    loop {
        match term {
            Term::Loc(_, t) => term = t,
            Term::App(f, a, icit) => {
                if *icit == Icit::Auto
                    && let Term::Meta(m) = a.strip_loc().spine().0
                {
                    out.push(*m);
                }
                term = f;
            }
            _ => return out,
        }
    }
}

/// After an application with the dictionary obligations `own`, of type `ty`:
/// one whose type its arguments have fixed (`List.sumBy f xs` once
/// `f` is checked) is found now, so the result type computes (its `+` isn't
/// stuck on the dictionary) wherever it's compared next, and `ty` is
/// computed again if it is an equation stuck on one. What's found depends only on the
/// type, so finding it earlier can't change it, unless unification could
/// still solve it (an argument of a type in the result, `Tree k [ord :=
/// ?d]`): those are left (docs/proposals/interfaces.md, "As built (stage
/// 5)").
pub(crate) fn found_dictionaries(cx: &mut Ctx, own: &[usize], ty: Value) -> Result<Value> {
    if own.is_empty() || cx.e.tables.interfaces.is_empty() {
        return Ok(ty);
    }
    Ok(crate::interfaces::find_ready_dictionaries(cx, &ty, Some(own))?.unwrap_or(ty))
}

/// Checks an explicit argument of `head` against its parameter type `dom`.
pub(super) fn check_arg(cx: &mut Ctx, head: &Term, value: &Expr, dom: &Value) -> Result<Term> {
    let expected = crate::reading::domain_as_written(cx, head, dom)?;
    // A `?` as the argument shows the parameter's type as written
    // (`0 < 1`, not `True = True`), where that is the goal.
    let written = match value {
        Expr::Goal(span) => parameter_statement(cx, head, *span),
        _ => None,
    };
    let saved = std::mem::replace(&mut cx.statement, written.map(Rc::new));
    let saved_arms = std::mem::replace(&mut cx.statement_arms, false);
    let result = crate::queue::framed(
        cx,
        |cx| crate::known_arms::given_once(cx, value, &expected),
        |_| ArgFrame {
            head: head.clone(),
            value: value.clone(),
            dom: dom.clone(),
        },
    );
    cx.statement = saved;
    cx.statement_arms = saved_arms;
    result
}

/// The next explicit parameter's type of `head` as `head`'s type writes it,
/// as the statement a `?` at `at` is checked against ([`Ctx::statement`]).
/// Only where the variables it mentions are the ones in scope here.
pub(super) fn parameter_statement(cx: &Ctx, head: &Term, at: Span) -> Option<Statement> {
    let (ty, env) = crate::dot::written_type_term(cx, head).ok()?.or_else(|| {
        // The type of a variable the statement's lambda bound.
        let Term::Var(ix) = head.strip_loc() else {
            return None;
        };
        let level = cx.level().checked_sub(1 + ix)?;
        let (_, ty) = cx.statement_params.iter().find(|(l, _)| *l == level)?;
        Some((ty.clone(), cx.env[..level].to_vec()))
    })?;
    let Term::Pi(_, Icit::Explicit, dom, _, _) = ty.strip_loc() else {
        return None;
    };
    let g = cx.g();
    let same_scope = env.len() <= cx.level()
        && env
            .iter()
            .zip(&cx.env)
            .all(|(a, b)| stitchwort_core::value::conv(&g, cx.level(), a, b).unwrap_or(false));
    same_scope.then(|| Statement {
        term: dom.clone(),
        level: env.len(),
        at,
        outer: None,
    })
}

/// An explicit argument, as an error frame (D2091): the callback notes of
/// [`check_arg`], also for a check inside it that waits and fails later.
pub(super) struct ArgFrame {
    head: Term,
    value: Expr,
    dom: Value,
}

/// `e`, an ability that an argument of a call of `head` performs and the
/// argument's row hasn't, with the definition's `@[auto.help]`, if it has one,
/// in place of the advice for any function: that says to add the ability to a
/// type, and the row is the parameter's (SW-8812).
fn ability_help(cx: &Ctx, head: &Term, mut e: Diagnostic) -> Diagnostic {
    let Term::Def(id) = head.spine().0.strip_loc() else {
        return e;
    };
    let Some(refused) = e.refused_ability() else {
        return e;
    };
    if refused.by_parameter || !cx.has_help(*id) {
        return e;
    }
    let advice = refused.advice.min(e.notes.len());
    e.notes.drain(..advice);
    e.detail_mut().refused_ability = None;
    cx.help_of(*id, e)
}

/// [`ability_help`] for a function given by its name, `Sql.outcome read`,
/// where `e` is that its type performs an ability the parameter's hasn't: the
/// help after what `e` says of it.
fn function_ability_help(
    cx: &mut Ctx,
    head: &Term,
    value: &Expr,
    dom: &Value,
    e: Diagnostic,
) -> Diagnostic {
    let Term::Def(id) = head.spine().0.strip_loc() else {
        return e;
    };
    if !cx.has_help(*id) || e.primary_span() != Some(value.span()) {
        return e;
    }
    let marks = crate::auto::Marks::of(cx.e);
    let performs = crate::undo::only_to_say(cx, |cx| {
        let (term, ty) = infer(cx, value)?;
        let (_, found) = insert(cx, term, ty)?;
        effects::abilities_not_allowed(cx, dom, &found)
    });
    marks.put_back(cx.e);
    match performs {
        Ok(Some(_)) => cx.help_of(*id, e),
        _ => e,
    }
}

impl crate::queue::ErrorFrame for ArgFrame {
    fn map(&self, cx: &mut Ctx, e: Diagnostic) -> Diagnostic {
        let (head, value, dom) = (&self.head, &self.value, &self.dom);
        // A proof left to `cases` is found by the compiler or not, as an
        // automatic argument is, so the definition's help is for it too.
        if let Expr::Cases {
            targets,
            body: None,
            span,
        } = value
            && targets.is_empty()
            && e.primary_span() == Some(*span)
            && let Term::Def(id) = head.spine().0.strip_loc()
        {
            return cx.help_of(*id, e);
        }
        match e.kind {
            Kind::Ability => return ability_help(cx, head, e),
            Kind::OwnCallEscapes => return partial_callback(cx, head, value, dom).unwrap_or(e),
            _ => {}
        }
        match e.code {
            "E-TYPE-MISMATCH" => {
                let e = local_signature(cx, head, e);
                let e = total_callback_note(cx, head, value, dom, e);
                let e = function_ability_help(cx, head, value, dom, e);
                sibling_note(cx, head, value, dom, e)
            }
            "E-PARTIAL" => {
                let e = total_rows_note(cx, head, e);
                total_lambda_note(cx, head, value, dom, e)
            }
            _ => e,
        }
    }
}

/// How many functions [`sibling_note`] names at most: past that the note
/// is a list to read through, not advice.
const SIBLINGS_NAMED: usize = 3;

/// For an argument that is a value of one data type where the function
/// takes another: the note naming the other ways to make the same thing
/// that take the argument's type at this place, as `Route.fixed` takes the
/// `Http.FixedPath` that `Route.on` doesn't. Those are the functions that,
/// like the called one, are in the namespace of the data type they return,
/// with the same explicit parameters but this one; a function with one
/// parameter has none, since nothing then says the two do the same job, and
/// nor has one that takes a value of the type it returns.
/// Only for the error at the argument itself, whose type is inferred again
/// and undone.
pub(super) fn sibling_note(
    cx: &mut Ctx,
    head: &Term,
    arg: &Expr,
    dom: &Value,
    e: Diagnostic,
) -> Diagnostic {
    let Term::Def(id) = head.spine().0.strip_loc() else {
        return e;
    };
    let id = *id;
    if !e.labels.first().is_some_and(|l| l.span == arg.span()) {
        return e;
    }
    let Ok(Value::Data(wanted, _)) = force(&cx.g(), dom.clone()) else {
        return e;
    };
    let g = cx.g();
    let position = explicit_arguments(head);
    // The data type each explicit parameter is, where it is one, and the
    // one returned.
    let signature = |ty: &Term| {
        let data = |t: &Term| match t.strip_loc() {
            Term::Data(d, _) => Some(*d),
            _ => None,
        };
        let mut heads = Vec::new();
        let mut ty = ty.strip_loc();
        while let Term::Pi(_, icit, dom, cod, _) = ty {
            if *icit == Icit::Explicit {
                heads.push(data(dom));
            }
            ty = cod.strip_loc();
        }
        (heads, data(ty))
    };
    let called = g.def(id);
    let (heads, Some(made)) = signature(called.ty()) else {
        return e;
    };
    let Some((namespace, _)) = called.path().rsplit_once('.') else {
        return e;
    };
    // A function that also takes what it returns (`Int.mul`, `Text.append`)
    // works on the type: the ones beside it do other jobs, they aren't other
    // ways to make one.
    if heads.len() < 2 || heads.contains(&Some(made)) || **g.data(made).path() != *namespace {
        return e;
    }
    let marks = crate::auto::Marks::of(cx.e);
    let found = crate::undo::only_to_say(cx, |cx| {
        let (term, ty) = infer(cx, arg)?;
        let (_, ty) = insert(cx, term, ty)?;
        Ok::<_, Diagnostic>(force(&cx.g(), ty)?)
    });
    // An error met here isn't shown.
    marks.put_back(cx.e);
    let Ok(found_ty @ Value::Data(found, _)) = found else {
        return e;
    };
    if found == wanted {
        return e;
    }
    // Read without recording: it only words the error.
    let siblings: Vec<stitchwort_core::DefId> =
        crate::reads::unrecorded_unless(false, g.env, || {
            g.env
                .def_ids()
                .filter(|other| *other != id)
                .filter(|other| {
                    let def = g.def(*other);
                    let beside = def
                        .path()
                        .rsplit_once('.')
                        .is_some_and(|(parent, last)| parent == namespace && !last.contains('%'));
                    if !beside || def.proof() {
                        return false;
                    }
                    let (theirs, makes) = signature(def.ty());
                    makes == Some(made)
                        && theirs.len() == heads.len()
                        && (theirs.iter().zip(&heads).enumerate()).all(
                            |(i, (theirs, ours))| match i == position {
                                true => *theirs == Some(found),
                                false => theirs == ours,
                            },
                        )
                })
                .collect()
        });
    if siblings.is_empty() || siblings.len() > SIBLINGS_NAMED {
        return e;
    }
    // Named as the types beside them are, by what is imported here.
    let siblings: Vec<String> = (siblings.iter())
        .filter_map(|other| {
            let function = cx.eval(&Term::Def(*other)).ok()?;
            Some(format!("`{}`", cx.only_named(|cx| cx.show(&function))))
        })
        .collect();
    if siblings.is_empty() {
        return e;
    }
    let found_shown = cx.show(&found_ty);
    let takes = if siblings.len() == 1 { "takes" } else { "take" };
    e.with_note(format!(
        "{} {takes} {} `{found_shown}` as this argument",
        crate::opaque::join_and(&siblings, "and"),
        crate::article(&found_shown),
    ))
}

/// `play start ()` is `(play start) ()`: when the argument that doesn't fit is
/// a name of a function from `()` and a `()` follows it, the call was meant to be
/// the argument (`play (start ())`).
#[inline(never)]
pub(super) fn unit_call_hint(
    cx: &Ctx,
    head: &Term,
    value: &Expr,
    dom: &Value,
    next_is_unit: bool,
    e: Diagnostic,
) -> Diagnostic {
    let (Expr::Var(arg), true, "E-TYPE-MISMATCH") = (value, next_is_unit, e.code) else {
        return e;
    };
    if matches!(force(&cx.g(), dom.clone()), Ok(Value::Pi(..))) {
        return e;
    }
    match called_name(cx, head) {
        Some(function) => e.with_note(unit_call_note(&function, &arg.text)),
        None => e,
    }
}

/// `apply start ()`, where `apply` takes a function and `start` is one: the
/// call to `apply` isn't a function, so the `()` was meant for `start`
/// (`apply (start ())`).
#[inline(never)]
pub(super) fn not_a_function_hint(
    cx: &Ctx,
    head: &Term,
    previous_function_name: Option<&AstName>,
    value: &Expr,
    named_head: bool,
    e: Diagnostic,
) -> Result<Diagnostic> {
    // `twice start ()` is a call missing its brackets, not one argument too
    // many: keep its hint.
    if let (Some(arg), Expr::Unit(_), "E-NOT-A-FUNCTION") = (previous_function_name, value, e.code)
        && let Some(function) = called_name(cx, head)
    {
        return Ok(e.with_note(unit_call_note(&function, &arg.text)));
    }
    let negative = negative_argument_note(value);
    // A named function given more explicit arguments than it takes: say so,
    // and label the first one that doesn't fit. Only a call written with the
    // name itself counts: a dot call may pass arguments to a function of its
    // own (`h.read x m` is not `Iff.forward` given three).
    if named_head
        && e.code == "E-NOT-A-FUNCTION"
        && let Some((name, wanted)) = head_function_arity(cx, head)?
    {
        let given = explicit_arguments(head) + 1;
        if given > wanted {
            let mut e = e;
            let plural = if wanted == 1 { "argument" } else { "arguments" };
            e.message = format!("`{name}` takes {wanted} {plural}, but is given {given}");
            let label = "this argument is extra";
            match e.labels.first_mut() {
                Some(first) => {
                    first.span = value.span();
                    first.message = label.into();
                }
                None => e = e.with_label(value.span(), label),
            }
            // A failure finding the note keeps the error as it was.
            if let Ok(Some(note)) = unfolded_function_note(cx, head) {
                e = e.with_note(note);
            }
            return Ok(match negative {
                Some(note) => e.with_note(note),
                None => e,
            });
        }
    }
    if e.code != "E-NOT-A-FUNCTION" {
        return Ok(e);
    }
    let e = cx.with_hidden_type_note(head, e);
    Ok(match negative {
        Some(note) => e.with_note(note),
        None => e,
    })
}

/// The note for an argument after a `?` that nothing takes: `xs.get? 0`.
const OPEN_BEFORE: &str = "the `?` before it is an argument, left open: a name can't end in `?`";

/// The note for `term`, a proof of an `↔` (its type is `ty`), given the
/// argument `value`: which of the two ways takes it.
#[cold]
#[inline(never)]
fn either_way_note(cx: &mut Ctx, term: &Term, ty: &Value, value: &Expr) -> Result<Option<String>> {
    let g = cx.g();
    let Value::Data(d, sides) = force(&g, ty.clone())? else {
        return Ok(None);
    };
    if !g.env.registry().is_data(Builtin::Iff, d) || sides.len() != 2 || cx.e.only_tested() {
        return Ok(None);
    }
    let fits = crate::undo::only_to_say(cx, |cx| {
        crate::undo::for_a_hint(cx, |cx| {
            let (fact, found) = infer(cx, value)?;
            let (_, found) = insert(cx, fact, found)?;
            for (side, way) in sides.iter().zip(["forward", "backward"]) {
                let before = crate::undo::Snapshot::take(cx);
                if crate::undo::unify(cx, &found, side)? {
                    return Ok(Some(way));
                }
                before.restore(cx);
            }
            Ok(None)
        })
    });
    let way = match fits {
        Ok(way) => way.flatten(),
        Err(e) if crate::undo::fatal(&e) => return Err(e),
        Err(_) => None,
    };
    let name = called_name(cx, term).unwrap_or_else(|| "…".into());
    let given = term.spine_icit().1;
    let given = given.iter().any(|(_, icit)| *icit == Icit::Explicit);
    let law = match given {
        true => format!("({name} …)"),
        false => name,
    };
    Ok(Some(match way {
        Some(way) => format!(
            "`{law}` proves an `↔`, which is used one way or the other: this argument proves \
             its {} side, so write `{law}.{way}` before it",
            if way == "forward" { "left" } else { "right" },
        ),
        None => format!(
            "`{law}` proves an `↔`, which is used one way or the other: `{law}.forward` takes \
             a proof of its left side and gives its right, `{law}.backward` the other way \
             round{}",
            match given {
                true => "",
                false => ". What it is about is found from that proof, and isn't written",
            }
        ),
    }))
}

/// The note naming the definition whose unfolding gave `head` its function
/// type, for an application of too many arguments: the type as written is a
/// call of one (`Pred`), which unfolds to a function type.
pub(super) fn unfolded_function_note(cx: &Ctx, head: &Term) -> Result<Option<String>> {
    let g = cx.g();
    let (written, env) = match head.spine().0.strip_loc() {
        Term::Def(id) => (Rc::new(g.def(*id).ty().clone()), Vec::new()),
        Term::Var(ix) => {
            let level = cx.level() - 1 - ix;
            let Some((written, env)) = crate::dot::written_at(cx, level) else {
                return Ok(None);
            };
            (written, env)
        }
        _ => return Ok(None),
    };
    let Term::Def(_) = written.spine().0.strip_loc() else {
        return Ok(None);
    };
    let shown = pretty::term_for_message_in(&g, cx.e, &cx.shown_names(false), &written);
    let unfolded = force(&g, eval(&g, &env, &written)?)?;
    let Some(wanted) = explicit_parameter_count(cx, &unfolded)? else {
        return Ok(None);
    };
    let takes = match wanted {
        0 => "takes no arguments".to_string(),
        1 => "takes 1 argument".to_string(),
        n => format!("takes {n} arguments"),
    };
    Ok(Some(format!(
        "`{shown}` unfolds to `{}`, which {takes}",
        cx.show(&unfolded)
    )))
}

/// The name and number of explicit parameters of the definition or local
/// variable `head` calls, if its type is a function type.
pub(super) fn head_function_arity(cx: &Ctx, head: &Term) -> Result<Option<(String, usize)>> {
    let (head, _) = head.spine();
    let (name, ty) = match head {
        Term::Def(id) => (
            cx.e.declared_told(Declaration::Def(*id)),
            kernel::def_ty(&cx.g(), *id)?,
        ),
        Term::Var(ix) => {
            let level = cx.level() - 1 - ix;
            (cx.names[level].to_string(), cx.types[level].clone())
        }
        _ => return Ok(None),
    };
    let Some(wanted) = explicit_parameter_count(cx, &ty)? else {
        return Ok(None);
    };
    Ok(Some((name, wanted)))
}

/// How many explicit parameters a function type `ty` has, or `None` if it
/// isn't a function type at all.
pub(super) fn explicit_parameter_count(cx: &Ctx, ty: &Value) -> Result<Option<usize>> {
    let g = cx.g();
    let mut ty = ty.clone();
    let mut level = cx.level();
    let mut wanted = 0;
    let mut function = false;
    loop {
        match force(&g, ty)? {
            Value::Pi(_, icit, _, cod, binder) => {
                function = true;
                if icit == Icit::Explicit {
                    wanted += 1;
                }
                ty = cod.open(&g, level, binder)?;
                level += 1;
            }
            _ => return Ok(function.then_some(wanted)),
        }
    }
}

/// How many explicit arguments `term` gives: only those count, not the
/// implicit ones inserted for it.
pub(super) fn explicit_arguments(term: &Term) -> usize {
    let mut term = term.strip_loc();
    let mut given = 0;
    while let Term::App(f, _, icit) = term {
        if *icit == Icit::Explicit {
            given += 1;
        }
        term = f.strip_loc();
    }
    given
}

/// The definition an application calls, if it is one, and how many explicit
/// arguments it is already given.
#[inline(never)]
fn called_definition(term: &Term) -> Option<(stitchwort_core::DefId, usize)> {
    let mut term = term.strip_loc();
    let mut given = 0;
    while let Term::App(f, _, icit) = term {
        given += usize::from(*icit == Icit::Explicit);
        term = f.strip_loc();
    }
    match term {
        Term::Def(id) => Some((*id, given)),
        _ => None,
    }
}

/// The note for an unbracketed negative argument, `n -1`, where the function
/// it's given to isn't one (D1467). The elaborator has no source text, so it
/// names the argument, not the head.
pub(crate) fn negative_argument_note(arg: &Expr) -> Option<String> {
    let Expr::Neg(inner, _, NegForm::Argument) = arg else {
        return None;
    };
    fn text(e: &Expr) -> Option<String> {
        match e {
            Expr::Num(n, _) => Some(n.to_string()),
            Expr::Float(t, _) => Some(t.clone()),
            Expr::Var(n) => Some(n.text.clone()),
            Expr::Field(e, n, _) => Some(format!("{}.{}", text(e)?, n.text)),
            _ => None,
        }
    }
    let shown = match text(inner) {
        Some(t) => format!("`-{t}`"),
        None => "this `-`".to_string(),
    };
    Some(format!(
        "{shown} here is a negative argument (a space before the `-`, none after it); to \
         subtract, put a space after the `-` as well"
    ))
}

/// The name of the definition or local variable an application calls.
pub(super) fn called_name(cx: &Ctx, head: &Term) -> Option<String> {
    match head.spine().0.strip_loc() {
        Term::Def(id) => Some(cx.e.declared_told(Declaration::Def(*id))),
        Term::Var(ix) => Some(cx.names[cx.level() - 1 - ix].to_string()),
        _ => None,
    }
}

/// The note suggesting `function (arg ())` for `function arg ()`.
pub(crate) fn unit_call_note(function: &str, arg: &str) -> String {
    format!(
        "did you mean `{function} ({arg} ())`? Without brackets, `{function} {arg} ()` passes `{arg}` itself to `{function}` and then applies the result to `()`"
    )
}

/// When the function given a partial argument was checked with its
/// row variables total, because its body or its type needs them total (D1215,
/// docs/proposals/partial-stage-3.md §2.2): why it can't take a partial
/// callback, where its signature alone suggests it could.
pub(super) fn total_rows_note(cx: &Ctx, head: &Term, e: Diagnostic) -> Diagnostic {
    let Term::Def(id) = head.spine().0.strip_loc() else {
        return e;
    };
    let Some(at) = cx.e.tables.total_rows.get(id).copied() else {
        return e;
    };
    let name = cx.g().def(*id).name().to_string();
    e.with_label(at, format!("`{name}` needs its row to be total here"))
        .with_note(format!(
            "`{name}` takes only total callbacks: it puts a callback where only total code \
         can go (a field of a data type, say), so its row variable stands for total rows only"
        ))
}

/// When the function with a wrong argument is a local definition, its whole
/// signature: its leading parameters are the variables it uses, in the order
/// they are written (D228), which nobody could guess from the call.
pub(super) fn local_signature(cx: &Ctx, head: &Term, e: Diagnostic) -> Diagnostic {
    if let Term::Def(id) = head.spine().0 {
        let def = cx.g().def(*id);
        if cx.e.tables.helper_keys.contains_key(&cx.e.def_key(*id)) {
            // The telescope with its parameters' names, as a signature.
            let g = cx.g();
            let mut names: Vec<Name> = Vec::new();
            let mut shown = Vec::new();
            let mut ty = def.ty().strip_loc();
            while let Term::Pi(x, icit, dom, cod, _) = ty {
                let dom = pretty::term_for_message_in(&g, cx.e, &names, dom);
                shown.push(match (&**x, icit) {
                    ("" | "_", Icit::Explicit) => dom,
                    (x, Icit::Explicit) => format!("({x}: {dom})"),
                    (x, _) => format!("[{x}: {dom}]"),
                });
                names.push(x.clone());
                ty = cod.strip_loc();
            }
            shown.push(pretty::term_for_message_in(&g, cx.e, &names, ty));
            return e.with_note(format!(
                "`{}` is a local definition with the signature `{}`; its leading parameters \
                 are the variables it uses, in the order they are written (the header's \
                 parameters, then the arm's pattern variables from left to right)",
                def.name(),
                shown.join(" -> ")
            ));
        }
    }
    e
}

/// Binds `ty`'s parameters and calls `result` on what the function returns,
/// swallowing errors (these only shape notes). `false` when `ty` is not a
/// function type.
pub(super) fn result_after_parameters(
    cx: &mut Ctx,
    ty: &Value,
    result: impl FnOnce(&mut Ctx, &Value) -> Result<bool>,
) -> bool {
    let g = cx.g();
    let mark = cx.mark();
    let outcome = (|| -> Result<bool> {
        let mut ty = force(&g, ty.clone())?;
        if !matches!(ty, Value::Pi(..)) {
            return Ok(false);
        }
        while let Value::Pi(x, _, d, c, _) = ty {
            cx.bind_hidden(x, (*d).clone());
            let v = cx.last_var();
            ty = force(&g, c.apply(&g, v)?)?;
        }
        result(cx, &ty)
    })();
    cx.reset(mark);
    outcome.unwrap_or(false)
}

/// Whether the function type `dom` ends in a result that must finish: not a
/// computation at all, or one in a total row with no divergence index (a
/// bare `{e}` has one, and may be partial).
pub(super) fn expects_total_result(cx: &mut Ctx, dom: &Value) -> bool {
    result_after_parameters(cx, dom, |cx, ty| {
        Ok(match crate::effects::comp_parts(cx, ty)? {
            Some((row, _)) => !row.partial && row.div.is_none(),
            None => true,
        })
    })
}

/// Whether the function type `dom` ends in a `Delay` over signatures that
/// aren't a row of abilities (`Effect.pfix`'s `Delay (Plus (Rec req) op) …`):
/// the callback builds that computation as a value, so it must finish.
pub(super) fn builds_delay_value(cx: &mut Ctx, dom: &Value) -> bool {
    let Some(delay) = cx.g().env.builtins().primitive_id(Primitive::Delay) else {
        return false;
    };
    result_after_parameters(cx, dom, |cx, ty| {
        Ok(matches!(ty, Value::Neutral(Head::Def(d), _) if *d == delay)
            && crate::effects::comp_parts(cx, ty)?.is_none())
    })
}

/// Whether `ty` is a function type whose result is a partial computation.
pub(super) fn gives_partial_result(cx: &mut Ctx, ty: &Value) -> bool {
    result_after_parameters(cx, ty, |cx, ty| {
        Ok(matches!(
            crate::effects::comp_parts(cx, ty)?,
            Some((row, _)) if row.partial
        ))
    })
}

/// The helper a callback is passed to, as the user wrote it, and whether it
/// is in std.
pub(super) fn helper_name(cx: &Ctx, head: &Term) -> Option<(String, bool)> {
    match head.spine().0 {
        Term::Def(id) => {
            let def = cx.g().def(*id);
            Some((def.name().to_string(), def.path().starts_with("Std.")))
        }
        _ => None,
    }
}

/// What the result of a callback's type performs.
pub(super) enum CallbackRow {
    /// It is no computation.
    None,
    /// It has a row variable.
    Open,
    Fixed {
        partial: bool,
        /// The row with `Partial` and a row variable, as written.
        opened: String,
    },
}

/// [`CallbackRow`] of the function type `dom`.
pub(super) fn callback_row(cx: &mut Ctx, dom: &Value) -> CallbackRow {
    let mut found = CallbackRow::None;
    result_after_parameters(cx, dom, |cx, ty| {
        if let Some((row, _)) = crate::effects::comp_parts(cx, ty)? {
            found = if row.tail.is_some() || row.div.is_some() {
                CallbackRow::Open
            } else {
                CallbackRow::Fixed {
                    partial: row.partial,
                    opened: crate::effects::show_opened_row(cx, &row),
                }
            };
        }
        Ok(true)
    });
    found
}

/// Why `helper`, a std function, refuses a partial callback, from its
/// callback's type `dom`: with no row there, or a fixed one, the
/// callback must finish. The std functions whose callbacks may be partial
/// say so with a row variable (`a → {e} Bool`), and those take one.
pub(super) fn std_callback_note(cx: &mut Ctx, helper: &str, dom: &Value) -> String {
    let why = match callback_row(cx, dom) {
        CallbackRow::None => "which has no `{e}`",
        CallbackRow::Open | CallbackRow::Fixed { .. } => "whose row is fixed",
    };
    let param = cx.show(dom);
    format!(
        "`{helper}` doesn't take partial callbacks: its callback has the type `{param}`, \
         {why}, so it must finish"
    )
}

/// A partial function given where the parameter's callback type must finish
/// (`List.sortBy xs partialComparison`): a plain type mismatch, so say why.
pub(super) fn total_callback_note(
    cx: &mut Ctx,
    head: &Term,
    arg: &Expr,
    dom: &Value,
    e: Diagnostic,
) -> Diagnostic {
    let Expr::Var(name) = arg else {
        return e;
    };
    let Some((helper, in_std)) = helper_name(cx, head) else {
        return e;
    };
    if !expects_total_result(cx, dom) {
        return e;
    }
    let mark = cx.mark();
    let found = infer(cx, arg).map(|(_, ty)| ty);
    let partial = match &found {
        Ok(ty) => gives_partial_result(cx, ty),
        Err(_) => false,
    };
    cx.reset(mark);
    if !partial {
        return e;
    }
    let note = if in_std {
        format!(
            "{}, and `{}` is partial",
            std_callback_note(cx, &helper, dom),
            name.text
        )
    } else {
        let param = cx.show(dom);
        format!(
            "`{helper}`'s parameter has the type `{param}`, which must finish, and `{}` is \
             partial",
            name.text
        )
    };
    e.with_note(note)
}

/// A callback written as a lambda, given where the callback type must
/// finish, and whose body is partial: the enclosing function's type isn't
/// the one to change.
pub(super) fn total_lambda_note(
    cx: &mut Ctx,
    head: &Term,
    arg: &Expr,
    dom: &Value,
    mut e: Diagnostic,
) -> Diagnostic {
    if !matches!(arg, Expr::Lam(..) | Expr::TypedLam(..)) {
        return e;
    }
    let Some((helper, in_std)) = helper_name(cx, head) else {
        return e;
    };
    if !expects_total_result(cx, dom) {
        return e;
    }
    if builds_delay_value(cx, dom) {
        e.notes.clear();
        return e.with_note(format!(
            "`{helper}`'s callback builds a partial computation and returns it as a value: \
             building it must finish, so the callback can't run anything that might not"
        ));
    }
    if matches!(crate::interfaces::has_unsolved(cx, dom), Ok(true)) {
        return e;
    }
    e.notes.clear();
    e.with_note(if in_std {
        std_callback_note(cx, &helper, dom)
    } else {
        let param = cx.show(dom);
        format!(
            "`{helper}`'s parameter has the type `{param}`, which must finish, so its callback \
             can't run anything partial"
        )
    })
}

/// Whether `ty` is a function type whose parameter's type isn't known yet:
/// a lambda checked against it couldn't use its parameter.
/// Whether the parameters after a postponed lambda, `rest` (the type of the
/// application so far), have types that don't mention it, except where the
/// argument given is a lambda too (which is then postponed with it, as in
/// `List.sortBySorted (a b => …) (a b => …) xs`). The result type may mention
/// it: it holds the placeholder, which the lambda then solves.
pub(super) fn only_lambdas_depend_on_it(rest: &Term, args: &[Arg]) -> bool {
    let mut explicit = args
        .iter()
        .filter(|a| matches!(a, Arg::Explicit(_) | Arg::Piped(_) | Arg::Default(_)));
    let mut ty = rest;
    let mut under = 0;
    while let Term::Pi(_, icit, dom, cod, _) = ty.strip_loc() {
        let arg = (*icit == Icit::Explicit).then(|| explicit.next()).flatten();
        if dom.mentions(under) && !matches!(arg, Some(Arg::Explicit(Expr::Lam(..)))) {
            return false;
        }
        ty = cod;
        under += 1;
    }
    true
}

/// The domain and codomain of `ty`, a function type with an explicit
/// parameter (made one, if it's unknown).
pub(crate) fn function_parts(cx: &mut Ctx, ty: &Value) -> Result<(Value, Closure)> {
    let mut ty = ty.clone();
    loop {
        return match force(&cx.g(), ty.clone())? {
            Value::Pi(_, Icit::Explicit, dom, cod, _) => Ok(((*dom).clone(), cod)),
            Value::Neutral(Head::Meta(_), _) => {
                // Unknown type: it must be a function type.
                let dom = cx.fresh_meta();
                let dom = cx.eval(&dom)?;
                let mark = cx.mark();
                cx.bind_hidden("x".into(), dom.clone());
                let cod = cx.fresh_meta();
                cx.reset(mark);
                let cod = Closure {
                    env: cx.env.as_slice().into(),
                    body: Rc::new(cod),
                };
                let pi = Value::Pi(
                    "x".into(),
                    Icit::Explicit,
                    Rc::new(dom.clone()).into(),
                    cod.clone(),
                    ProofMark::Unknown,
                );
                if !cx.unify(&ty, &pi)? {
                    return Err(cx.mismatch(&pi, &ty));
                }
                Ok((dom, cod))
            }
            // A call's result in a row nothing has settled, as
            // `[double, succ].foldRight id (g f => x => g (f x))` gives with the
            // lambda pure: given an argument, it is a function, which a
            // computation isn't, so the row is the empty one (SW-5451).
            other if let Some(value) = effects::unknown_bare_value(cx, &other)? => {
                effects::settle_empty(cx, &other)?;
                ty = value;
                continue;
            }
            other => {
                let error = cx.error(
                    "E-NOT-A-FUNCTION",
                    "this isn't a function",
                    format!(
                        "it's applied to an argument, but its type is `{}`",
                        cx.show(&other)
                    ),
                );
                Err(match crate::reading::applied_fact_note(cx, &other)? {
                    Some(note) => error.with_note(note),
                    None => match crate::reading::cons_step_note(cx, &other)? {
                        Some(note) => error.with_note(note),
                        None => error,
                    },
                })
            }
        };
    }
}

/// `x |> f` or `x.f`, where `x`'s type isn't what `f` takes first.
pub(crate) fn piped_mismatch(cx: &Ctx, piped: &Piped, dom: &Value) -> Diagnostic {
    let dot = match piped.origin {
        PipeOrigin::Made(site) => return site(cx, piped, dom),
        PipeOrigin::Dot => true,
        PipeOrigin::Pipe => false,
    };
    let (message, how, before) = if dot {
        (
            "the value before `.` doesn't fit the function",
            "dot notation",
            "`.`",
        )
    } else {
        (
            "the value piped in doesn't fit the function",
            "`|>`",
            "`|>`",
        )
    };
    Diagnostic::error("E-TYPE-MISMATCH", message).with_label(
        piped.span,
        format!(
            "{how} passes the value as the first argument, which takes `{}`, but the value \
             before {before} has type `{}`",
            cx.show(dom),
            cx.show(&piped.ty)
        ),
    )
}

/// A recursive call of the partial group being described, passed as `arg`
/// to `head`, whose parameter of type `dom` is a function with a fixed row:
/// nothing in `head` can answer its requests (docs/proposals/partial.md
/// §7.3.4).
pub(super) fn partial_callback(
    cx: &mut Ctx,
    head: &Term,
    arg: &Expr,
    dom: &Value,
) -> Option<Diagnostic> {
    if !matches!(force(&cx.g(), dom.clone()), Ok(Value::Pi(..))) {
        return None;
    }
    let (helper, in_std) = match head.spine().0 {
        Term::Def(id) => {
            let def = cx.g().def(*id);
            (def.name().to_string(), def.path().starts_with("Std."))
        }
        Term::Var(ix) => (cx.names[cx.level() - 1 - ix].to_string(), false),
        _ => return None,
    };
    let members = cx.e.decl.recursion.as_ref()?.names.clone();
    let shown = |n: &String| format!("`{n}`");
    let what = match arg {
        Expr::Var(name) if !name.text.starts_with('%') => format!("`{}`", name.text),
        _ => "this".to_string(),
    };
    let param = cx.show(dom);
    // A row that is already open (`| e`), or whose type isn't solved yet,
    // is not one a signature edit can fix: the row variable stands for total
    // rows only.
    let row = match crate::interfaces::has_unsolved(cx, dom) {
        Ok(true) => CallbackRow::Open,
        _ => callback_row(cx, dom),
    };
    let diagnostic = Diagnostic::error(
        "E-PARTIAL-CALLBACK",
        format!("{what} can't be passed to `{helper}` here"),
    )
    .with_label(
        arg.span(),
        format!(
            "{what} calls {}, so as a value it makes requests that only {}'s own \
             definition can answer",
            members.iter().map(shown).collect::<Vec<_>>().join(", "),
            shown(&members[0]),
        ),
    );
    if in_std {
        return Some(diagnostic.with_note(std_callback_note(cx, &helper, dom)));
    }
    let has = format!("`{helper}`'s parameter has the type `{param}`");
    Some(match row {
        CallbackRow::Open => diagnostic.with_note(format!(
            "{has}, whose row variable stands only for total rows here: `{helper}`'s body needs \
             it total, or it's an argument of a data type, so changing `{helper}`'s signature \
             won't help"
        )),
        CallbackRow::None => diagnostic.with_note(format!(
            "{has}, which must finish: give it a `{{Partial | e}}` result and add `Partial` and \
             `| e` to `{helper}`'s own row too"
        )),
        CallbackRow::Fixed { partial, opened } => {
            // A name for the type, `Step`, has no place for a row variable.
            let give = match dom {
                Value::Pi(..) => format!("give the parameter's result the row `{opened}`"),
                _ => format!(
                    "write the parameter's type out, not as `{param}`, with the row `{opened}` on \
                     its result"
                ),
            };
            let own = if partial { "" } else { "`Partial` and " };
            diagnostic
                .with_note(format!("{has}, whose row is fixed"))
                .with_note(format!(
                    "make `{helper}` polymorphic in the rest of the row: {give}, and add {own}\
                     `| e` to `{helper}`'s own row too"
                ))
        }
    })
}
