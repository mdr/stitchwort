use super::*;

/// How deep inside the two types [`Ctx::alias_notes`] looks for an alias
/// that hides their difference.
pub(super) const ALIAS_NOTE_DEPTH: usize = 4;

/// Whether the two shown types are the same function type but for its
/// result: `Bool` expected, `Prop` found (a lambda `x => x < n` with no
/// type is inferred as returning the proposition).
pub(super) fn bool_function_found_prop(expected: &str, found: &str) -> bool {
    matches!(
        (expected.rsplit_once(" → "), found.rsplit_once(" → ")),
        (Some((e, "Bool")), Some((f, "Prop"))) if e == f
    )
}

/// Whether the shown types are the same but for `Prop` where `Bool` is
/// expected, as in `List Bool` expected, `List Prop` found: the result of
/// `map (n => 9 < n)`.
pub(super) fn bool_found_prop(expected: &str, found: &str) -> bool {
    expected.contains("Bool") && found.contains("Prop") && expected.replace("Bool", "Prop") == found
}

/// Whether `term`, a statement as written, is a comparison `a < b` or
/// `a <= b`: the `Bool` comparison being `True`, or the comparison itself
/// (SW-3100).
pub(super) fn written_comparison(g: &Ev, term: &Term) -> bool {
    let reg = &g.env.registry();
    let is_comparison = |t: &Term| {
        let (head, _) = t.strip_loc().spine();
        let Term::Def(id) = head else {
            return false;
        };
        matches!(
            reg.def_builtin(*id),
            Some(
                Builtin::Leq
                    | Builtin::LessEq
                    | Builtin::LessThan
                    | Builtin::IntLeq
                    | Builtin::IntLess
                    | Builtin::IntLessEq
                    | Builtin::IntLessThan
                    | Builtin::FloatLeq
                    | Builtin::FloatLess
                    | Builtin::FloatLessEq
                    | Builtin::FloatLessThan
            )
        )
    };
    match term.strip_loc() {
        Term::Eq(_, a, b) => {
            matches!(b.strip_loc(), Term::Ctor(d, c, fields)
                if fields.is_empty() && reg.ctor(Builtin::True) == Some((*d, *c)))
                && is_comparison(a)
        }
        other => is_comparison(other),
    }
}

pub(crate) const NE_AS_PROP_NOTE: &str =
    "`!=` here is the proposition `≠`; for the `Bool` test write `((a != b): Bool)`";

/// Whether `value` is a `Bool` test, `e = True` or `e = False`: the form the
/// `!=` note asks the user to write (SW-3125).
pub(super) fn is_bool_test(cx: &Ctx, value: &Value) -> bool {
    let g = cx.g();
    let Ok(Value::Eq(ty, _, _)) = force(&g, value.clone()) else {
        return false;
    };
    matches!(force(&g, (*ty).clone()), Ok(Value::Data(d, _))
        if g.env.registry().is_data(Builtin::Bool, d))
}

/// Whether the declaration's body goal, as written, is the expected type and
/// has an ASCII `!=` in it: the `!=` note quotes the source, so it is given
/// only where the source wrote `!=` rather than `≠` (SW-3125).
pub(crate) fn goal_wrote_ne(cx: &Ctx, expected: &Value) -> bool {
    let Some((level, goal)) = &cx.goal else {
        return false;
    };
    if *level != cx.level() {
        return false;
    }
    let Ok(value) = cx.eval(goal) else {
        return false;
    };
    if !stitchwort_core::value::conv(&cx.g(), *level, &value, expected).unwrap_or(false) {
        return false;
    }
    goal.subterms()
        .any(|(t, _)| matches!(t, Term::Loc(span, _) if cx.e.decl.wrote_ascii_ne_at(span)))
}

/// Whether the `!=` note applies to this mismatch: the expected type is a
/// proposition `≠`, the found term is the `Bool` test itself (not a written
/// `.read` of one, whose reading is a different proposition), and the body
/// goal as written says `!=` (SW-3125).
pub(super) fn ne_read_as_prop_here(
    cx: &Ctx,
    expected: &Value,
    found: &Value,
    expected_shown: &str,
    found_shown: &str,
) -> bool {
    expected_shown.contains(" ≠ ")
        && found_is_decided_test(found_shown)
        && is_bool_test(cx, found)
        && !crate::build::is_read(cx)
        && goal_wrote_ne(cx, expected)
}

/// Whether the expected type mentions a proposition `≠` and what was found
/// is a `Bool` test (`Decidable.holds …`, or `….holds`): a `Bool` `!=` that was read as `≠`
/// because it sits beside `=` in a statement. Callers also ask
/// [`goal_wrote_ne`], since the note quotes the source (SW-3125).
pub(crate) fn ne_read_as_prop(expected: &str, found: &str) -> bool {
    expected.contains(" ≠ ") && found_is_decided_test(found)
}

/// Whether the shown type of a `Bool` test is a decided `!=` (as a message
/// writes it, `a != b`) or a `.holds` it couldn't write that way.
pub(super) fn found_is_decided_test(found: &str) -> bool {
    found.contains("Decidable.holds") || found.contains(".holds") || found.contains(" != ")
}

/// Whether two forced types are built by the same outermost former (the
/// same data type, both functions, both equations, the same stuck head, …),
/// so that they differ only in what's inside.
pub(super) fn same_type_head(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Sort(_), Value::Sort(_)) => true,
        (Value::Pi(..), Value::Pi(..)) => true,
        (Value::Eq(..), Value::Eq(..)) => true,
        (Value::Data(x, _), Value::Data(y, _)) => x == y,
        (Value::Neutral(x, _), Value::Neutral(y, _)) => x == y,
        _ => false,
    }
}

pub(super) fn with_span<T>(
    cx: &mut Ctx,
    span: Span,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    let saved = std::mem::replace(&mut cx.span, span);
    stitchwort_core::budget::push_span(span);
    let result = f(cx);
    stitchwort_core::budget::pop_span();
    cx.span = saved;
    result
}

/// An argument in an application.
#[derive(Clone, Copy)]
pub(crate) enum Arg<'a> {
    Explicit(&'a Expr),
    /// `[x := e]`: an implicit or `auto` argument by name.
    Named(&'a AstName, &'a Expr),
    /// `(x := e)`: an explicit argument by name. `named::plan` puts it in
    /// its parameter's place, as an `Explicit`, before it's applied.
    NamedExplicit(&'a AstName, &'a Expr),
    /// The value piped in by `|>`, already elaborated (`pipe.rs`).
    Piped(&'a Piped),
    /// A parameter's default, for a call that leaves it out
    /// (`defaults::apply`): its helper applied to the arguments before it,
    /// put in its place before any later argument is elaborated.
    Default(crate::defaults::DefaultRef),
}

/// An argument as written.
pub(crate) fn arg_of(arg: &Expr) -> Arg<'_> {
    match arg {
        Expr::NamedArg(name, value, _, Bracket::Square) => Arg::Named(name, value),
        Expr::NamedArg(name, value, _, Bracket::Round) => Arg::NamedExplicit(name, value),
        other => Arg::Explicit(other),
    }
}

/// How many arguments a call writes, when every one is positional: what the
/// unknown-name hint compares a library name's arity against (SW-3978).
/// `None` for a call with no arguments written, and for one with a named
/// argument, where the count says nothing about the parameters it fills.
pub(crate) fn call_argument_count(args: &[Arg<'_>]) -> Option<usize> {
    (!args.is_empty() && args.iter().all(|a| matches!(a, Arg::Explicit(_)))).then_some(args.len())
}

/// Where an argument is written, for a label that points at it.
pub(crate) fn argument_span(arg: &Arg) -> Option<Span> {
    match arg {
        Arg::Explicit(e) | Arg::Named(_, e) | Arg::NamedExplicit(_, e) => Some(e.span()),
        Arg::Piped(piped) => Some(piped.span),
        Arg::Default(_) => None,
    }
}

/// The arguments of the application `expr` as written, and its head.
pub(crate) fn spine(expr: &Expr) -> (&Expr, Vec<Arg<'_>>) {
    let mut args = Vec::new();
    let mut head = expr;
    loop {
        match head {
            Expr::App(f, a) => {
                args.push(arg_of(a));
                head = f;
            }
            Expr::Bracketed(call, _) => head = call,
            _ => break,
        }
    }
    args.reverse();
    (head, args)
}

/// A call to finish, and the arguments after it ([`finished_call`]).
pub(crate) type FinishedCall<'a> = (&'a Expr, Vec<Arg<'a>>);

/// `(f a) b`, where `f` has parameter defaults: the bracketed call, to be
/// finished (its defaults filled) before it's applied to the arguments
/// after it (docs/proposals/signature-defaults.md §6.3). For a method called
/// by a dot, `(x.f a) b`, only where [`crate::dot::finishes`] says so.
pub(crate) fn finished_call<'a>(cx: &Ctx, expr: &'a Expr) -> Result<Option<Box<FinishedCall<'a>>>> {
    let mut args = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(arg_of(a));
        head = f;
    }
    let Expr::Bracketed(call, _) = head else {
        return Ok(None);
    };
    args.reverse();
    let finished = match spine(call).0 {
        Expr::Var(name) => crate::defaults::of_name(cx, &name.text).is_some(),
        Expr::Field(..) => crate::dot::finishes(cx, call, &args)?,
        _ => false,
    };
    Ok(finished.then(|| Box::new((&**call, args))))
}

/// The left side of `x |> f`, elaborated, as `f`'s first argument.
#[derive(Clone)]
pub(crate) struct Piped {
    pub term: Term,
    pub ty: Value,
    /// The right side's span: errors about the value not fitting point at
    /// the function it's piped into.
    pub span: Span,
    /// Where the argument came from, which decides how a mismatch is told.
    pub origin: PipeOrigin,
}

/// Where a [`Piped`] argument came from.
#[derive(Clone, Copy)]
pub(crate) enum PipeOrigin {
    /// The left side of `x |> f`.
    Pipe,
    /// A dot call's receiver (`x.f`).
    Dot,
    /// Made by the compiler, never written as a pipe: a mismatch must not
    /// mention `|>`, so the site supplies its own message from the
    /// function's parameter type and the argument's type.
    Made(fn(&Ctx, &Piped, &Value) -> Diagnostic),
}

/// The message for a [`PipeOrigin::Made`] argument whose site has nothing
/// more to say than which compiler step passed it.
pub(crate) fn made_mismatch(cx: &Ctx, piped: &Piped, dom: &Value, step: &str) -> Diagnostic {
    Diagnostic::error("E-TYPE-MISMATCH", format!("type mismatch in {step}")).with_label(
        piped.span,
        format!(
            "the function takes `{}` here, but the argument has type `{}`",
            cx.show(dom),
            cx.show(&piped.ty)
        ),
    )
}

pub fn infer(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    cx.g().machine.budget.nesting(PASS)?;
    let _memo = crate::performs_memo::scope(cx.e, expr);
    let span = expr.span();
    with_span(cx, span, |cx| match infer_inner(cx, expr) {
        Ok(found) => Ok(located(cx, expr, span, found)),
        Err(e) => Err(effects::refused_lambda::inferred(cx, e, expr)?),
    })
}

/// What [`infer`] gives of `expr`, at `span`, which was inferred as `term`, of
/// type `ty`: out of line, as nested expressions stand on its frame.
#[inline(never)]
fn located(cx: &mut Ctx, expr: &Expr, span: Span, (term, ty): (Term, Value)) -> (Term, Value) {
    cx.e.note_expr(cx, span, &ty, false);
    note_map_call(cx, expr, &ty);
    crate::proof_chain::note_calc(cx, expr, &ty);
    (Term::Loc(span, Rc::new(term)), ty)
}

/// [`infer`] for an expression whose own value is a computation that goes
/// to a place of computation type (a call's argument, a dot call's
/// receiver, a value piped in): its value is the computation, which isn't
/// run, though anything in it that performs is (stage 0 of
/// docs/proposals/effect-polymorphism.md).
pub(crate) fn infer_unrun(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    cx.g().machine.budget.nesting(PASS)?;
    let _memo = crate::performs_memo::scope(cx.e, expr);
    let span = expr.span();
    with_span(cx, span, |cx| {
        let (term, ty) = infer_value(cx, expr)?;
        cx.e.note_expr(cx, span, &ty, false);
        note_map_call(cx, expr, &ty);
        Ok((Term::Loc(span, Rc::new(term)), ty))
    })
}

pub(super) fn infer_inner(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    // The pieces are elaborated under the whole literal's span, so errors
    // point at all of it; the pieces' own span is still noted.
    if let Expr::Interpolated(text, _) = expr {
        return infer_interpolated(cx, text);
    }
    // Nested calls and lambdas stand on this frame at every level, so the
    // rarer readings are out of line (SW-8575), and so is what follows the
    // value (SW-9233).
    if let Expr::App(..) = expr
        && let Some(call) = named_fields(cx, expr)?
    {
        return infer_named_fields(cx, call);
    }
    // Code that performs operations, in a pure context: it may only perform
    // what it handles itself.
    if effects::may_perform(cx, expr)? {
        return infer_performing(cx, expr);
    }
    // `may_perform` reads a dot call's function off its receiver's type
    // without elaborating it, which it can't for every receiver (`(if c then
    // xs else ys).map f`, a `match`). Such a call still comes out in a row
    // nothing has settled, and in a pure context that's the empty one, as
    // `pure_first` settles it for `ks.map f`. Left unknown, a `let` bound to
    // it would be a computation, and each use `runPure` of it, which a proof
    // can't see through (SW-5169).
    let mut found = infer_value(cx, expr)?;
    in_empty_row(cx, &mut found)?;
    Ok(found)
}

/// [`infer_inner`] of an interpolated text's pieces, `text`.
#[inline(never)]
fn infer_interpolated(cx: &mut Ctx, text: &Expr) -> Result<(Term, Value)> {
    let (term, ty) = infer_inner(cx, text)?;
    cx.e.note_expr(cx, text.span(), &ty, false);
    Ok((term, ty))
}

/// Puts the type of `found` in a pure context: a row nothing has settled is
/// the empty one.
#[inline(never)]
fn in_empty_row(cx: &mut Ctx, found: &mut (Term, Value)) -> Result<()> {
    if let Some(value) = effects::unknown_bare_value(cx, &found.1)? {
        effects::settle_empty(cx, &found.1)?;
        found.1 = value;
    }
    Ok(())
}

/// An application that gives a constructor's fields by name, or arguments in
/// braces.
enum NamedFields {
    /// As it is without the braces.
    Rewritten(Expr),
    Ctor(records::NamedCall),
}

/// `expr` as an application of [`NamedFields`], if it is one.
#[inline(never)]
fn named_fields(cx: &mut Ctx, expr: &Expr) -> Result<Option<Box<NamedFields>>> {
    if let Some(rewritten) = records::brace_arguments(cx, expr)? {
        return Ok(Some(Box::new(NamedFields::Rewritten(rewritten))));
    }
    let named = records::named_ctor_call(cx, expr)?;
    Ok(named.map(|call| Box::new(NamedFields::Ctor(call))))
}

/// [`infer_inner`] of a `call` that [`named_fields`] gave.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn infer_named_fields(cx: &mut Ctx, call: Box<NamedFields>) -> Result<(Term, Value)> {
    match *call {
        NamedFields::Rewritten(call) => infer_inner(cx, &call),
        NamedFields::Ctor((d, c, fields)) => {
            crate::defaults::ctor_with_defaults(cx, d, c, &fields, None)
        }
    }
}

/// [`infer_inner`] of code that performs operations.
#[inline(never)]
fn infer_performing(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    crate::known_arms::failing_once(cx, expr, None, |cx| infer_plain_or_run(cx, expr))
}

/// `expr`, which may perform operations, inferred as a value first and run if
/// that fails.
fn infer_plain_or_run(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    match pure_first(cx, expr, None, |cx| infer_value(cx, expr))? {
        PureFirst::Done(found) => Ok(found),
        PureFirst::Run(plain_error) => {
            let _noted = (plain_error.as_ref()).map(|e| crate::progress::retrying(cx.e, e));
            let noted = cx.e.attempt.branch_errors.borrow().len();
            run_after_plain(cx, expr, None, plain_error.as_ref())
                .map_err(|e| PureFirst::error(cx, plain_error, e, noted))
        }
    }
}

/// In a pure context, an expression that performs only through calls whose
/// result is in a bare row (`List.map f xs`, whose result is `{e} (List b)`)
/// is first elaborated as plain calls, by `plain`: the row is settled by
/// unification, the empty row when the callbacks are pure (D1123), and the
/// call is the plain function's (docs/proposals/effect-polymorphism.md,
/// stage 3). If that fails, or leaves a computation (a callback with
/// abilities made the row one, D1124), it's undone and `None` is returned:
/// the caller runs the expression in the empty row as before, which says
/// which ability isn't allowed. If that fails too, the plain way's error is
/// the one reported: it's the error the plain function would give. A plain
/// way that fails because a part of the expression performs an ability
/// (`E-ABILITY`) is that error at once, without running.
pub(crate) fn pure_first(
    cx: &mut Ctx,
    expr: &Expr,
    expected: Option<&Value>,
    plain: impl FnOnce(&mut Ctx) -> Result<(Term, Value)>,
) -> Result<PureFirst> {
    if !effects::performs_only_in_bare_rows(cx, expr, expected)? {
        return Ok(PureFirst::Run(None));
    }
    // Nested calls stand on this frame: what it keeps is on the heap, and
    // the answer is worked out in a function of its own.
    let start = PureStart::now(cx);
    let first_new = cx.e.attempt.row_constraints.borrow().len();
    // The row comparisons the expression put aside are retried before the
    // row is looked at: a callback whose type was blocked (`Answer ?flag`)
    // may have become a computation with abilities once later arguments were
    // checked, which makes the row effectful (D1124) rather than empty
    // (SW-437).
    let found = crate::known_arms::leaving_nothing(cx, plain).and_then(|found| {
        while cx.e.retry_rows_from(first_new)? {}
        Ok(found)
    });
    pure_found(cx, expr, expected, start, found)
}

/// Where [`pure_first`]'s plain way began.
struct PureStart {
    snapshot: crate::undo::Snapshot,
    began: crate::unavoidable::Began,
    queued: usize,
}

impl PureStart {
    #[inline(never)]
    fn now(cx: &Ctx) -> Box<PureStart> {
        Box::new(PureStart {
            snapshot: crate::undo::Snapshot::take(cx),
            began: crate::unavoidable::Began::now(cx),
            queued: crate::queue::queued(cx),
        })
    }
}

/// [`pure_first`], where the plain way gave `found`.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn pure_found(
    cx: &mut Ctx,
    expr: &Expr,
    expected: Option<&Value>,
    start: Box<PureStart>,
    found: Result<(Term, Value)>,
) -> Result<PureFirst> {
    let PureStart {
        snapshot,
        began,
        queued,
    } = *start;
    match found {
        // A call that can't be judged, left as written where it won't do.
        Ok(_)
            if crate::queue::waits_for_row(cx, queued)
                || (effects::unsure_at(cx, expr, expected)?
                    && effects::computation_refused_later(cx, queued)?) =>
        {
            snapshot.restore(cx);
            Ok(PureFirst::Run(None))
        }
        Ok((term, ty)) => {
            let effectful = match effects::comp_parts(cx, &ty)? {
                Some(_) => effects::unknown_bare_value(cx, &ty)?.is_none(),
                None => false,
            };
            if !effectful {
                // A row nothing has settled yet is the empty one: the value
                // is used where it stands, and a proof about it (`byComputing` in a
                // `calc` step) needs the plain function now. The type is then
                // the value type: `CompIn Empty T` stays stuck as a value until
                // it's evaluated again.
                let ty = match effects::unknown_bare_value(cx, &ty)? {
                    Some(value) => {
                        effects::settle_empty(cx, &ty)?;
                        value
                    }
                    None => ty,
                };
                return Ok(PureFirst::Done((term, ty)));
            }
            // A call that can't be judged is left as written wherever that
            // fits, as in a declaration's first check, where it isn't taken
            // to perform (`effects::unjudged`).
            if effects::unsure_at(cx, expr, expected)? {
                return Ok(PureFirst::Done((term, ty)));
            }
            snapshot.restore(cx);
            Ok(PureFirst::Run(None))
        }
        Err(e) if crate::undo::fatal(&e) => Err(e),
        // A part of it that runs performs an ability a pure context can't
        // (found running a nested call, or a callback that turned out to
        // perform, SW-437): running the whole in the empty row runs that
        // part too, so it can only fail the same way. It isn't tried: doing
        // so at every level of nested calls re-elaborated everything below
        // each one (SW-439), and the error names the call that performs.
        Err(e) if e.kind == Kind::Ability => Err(snapshot.restore_saying(cx).again_with(cx, e)),
        Err(e) => {
            let drafted = began.drafted(cx);
            let others = snapshot.others(cx);
            let said = snapshot
                .restore_saying_all(cx, |other| crate::unavoidable::unavoidable(began, other));
            let e = match expected {
                None if !drafted => crate::unavoidable::inferred(cx, expr, began, e)?,
                _ => e,
            };
            // Nor is it run where that gives the same error (SW-8704).
            if crate::unavoidable::needs_no_run(cx, expr, began, &e)? {
                said.again(cx);
                return Err(crate::unavoidable::beside(began, e, others));
            }
            Ok(PureFirst::Run(Some(e.with_beside(others))))
        }
    }
}

/// [`effects::run_pure`] after [`pure_first`]'s plain way failed with
/// `plain_error`, counted as a retry (`STITCHWORT_RETRY_METRICS`); with no
/// error (the plain way left a computation) it is the run as before.
pub(super) fn run_after_plain(
    cx: &mut Ctx,
    expr: &Expr,
    expected: Option<&Value>,
    plain_error: Option<&Diagnostic>,
) -> Result<(Term, Value)> {
    let fired = plain_error.map(|first| {
        crate::retries::fire(crate::retries::Site::PureFirst, Some(expr.span()), first)
    });
    let result = effects::run_pure(cx, expr, expected);
    match fired {
        Some(fired) => fired.finish(result),
        None => result,
    }
}

/// What [`pure_first`] found.
pub(crate) enum PureFirst {
    /// Elaborated as plain calls, with its type: a computation's only if
    /// the expression can't be judged ([`effects::unsure`]).
    Done((Term, Value)),
    /// To be run in the empty row; the plain way's error, if it failed.
    Run(Option<Diagnostic>),
}

impl PureFirst {
    /// The error to report when running the expression failed too: the
    /// plain way's, unless running it found an ability a pure context
    /// can't perform, which is what the plain way's mismatch came from, or
    /// the result of a computation that the plain way took as a value.
    /// (`noted`: how many errors were noted before it was run.)
    pub(super) fn error(
        cx: &Ctx,
        plain_error: Option<Diagnostic>,
        run_error: Diagnostic,
        noted: usize,
    ) -> Diagnostic {
        match plain_error {
            Some(plain) if run_error.kind != Kind::Ability && !finds_result(&plain, &run_error) => {
                crate::trace::error_replaced(&plain, &run_error);
                let plain = crate::undo::wrong_too_noted(cx, plain, &run_error, noted);
                crate::retries::error_with_ran_out(plain, run_error)
            }
            plain => {
                if let Some(plain) = plain {
                    crate::trace::error_replaced(&run_error, &plain);
                }
                run_error
            }
        }
    }
}

/// Whether `plain`, an error of code taken as written, is that a computation
/// isn't what its place needs, and `run`, that of the same code run, is about
/// what the computation gives, or something else.
pub(crate) fn finds_result(plain: &Diagnostic, run: &Diagnostic) -> bool {
    plain.is_unrun() && !run.is_unrun() && !crate::undo::stops_arms(run)
}

/// [`infer_inner`] once it's known that `expr` isn't run as a whole.
///
/// A nested application or lambda recurses through here at every level,
/// so the arms with bodies of their own are out of line: this frame was
/// 2.6 KiB, sized for every arm, on each level of 2021 day 6's proofs
/// (SW-3180). Those that nest most are matched here, and any other in
/// [`infer_form`], whose frame is bigger (SW-9233).
pub(crate) fn infer_value(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    if let Some(logic) = crate::logic::classify(cx, expr) {
        return crate::logic::infer(cx, logic);
    }
    match expr {
        Expr::Var(_) | Expr::App(..) => infer_call(cx, expr),
        Expr::Bracketed(call, _) => infer(cx, call),
        Expr::Pipe(value, f) => {
            let found = crate::pipe::infer_pipe(cx, value, f)?;
            note_piped(cx, expr, &found.0);
            Ok(found)
        }
        Expr::Arrow(a, b) => infer_arrow(cx, a, b),
        _ => infer_form(cx, expr),
    }
}

/// Notes what the pipe `expr`, elaborated as `term`, calls.
#[inline(never)]
fn note_piped(cx: &mut Ctx, expr: &Expr, term: &Term) {
    if let (Term::Def(id), _) = term.spine() {
        cx.e.note_operator(expr.span(), *id);
    }
}

/// [`infer_value`] of the forms that nest less.
#[inline(never)]
fn infer_form(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    match expr {
        Expr::Unit(_) => infer_unit(cx),
        Expr::Tuple(a, b, _) => infer_tuple(cx, a, b),
        Expr::Match { .. } => crate::matching::infer_match(cx, expr),
        Expr::Reify { .. } => crate::reify::infer_reify(cx, expr),
        Expr::Induct { .. } => crate::induct_match::infer_induct(cx, expr),
        Expr::Calc { .. } => crate::calc::infer_calc(cx, expr),
        Expr::Rewrite { .. } => crate::rewrite::infer_rewrite(cx, expr),
        Expr::Omega { .. } => Err(crate::omega::no_goal(cx, expr)),
        Expr::Cases { .. } => Err(crate::cases::no_goal(cx, expr)),
        Expr::Walk(..) => Err(crate::walk::no_goal(cx, expr)),
        Expr::Facts(..) => Err(crate::facts::no_goal(cx, expr)),
        Expr::Ring { .. } => Err(crate::ring::no_goal(cx, expr)),
        Expr::LocalDefs { defs, body, .. } => crate::local::around(cx, defs, |cx| infer(cx, body)),
        Expr::Effect(row, ty) => infer_effect(cx, row, ty),
        Expr::Let {
            name,
            ty,
            value,
            body,
            ..
        } => effects::pure_let(cx, name, ty.as_deref(), value, body, None),
        Expr::Seq(..) | Expr::Handle { .. } => {
            unreachable!("these may perform operations, so they're handled above")
        }
        Expr::Var(_) | Expr::App(..) | Expr::Bracketed(..) | Expr::Pipe(..) | Expr::Arrow(..) => {
            unreachable!("matched in `infer_value`")
        }
        Expr::Interpolated(text, _) => {
            let (term, ty) = infer_value(cx, text)?;
            cx.e.note_expr(cx, text.span(), &ty, false);
            Ok((term, ty))
        }
        Expr::NamedArg(..) | Expr::Spread(..) => Err(out_of_place(cx, expr)),
        // `-k` with nothing expected is an `Int`.
        Expr::Neg(..) => crate::numbers::group(cx, expr, None),
        Expr::Num(n, _) => infer_number(cx, n),
        Expr::Float(text, _) => crate::numbers::infer_decimal(cx, text),
        Expr::Char(c, _) => infer_char(cx, *c),
        Expr::Str(s, _) => infer_text(cx, s),
        Expr::Include(path, span) => infer_include(cx, path, *span),
        Expr::Binary(BinOp::Append, a, b, _) => append(cx, expr.span(), a, b),
        Expr::Binary(op @ (BinOp::Range | BinOp::RangeThrough), a, b, _) => range(cx, *op, a, b),
        Expr::Type(i, span) => infer_universe(*i, *span),
        Expr::Prop(_) => Ok((Term::Sort(Sort::Prop), Value::Sort(Sort::Type(0)))),
        Expr::Hole(_) | Expr::Goal(_) | Expr::Missing(_) => infer_hole(cx, expr),
        Expr::Lam(..) if expr.section_name().is_some() => infer_section(cx, expr),
        // `x => y => b` is inferred as `x y => b` is (SW-910): one function
        // type for all its parameters, so the inner lambda is checked
        // against a function type, not an unknown.
        Expr::Lam(..) => cx.in_lambda(|cx| infer_curried_lambda(cx, expr)),
        Expr::TypedLam(name, mode, ann, body, _) => {
            cx.in_lambda(|cx| infer_typed_lambda(cx, name, *mode, ann, body, expr.span()))
        }
        Expr::Pi { .. } => infer_pi(cx, expr),
        // `x in c`: a proposition, by the type of `c`.
        Expr::Binary(BinOp::In, a, b, op) => crate::membership::infer_member(cx, *op, a, b),
        Expr::Binary(BinOp::Subset, a, b, op) => crate::subset::infer_subset(cx, *op, a, b),
        Expr::Binary(op @ (BinOp::Union | BinOp::Intersect), a, b, _) => {
            crate::set_operators::elaborate(cx, *op, a, b, expr.span(), None)
        }
        // Arithmetic and comparisons: typed a group at a time.
        Expr::Binary(..) => crate::numbers::group(cx, expr, None),
        Expr::If { .. } => infer_if(cx, expr),
        // An `if` line's block has no type yet: its reading is chosen
        // against an unknown, and its nested form inferred.
        Expr::IfLine { .. } => infer_if_line(cx, expr),
        Expr::Ann(e, ty, _) => infer_annotated(cx, e, ty),
        Expr::Record {
            base: None, fields, ..
        } => records::infer_literal(cx, fields),
        Expr::Record {
            base: Some(base),
            fields,
            ..
        } => records::infer_update(cx, base, fields),
        Expr::CtorFields {
            ctor,
            base: None,
            fields,
            span,
            ..
        } => infer_ctor_fields(cx, ctor, fields, *span),
        Expr::CtorFields { .. } => infer_ctor_update(cx, expr),
        Expr::Field(e, field, id) => crate::dot::infer_call(cx, e, field, id, &[]),
        Expr::List(items, _) => infer_list(cx, expr, items),
    }
}

/// [`infer_value`] of an `if` line's block.
#[inline(never)]
fn infer_if_line(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let ty = cx.fresh_meta();
    let ty = cx.eval(&ty)?;
    let row = effects::Row::empty();
    crate::if_line::elaborate(cx, expr, &row, &ty, infer)
}

/// [`infer_value`] of a constructor's record with some fields replaced.
#[inline(never)]
fn infer_ctor_update(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    infer_inner(cx, &records::ctor_update(expr))
}

/// [`infer_value`] of a name or an application.
pub(crate) fn infer_call(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    if let Some(finished) = finished_call(cx, expr)? {
        return infer_finished_call(cx, finished);
    }
    let (head, args) = spine(expr);
    let mark = cx.mark();
    // Read first: what is checked inside replaces it for a while.
    let checked = cx.e.decl.call_checked.get() == std::ptr::from_ref(expr) as usize;
    match infer_app(cx, head, &args) {
        Err(e) if !checked && crate::left_out::may_explain(expr) => {
            Err(crate::left_out::explained(cx, (expr, mark), e, infer_call))
        }
        result => result,
    }
}

/// [`infer_call`] of a `call` with parameter defaults, finished and then
/// applied to `args` ([`finished_call`]).
#[allow(clippy::boxed_local)]
#[inline(never)]
fn infer_finished_call(cx: &mut Ctx, finished: Box<FinishedCall>) -> Result<(Term, Value)> {
    let (call, args) = *finished;
    let head = infer(cx, call)?;
    apply_args(cx, head, &args)
}

/// [`infer_value`] of an effect type.
#[inline(never)]
pub(super) fn infer_effect(
    cx: &mut Ctx,
    row: &stitchwort_syntax::ast::Row,
    ty: &Expr,
) -> Result<(Term, Value)> {
    let (term, sort) = effects::effect_type(cx, row, ty)?;
    Ok((term, Value::Sort(sort)))
}

/// [`infer_value`] of an included file: its text.
#[inline(never)]
pub(super) fn infer_include(cx: &mut Ctx, path: &str, span: Span) -> Result<(Term, Value)> {
    let text = cx.e.read_include(path, span)?;
    infer(cx, &Expr::Str(text, span))
}

/// [`infer_value`] of `()`: the unit value.
#[inline(never)]
pub(super) fn infer_unit(cx: &mut Ctx) -> Result<(Term, Value)> {
    let unit = builtin_data(cx, Builtin::UnitType)?;
    Ok((
        Term::Ctor(unit, 0, Vec::new()),
        Value::Data(unit, Vec::new().into()),
    ))
}

/// The error for a named argument or a `..` spread where
/// [`infer_value`] finds one: outside an application or a list.
#[cold]
#[inline(never)]
pub(super) fn out_of_place(cx: &Ctx, expr: &Expr) -> Diagnostic {
    match expr {
        Expr::NamedArg(_, _, _, Bracket::Square) => cx.error(
            "E-PARSE",
            "a named implicit argument must follow a function",
            "write `f [x := …]`",
        ),
        Expr::NamedArg(_, _, _, Bracket::Round) => cx.error(
            "E-PARSE",
            "a named argument must follow a function",
            "write `f (x := …)`",
        ),
        Expr::Spread(..) => cx.error(
            "E-PARSE",
            "a `..` spread outside a list",
            "`..xs` joins a list into a list literal: write `[x, ..xs]`",
        ),
        _ => unreachable!("only named arguments and spreads are out of place"),
    }
}

/// [`infer_value`] of a number. With nothing expected it waits for its
/// type as a checked one does (K4, D2126): its type is a new unknown,
/// which a later use may say, and which is `Nat` by default. The unknown
/// mentions no variable: a numeral's type is `Nat`, `Int`, `Float`,
/// `SafeNat`, `SafeInt` or `Fin n`, and only `Fin n` could, which an
/// inferred literal never was (it was `Nat` at once). Applied to the
/// variables in scope, a `match` on one of them would substitute into it,
/// and `?0 (Node x kids) = Nat` can't be solved.
#[inline(never)]
pub(super) fn infer_number(cx: &mut Ctx, n: &num_bigint::BigUint) -> Result<(Term, Value)> {
    let ty = Value::Neutral(Head::Meta(cx.metas().new_meta(cx.span)), Default::default());
    let term = crate::numbers::check_literal(cx, n, false, &ty)?;
    Ok((term, ty))
}

/// [`infer_value`] of a character.
#[inline(never)]
pub(super) fn infer_char(cx: &mut Ctx, c: char) -> Result<(Term, Value)> {
    let char_data = builtin_data(cx, Builtin::Char)?;
    Ok((char_term(cx, c)?, Value::Data(char_data, Vec::new().into())))
}

/// [`infer_value`] of a text: `"ab"` is `MkText ['a', 'b']`, its
/// characters one compact list when the prelude's `List` and `Char` are
/// registered for it (`stitchwort_core::chars`), and otherwise cons cells.
#[inline(never)]
pub(super) fn infer_text(cx: &mut Ctx, s: &str) -> Result<(Term, Value)> {
    let (text, mk_text) = builtin_ctor(cx, Builtin::MkText)?;
    let (list, nil) = builtin_ctor(cx, Builtin::Nil)?;
    let (_, cons) = builtin_ctor(cx, Builtin::Cons)?;
    let chars = match cx.g().env.builtins().compact_literals() {
        Some(text_rep) => {
            let buffer: std::rc::Rc<[char]> = s.chars().collect();
            compact::term(text_rep, &Chars::whole(buffer))
        }
        None => {
            let mut chars = Term::Ctor(list, nil, Vec::new());
            for c in s.chars().rev() {
                chars = Term::ctor(list, cons, vec![char_term(cx, c)?, chars]);
            }
            chars
        }
    };
    Ok((
        Term::ctor(text, mk_text, vec![chars]),
        Value::Data(text, Vec::new().into()),
    ))
}

/// [`infer_value`] of `Type i`. `Type MAX_LEVEL` is the top universe:
/// nothing for it to live in (SW-902).
#[inline(never)]
pub(super) fn infer_universe(i: u32, span: Span) -> Result<(Term, Value)> {
    match Sort::Type(i).succ() {
        Some(above) => Ok((Term::Sort(Sort::Type(i)), Value::Sort(above))),
        None => Err(Diagnostic::error("E-UNIVERSE", format!("`Type {i}` has no type"))
            .with_label(
                span,
                format!("`Type {MAX_LEVEL}` is the largest universe, and no universe holds it"),
            )
            .with_note(format!(
                "`Type n` can be used as a term for `n` up to {}: every term needs a type, and `Type n : Type n` would make the logic inconsistent",
                MAX_LEVEL - 1
            ))),
    }
}

/// [`infer_value`] of a hole, a goal or a gap, where nothing says its type:
/// that's unknown too, and printed as such if nothing works it out.
#[inline(never)]
pub(super) fn infer_hole(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let ty = cx.fresh_meta();
    let ty = cx.eval(&ty)?;
    match expr {
        Expr::Hole(_) => Ok((cx.fresh_meta_of(&ty), ty)),
        // A gap's type is flagged with it: a message that shows it isn't
        // reported.
        Expr::Missing(_) => Ok((crate::goals::error_hole(cx, &ty), ty)),
        _ => Ok((crate::goals::hole(cx, &ty), ty)),
    }
}

/// [`infer_value`] of a lambda whose parameters' types aren't written.
#[inline(never)]
pub(super) fn infer_curried_lambda(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let (names, _) = curried_lambda(expr);
    let names: Vec<Name> = names.iter().map(|name| name.text.as_str().into()).collect();
    infer_lambda(cx, expr, &names)
}

/// [`infer_value`] of `(x: A) => body`, `[a: Type] => body`, `[auto h: P]
/// => body`: the parameter's type is written, so the function's type
/// follows from the body's, with the parameter's mode (§4.3 of
/// docs/proposals/lambda-syntax.md).
#[inline(never)]
pub(super) fn infer_typed_lambda(
    cx: &mut Ctx,
    name: &AstName,
    mode: Mode,
    ann: &Expr,
    body: &Expr,
    at: Span,
) -> Result<(Term, Value)> {
    let icit = mode_icit(mode);
    let metas_from = cx.metas().metas.borrow().len();
    let (dom, _) = check_type(cx, ann)?;
    annotation_metas_may_ignore(cx, metas_from);
    let dom = cx.eval(&dom)?;
    let (body, cod) = with_own_row(cx, at, |cx, row| {
        let signed = crate::signature_types::Signed::written(cx, ann)?;
        let mark = cx.mark();
        cx.bind(&name.text, dom.clone());
        cx.sign(signed);
        // A body that may perform abilities is checked against a
        // computation whose row it works out: not one that calls only the
        // like of `List.all`, with callbacks that turn out pure, whose type
        // would then say `CompIn Empty Bool` for `Bool`.
        let inferred = effects::pure_in_bare_rows(cx, body).and_then(|plain| {
            if let Some((term, ty)) = plain {
                return Ok((term, cx.quote_folded(&ty)?, false));
            }
            if effects::to_run(cx, body)? {
                let result = cx.fresh_meta();
                let cod = cx.eval(&inferred_comp(cx, row, result)?)?;
                let term = check(cx, body, &cod)?;
                Ok((term, cx.quote_folded(&cod)?, true))
            } else {
                let (term, ty) = infer(cx, body)?;
                let (term, ty) = insert(cx, term, ty)?;
                Ok((term, cx.quote_folded(&ty)?, false))
            }
        });
        cx.reset(mark);
        let (body, cod, performs) = inferred?;
        if performs {
            settle_inferred_row(cx, row)?;
        }
        Ok((body, cod))
    })?;
    let x: Name = name.text.as_str().into();
    let lam = Term::Lam(x.clone(), icit, Rc::new(body), ProofMark::Unknown);
    let cod = Closure {
        env: cx.env.as_slice().into(),
        body: Rc::new(cod),
    };
    let pi = Value::Pi(x, icit, Rc::new(dom).into(), cod, ProofMark::Unknown);
    // Annotated for the kernel, which doesn't infer a lambda's type.
    // For an implicit or auto lambda, this shape (an annotation
    // straight around the lambda) is what tells [`insert`] not to
    // apply it to unknowns.
    let ann = Term::Ann(Rc::new(lam), Rc::new(cx.quote_folded(&pi)?));
    Ok((ann, pi))
}

/// [`infer_value`] of a function type with named parameters.
#[inline(never)]
pub(super) fn infer_pi(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let Expr::Pi {
        name,
        implicit,
        auto,
        dom,
        cod,
        span,
    } = expr
    else {
        unreachable!("called on a function type")
    };
    let names = std::slice::from_ref(name);
    let icit = match (implicit, auto) {
        (_, true) => Icit::Auto,
        (true, false) => Icit::Implicit,
        (false, false) => Icit::Explicit,
    };
    let dom_end = dom.span().end;
    let (dom, s1) = domain(cx, dom)?;
    if let Ok(written) = cx.eval(&dom) {
        crate::membership::note_foldable(cx, name, &written, cod);
    }
    let mark = cx.mark();
    for (k, name) in names.iter().enumerate() {
        let shifted = Rc::new(dom.shift(&cx.g(), k, 0)?);
        let ty = cx.eval(&shifted)?;
        cx.bind(&name.text, ty);
        // The type as written, so dot notation on this variable
        // starts from an alias (`bank: Bank`), as for a parameter.
        cx.set_written(crate::dot::Written::Here(shifted));
    }
    crate::membership::note_bounded(cx, name, cod);
    let result = codomain(cx, cod, s1);
    // `(x: Nat) -> x + 1` is a function type whose codomain isn't one;
    // written with `=>` it would be the lambda `(x: Nat) => x + 1`. Only
    // say so when the codomain is a value: a comparison mistake such as
    // `(a ≠ b) = !d` isn't a lambda written with the wrong arrow. The
    // error may pass out through several binders, so add the note once.
    const LAMBDA_ARROW: &str = "if this was meant as a lambda, its parameter and body are \
                                 separated by `=>`, not `->`: `(x: Nat) => body`";
    let lambda_note = matches!(
        &result,
        Err(error)
            if error.code == "E-NOT-A-TYPE"
                && !names.is_empty()
                && !error.notes.iter().any(|note| note == LAMBDA_ARROW)
                && codomain_is_value(cx, cod)
    );
    cx.reset(mark);
    let (mut term, s2) = match result {
        Ok(checked) => checked,
        Err(error) if lambda_note => return Err(error.with_note(LAMBDA_ARROW)),
        Err(error) => return Err(error),
    };
    let ty = match s2 {
        Universe::Is(s2) => {
            crate::arrow_forall::note(cx, names, *implicit || *auto, dom_end, cod, s1, s2, *span);
            Value::Sort(Sort::pi(s1, s2))
        }
        Universe::Unknown(ty) => universe_outside(cx, &dom, &ty)?,
    };
    for (k, name) in names.iter().enumerate().rev() {
        term = Term::Pi(
            name.text.as_str().into(),
            icit,
            Rc::new(dom.shift(&cx.g(), k, 0)?),
            Rc::new(term),
            ProofMark::Unknown,
        );
    }
    Ok((term, ty))
}

/// Whether `expr`, a function type's codomain that isn't a type, is a value
/// of data: what a lambda body would be. A `Bool` isn't, nor is a
/// proposition or a comparison mistake such as `(a ≠ b) = !d`.
pub(super) fn codomain_is_value(cx: &mut Ctx, expr: &Expr) -> bool {
    let mut written = expr;
    while let Expr::Bracketed(inner, _) = written {
        written = inner;
    }
    // A function type's type is a sort, never data. And its error came from
    // its own codomain, where this was already asked: inferring it again
    // would check it again, and ask again inside, at every binder of
    // `∀ (a: A) (b: B) …: body`, so twice as long for each binder (SW-4931).
    if matches!(written, Expr::Pi { .. } | Expr::Arrow(..)) {
        return false;
    }
    crate::undo::only_to_say(cx, |cx| match infer(cx, expr) {
        Ok((_, ty)) => matches!(
            force(&cx.g(), ty),
            Ok(Value::Data(d, _)) if !cx.g().env.registry().is_data(Builtin::Bool, d)
        ),
        Err(_) => false,
    })
}

/// [`infer_value`] of `A -> B`.
#[inline(never)]
pub(super) fn infer_arrow(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    let (a, s1) = domain(cx, a)?;
    let mark = cx.mark();
    let a_value = cx.eval(&a)?;
    cx.bind_hidden("_".into(), a_value);
    let result = codomain(cx, b, s1);
    cx.reset(mark);
    let (b, s2) = result?;
    let ty = match s2 {
        Universe::Is(s2) => Value::Sort(Sort::pi(s1, s2)),
        Universe::Unknown(ty) => universe_outside(cx, &a, &ty)?,
    };
    Ok((
        Term::Pi(
            "_".into(),
            Icit::Explicit,
            Rc::new(a),
            Rc::new(b),
            ProofMark::Unknown,
        ),
        ty,
    ))
}

/// The universe of a type.
enum Universe {
    Is(Sort),
    /// This unknown: the type is a dot call whose receiver's type comes later.
    Unknown(Box<Value>),
}

/// The domain of a function type: a type of data, or a proposition.
#[inline(never)]
fn domain(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Sort)> {
    let (term, sort) = check_type(cx, expr)?;
    crate::queue::stands(cx, &term, TestPlace::Domain);
    Ok((term, sort))
}

/// The codomain of a function type over a domain in `domain`. Where what it is
/// waits for a type, `s.taken` in `List.All (s => s.held → s.taken) seats`, its
/// universe stays unknown: the function type's own is the same, and what is
/// expected of that says it (SW-9437).
fn codomain(cx: &mut Ctx, expr: &Expr, domain: Sort) -> Result<(Term, Universe)> {
    if matches!(domain, Sort::Type(1..)) || crate::logic::classify(cx, expr).is_some() {
        return check_type(cx, expr).map(|(term, sort)| (term, Universe::Is(sort)));
    }
    other_type(cx, expr, None)
}

/// The unknown `universe`, that of a codomain under a variable in `domain`, as
/// an unknown outside that variable.
#[cold]
#[inline(never)]
fn universe_outside(cx: &mut Ctx, domain: &Term, universe: &Value) -> Result<Value> {
    let outside = cx.fresh_meta();
    let outside = cx.eval(&outside)?;
    let domain = cx.eval(domain)?;
    let mark = cx.mark();
    cx.bind_hidden("_".into(), domain);
    let same = cx.unify(universe, &outside);
    let error = matches!(same, Ok(false)).then(|| cx.mismatch(&outside, universe));
    cx.reset(mark);
    match error {
        Some(error) => Err(error),
        None => same.map(|_| outside),
    }
}

/// [`infer_value`] of an `if`. A fresh unknown for the type is right for
/// data. For proofs the branches solve it with a proposition, where a
/// `Type` is expected (an `E-UNIVERSE` raised later, by whoever uses the
/// type), so that outcome is undone and retried with the branches' own
/// proposition. Data takes the first path only.
#[inline(never)]
pub(super) fn infer_if(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let Expr::If {
        binder,
        cond,
        then,
        otherwise,
        ..
    } = expr
    else {
        unreachable!("called on an `if`")
    };
    let snapshot = crate::undo::Snapshot::take(cx);
    let ty = cx.fresh_meta();
    let ty = cx.eval(&ty)?;
    let whole = crate::row_joins::Whole::If;
    let _made_up = made_up::begin(cx, &ty);
    effects::note_unjudged_type(cx, expr, &ty)?;
    let (term, ty) = crate::row_joins::check_joining(cx, expr.span(), whole, ty, |cx, ty| {
        check_if(cx, binder.as_ref(), cond, then, otherwise, ty, ty)
    })?;
    if crate::omega::is_prop(cx, &ty)? != Some(true) {
        return Ok((term, ty));
    }
    snapshot.restore(cx);
    match proof_branch_type(cx, then, otherwise)? {
        Some(ty) => {
            let _made_up = made_up::begin(cx, &ty);
            let term = check_if(cx, binder.as_ref(), cond, then, otherwise, &ty, &ty)?;
            Ok((term, ty))
        }
        // Not inferable on its own: left as it was.
        None => {
            let ty = cx.fresh_meta();
            let ty = cx.eval(&ty)?;
            let term = check_if(cx, binder.as_ref(), cond, then, otherwise, &ty, &ty)?;
            Ok((term, ty))
        }
    }
}

/// [`infer_value`] of `(e : T)`.
#[inline(never)]
pub(super) fn infer_annotated(cx: &mut Ctx, e: &Expr, written: &Expr) -> Result<(Term, Value)> {
    let ((ty, ty_value), checked) =
        crate::effects::with_own_calls(cx, written, |cx, (ty, ty_value)| {
            let expected = crate::reading::here_as_written(cx, ty, ty_value)?;
            check(cx, e, &expected)
                .map_err(|error| annotated_body(cx, e, written, &expected, error))
        })?;
    Ok((Term::Ann(Rc::new(checked?), Rc::new(ty)), ty_value))
}

/// `error`, with a note if it is that `e`, a lambda annotated with `ty`, isn't
/// of that type: a lambda takes everything to its right but the annotation, so
/// `(n => { x = n }: P)` says the type of the function, not of what it gives.
#[cold]
#[inline(never)]
fn annotated_body(
    cx: &Ctx,
    e: &Expr,
    ty: &Expr,
    expected: &Value,
    error: Diagnostic,
) -> Diagnostic {
    let Expr::Lam(names, ..) = e else {
        return error;
    };
    let other = matches!(
        force(&cx.g(), expected.clone()),
        Ok(Value::Data(..) | Value::Sort(_))
    );
    if !other || e.section_name().is_some() || error.primary_span() != Some(e.span()) {
        return error;
    }
    let ty = crate::queue::syntax(ty);
    let written: Vec<&str> = names.iter().map(|n| n.text.as_str()).collect();
    let params = match written.iter().any(|n| n.starts_with('%')) {
        true => "…".to_string(),
        false => written.join(" "),
    };
    error.with_note(format!(
        "`: {ty}` is the type of the whole function; for the type of what it gives, put that in \
         brackets of its own: `{params} => (…: {ty})`"
    ))
}

/// [`infer_value`] of `C { … }`.
#[inline(never)]
pub(super) fn infer_ctor_fields(
    cx: &mut Ctx,
    ctor: &AstName,
    fields: &[(AstName, Expr)],
    span: Span,
) -> Result<(Term, Value)> {
    match records::ctor_fields(cx, ctor, fields, span, None)? {
        records::Construction::Positional(positional) => infer_inner(cx, &positional),
        records::Construction::Argument(positional, hint) => {
            infer_inner(cx, &positional).map_err(|e| match &hint {
                Some(hint) => hint.apply(e),
                None => e,
            })
        }
        records::Construction::Defaults(d, c) => {
            crate::defaults::ctor_with_defaults(cx, d, c, fields, None)
        }
    }
}

/// [`infer_value`] of a list literal.
#[inline(never)]
pub(super) fn infer_list(cx: &mut Ctx, expr: &Expr, items: &[Expr]) -> Result<(Term, Value)> {
    warn_range_in_brackets(cx, items);
    let list = builtin_data(cx, Builtin::List)?;
    let ty = Value::Data(list, fresh_params(cx, list)?.into());
    let term = check(cx, expr, &ty)?;
    Ok((annotate(cx, term, &ty)?, ty))
}

/// Infers a function on its own, ready to be applied (a name, without
/// inserting its implicit arguments, or filling its parameters' defaults:
/// the caller applies it to the call's arguments).
pub(crate) fn infer_head(cx: &mut Ctx, head: &Expr) -> Result<(Term, Value)> {
    infer_app_with(cx, head, &[], false)
}

/// What the unknown for the type of a lambda's parameter `param` stands for.
/// A pattern's or a section's parameter has a name nobody wrote.
fn untyped_origin(param: &Name) -> String {
    match param.starts_with('%') {
        true => "the type of a function's parameter, not worked out".to_string(),
        false => format!("the type of the parameter `{param}`, not worked out"),
    }
}

/// Infers an application `head args`.
pub(crate) fn infer_app(cx: &mut Ctx, head: &Expr, args: &[Arg]) -> Result<(Term, Value)> {
    infer_app_with(cx, head, args, true)
}

/// `head` applied to `args`, where `head` is a definition or a local
/// definition: with `fill`, a defaulted parameter `args` don't name gets its
/// default (docs/proposals/signature-defaults.md §6.1). Its name is written
/// at `at`.
pub(crate) fn apply_named_head(
    cx: &mut Ctx,
    head: (Term, Value),
    args: &[Arg],
    fill: bool,
    at: Span,
) -> Result<(Term, Value)> {
    match crate::defaults::of_head(cx, &head.0) {
        Some(defaults) if fill => {
            crate::defaults::note_left_out(cx, at, &head, args);
            crate::defaults::apply(cx, head, defaults, args)
        }
        _ => apply_args_named(cx, head, args),
    }
}

/// A nested application recurses through here at every level, on the way
/// to [`apply_named_head`] or [`apply_args`]: the rarer heads and names are
/// out of line, so that this frame stays small (SW-3180).
pub(super) fn infer_app_with(
    cx: &mut Ctx,
    head: &Expr,
    args: &[Arg],
    fill: bool,
) -> Result<(Term, Value)> {
    match head {
        Expr::Field(recv, field, id) => crate::dot::infer_call(cx, recv, field, id, args),
        Expr::Var(name) => infer_name_app(cx, name, args, fill),
        _ => infer_unnamed_head_app(cx, head, args),
    }
}

/// [`infer_app_with`] of a name.
#[inline(never)]
fn infer_name_app(cx: &mut Ctx, name: &AstName, args: &[Arg], fill: bool) -> Result<(Term, Value)> {
    if let Some(head) = cx.local(&name.text)? {
        cx.note_local_use(name, &head.1);
        return apply_named_head(cx, head, args, fill, name.span);
    }
    if let Some(level) = cx.lookup(&name.text) {
        crate::both_branches::known_name(cx, name, level)?;
        let head = (Term::Var(cx.level() - 1 - level), cx.types[level].clone());
        cx.e.note_local(cx, name, &head.1);
        cx.note_text_fixed_use(level, name.span);
        return apply_args_named(cx, head, args);
    }
    if let Some(done) = infer_unusual_name_app(cx, name, args, fill) {
        return done;
    }
    cx.e.note_name(name);
    match cx.e.named(&name.text) {
        None => {
            let call = crate::scope::CallSite {
                argc: call_argument_count(args),
                proof: cx.body_wants_proof(),
                value: false,
            };
            let e = cx.e.not_found_with(name, &cx.scope_names(), call);
            Err(crate::dot::no_such_method(cx, name, e))
        }
        Some((Global::Def(id), _)) => {
            let head = (Term::Def(*id), crate::kernel::def_ty(&cx.g(), *id)?);
            apply_named_head(cx, head, args, fill, name.span).map_err(|e| {
                match cx.e.hidden_by(&name.text) {
                    Some(note) if e.code == "E-TYPE-MISMATCH" && !e.notes.contains(&note) => {
                        e.with_note(note)
                    }
                    _ => e,
                }
            })
        }
        // The parameters, then the indices: one telescope; `auto` parameters
        // are found (docs/proposals/interfaces.md §7.5).
        Some((Global::Data(d), _)) if cx.g().data(*d).new_type() => {
            new_type_app(cx, name, *d, args)
        }
        Some((Global::Data(d), _)) => crate::data_auto::data_app(cx, *d, args),
        Some((global, _)) => infer_other_global_app(cx, name, global, args),
    }
}

/// `name args`, where `name` finds the `new` type `d` and not its constructor
/// of the same name ([`Elaborator::new_type_alone`]): the type, or if that is
/// refused, what the constructor builds. The error is the type's.
#[inline(never)]
fn new_type_app(cx: &mut Ctx, name: &AstName, d: DataId, args: &[Arg]) -> Result<(Term, Value)> {
    let before = crate::undo::Snapshot::take(cx);
    match crate::data_auto::data_app(cx, d, args) {
        Err(e) if !crate::undo::fatal(&e) && cx.e.new_type_alone(&name.text) == Some(d) => {
            if cx.e.abstract_outside(d).is_some() {
                let builds = crate::abstract_types::Use::Build;
                let sure = !args.is_empty() && cx.g().data(d).params().is_empty();
                return Err(match sure {
                    true => cx.e.abstract_error(d, name.span, builds),
                    false => e,
                });
            }
            before.restore(cx);
            let ctor = Global::Ctor(d, 0);
            crate::undo::attempt(cx, |cx| infer_other_global_app(cx, name, &ctor, args))?.ok_or(e)
        }
        as_type => as_type,
    }
}

/// [`infer_app_with`] of a head that isn't a name. Lambdas called in place
/// nest here, so any other head is out of line (SW-9233).
pub(super) fn infer_unnamed_head_app(
    cx: &mut Ctx,
    head: &Expr,
    args: &[Arg],
) -> Result<(Term, Value)> {
    if let Some((done, _)) = in_place_lambda(cx, head, args)? {
        return Ok(done);
    }
    apply_unnamed_head(cx, head, args)
}

/// [`infer_unnamed_head_app`] once `head` isn't a lambda whose arguments are
/// elaborated first.
#[inline(never)]
fn apply_unnamed_head(cx: &mut Ctx, head: &Expr, args: &[Arg]) -> Result<(Term, Value)> {
    // `?hole` reads as the hole `?` applied to `hole`, so the error is
    // about an unknown name at `hole`; note that a proof's hole has no
    // name of its own (SW-4274).
    let goal = match head {
        Expr::Goal(span) => Some(*span),
        _ => None,
    };
    // A record is never a function, and braces holding only names, applied
    // to something, are most likely an ability row and its result type,
    // `{e} a`. Refused here: the literal alone would wait for its type, and
    // report it from there.
    if let Expr::Record {
        base: None,
        fields,
        span,
    } = head
        && !args.is_empty()
        && fields
            .iter()
            .all(|(name, value)| matches!(value, Expr::Var(v) if v.text == name.text))
    {
        return Err(row_as_record(*span));
    }
    let head = match head {
        // A numeral given arguments is never a function, whatever its
        // type turns out to be: decided by its syntax, as a `Nat`, not
        // by the literal waiting for its type while the arguments ask
        // for a function (stage 7, D2126).
        Expr::Num(n, _) => (
            Term::Nat(Rc::new(n.clone())),
            Value::Data(nat(cx)?, Vec::new().into()),
        ),
        // So is a decimal, at its default type.
        Expr::Float(text, _) => {
            let ty = crate::numbers::decimal_default(cx)?;
            (crate::numbers::check_decimal(cx, text, false, &ty)?, ty)
        }
        _ => infer(cx, head)?,
    };
    match apply_args(cx, head, args) {
        Err(e)
            if e.kind == Kind::UnknownName
                && goal.is_some_and(|span| {
                    args.iter().any(|arg| {
                        matches!(arg, Arg::Explicit(Expr::Var(name)) if name.span.start == span.end)
                    })
                }) =>
        {
            Err(e.with_note(
                "holes aren't named in a proof: write `?` alone; a named hole such as `?x` is \
                 only for a search pattern in `stitchwort search`",
            ))
        }
        result => result,
    }
}

#[cold]
#[inline(never)]
fn row_as_record(span: Span) -> Diagnostic {
    Diagnostic::error("E-NOT-A-RECORD", stitchwort_syntax::ROW_AS_RECORD)
        .with_label(span, "read as a record, which can't be applied")
        .with_note(stitchwort_syntax::ROW_AS_RECORD_NOTE)
}

/// `head args`, where `head` is a lambda without parameter types called in
/// place, as `(∘)` is in `(∘) double succ 3`: the arguments for its first
/// parameters are elaborated first, and the lambda with those parameters'
/// types known. Elaborated alone, the lambda would have to type `g (f x)`
/// with `g`'s type unknown: a function type whose result depends on
/// `f x`, which can't be solved as the lambda's result (SW-5451). Only
/// for the leading arguments that are names, fields or calls, whose types
/// don't wait for the type expected of them as a literal's do, and that
/// perform nothing. `None` where there are none, or that fails: the
/// lambda is then elaborated alone, as any other head. If the declaration
/// fails, it is checked once more with the arguments of any other form taken
/// first too ([`crate::last_check`]), and a method section's: alone,
/// `.with (n => small n)` can't say what its callback may perform (SW-9143).
/// With how many of `args` were taken: all of them.
#[inline(never)]
pub(super) fn in_place_lambda(
    cx: &mut Ctx,
    head: &Expr,
    args: &[Arg],
) -> Result<Option<((Term, Value), usize)>> {
    let last = cx.e.decl.last_check.arguments_first();
    match untyped_lambda(head).filter(|lambda| last || lambda.section_name().is_none()) {
        Some(lambda) => lambda_given_arguments(cx, lambda, args, false),
        None => Ok(None),
    }
}

/// `head args`, where `head` is a lambda without parameter types called in
/// place whose body performs, its arguments run already: `(b => b.opened)
/// box`, or `(.opened) box`, with `Box.opened: Box → {Fail} Nat`. Only in the last check
/// ([`crate::last_check`]) are the arguments taken first: what is accepted
/// without keeps its term. `None` before, and for any other head. With how many
/// of `args` were taken: not those after the body where it performs before it
/// gives the function they go to, as in `(.checked) box 3` with `Box.checked:
/// Box → {Fail} (Nat → Nat)`.
#[inline(never)]
pub(crate) fn performing_lambda(
    cx: &mut Ctx,
    head: &Expr,
    args: &[Arg],
) -> Result<Option<((Term, Value), usize)>> {
    let Some(lambda) = untyped_lambda(head).filter(|_| !args.is_empty()) else {
        return Ok(None);
    };
    if !cx.e.decl.last_check.arguments_first() {
        cx.e.decl.last_check.note_lambda(lambda.span());
        return Ok(None);
    }
    lambda_given_arguments(cx, lambda, args, true)
}

/// The lambda without parameter types that `head` is, bracketed or not: a
/// method section too.
fn untyped_lambda(head: &Expr) -> Option<&Expr> {
    let mut lambda = head;
    while let Expr::Bracketed(inner, _) = lambda {
        lambda = inner;
    }
    matches!(lambda, Expr::Lam(..)).then_some(lambda)
}

/// [`in_place_lambda`] of `lambda`. If it fails that is the error, and not
/// `None`, where an argument is only taken in the last check, or `once`.
///
/// Lambdas called in place in one another's bodies stand on this frame, so
/// all but the check of the lambda is out of line (SW-9233).
fn lambda_given_arguments(
    cx: &mut Ctx,
    lambda: &Expr,
    args: &[Arg],
    once: bool,
) -> Result<Option<((Term, Value), usize)>> {
    let Some(leading) = leading_arguments(cx, lambda, args, once)? else {
        return Ok(None);
    };
    if leading.others {
        // Alone it was refused in the check before.
        return given_leading(cx, lambda, args, &leading, once).map(Some);
    }
    let mut failed = None;
    let done = crate::undo::attempt_nested(cx, |cx| {
        given_leading(cx, lambda, args, &leading, once)
            .inspect_err(|error| failed = Some(error.clone()))
    });
    if let Some(error) = failed {
        let last = leading.values.last().expect("one at least");
        (cx.e.decl.last_check).note_given(lambda.span().to(last.span()), &error);
    }
    done
}

/// The arguments that [`lambda_given_arguments`] elaborates before the lambda.
struct Leading<'a> {
    /// One at least.
    values: Vec<&'a Expr>,
    /// Whether one is among them that is only taken in the last check.
    others: bool,
}

#[inline(never)]
fn leading_arguments<'a>(
    cx: &mut Ctx,
    lambda: &Expr,
    args: &[Arg<'a>],
    once: bool,
) -> Result<Option<Leading<'a>>> {
    let (names, _) = curried_lambda(lambda);
    let mut values = Vec::new();
    let mut others = once;
    for arg in args.iter().take(names.len()) {
        match arg {
            Arg::Explicit(e @ (Expr::Var(_) | Expr::Field(..) | Expr::App(..)))
                if !effects::may_perform(cx, e)? || effects::unsure(cx, e)? =>
            {
                values.push(*e);
            }
            Arg::Explicit(e)
                if !matches!(e, Expr::Hole(_) | Expr::Goal(_)) && !effects::may_perform(cx, e)? =>
            {
                if !cx.e.decl.last_check.arguments_first() {
                    cx.e.decl.last_check.note_lambda(lambda.span());
                    break;
                }
                others = true;
                values.push(*e);
            }
            _ => break,
        }
    }
    Ok((!values.is_empty()).then_some(Leading { values, others }))
}

/// `lambda` applied to `args`, those of `leading` elaborated before it, and
/// how many of `args` were taken.
fn given_leading(
    cx: &mut Ctx,
    lambda: &Expr,
    args: &[Arg],
    leading: &Leading,
    once: bool,
) -> Result<((Term, Value), usize)> {
    let (terms, types) = infer_leading(cx, &leading.values)?;
    let names = curried_names(lambda);
    let lambda = infer_lambda_given(cx, lambda, &names, &types)?;
    apply_to_leading(cx, lambda, terms, args, once)
}

/// `values`, inferred: the terms, and their types.
#[inline(never)]
fn infer_leading(cx: &mut Ctx, values: &[&Expr]) -> Result<(Vec<Term>, Vec<Value>)> {
    let mut terms = Vec::new();
    let mut types = Vec::new();
    for value in values {
        let (term, ty) = infer(cx, value)?;
        let (term, ty) = insert(cx, term, ty)?;
        terms.push(term);
        types.push(ty);
    }
    Ok((terms, types))
}

/// The names of [`curried_lambda`]'s parameters.
#[inline(never)]
fn curried_names(lambda: &Expr) -> Vec<Name> {
    let (names, _) = curried_lambda(lambda);
    names.iter().map(|name| name.text.as_str().into()).collect()
}

/// `term`, a lambda of type `ty`, applied to `leading`, the first of `args`
/// elaborated, and to the rest, but not where `once` and its body performs
/// before those.
#[inline(never)]
fn apply_to_leading(
    cx: &mut Ctx,
    (mut term, mut ty): (Term, Value),
    leading: Vec<Term>,
    args: &[Arg],
    once: bool,
) -> Result<((Term, Value), usize)> {
    let g = cx.g();
    let taken = leading.len();
    for arg in leading {
        let Value::Pi(_, _, _, cod, _) = force(&g, ty)? else {
            unreachable!("the lambda's type has a parameter for each argument")
        };
        ty = cod.apply(&g, cx.eval(&arg)?)?;
        term = Term::App(Rc::new(term), Rc::new(arg), Icit::Explicit);
    }
    match &args[taken..] {
        [] => Ok(((term, ty), args.len())),
        _ if once && effects::is_comp_type(cx, &ty)? => Ok(((term, ty), taken)),
        rest => Ok((apply_args(cx, (term, ty), rest)?, args.len())),
    }
}

/// [`infer_app_with`] of a name that isn't a variable, before it's looked
/// up as a global: the answer, if the name is a member probe, an equation
/// that can't be used, a variable's fields, or a built-in form; otherwise
/// `None`.
#[inline(never)]
pub(super) fn infer_unusual_name_app(
    cx: &mut Ctx,
    name: &AstName,
    args: &[Arg],
    fill: bool,
) -> Option<Result<(Term, Value)>> {
    if let Some((written, last)) = name.text.rsplit_once('.')
        && last == crate::dot::DUMMY
    {
        let recv = Expr::Var(AstName {
            text: written.into(),
            span: name.span,
        });
        crate::dot::probe_members(cx, &recv, name);
    }
    if let Some(d) = crate::opaque::no_unfold_equation(cx.e, name) {
        return Some(Err(d));
    }
    if let Some(d) = crate::equations::no_equation(cx.e, name) {
        return Some(Err(d));
    }
    if let Some(d) = crate::time::no_time(cx.e, name) {
        return Some(Err(d));
    }
    if let Some(cost) = crate::method_cost::infer(cx, name) {
        return Some(cost.and_then(|head| apply_args(cx, head, args)));
    }
    if let Some(d) = crate::equation_notes::unknown_equation(cx, name) {
        return Some(Err(d));
    }
    if let Some(fields) = as_fields(cx, name) {
        return Some(infer_app_with(cx, &fields, args, fill));
    }
    // The built-ins have no declaration but `Builtins.sw`'s, which
    // navigation is pointed to (SW-1146).
    if matches!(name.text.as_str(), "byComputing" | "J")
        || crate::quot::head_form(cx, &name.text).is_some()
    {
        cx.e.note_builtin(name);
    }
    if let Some(form) = crate::quot::head_form(cx, &name.text) {
        return Some(crate::quot::elaborate(cx, form, args, None));
    }
    match name.text.as_str() {
        "byComputing" => Some(Err(cx
            .error(
                "E-CANNOT-INFER",
                "can't work out what `byComputing` proves here",
                "add a type annotation: `(byComputing: a = b)`",
            )
            .with_kind(Kind::CannotInfer))),
        "J" => {
            let [
                Arg::Explicit(motive),
                Arg::Explicit(base),
                Arg::Explicit(proof),
            ] = args[..]
            else {
                let given = args.len();
                let d = cx.error(
                    "E-ARITY",
                    format!(
                        "`J` takes 3 arguments: a motive, a base case and a proof, but \
                         this call has {given}"
                    ),
                    "here",
                );
                return Some(Err(if given > 3 {
                    d.with_note(
                        "`(J m b p) q` reads as `J m b p q`: brackets don't stop the extra \
                         argument joining the call. Bind the result first: `let r := J m b \
                         p` on its own line, then `r q`, as std's `Bag.sameCounts` does",
                    )
                } else {
                    d
                }));
            };
            Some(infer_j(cx, motive, base, proof))
        }
        _ => None,
    }
}

/// [`infer_app_with`] of a global that isn't a definition or a data type.
#[inline(never)]
pub(super) fn infer_other_global_app(
    cx: &mut Ctx,
    name: &AstName,
    global: &Global,
    args: &[Arg],
) -> Result<(Term, Value)> {
    match global {
        Global::Def(_) | Global::Data(_) => unreachable!("applied by `infer_app_with`"),
        Global::Unchecked(item) => Err(cx.e.unchecked(name, *item)),
        Global::Failed => Err(cx.e.failed_global(name)),
        Global::Pending(file, _) => Err(cx.e.unloaded(name, *file)),
        Global::Ability(_) => Err(cx
            .error(
                "E-ABILITY",
                format!("`{}` is an ability, not a type or a value", name.text),
                "abilities go in a function type's row: `-> {State s} …`",
            )
            .with_note(format!(
                "an ability isn't a type, so it can't be a type's argument, and neither can a \
                 row of them: abilities go on a function's arrow, `A → {{{0}}} B`, so write the \
                 function that performs `{0}` and give it that type",
                name.text
            ))
            .with_kind(Kind::Ability)),
        Global::Op(a, i) if args.is_empty() => {
            let (term, ty) = effects::op_value(cx, *a, *i)?;
            let ty_term = cx.quote_folded(&ty)?;
            Ok((Term::Ann(Rc::new(term), Rc::new(ty_term)), ty))
        }
        Global::Op(a, _) => {
            let ability = cx.e.tables.abilities[*a].name.clone();
            Err(cx
                .error(
                    "E-ABILITY",
                    format!(
                        "`{}` is an operation of `{ability}`, which isn't allowed here",
                        name.text
                    ),
                    "this function's type has no abilities",
                )
                .with_kind(Kind::Ability)
                .with_note(format!(
                    "add `{ability}` to the function's type: `-> {{{ability} …}} …`"
                )))
        }
        Global::Ctor(d, c) => {
            let explicit = ctor_args(args);
            let missing = ctor_missing(cx, *d, *c, &explicit)?;
            if !missing.is_empty() {
                // A partially applied constructor is a function; unification
                // works out its type. Its parameters keep the fields' names,
                // so they can be given by name (§4.3).
                let expected = fresh_function_type(cx, &missing)?;
                let expected = cx.eval(&expected)?;
                let (term, ty) = ctor_app(cx, *d, *c, &explicit, Some(&expected))?;
                let ann = Term::Ann(Rc::new(term), Rc::new(cx.quote_folded(&ty)?));
                return Ok((ann, ty));
            }
            let (term, ty) = ctor_app(cx, *d, *c, &explicit, None)?;
            Ok((annotate(cx, term, &ty)?, ty))
        }
    }
}

/// `(x1: ?a1) -> … -> (xn: ?an) -> ?b`, with each type a fresh
/// metavariable, for parameters named `names`.
pub(super) fn fresh_function_type(cx: &mut Ctx, names: &[Name]) -> Result<Term> {
    fresh_function_type_in(cx, names, LastParameter::Unknown, None)
}

/// What is known of the last parameter of a lambda whose type is inferred.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LastParameter {
    /// It has a name or a pattern, which its type is worked out from.
    Unknown,
    /// It is written `()`: `() => e`, `x () => e`, `x => () => e`. So its type
    /// is `()`, and that of `e` is the plain lambda's body's, not one that may
    /// depend on the parameter, for which the `match` on it would be kept
    /// (`matching::unit_parameter`): the same thunk where a type is expected
    /// is the plain lambda (SW-8993, SW-9005).
    Unit,
}

/// Whether the last parameter of `lambda` and the lambdas that are directly
/// its body ([`curried_lambda`]) is a `()`, and the only one that is a pattern.
fn ends_in_thunk(lambda: &Expr) -> bool {
    let (names, body) = curried_lambda(lambda);
    names
        .last()
        .is_some_and(|last| crate::reify::thunk_body(last, body).is_some())
}

/// Whether `body`, the body of a lambda with parameters `names`, is to be
/// run ([`effects::to_run`]), with the parameters in scope: the first have
/// the types `given`, the rest types nothing says yet.
fn lambda_body_runs(cx: &mut Ctx, names: &[Name], given: &[Value], body: &Expr) -> Result<bool> {
    let snapshot = crate::undo::Snapshot::take(cx);
    let runs = (|| {
        for (i, name) in names.iter().enumerate() {
            let ty = match given.get(i) {
                Some(ty) => ty.clone(),
                None => {
                    let ty = cx.fresh_meta();
                    cx.eval(&ty)?
                }
            };
            cx.bind(name, ty);
        }
        effects::to_run(cx, body)
    })();
    match runs {
        Ok(runs) => {
            snapshot.restore(cx);
            Ok(runs)
        }
        // The lambda isn't checked then.
        Err(e) => {
            snapshot.restore_saying_all(cx, |_| true).again(cx);
            Err(e)
        }
    }
}

/// [`fresh_function_type`], whose result is a computation in `row`, if
/// given ([`inferred_comp`]), with what is known of the last parameter.
pub(super) fn fresh_function_type_in(
    cx: &mut Ctx,
    names: &[Name],
    last: LastParameter,
    row: Option<&InferredRow>,
) -> Result<Term> {
    let Some((name, rest)) = names.split_first() else {
        let result = cx.fresh_meta();
        return match row {
            Some(row) => inferred_comp(cx, row, result),
            None => Ok(result),
        };
    };
    if rest.is_empty() && last == LastParameter::Unit {
        let result = fresh_function_type_in(cx, rest, last, row)?;
        return Ok(Term::Pi(
            name.clone(),
            Icit::Explicit,
            Rc::new(Term::Data(builtin_data(cx, Builtin::UnitType)?, Vec::new())),
            Rc::new(result.shift(&cx.g(), 1, 0)?),
            ProofMark::Unknown,
        ));
    }
    let dom = cx.fresh_meta();
    note_param_origin(cx, &dom, name, untyped_origin(name));
    let mark = cx.mark();
    let dom_value = cx.eval(&dom)?;
    // Noted now, not only once the lambda is checked: a case split in its
    // body unpins it from the matched variable ([`unpin_parameter_types`]).
    if let Value::Neutral(Head::Meta(m), _) = force(&cx.g(), dom_value.clone())? {
        cx.e.attempt
            .parameter_metas
            .borrow_mut()
            .insert(m, crate::state::UntypedParameter::named(name));
    }
    cx.bind_hidden(name.clone(), dom_value);
    let cod = fresh_function_type_in(cx, rest, last, row);
    cx.reset(mark);
    Ok(Term::Pi(
        name.clone(),
        Icit::Explicit,
        Rc::new(dom),
        Rc::new(cod?),
        ProofMark::Unknown,
    ))
}

/// The row of a lambda's result, for its body to work out
/// ([`inferred_row`]). Each unknown is kept as a term, which only means
/// something outside the lambda's parameters, and as a value, for use under
/// them.
pub(super) struct InferredRow {
    row: (Term, Value),
    /// Whether the result may be partial, also unknown: only in a definition
    /// whose own rows may be (it binds a divergence index).
    divergence: Option<(Term, Value)>,
}

/// A row unknown for the result of a lambda whose body may perform
/// abilities, made outside its parameters, as a row doesn't depend on
/// their values.
///
/// Where a row variable `e` in scope may stand for a partial row, a body
/// that runs a computation in `e` may be partial just when `e` is, so
/// whether the lambda is gets an unknown too, as a written `{e}` gets the
/// signature's index (docs/proposals/partial-stage-3.md §2.2). Elsewhere
/// the row is total, until a body that runs something partial is checked
/// again ([`with_own_row`]).
pub(super) fn inferred_row(cx: &Ctx) -> Result<InferredRow> {
    inferred_row_with(cx, &effects::RowNeeds::default())
}

/// [`inferred_row`]'s unknowns, before what the row is known to need.
fn unknown_row(cx: &Ctx) -> Result<InferredRow> {
    let evaluated = |unknown: Term| -> Result<(Term, Value)> {
        let value = cx.eval(&unknown)?;
        Ok((unknown, value))
    };
    let row = evaluated(crate::rows::fresh_row(cx))?;
    let divergence = effects::divergence_in_scope(cx)?
        .map(|ty| evaluated(cx.fresh_meta_of(&ty)))
        .transpose()?;
    Ok(InferredRow { row, divergence })
}

/// [`inferred_row`], holding what `needs` says from the start.
fn inferred_row_with(cx: &Ctx, needs: &effects::RowNeeds) -> Result<InferredRow> {
    let mut inferred = unknown_row(cx)?;
    if let Some(row) = needs.row(cx, inferred.row.1.clone())? {
        inferred.row = (cx.quote_folded(&row)?, row);
    }
    if needs.partial() {
        let may = effects::div_ctor(cx, Builtin::DivMay)?;
        inferred.divergence = Some((cx.quote_folded(&may)?, may));
    }
    Ok(inferred)
}

/// Runs `check`, which checks the body of the lambda at `at` in the row it's
/// given and works the row out. If the body needs something that row turned
/// out to have no room for, an ability after a row variable (`say "a"`, then
/// `Ask.ask ()`) or to be partial, it's checked again in a row that has it,
/// so the row doesn't depend on the order things are run in. Only a body that
/// failed is checked again, once for each computation in it that needs more
/// than those before it.
fn with_own_row<T>(
    cx: &mut Ctx,
    at: Span,
    mut check: impl FnMut(&mut Ctx, &InferredRow) -> Result<T>,
) -> Result<T> {
    // What a nested lambda stands on is this frame, so what is kept for
    // another check is boxed, and before and after are out of line (SW-9233).
    let mut own = OwnRow::new();
    loop {
        own.begin(cx)?;
        let result = check(cx, own.row());
        own.checked(&result);
        match result {
            Err(e) => own.failed(cx, at, e)?,
            Ok(found) => {
                own.done(cx, at)?;
                return Ok(found);
            }
        }
    }
}

/// What [`with_own_row`] knows of its lambda's row, and of the check it is
/// making.
struct OwnRow {
    needs: effects::RowNeeds,
    /// The check before failed, and this one is for what it said.
    fired: Option<crate::retries::Fired>,
    check: Option<OwnRowCheck>,
}

/// One check of [`with_own_row`]: where it began, and the row it is in.
struct OwnRowCheck {
    snapshot: crate::undo::Snapshot,
    around: Option<Span>,
    row: InferredRow,
}

impl OwnRow {
    #[inline(never)]
    fn new() -> Box<OwnRow> {
        Box::new(OwnRow {
            needs: effects::RowNeeds::default(),
            fired: None,
            check: None,
        })
    }

    #[inline(never)]
    fn begin(&mut self, cx: &mut Ctx) -> Result<()> {
        let snapshot = crate::undo::Snapshot::take(cx);
        let around = effects::begin_lambda_row(cx);
        let row = inferred_row_with(cx, &self.needs)?;
        self.check = Some(OwnRowCheck {
            snapshot,
            around,
            row,
        });
        Ok(())
    }

    /// The row of the check begun.
    fn row(&self) -> &InferredRow {
        &self.check.as_ref().expect("a check begun").row
    }

    fn checked<T>(&mut self, result: &Result<T>) {
        if let Some(fired) = self.fired.take() {
            fired.outcome(result);
        }
    }

    /// The check gave `e`: that is passed on, unless the row is now known to
    /// need more, and then all is as it was before the check.
    #[cold]
    #[inline(never)]
    fn failed(&mut self, cx: &mut Ctx, at: Span, e: Diagnostic) -> Result<()> {
        let check = self.check.take().expect("a check begun");
        if crate::undo::fatal(&e) || !self.needs.learn(cx, &check.row.row.1)? {
            effects::end_lambda_row(cx, check.around);
            return Err(e);
        }
        effects::end_lambda_row(cx, check.around);
        self.fired = Some(crate::retries::fire(
            crate::retries::Site::LambdaRow,
            Some(at),
            &e,
        ));
        check.snapshot.restore(cx);
        Ok(())
    }

    #[inline(never)]
    fn done(&mut self, cx: &mut Ctx, at: Span) -> Result<()> {
        let check = self.check.take().expect("a check begun");
        let row = check.row;
        let divergence = row.divergence.as_ref().map(|(_, value)| value);
        effects::note_partial_lambda(cx, at, &self.needs, divergence)?;
        effects::end_lambda_row(cx, check.around);
        if self.needs.partial() {
            effects::close_partial_row(cx, &row.row.1)?;
        }
        Ok(())
    }
}

/// `CompIn row result`, or `CompD divergence row result` for a row that may
/// be partial.
pub(super) fn inferred_comp(cx: &Ctx, inferred: &InferredRow, result: Term) -> Result<Term> {
    let comp = match &inferred.divergence {
        Some((_, divergence)) => Term::app(
            Term::Def(builtin_def(cx, Builtin::CompD)?),
            cx.quote_or_written(divergence)?,
        ),
        None => Term::Def(builtin_def(cx, Builtin::CompIn)?),
    };
    let comp = Term::app(comp, cx.quote_or_written(&inferred.row.1)?);
    Ok(Term::app(comp, result))
}

/// After a lambda's body was checked against a result in `inferred`: the row
/// is closed at the abilities the body performs, and noted, so that a row
/// still unknown is the empty one if nothing else settles it. Whether it's
/// partial is settled and noted likewise.
pub(super) fn settle_inferred_row(cx: &Ctx, inferred: &InferredRow) -> Result<()> {
    let (row, row_value) = &inferred.row;
    effects::close_inferred_row(cx, row_value)?;
    let row_type = Value::Data(builtin_data(cx, Builtin::Row)?, Vec::new().into());
    crate::rows::note_row_meta(cx, &row_type, row);
    if let Some((divergence, value)) = &inferred.divergence {
        effects::close_inferred_divergence(cx, row_value, value)?;
        let ty = Value::Data(builtin_data(cx, Builtin::Divergence)?, Vec::new().into());
        crate::rows::note_row_meta(cx, &ty, divergence);
    }
    Ok(())
}

/// A lambda with no expected type: checked against a function type whose
/// parameter and result types are unknowns, for its body, its patterns
/// and its later uses to work out. A body that may perform abilities
/// works out the row of its result too.
pub(super) fn infer_lambda(cx: &mut Ctx, lambda: &Expr, names: &[Name]) -> Result<(Term, Value)> {
    infer_lambda_given(cx, lambda, names, &[])
}

/// [`infer_lambda`], with the types of its first parameters `given`: the
/// lambda is checked against a function type that takes those, and whose
/// later parameters' and result's types are unknowns that can't depend on
/// them. Called in place, the lambda's given parameters are its arguments,
/// so an unknown that depended on one would be left applied to an
/// argument (`?t double`), which nothing solves (SW-5451).
pub(super) fn infer_lambda_given(
    cx: &mut Ctx,
    lambda: &Expr,
    names: &[Name],
    given: &[Value],
) -> Result<(Term, Value)> {
    with_own_row(cx, lambda.span(), |cx, row| {
        infer_lambda_in(cx, lambda, names, given, row)
    })
}

/// [`infer_lambda_given`], its result a computation in `row`.
fn infer_lambda_in(
    cx: &mut Ctx,
    lambda: &Expr,
    names: &[Name],
    given: &[Value],
    row: &InferredRow,
) -> Result<(Term, Value)> {
    let (ty, performs) = lambda_type_given(cx, lambda, names, given, row)?;
    let term = check(cx, lambda, &ty)?;
    annotated_lambda(cx, term, ty, performs.then_some(row))
}

/// The type that [`infer_lambda_in`] checks `lambda` against, and whether its
/// result is a computation.
#[inline(never)]
fn lambda_type_given(
    cx: &mut Ctx,
    lambda: &Expr,
    names: &[Name],
    given: &[Value],
    row: &InferredRow,
) -> Result<(Value, bool)> {
    let performs = match lambda {
        Expr::Lam(..) => lambda_body_runs(cx, names, given, curried_lambda(lambda).1)?,
        _ => false,
    };
    let last = match ends_in_thunk(lambda) {
        true => LastParameter::Unit,
        false => LastParameter::Unknown,
    };
    let fresh = fresh_function_type_in(cx, &names[given.len()..], last, performs.then_some(row))?;
    let g = cx.g();
    let mut written = match given.len() {
        0 => fresh,
        n => fresh.shift(&g, n, 0)?,
    };
    for (i, (name, ty)) in names.iter().zip(given).enumerate().rev() {
        let dom = cx.quote_folded(ty)?.shift(&g, i, 0)?;
        written = Term::Pi(
            name.clone(),
            Icit::Explicit,
            Rc::new(dom),
            Rc::new(written),
            ProofMark::Unknown,
        );
    }
    Ok((cx.eval(&written)?, performs))
}

/// `term`, a lambda checked against `ty` whose result is a computation in
/// `row`, if any, as [`infer_lambda_in`] gives it.
#[inline(never)]
fn annotated_lambda(
    cx: &mut Ctx,
    term: Term,
    ty: Value,
    row: Option<&InferredRow>,
) -> Result<(Term, Value)> {
    if let Some(row) = row {
        settle_inferred_row(cx, row)?;
    }
    note_parameter_metas(cx, &ty)?;
    // Annotated for the kernel, which doesn't infer a lambda's type.
    let ann = Term::Ann(Rc::new(term), Rc::new(cx.quote_folded(&ty)?));
    Ok((ann, ty))
}

/// The parameters of `lambda`, a plain lambda, and of each plain lambda
/// that is directly its body, with the innermost body: `x => y z => b`
/// gives `x, y, z` and `b`. A section (`.f`) inside isn't taken in.
pub(super) fn curried_lambda(lambda: &Expr) -> (Vec<&AstName>, &Expr) {
    let mut names = Vec::new();
    let mut e = lambda;
    while let Expr::Lam(more, body, _) = e
        && (names.is_empty() || e.section_name().is_none())
    {
        names.extend(more.iter());
        e = body;
    }
    (names, e)
}

/// A method section inferred, as in `let g := .drop 1` or `(.length)
/// "abcd"`: a lambda whose argument's type is unknown, so the section waits
/// for it (K3, `dot::Section`). Unlike [`infer_lambda`]'s, its result type
/// doesn't depend on its argument: nothing elaborated says so before the
/// section is resumed, and meanwhile a use can say what it returns, as
/// `(.length) "abcd"` against `Nat` does (`?r` against `Nat`, where
/// `?r "abcd"` would be solved by nothing). A section whose result does
/// depend on its argument is a mismatch at the section when it is resumed.
pub(super) fn infer_section(cx: &mut Ctx, section: &Expr) -> Result<(Term, Value)> {
    let Expr::Lam(names, body, _) = section else {
        unreachable!("a section is a lambda")
    };
    let name: Name = names[0].text.as_str().into();
    let row = inferred_row(cx)?;
    let dom = cx.fresh_meta();
    note_param_origin(cx, &dom, &name, untyped_origin(&name));
    let dom_value = cx.eval(&dom)?;
    let performs = lambda_body_runs(cx, std::slice::from_ref(&name), &[dom_value], body)?;
    let result = cx.fresh_meta();
    let cod = match performs {
        true => inferred_comp(cx, &row, result)?,
        false => result,
    };
    let ty = Term::Pi(
        name,
        Icit::Explicit,
        Rc::new(dom),
        Rc::new(cod.shift(&cx.g(), 1, 0)?),
        ProofMark::Unknown,
    );
    let ty = cx.eval(&ty)?;
    let term = check(cx, section, &ty)?;
    if performs {
        settle_inferred_row(cx, &row)?;
    }
    note_parameter_metas(cx, &ty)?;
    crate::field_value::note_read(cx, section, &ty)?;
    let ann = Term::Ann(Rc::new(term), Rc::new(cx.quote_folded(&ty)?));
    Ok((ann, ty))
}

/// For the body of a section that is a comparison, `(<)`, `(> 3)` or
/// `(.size <= n)`, whose result type `cod` nothing has fixed yet (SW-930):
/// solves that unknown (or, for a computation `{e} ?t`, its result) with
/// `Bool`, so the comparison is decided, as `a < b` is where a `Bool` is
/// expected. So `xs.zipWith ys (<)` is a `List Bool`, and `xs.map (> 3) |>
/// .count (b => b)` counts. A written lambda's comparison is a proposition
/// there, as before, and so is a section's where a proposition is expected
/// (`List.All (< 5) xs`). `param` is the lambda's last parameter.
pub(super) fn settle_section_comparison(
    cx: &mut Ctx,
    param: &AstName,
    body: &Expr,
    cod: &Value,
) -> Result<()> {
    // `%right` is the second parameter of a bare operator, `(<)`.
    if !matches!(param.text.as_str(), SECTION | "%right")
        || !matches!(body, Expr::Binary(BinOp::Lt | BinOp::Le, ..))
    {
        return Ok(());
    }
    let result = match crate::effects::comp_parts(cx, cod)? {
        Some((_, result)) => result,
        None => cod.clone(),
    };
    if matches!(
        force(&cx.g(), result.clone())?,
        Value::Neutral(Head::Meta(_), _)
    ) {
        let bool_ty = Value::Data(builtin_data(cx, Builtin::Bool)?, Vec::new().into());
        crate::undo::unify(cx, &result, &bool_ty)?;
    }
    Ok(())
}

/// Records each parameter type of `ty` still unknown after checking the
/// lambda, so that if nothing works it out, the error names the parameter.
pub(super) fn note_parameter_metas(cx: &mut Ctx, ty: &Value) -> Result<()> {
    let g = cx.g();
    let mut level = cx.level();
    let mut rest = force(&g, ty.clone())?;
    while let Value::Pi(name, _, dom, cod, binder) = rest {
        if let Value::Neutral(Head::Meta(m), _) = force(&g, (*dom).clone())? {
            cx.e.attempt
                .parameter_metas
                .borrow_mut()
                .insert(m, crate::state::UntypedParameter::named(&name));
        }
        rest = force(&g, cod.open(&g, level, binder)?)?;
        level += 1;
    }
    Ok(())
}

/// Before a case split on variable `level`: the type of each variable in
/// scope that is still the unknown made up for an unannotated lambda's
/// parameter (`x => …`, nothing written) can't depend on `level`, so the
/// split's substitution leaves it as it is (SW-873). Otherwise, in
/// `x => match k with | 0 => g x | …`, `x` would have type `?t k` and, in
/// each arm, `?t 0`, which no type solves when `g x` asks for a `Nat`. The
/// same holds for such an unknown as a parameter type of a variable's
/// function type: `let check := r => …` before `match o with`, used as
/// `check b` in an arm, where `check : ?r o → …` would be `?r (Some x) → …`
/// there, which `b`'s type can't solve (SW-4586). A type written by the
/// user, or one already worked out, is never touched: only an unknown in
/// `parameter_metas`, as the parameter's whole type, is, so dependent
/// matching on a written type works as before. The unknown standing for the
/// pruned one is noted in its place, for a later split and for the message
/// if nothing works it out.
pub(crate) fn unpin_parameter_types(cx: &Ctx, level: usize) -> Result<()> {
    if cx.e.attempt.parameter_metas.borrow().is_empty() {
        return Ok(());
    }
    let g = cx.g();
    let unpin = |ty: &Value| -> Result<()> {
        let Value::Neutral(Head::Meta(m), _) = force(&g, ty.clone())? else {
            return Ok(());
        };
        let Some(parameter) = cx.e.attempt.parameter_metas.borrow().get(&m).cloned() else {
            return Ok(());
        };
        crate::unify::prune_variable(&cx.u(), ty, level)?;
        if let Value::Neutral(Head::Meta(m2), _) = force(&g, ty.clone())?
            && m2 != m
        {
            (cx.e.attempt.parameter_metas.borrow_mut()).insert(m2, parameter);
        }
        Ok(())
    };
    for ty in &cx.types {
        unpin(ty)?;
        // The parameters of a function type, opened at fresh levels past the
        // context's, as the lambda's own were.
        let mut opened = cx.level();
        let mut rest = force(&g, ty.clone())?;
        while let Value::Pi(_, _, dom, cod, binder) = rest {
            unpin(&dom)?;
            rest = force(&g, cod.open(&g, opened, binder)?)?;
            opened += 1;
        }
    }
    Ok(())
}

/// The prelude's data type `b`, which syntax stands for (the built-in
/// registry, docs/proposals/namespaces.md §4.7): by identity, never by what
/// its name means here.
pub fn builtin_data(cx: &Ctx, b: Builtin) -> Result<DataId> {
    cx.g()
        .env
        .registry()
        .data(b)
        .ok_or_else(|| missing_builtin(cx, b))
}

/// The projection of field `i` of the prelude's `Decidable`: 0 is `holds`, 1
/// `sound` and 2 `complete`.
pub fn decidable_field(cx: &Ctx, i: usize) -> Result<stitchwort_core::DefId> {
    let decidable = builtin_data(cx, Builtin::Decidable)?;
    cx.e.tables
        .records
        .get(&decidable)
        .and_then(|r| r.projections.get(i).copied().flatten())
        .ok_or_else(|| missing_builtin(cx, Builtin::Decidable))
}

/// The prelude's constructor `b`: its data type and index.
pub fn builtin_ctor(cx: &Ctx, b: Builtin) -> Result<(DataId, usize)> {
    cx.g()
        .env
        .registry()
        .ctor(b)
        .ok_or_else(|| missing_builtin(cx, b))
}

/// The prelude's definition `b`.
pub fn builtin_def(cx: &Ctx, b: Builtin) -> Result<stitchwort_core::DefId> {
    cx.g()
        .env
        .registry()
        .def(b)
        .ok_or_else(|| missing_builtin(cx, b))
}

/// Only while the prelude loads, before `b`'s declaration is admitted: user
/// code isn't elaborated until every built-in is bound.
pub(super) fn missing_builtin(cx: &Ctx, b: Builtin) -> Diagnostic {
    Diagnostic::unknown_name(format!("this needs the prelude's `{}`", b.name()))
        .with_needs_prelude()
        .with_label(cx.span, "here")
}

/// A qualified name that's really field access: its first component is a
/// local variable (`P.name`), or it names a declaration followed by
/// components that don't (`Origin.x`).
pub(super) fn as_fields(cx: &Ctx, name: &AstName) -> Option<Expr> {
    let (first, _) = name.text.split_once('.')?;
    let parts: Vec<&str> = name.text.split('.').collect();
    let taken = if cx.lookup(first).is_some() {
        1
    } else {
        match cx.e.resolve(&name.text) {
            // A type has no fields: `List.chunksOf` is a function of
            // `List`'s, and if there's none, that's the error
            // (`Elaborator::no_member`).
            crate::scope::Resolved::Found { global, .. } if cx.e.is_type_former(global) => {
                return None;
            }
            crate::scope::Resolved::Found { rest, .. } if !rest.is_empty() => {
                let taken = parts.len() - rest.len();
                cx.e.note_parts_of(name, taken);
                taken
            }
            _ => return None,
        }
    };
    let mut expr = Expr::Var(AstName {
        text: parts[..taken].join("."),
        span: name.span,
    });
    for field in &parts[taken..] {
        expr = Expr::Field(
            Box::new(expr),
            AstName {
                text: field.to_string(),
                span: name.span,
            },
            NodeId::fresh(),
        );
    }
    Some(expr)
}

/// If `expr` is a constructor applied to explicit arguments: the constructor
/// and the arguments.
pub(super) fn ctor_head<'a>(cx: &Ctx, expr: &'a Expr) -> Result<Option<CtorHead<'a>>> {
    ctor_head_by(cx, expr, |name| match cx.e.named(name) {
        Some((Global::Ctor(d, c), _)) => Some((*d, *c)),
        _ => None,
    })
}

/// [`ctor_head`] where a value is expected, so that a `new` type's name found
/// alone is its constructor's.
pub(super) fn ctor_head_in_value<'a>(cx: &Ctx, expr: &'a Expr) -> Result<Option<CtorHead<'a>>> {
    ctor_head_by(cx, expr, |name| cx.e.ctor_in_value(name))
}

/// A constructor of a type, by its place, and the arguments it is applied to.
type CtorHead<'a> = (DataId, usize, Vec<CtorArg<'a>>);

fn ctor_head_by<'a>(
    cx: &Ctx,
    expr: &'a Expr,
    named: impl FnOnce(&str) -> Option<(DataId, usize)>,
) -> Result<Option<CtorHead<'a>>> {
    let mut args = Vec::new();
    let mut head = expr;
    while let Expr::App(f, a) = head {
        args.push(a.as_ref());
        head = f;
    }
    args.reverse();
    let Expr::Var(name) = head else {
        return Ok(None);
    };
    if cx.lookup(&name.text).is_some() || as_fields(cx, name).is_some() {
        return Ok(None);
    }
    cx.e.note_name(name);
    match named(&name.text) {
        Some((d, c)) => {
            let args = (args.into_iter())
                .map(|a| match a {
                    Expr::NamedArg(n, e, _, Bracket::Square) => CtorArg::Named(n, e),
                    Expr::NamedArg(n, e, _, Bracket::Round) => CtorArg::NamedExplicit(n, e),
                    e => CtorArg::Pos(e),
                })
                .collect();
            Ok(Some((d, c, args)))
        }
        _ => Ok(None),
    }
}

/// An argument of a constructor: positional, for an explicit field,
/// `[n := e]`, for an implicit one (docs/proposals/indexed-families.md §7.2),
/// or `(n := e)`, for an explicit one by name (D1096).
#[derive(Clone, Copy)]
pub(crate) enum CtorArg<'a> {
    Pos(&'a Expr),
    Named(&'a AstName, &'a Expr),
    NamedExplicit(&'a AstName, &'a Expr),
}

/// An unknown for each binder of `telescope` (a data type's parameters, say),
/// each of its type given the ones before it.
pub(crate) fn fresh_telescope<'t>(
    cx: &Ctx,
    telescope: impl IntoIterator<Item = &'t (Name, Term)>,
) -> Result<Vec<Value>> {
    let mut params = Vec::new();
    for (_, ty) in telescope {
        let ty = eval(&cx.g(), &params, ty)?;
        let meta = cx.fresh_meta_of(&ty);
        params.push(cx.eval(&meta)?);
    }
    Ok(params)
}

/// [`fresh_telescope`] for the parameters of data type `data`, each
/// unknown recording that it is that parameter of that type, so that a
/// message printing it as `_a` can say where it comes from.
pub(crate) fn fresh_params(cx: &Ctx, data: DataId) -> Result<Vec<Value>> {
    let g = cx.g();
    let owner = g.data(data).name().to_string();
    let owner = owner.rsplit('.').next().unwrap_or(&owner).to_string();
    let mut params = Vec::new();
    for (name, ty) in g.data(data).params() {
        let ty = eval(&g, &params, ty)?;
        let meta = cx.fresh_meta_of(&ty);
        note_param_origin(
            cx,
            &meta,
            name,
            format!("`{owner}`'s type parameter `{name}`, not worked out"),
        );
        params.push(cx.eval(&meta)?);
    }
    Ok(params)
}

/// Records that unknown `meta` stands for `param`, in words `origin`
/// completes ("`_param` is …"), for the note a message gives it. The first
/// recorded origin stays.
pub(crate) fn note_param_origin(cx: &Ctx, meta: &Term, param: &Name, origin: String) {
    let Term::Meta(m) = meta.spine().0 else {
        return;
    };
    if cx.metas().meta_origin(*m).is_some() {
        return;
    }
    cx.metas().set_meta_origin(
        *m,
        param.to_string().into(),
        origin.into(),
        meta.spine().1.len(),
    );
}

/// Elaborates constructor `c` of `d` applied to `args`. The data type's
/// parameters come from `expected` if given, or are left to unification;
/// implicit fields not given by name are left to unification too.
/// A partially applied constructor is a function, which needs `expected`.
pub(super) fn ctor_app(
    cx: &mut Ctx,
    d: DataId,
    c: usize,
    args: &[CtorArg],
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    ctor_app_unexplained(cx, d, c, args, expected)
        .map_err(|e| records::explain_ctor_update(cx, (d, c), args, e))
}

/// [`ctor_app`], without its note on an update.
fn ctor_app_unexplained(
    cx: &mut Ctx,
    d: DataId,
    c: usize,
    args: &[CtorArg],
    expected: Option<&Value>,
) -> Result<(Term, Value)> {
    let g = cx.g();
    let data = g.data(d);
    let ctor = &data.ctors()[c];
    let k = ctor.fields.len();
    let implicit: Vec<bool> = (0..k)
        .map(|i| ctor.implicit.get(i).copied().unwrap_or(false))
        .collect();
    // What each field is given, by position or by name (`named.rs`), and
    // the parameters named.
    let CtorGiven {
        params: named_params,
        fields: given,
    } = ctor_fill(cx, d, c, args)?;
    let missing: Vec<usize> = (0..k)
        .filter(|&i| !implicit[i] && given[i].is_none())
        .collect();

    // Partial application: `x … => C args x …`, checked against a function
    // type, with a parameter for each explicit field not given (§4.2 rule 3).
    let mut missing_types = Vec::new();
    let mut missing_level: Vec<Option<usize>> = vec![None; k];
    let mark = cx.mark();
    // The parameters, if `expected` doesn't fix them, are metavariables made
    // out here, before the parameters of the lambda are bound: a meta made
    // under them would take them into its spine, and would leak them when it
    // solves one of the outer metas of `expected` (`Eq.cong (Call o) p`).
    let fallback_params: Vec<Value> = if missing.is_empty() {
        Vec::new()
    } else {
        fresh_telescope(cx, data.params())?
    };
    let mut target = expected.cloned();
    for &i in &missing {
        match target.as_ref().map(|t| force(&g, t.clone())).transpose()? {
            Some(Value::Pi(_, Icit::Explicit, dom, cod, _)) => {
                let var = cx.fresh_var(&dom);
                let name: Name = ctor.fields[i].0.clone();
                missing_level[i] = Some(cx.level());
                cx.bind_hidden(name.clone(), (*dom).clone());
                missing_types.push(name);
                target = Some(cod.apply(&g, var)?);
            }
            _ => {
                cx.reset(mark);
                return Err(cx
                    .error(
                        "E-CANNOT-INFER",
                        format!(
                            "`{}` is missing {} argument(s)",
                            cx.e.ctor_told(d, c),
                            missing.len()
                        ),
                        "add the missing arguments, or a type annotation",
                    )
                    .with_kind(Kind::CannotInfer));
            }
        }
    }

    let np = data.params().len();
    // A callback of an effect-polymorphic function whose row isn't known yet
    // (`xs.map (Cons { … })`, a `CompIn ?e (List Hit)` result): the
    // parameters are the value type's. The comparison below settles the row.
    let value_target = match &target {
        Some(t) => effects::unknown_bare_value(cx, t)?.or_else(|| Some(t.clone())),
        None => None,
    };
    // The whole of the expected type, when the parameters come from it.
    let mut expected_args: Option<Vec<Value>> = None;
    let params = match value_target.map(|t| force(&g, t)).transpose()? {
        Some(Value::Data(d2, args)) if d2 == d && args.len() >= np => {
            expected_args = Some(args.to_vec());
            args[..np].to_vec()
        }
        _ if !missing.is_empty() => fallback_params,
        _ => fresh_params(cx, d)?,
    };
    // A parameter given by name, `[a := Nat]`, is checked against its type
    // and must agree with what `expected` says, if anything. A disagreement
    // is reported as a function's is, between the whole types: `List Nat`
    // expected, `List Text` given.
    for (j, given) in named_params.iter().enumerate() {
        let Some(e) = given else { continue };
        let ty = eval(&g, &params[..j], &data.params()[j].1)?;
        let term = check(cx, e, &ty)?;
        let value = cx.eval(&term)?;
        if !cx.unify(&params[j], &value)? {
            let error = match &expected_args {
                Some(args) => {
                    let mut found = args.clone();
                    found[j] = value;
                    let expected = Value::Data(d, args.clone().into());
                    cx.mismatch(&expected, &Value::Data(d, found.into()))
                }
                None => cx.mismatch(&params[j], &value),
            };
            cx.reset(mark);
            return Err(error);
        }
    }
    // A missing field's type is known from `expected` (`List Hit` in
    // `xs.map (Cons { … })`): unify it first, so the parameters it fixes are
    // known when the given arguments are checked, whatever the field order.
    // Only for a type that doesn't depend on earlier fields.
    for (i, (_, field_ty)) in ctor.fields.iter().enumerate() {
        let Some(level) = missing_level[i] else {
            continue;
        };
        if (0..i).any(|j| field_ty.mentions(i - 1 - j)) {
            continue;
        }
        let mut early = params.clone();
        early.extend((0..i).map(|_| unused()));
        let ty = eval(&g, &early, field_ty)?;
        let found = cx.types[level].clone();
        // A mismatch is reported by the pass below.
        cx.unify(&found, &ty)?;
    }
    let checked = crate::row_joins::check_fields(cx, (d, c), &params, |cx, at| {
        let mut env = params.clone();
        let mut terms = Vec::new();
        for (i, (_, field_ty)) in ctor.fields.iter().enumerate() {
            at.field(cx, i);
            let ty = eval(&g, &env, field_ty)?;
            let term = if let Some(level) = missing_level[i] {
                let found = cx.types[level].clone();
                if !cx.unify(&found, &ty)? {
                    return Err(cx.mismatch(&ty, &found));
                }
                Term::Var(cx.level() - 1 - level)
            } else {
                match given[i] {
                    Some(e) => check(cx, e, &ty)?,
                    None => implicit_arg(cx, Icit::Implicit, &ty),
                }
            };
            let needed = kernel::later_types_mention(&ctor.fields, i)
                || ctor.result.iter().any(|r| r.mentions(k - 1 - i));
            env.push(if needed { cx.eval(&term)? } else { unused() });
            terms.push(term);
        }
        Ok((env, terms))
    });
    if checked.is_err() {
        cx.reset(mark);
    }
    let (env, terms) = checked?;
    let indices = (ctor.result.iter())
        .map(|r| eval(&g, &env, r))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let result_ty = Value::Data(d, params.into_iter().chain(indices).collect());
    if let Some(target) = &target
        && !cx.unify(&result_ty, target)?
    {
        let error = cx.mismatch(target, &result_ty);
        cx.reset(mark);
        return Err(error);
    }
    cx.reset(mark);
    let mut term = Term::ctor(d, c, terms);
    if missing_types.is_empty() {
        return Ok((term, result_ty));
    }
    for name in missing_types.into_iter().rev() {
        term = Term::Lam(name, Icit::Explicit, Rc::new(term), ProofMark::Unknown);
    }
    Ok((term, expected.expect("checked above").clone()))
}

/// Wraps an inferred constructor in a type annotation, so the kernel (which
/// can only check constructors of parameterised types) can infer it too.
pub(crate) fn annotate(cx: &Ctx, term: Term, ty: &Value) -> Result<Term> {
    Ok(match force(&cx.g(), ty.clone())? {
        Value::Data(d, _) if !cx.g().data(d).params().is_empty() => {
            Term::Ann(Rc::new(term), Rc::new(cx.quote_folded(ty)?))
        }
        _ => term,
    })
}

/// `term`, inferred from `expr`, without the annotation [`annotate`] put on
/// a constructor: for a receiver or piped value passed as an explicit
/// argument, where the parameter's type is known, so it elaborates as the
/// same argument checked in prefix form does. An annotation written in the
/// source stays.
pub(crate) fn without_inferred_annotation(expr: &Expr, term: Term) -> Term {
    if matches!(expr, Expr::Ann(..)) {
        return term;
    }
    let span = match &term {
        Term::Loc(span, _) => Some(*span),
        _ => None,
    };
    match term.strip_loc() {
        Term::Ann(inner, _) if matches!(inner.strip_loc(), Term::Ctor(..)) => match span {
            Some(span) => Term::Loc(span, inner.clone()),
            None => (**inner).clone(),
        },
        _ => term,
    }
}

/// Whether a tuple note is for a pattern (which names fields) or a value
/// (whose record literal writes them).
#[derive(Clone, Copy)]
pub(crate) enum TupleNote {
    Pattern,
    Value,
}

/// The tail of a tuple message for `value`: what it is written with, if it
/// is a data type. `None` for anything else (an equation, a variable of
/// proposition type), where the caller's own wording applies.
pub(crate) fn tuple_target_note(cx: &Ctx, value: &Value, note: TupleNote) -> Option<String> {
    let g = cx.g();
    let shown = cx.show(value);
    match value {
        Value::Data(d, _) if g.data(*d).record() && !g.data(*d).ctors().is_empty() => {
            let fields = g.data(*d).ctors()[0]
                .fields
                .iter()
                .map(|(name, _)| match note {
                    TupleNote::Pattern => name.to_string(),
                    TupleNote::Value => format!("{name} = …"),
                })
                .collect::<Vec<_>>()
                .join(", ");
            Some(format!("`{shown}` is a record: write `{{ {fields} }}`"))
        }
        Value::Data(d, _)
            if [Builtin::Text, Builtin::Char]
                .into_iter()
                .any(|literal| g.env.registry().is_data(literal, *d)) =>
        {
            Some(format!("`{shown}` is one value, not a tuple of them"))
        }
        Value::Data(d, _) => {
            let names = g
                .data(*d)
                .ctors()
                .iter()
                .map(|c| format!("`{}`", c.name))
                .collect::<Vec<_>>()
                .join(" or ");
            Some(format!("`{shown}` is built with {names}"))
        }
        _ => None,
    }
}

/// `Pair A B` for `(A, B)`: each component must be a type in `Type`, as
/// `Pair`'s parameters are (a proposition can't be a component).
pub(super) fn type_tuple(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    let pair = builtin_data(cx, Builtin::Pair)?;
    let mut parts = Vec::new();
    for part in [a, b] {
        let (term, sort) = check_type(cx, part)?;
        if sort != Sort::Type(0) {
            return Err(cx.mismatch(&Value::Sort(Sort::Type(0)), &Value::Sort(sort)));
        }
        parts.push(Rc::new(term));
    }
    Ok((Term::Data(pair, parts), Value::Sort(Sort::Type(0))))
}

/// `(a, b)` with no expected type: a type tuple if the first component's
/// type is a universe, otherwise a value tuple.
pub(super) fn infer_tuple(cx: &mut Ctx, a: &Expr, b: &Expr) -> Result<(Term, Value)> {
    // A lambda in it says itself what its type is, which may turn out to be
    // another than the one expected (`last_check.rs`).
    for part in [a, b] {
        if super::checking::holds_lambda(part) {
            cx.e.decl.last_check.note_part(part.span());
        }
    }
    let (ta, tya) = infer(cx, a)?;
    if let Value::Sort(_) = force(&cx.g(), tya.clone())? {
        return type_tuple(cx, a, b);
    }
    // A pair's parts are never proofs, so a tuple whose first part is one
    // proves `∧` (docs/proposals/proof-tuples.md §4.1).
    if crate::rewrite::is_proof_type(cx, &tya)? {
        let and = builtin_data(cx, Builtin::And)?;
        let (tb, tyb) = infer(cx, b)?;
        if !crate::rewrite::is_proof_type(cx, &tyb)? {
            return Err(
                Diagnostic::error("E-TYPE-MISMATCH", "type mismatch").with_label(
                    b.span(),
                    "the tuple's first part is a proof, so the tuple proves `∧` and this \
                     part must be a proof too",
                ),
            );
        }
        let ty = Value::Data(and, vec![tya, tyb].into());
        let term = annotate(cx, Term::ctor(and, 0, vec![ta, tb]), &ty)?;
        return Ok((term, ty));
    }
    let (tb, tyb) = infer(cx, b)?;
    // A value and a proof about it fit many `∃` statements: which one is
    // meant has to come from the expected type.
    if crate::rewrite::is_proof_type(cx, &tyb)? {
        return Err(cx
            .error(
                "E-CANNOT-INFER",
                "can't tell which statement this tuple proves",
                "a value and then a proof: a proof of an `∃`, but of which one?",
            )
            .with_kind(Kind::CannotInfer)
            .with_note(
                "a witness and a proof fit many `∃` statements: give the type, as in \
                 `(…: ∃ (x: T) => …)`, or use the tuple where the goal is known",
            ));
    }
    // A value's leading implicits are its arguments here, as anywhere a value
    // is inferred: `(Set.empty, [])` holds a `Set ?k`, not the function from
    // `k` (and its `Ord k`) that `Set.empty` is on its own (SW-6588).
    let (ta, tya) = with_span(cx, a.span(), |cx| insert(cx, ta, tya))?;
    let (tb, tyb) = with_span(cx, b.span(), |cx| insert(cx, tb, tyb))?;
    let (pair, mk) = builtin_ctor(cx, Builtin::MkPair)?;
    Ok((
        Term::ctor(pair, mk, vec![ta, tb]),
        Value::Data(pair, vec![tya, tyb].into()),
    ))
}

pub fn check_type(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Sort)> {
    check_type_defaulting(cx, expr, Sort::Type(0))
}

/// [`check_type`], where an expression whose type of types isn't known yet
/// (a method call on a lambda parameter whose type comes later) is taken
/// to be in `default`: `Prop` for an operand of `∧`, `∨` and `¬`.
pub(crate) fn check_type_defaulting(
    cx: &mut Ctx,
    expr: &Expr,
    default: Sort,
) -> Result<(Term, Sort)> {
    // `p && q`, `p || q` and `not p` where a type is wanted are propositions.
    // Each operand of a chain of them stands on this frame, so everything
    // else is out of line (SW-8538).
    let Some(logic) = crate::logic::classify(cx, expr) else {
        return Ok(match other_type(cx, expr, Some(default))? {
            (term, Universe::Is(sort)) => (term, sort),
            (_, Universe::Unknown(_)) => unreachable!("it has a default"),
        });
    };
    let span = expr.span();
    let term = with_span(cx, span, |cx| crate::logic::as_prop(cx, logic))?;
    Ok((Term::Loc(span, Rc::new(term)), Sort::Prop))
}

/// [`check_type_defaulting`] of anything but `∧`, `∨` and `¬`. The types
/// inside `expr` stand on this frame, so all but inferring it is out of line
/// (SW-9233). With no `default`, a universe that waits for a type stays
/// unknown ([`codomain`]).
#[inline(never)]
fn other_type(cx: &mut Ctx, expr: &Expr, default: Option<Sort>) -> Result<(Term, Universe)> {
    cx.g().machine.budget.nesting(crate::check::PASS)?;
    let mut written = expr;
    while let Expr::Bracketed(inner, _) = written {
        written = inner;
    }
    if let Some((term, sort)) = type_by_form(cx, expr, written)? {
        return Ok((term, Universe::Is(sort)));
    }
    let start = TypeStart::take(cx, written);
    let inferred = match start.before {
        Some(_) => infer_test(cx, expr),
        None => infer(cx, expr),
    };
    type_inferred(cx, (expr, written), start, inferred, default)
}

/// [`other_type`] where the form of `expr` (`written`, with any brackets
/// taken off) says what it is, or that it is no type.
#[inline(never)]
fn type_by_form(cx: &mut Ctx, expr: &Expr, written: &Expr) -> Result<Option<(Term, Sort)>> {
    let span = expr.span();
    if let Expr::Unit(_) = expr {
        return Ok(Some((
            Term::Data(builtin_data(cx, Builtin::UnitType)?, Vec::new()),
            Sort::Type(0),
        )));
    }
    // A tuple where a type is wanted is a type tuple, whatever its components
    // look like (a function's domain, for one).
    if let Expr::Tuple(a, b, _) = expr {
        let (term, _) = type_tuple(cx, a, b)?;
        return Ok(Some((term, Sort::Type(0))));
    }
    // A numeral is never a type, whatever its own type turns out to be:
    // decided by its syntax, not by the literal waiting for its type and
    // then meeting `Type` (stage 7, D2126).
    if let Expr::Num(..) = written {
        let nat = Value::Data(nat(cx)?, Vec::new().into());
        return Err(not_a_type(cx, span, &nat));
    }
    if let Expr::Float(..) = written {
        return Err(not_a_type(cx, span, &crate::numbers::decimal_default(cx)?));
    }
    if let Some((name, value, body)) = expr.as_chain_let() {
        return crate::chain::check_type(cx, name, value, body).map(Some);
    }
    Ok(None)
}

/// What [`other_type`] keeps while `expr` is inferred.
struct TypeStart {
    /// How many names of types were noted.
    marked: usize,
    /// The construct that `expr` is, where it states something by cases.
    states: Option<&'static str>,
    /// Where it began, if it has arms.
    before: Option<crate::undo::Snapshot>,
}

impl TypeStart {
    #[inline(never)]
    fn take(cx: &mut Ctx, written: &Expr) -> Box<TypeStart> {
        let marked = type_names(written, &mut cx.e.decl.type_names.borrow_mut());
        let states = crate::logic::branching_statement(cx, written);
        // A `let` has no first arm for the rest to follow.
        let has_arms = !matches!(written, Expr::Let { .. });
        let before = (states.filter(|_| has_arms)).map(|_| crate::undo::Snapshot::take(cx));
        Box::new(TypeStart {
            marked,
            states,
            before,
        })
    }
}

/// [`other_type`] once `expr` gave `inferred`.
#[allow(clippy::boxed_local)]
#[inline(never)]
fn type_inferred(
    cx: &mut Ctx,
    (expr, written): (&Expr, &Expr),
    start: Box<TypeStart>,
    mut inferred: Result<(Term, Value)>,
    default: Option<Sort>,
) -> Result<(Term, Universe)> {
    let span = expr.span();
    let TypeStart {
        marked,
        states,
        before,
    } = *start;
    // An arm that nothing decides (`∀ (j: Nat) => …`) after one that made
    // the `match` a `Bool`: the arms are propositions then.
    if let (Err(e), Some(before)) = (&inferred, before)
        && !crate::undo::fatal(e)
    {
        before.restore(cx);
        let prop = Value::Sort(Sort::Prop);
        if let Some(term) = crate::undo::attempt(cx, |cx| check(cx, expr, &prop))? {
            inferred = Ok((term, prop));
        }
    }
    let kept = cx.e.decl.type_names.borrow().len() - marked;
    cx.e.decl.type_names.borrow_mut().truncate(kept);
    let (term, ty) = match inferred {
        Ok(found) => found,
        // A constructor with arguments missing is inferred as a function whose
        // parameter types are unknown yet, and that can fail on a dependent
        // field with an error about those unknowns; say what's wrong instead.
        Err(error) => match ctor_head(cx, written)? {
            // `T` of `type T (n: Nat) = new Nat` is the type's name too: what is
            // wrong is in its arguments.
            Some((d, ..)) if cx.g().data(d).new_type() => return Err(error),
            Some((d, c, _)) => {
                let name = cx.g().data(d).ctors()[c].name.clone();
                let error = Diagnostic::error("E-NOT-A-TYPE", "expected a type").with_label(
                    span,
                    format!("`{name}` is a constructor, so it isn't a type"),
                );
                return Err(hidden_note(cx, written, error));
            }
            None => return Err(error),
        },
    };
    // Trailing implicit and `auto` parameters, as in a synonym's
    // `type Set (k: Type) [auto ord: Ord k] = …`: `Set Nat` finds `ord`
    // (docs/proposals/interfaces.md §7.5).
    let (term, ty) = match force(&cx.g(), ty.clone())? {
        Value::Pi(_, icit, _, _, _) if icit.is_implicit() => insert(cx, term, ty)?,
        _ => (term, ty),
    };
    match force(&cx.g(), ty)? {
        Value::Sort(s) => Ok((term, Universe::Is(s))),
        ty @ Value::Neutral(Head::Meta(_), _) => {
            if default != Some(Sort::Type(0)) && !is_equation_side(cx, expr) {
                let waits = crate::queue::stands(cx, &term, TestPlace::Proposition).is_some();
                if !waits
                    && default == Some(Sort::Prop)
                    && let Some(prop) = read_once_known(cx, &term, &ty)?
                {
                    return Ok((prop, Universe::Is(Sort::Prop)));
                }
                if default.is_none()
                    && (waits || matches!(written, Expr::Pi { .. } | Expr::Arrow(..)))
                {
                    return Ok((term, Universe::Unknown(Box::new(ty))));
                }
            }
            // An unknown type of types defaults to `Type`.
            let default = default.unwrap_or(Sort::Type(0));
            if cx.unify(&ty, &Value::Sort(default))? {
                Ok((term, Universe::Is(default)))
            } else {
                Err(not_a_type(cx, span, &ty))
            }
        }
        other => match bool_as_prop(cx, expr, &term, &other)? {
            Some(prop) => {
                if let Some(name) = states {
                    cx.e.decl.bool_statement.set(Some((name, span)));
                }
                Ok((prop, Universe::Is(Sort::Prop)))
            }
            None => {
                let error = cx.with_hidden_type_note(&term, not_a_type(cx, span, &other));
                let error = crate::autobind::type_wanted(cx, error);
                Err(hidden_note(cx, written, error))
            }
        },
    }
}

/// `error` for the name a written type starts with, with a note if that name
/// hides another meaning (an imported constructor over an imported type of
/// the same name): the type may be the one meant.
pub(super) fn hidden_note(cx: &Ctx, written: &Expr, error: Diagnostic) -> Diagnostic {
    let mut head = written;
    while let Expr::App(f, _) = head {
        head = f;
    }
    match head {
        Expr::Var(name) if cx.lookup(&name.text).is_none() => {
            cx.e.with_hidden_note(error, &name.text)
        }
        _ => error,
    }
}

/// Pushes onto `out` the short names `ty` writes as a type: its head, and
/// its bare arguments (`List Box`). Returns how many it pushed.
pub(super) fn type_names(ty: &Expr, out: &mut Vec<String>) -> usize {
    let before = out.len();
    let mut head = ty;
    loop {
        match head {
            Expr::App(f, arg) => {
                if let Expr::Var(name) = &**arg {
                    out.push(name.text.clone());
                }
                head = f;
            }
            Expr::Bracketed(inner, _) => head = inner,
            Expr::Var(name) => {
                out.push(name.text.clone());
                break;
            }
            _ => break,
        }
    }
    out.len() - before
}

/// `term`, a `Bool` `b` written as `expr` where a proposition is expected,
/// as the proposition `b = True` (docs/proposals/bool-as-proposition.md
/// §4): the same term as writing the equation out, so which was written
/// doesn't show in a hash. `None` if `found` isn't `Bool`, or `expr` is a
/// side of an `=` ([`Decl::not_coerced`](crate::state::Decl)).
pub(crate) fn bool_as_prop(
    cx: &Ctx,
    expr: &Expr,
    term: &Term,
    found: &Value,
) -> Result<Option<Term>> {
    let is_bool = matches!(force(&cx.g(), found.clone())?,
        Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::Bool, d));
    if !is_bool || is_equation_side(cx, expr) {
        return Ok(None);
    }
    // `False` or `True` written as a proposition is nearly always `Void` or
    // `Unit` meant (`L-BOOL-FALSE-PROP`).
    if let Expr::Var(n) = expr
        && matches!(&*n.text, "False" | "True")
    {
        cx.e.note_lint_bool_literal_prop(n.span);
    }
    Ok(Some(crate::logic::true_prop(cx, term.clone())?))
}

/// `term`, standing where a proposition is expected, if its type `ty` is the
/// unknown one of a dot call that waits for what it is called on: `t` in
/// `List.All (c => let t := c.isWhitespace; ¬t) cs`, or an `if` whose `then` is
/// such a call. A placeholder that is filled once the type is known, with what
/// [`bool_as_prop`] would have given (SW-9450). The call itself is told where it
/// stands instead ([`crate::queue::stands`]).
pub(super) fn read_once_known(cx: &Ctx, term: &Term, ty: &Value) -> Result<Option<Term>> {
    let Some(blocker) = crate::queue::result_of_waiting_call(cx, ty)? else {
        return Ok(None);
    };
    let error = Diagnostic::cannot_infer("can't tell yet what this states")
        .with_label(cx.span, "the type of this isn't known here");
    let reads = ReadOnceKnown {
        term: term.clone(),
        ty: ty.clone(),
    };
    let needs = crate::queue::on(blocker);
    crate::queue::queue(cx, Rc::new(reads), needs, Value::Sort(Sort::Prop), error).map(Some)
}

/// See [`read_once_known`].
struct ReadOnceKnown {
    term: Term,
    ty: Value,
}

impl crate::queue::Check for ReadOnceKnown {
    fn display(&self, cx: &Ctx) -> Option<String> {
        Some(cx.show(&cx.eval(&self.term).ok()?))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        use crate::queue::Resumed;
        Ok(match force(&cx.g(), self.ty.clone())? {
            Value::Sort(Sort::Prop) => Resumed::Done(self.term.clone()),
            Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::Bool, d) => {
                Resumed::Done(crate::logic::true_prop(cx, self.term.clone())?)
            }
            Value::Neutral(Head::Meta(m), _) => Resumed::Waiting(crate::queue::on(m)),
            found => return Err(cx.mismatch(&Value::Sort(Sort::Prop), &found)),
        })
    }
}

/// Whether the first result of `expr`, an `if` or a `let`, is a dot call on a
/// variable whose type isn't known yet, or a `let`'s name for one. Whether that is
/// a `Bool`, and `expr` then a test, isn't known before the call is made.
fn first_result_waits(cx: &Ctx, expr: &Expr) -> Result<bool> {
    let mut lets: Vec<(&str, &Expr)> = Vec::new();
    let mut at = expr;
    loop {
        at = match at {
            Expr::Bracketed(inner, _) => inner,
            Expr::If { then, .. } => then,
            Expr::Let {
                name,
                ty: None,
                value,
                body,
                ..
            } => {
                lets.push((&name.text, value));
                body
            }
            Expr::Var(name) => {
                // What the value names is from above its own `let`.
                let Some(i) = lets
                    .iter()
                    .rposition(|(bound, _)| *bound == name.text.as_str())
                else {
                    return Ok(false);
                };
                let value = lets[i].1;
                lets.truncate(i);
                value
            }
            Expr::App(f, _) => {
                let mut head = &**f;
                while let Expr::App(f, _) = head {
                    head = f;
                }
                match head {
                    Expr::Field(..) => head,
                    _ => return Ok(false),
                }
            }
            Expr::Field(receiver, ..) => {
                let Expr::Var(name) = &**receiver else {
                    return Ok(false);
                };
                if lets.iter().any(|(bound, _)| *bound == name.text.as_str()) {
                    return Ok(false);
                }
                let Some(level) = cx.lookup(&name.text) else {
                    return Ok(false);
                };
                let ty = force(&cx.g(), cx.types[level].clone())?;
                return Ok(matches!(ty, Value::Neutral(Head::Meta(_), _)));
            }
            _ => return Ok(false),
        };
    }
}

pub(super) fn is_equation_side(cx: &Ctx, expr: &Expr) -> bool {
    let address = std::ptr::from_ref(expr) as usize;
    cx.e.decl.not_coerced.borrow().contains(&address)
}

/// `f`, with a `Bool` not read as a proposition at the expressions whose
/// addresses are `at` ([`Decl::not_coerced`](crate::state::Decl)).
pub(crate) fn without_coercion<T>(
    cx: &mut Ctx,
    at: Vec<usize>,
    f: impl FnOnce(&mut Ctx) -> Result<T>,
) -> Result<T> {
    if at.is_empty() {
        return f(cx);
    }
    let marked = at.len();
    cx.e.decl.not_coerced.borrow_mut().extend(at);
    let result = f(cx);
    let mut marks = cx.e.decl.not_coerced.borrow_mut();
    let kept = marks.len() - marked;
    marks.truncate(kept);
    result
}

/// The results of `expr`, an `if`, `let` or `match`, through the ones
/// nested in them: where an expected proposition is pushed in.
pub(super) fn results(expr: &Expr, out: &mut Vec<usize>) {
    // A work list, in the order of a recursive walk: a block of `let`s nests
    // as deeply as it has lines, which a recursion would follow before any
    // stack check had run.
    let address = |e: &Expr| std::ptr::from_ref(e) as usize;
    let mut work: Vec<(&Expr, bool)> = vec![(expr, false)];
    while let Some((expr, is_result)) = work.pop() {
        if is_result {
            out.push(address(expr));
        }
        match expr {
            Expr::Bracketed(inner, _) => work.push((inner, false)),
            Expr::If {
                then, otherwise, ..
            } => work.extend([(&**otherwise, true), (&**then, true)]),
            Expr::Let { body, .. } => work.push((body, true)),
            Expr::Match { alts, .. } => work.extend(
                alts.iter()
                    .rev()
                    .filter_map(|a| Some((a.body.as_ref()?, true))),
            ),
            _ => {}
        }
    }
}

/// `expr`, an `if`, `let` or `match` checked against `Prop`
/// (`expected`): pushed in, as for any type, unless its results are
/// `Bool`s; then it is a test, and the proposition is the whole test being
/// `True`, as where a type is expected ([`check_type`]), not a test per
/// branch (docs/proposals/bool-operators-in-propositions.md §5, rule 2).
/// `None` for any other expression.
#[inline(never)]
pub(super) fn whole_test(cx: &mut Ctx, expr: &Expr, expected: &Value) -> Result<Option<Term>> {
    // Every check comes here: most expressions have no results to look for,
    // and [`results`]' work list would be an allocation each time.
    if !matches!(
        expr,
        Expr::Bracketed(..) | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
    ) {
        return Ok(None);
    }
    // Only a proposition is looked at, and that is the cheap question: a
    // block of `n` lines would otherwise walk its `n` results at each line.
    if !matches!(force(&cx.g(), expected.clone())?, Value::Sort(Sort::Prop)) {
        return Ok(None);
    }
    let mut at = Vec::new();
    results(expr, &mut at);
    if at.is_empty() {
        return Ok(None);
    }
    if !is_equation_side(cx, expr) && first_result_waits(cx, expr)? {
        let whole = crate::undo::attempt(cx, |cx| {
            let (term, found) = infer(cx, expr)?;
            if matches!(force(&cx.g(), found.clone())?, Value::Sort(Sort::Prop)) {
                return Ok(term);
            }
            match read_once_known(cx, &term, &found)? {
                Some(prop) => Ok(prop),
                None => Err(Diagnostic::error("E-TYPE-MISMATCH", "not a test")),
            }
        })?;
        if whole.is_some() {
            return Ok(whole);
        }
    }
    let pushed = without_coercion(cx, at, |cx| {
        crate::undo::attempt(cx, |cx| check_inner(cx, expr, expected))
    })?;
    if let Some(term) = pushed {
        return Ok(Some(term));
    }
    let whole = crate::undo::attempt(cx, |cx| {
        let (term, found) = infer_test(cx, expr)?;
        match bool_as_prop(cx, expr, &term, &found)? {
            Some(prop) => Ok(prop),
            None => Err(Diagnostic::error("E-TYPE-MISMATCH", "not a test")),
        }
    })?;
    match whole {
        Some(prop) => Ok(Some(prop)),
        // Neither: the error is the one pushing in gives.
        None => check_inner(cx, expr, expected).map(Some),
    }
}

/// [`infer`] of a construct with arms in a proposition's place, where an arm
/// may make the whole a test: an arm that quantifies over values doesn't join it
/// ([`Decl::no_quantified_tests`](crate::state::Decl)).
fn infer_test(cx: &mut Ctx, expr: &Expr) -> Result<(Term, Value)> {
    let e = cx.e;
    let _propositions = crate::state::ScopedCell::set(&e.decl.no_quantified_tests, true);
    infer(cx, expr)
}

pub(super) fn not_a_type(cx: &Ctx, span: Span, ty: &Value) -> Diagnostic {
    let error = Diagnostic::error("E-NOT-A-TYPE", "expected a type").with_label(
        span,
        format!("this has type `{}`, so it isn't a type", cx.show(ty)),
    );
    let is_bool = matches!(force(&cx.g(), ty.clone()),
        Ok(Value::Data(d, _)) if cx.g().env.registry().is_data(Builtin::Bool, d));
    if is_bool {
        // A `Bool` is refused only as a side of an `=` ([`bool_as_prop`]).
        error.with_note(
            "a `Bool` stands for the proposition that it is `True`, but not as a side of `=`, \
             where that would make an equation between propositions: write its `= True` out",
        )
    } else {
        error
    }
}

pub(super) fn infer_j(
    cx: &mut Ctx,
    motive: &Expr,
    base: &Expr,
    proof: &Expr,
) -> Result<(Term, Value)> {
    let g = cx.g();
    let (proof, proof_ty) = infer(cx, proof)?;
    let (proof, proof_ty) = insert(cx, proof, proof_ty)?;
    let Value::Eq(ty, x, y) = force(&g, proof_ty.clone())? else {
        if matches!(
            force(&g, proof_ty.clone())?,
            Value::Neutral(Head::Meta(_), _)
        ) {
            // `(byComputing: 0.5 = 0.5)`: the type of a literal waits for
            // the rest of the declaration, so the equation's type isn't
            // known yet, though the argument is written as an equation.
            return Err(cx
                .error(
                    "E-TYPE-MISMATCH",
                    "`J` can't tell what equation its last argument proves",
                    "its type isn't known yet: a literal in it has no type so far",
                )
                .with_note(
                    "a number literal's type waits for the rest of the declaration (a decimal \
                     with nothing saying is a `Rat`), but `J` needs the equation's type now: \
                     ascribe a type to a literal, `(0.5: Float)`",
                ));
        }
        return Err(cx.error(
            "E-TYPE-MISMATCH",
            "`J` needs a proof of an equation",
            format!("its last argument has type `{}`", cx.show(&proof_ty)),
        ));
    };
    let Expr::Lam(names, body, _) = motive else {
        return Err(motive_error(cx));
    };
    let [y_name, p_name] = &names[..] else {
        return Err(motive_error(cx));
    };
    let mark = cx.mark();
    let level = cx.level();
    cx.bind(&y_name.text, (*ty).clone());
    cx.bind(
        &p_name.text,
        Value::Eq(ty.clone(), x.clone(), Rc::new(cx.env[level].clone()).into()),
    );
    let result = check_type(cx, body);
    cx.reset(mark);
    let (body, _) = result?;
    let motive = Term::Lam(
        y_name.text.as_str().into(),
        Icit::Explicit,
        Rc::new(Term::Lam(
            p_name.text.as_str().into(),
            Icit::Explicit,
            Rc::new(body),
            ProofMark::Unknown,
        )),
        ProofMark::Unknown,
    );
    let motive_value = cx.eval(&motive)?;
    let base_ty = apply(
        &g,
        apply(&g, motive_value.clone(), (*x).clone())?,
        Value::Refl,
    )?;
    let base = check(cx, base, &base_ty)?;
    let proof_value = cx.eval(&proof)?;
    let result = apply(&g, apply(&g, motive_value, (*y).clone())?, proof_value)?;
    Ok((
        Term::J(
            Rc::new(motive),
            Rc::new(base),
            Rc::new(proof),
            ProofMark::Unknown,
        ),
        result,
    ))
}

pub(super) fn motive_error(cx: &Ctx) -> Diagnostic {
    Diagnostic::cannot_infer("the first argument of `J` must be a function of two arguments")
        .with_label(cx.span, "write it as `y p => …`")
}

/// `Nat`, which numbers need.
pub(crate) fn nat(cx: &Ctx) -> Result<DataId> {
    cx.e.kernel.env.builtins().nat.ok_or_else(|| {
        Diagnostic::unknown_name("numbers need the prelude's `Nat`").with_label(cx.span, "here")
    })
}

/// Arguments as written, for [`apply_args`].
pub(crate) fn args_of(exprs: &[Expr]) -> Vec<Arg<'_>> {
    exprs.iter().map(arg_of).collect()
}
