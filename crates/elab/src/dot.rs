//! Dot notation by type (docs/proposals/namespaces.md §4.8): `e.f a` is
//! `T.f e a`, with `e` as `T.f`'s first explicit argument (D303, "the value
//! goes first"), where `T` is found from `e`'s type. If that parameter isn't
//! a `T`, it's an error (D306), not a search for a later one. A record's field is the special case
//! where `T.f` is its generated projection.
//!
//! The namespace comes from the **type-head view** of `e`'s type *as
//! written* (a term), not of its value, since evaluation unfolds nicknames
//! like `Price = Nat` at once: `p : Price` tries `Price.show` and then
//! `Nat.show`. An inferred type keeps the nickname where it came from one
//! (a glued call), so `codes.map (code => code.f)` with `codes: List Code`
//! tries `Code.f` too.

use std::cell::Cell;
use std::rc::Rc;

use stitchwort_core::partial::Primitive;
use stitchwort_core::pretty::Declaration;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Head, eval, force, force_solved};
use stitchwort_core::{DataId, DefId, Ev, Icit, Sort, Term, Value};
use stitchwort_syntax::ast::{
    Bracket, Expr, Name as AstName, NodeId, NodeKey, SECTION, generator_method,
};
use stitchwort_syntax::{Diagnostic, Kind, Span};

use crate::bound_names::{self, Known, Stands};
use crate::check::{
    Arg, Ctx, Result, apply_args, implicit_arg_for_call, infer, insert, next_argument, note_origin,
};
use crate::named::Slot;
use crate::queue::TestPlace;
use crate::reads::Ask;
use crate::{Global, scope};

/// A variable's type as written.
#[derive(Clone, Debug)]
pub(crate) enum Written {
    /// A term in the context of the variables before the one it's the type
    /// of, whose values are read from the context where it's used (so a case
    /// branch's refinements apply).
    Here(Rc<Term>),
    /// A term with the values of its free variables (levels).
    With(Rc<Term>, Vec<Value>),
}

/// Where the type-head view has got to: a type as written, with the values
/// of its free variables, or a value (once a case tree has run, or where
/// nothing was written).
#[derive(Clone)]
enum Ty {
    Term(Rc<Term>, Vec<Value>),
    Value(Value),
}

/// A head the view can find a namespace from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TyHead {
    Data(DataId),
    /// A folded definition: a nickname, or an application of a type-level
    /// function.
    Def(DefId),
    /// The built-in equality, `x = y`: namespace `Eq`.
    Eq,
    /// A function type, dependent or not, with or without abilities:
    /// namespace `Function` (D3859), so `f.uncurry` is `Function.uncurry f`.
    Function,
}

/// One step of the view.
enum Step {
    /// A namespace to try. For a definition, the type at this step, to
    /// unfold if the namespace has nothing.
    Head(TyHead, Option<Ty>),
    /// An unsolved metavariable, at the type's head.
    Unknown(usize),
    /// No namespace: what the type is instead.
    Nothing(&'static str),
}

/// What a type is, without unfolding a definition at its head.
fn step(g: &Ev, ty: Ty) -> Result<Step> {
    let (term, env) = match ty {
        Ty::Value(v) => return step_value(g, v),
        Ty::Term(term, env) => (term, env),
    };
    let stripped = strip(&term);
    let (head, args) = stripped.spine();
    match head {
        Term::Data(d, _) if args.is_empty() => Ok(Step::Head(TyHead::Data(*d), None)),
        Term::Eq(..) if args.is_empty() => Ok(Step::Head(TyHead::Eq, None)),
        Term::Pi(..) if args.is_empty() => Ok(Step::Head(TyHead::Function, None)),
        Term::Sort(_) if args.is_empty() => Ok(Step::Nothing("a type")),
        Term::Def(id) => Ok(Step::Head(TyHead::Def(*id), Some(Ty::Term(term, env)))),
        _ => step_value(g, eval(g, &env, &term)?),
    }
}

fn step_value(g: &Ev, value: Value) -> Result<Step> {
    // A glued call is a definition as written (`Code`, kept while gluing),
    // say an inferred type that came from one: try its namespace before
    // unfolding it.
    let value = force_solved(g, value)?;
    if let Value::Call(id, spine, _) = &value
        && !stitchwort_core::value::is_call_field(spine)
    {
        return Ok(Step::Head(TyHead::Def(*id), Some(Ty::Value(value))));
    }
    Ok(match force(g, value)? {
        Value::Data(d, _) => Step::Head(TyHead::Data(d), None),
        Value::Eq(..) => Step::Head(TyHead::Eq, None),
        Value::Neutral(Head::Def(id), _) => Step::Head(TyHead::Def(id), None),
        Value::Neutral(Head::Meta(m), _) => Step::Unknown(m),
        Value::Neutral(Head::Var(_, _, _), _) => Step::Nothing("a type variable"),
        Value::Pi(..) => Step::Head(TyHead::Function, None),
        Value::Sort(_) => Step::Nothing("a type"),
        _ => Step::Nothing("not a type"),
    })
}

/// Unfolds the definition `id` at the head of `ty` once: by substituting
/// its arguments into its body if that's not a case tree, or else by
/// running it. `None` if it can't unfold (it's stuck, say on a variable).
fn unfold(g: &Ev, id: DefId, ty: Option<Ty>) -> Result<Option<Ty>> {
    let (term, env) = match ty {
        // A glued call unfolds by forcing.
        Some(Ty::Value(value @ Value::Call(..))) => {
            return Ok(Some(Ty::Value(force(g, value)?)));
        }
        // A value is already as unfolded as evaluation could make it.
        None | Some(Ty::Value(_)) => return Ok(None),
        Some(Ty::Term(term, env)) => (term, env),
    };
    let stripped = strip(&term);
    let (_, args) = stripped.spine();
    let def = g.def(id);
    // Not an opaque definition's hidden body
    // (docs/proposals/opaque-definitions.md §6.4).
    if let Some(body) = stitchwort_core::value::body_seen(g, id)
        && def.arity() == args.len()
    {
        let inner = Term::peel_lams_rc(body, def.arity());
        if !matches!(inner.strip_loc(), Term::Case(..) | Term::NumCase(..)) {
            let mut values = Vec::new();
            for arg in &args {
                values.push(eval(g, &env, arg)?);
            }
            return Ok(Some(Ty::Term(inner, values)));
        }
    }
    let value = force(g, eval(g, &env, &term)?)?;
    Ok(match &value {
        Value::Neutral(Head::Def(i), _) if *i == id => None,
        _ => Some(Ty::Value(value)),
    })
}

/// `term` without locations, annotations or a meaningless outer wrapper.
fn strip(term: &Rc<Term>) -> Rc<Term> {
    let mut t = term.clone();
    loop {
        match &*t {
            Term::Loc(_, inner) => t = inner.clone(),
            Term::Ann(inner, _) => t = inner.clone(),
            _ => return t,
        }
    }
}

/// Every head the view goes through, from `ty`: for finding a function's
/// receiver parameter. Stops at the first head with no namespace, or one
/// already seen.
fn heads(g: &Ev, mut ty: Ty) -> Result<Vec<TyHead>> {
    let mut out = Vec::new();
    loop {
        match step(g, ty)? {
            Step::Head(h, at) => {
                if out.contains(&h) {
                    return Ok(out);
                }
                out.push(h);
                match h {
                    TyHead::Def(id) => match unfold(g, id, at)? {
                        Some(next) => ty = next,
                        None => return Ok(out),
                    },
                    _ => return Ok(out),
                }
            }
            Step::Unknown(_) | Step::Nothing(_) => return Ok(out),
        }
    }
}

/// The type `term` (elaborated here) was checked or inferred at, as
/// written, if that's known: an annotation, a variable's declared type, or
/// a function's declared result type, instantiated.
fn written_type(cx: &Ctx, term: &Term) -> Result<Option<Ty>> {
    let g = cx.g();
    let stripped = term.strip_loc();
    if let Term::Ann(_, ty) = stripped {
        return Ok(Some(Ty::Term(ty.clone(), cx.env.clone())));
    }
    let (head, args) = stripped.spine();
    let (mut ty, mut env) = match head {
        Term::Var(ix) => {
            let level = cx.level() - 1 - ix;
            match &cx.written[level] {
                Some(Written::Here(t)) => (t.clone(), cx.env[..level].to_vec()),
                Some(Written::With(t, env)) => (t.clone(), env.clone()),
                None => return Ok(None),
            }
        }
        Term::Def(id) => (Rc::new(g.def(*id).ty().clone()), Vec::new()),
        _ => return Ok(None),
    };
    for arg in args {
        let Term::Pi(_, _, _, cod, _) = ty.strip_loc() else {
            return Ok(None);
        };
        let cod = cod.clone();
        // An argument the rest of the type doesn't mention isn't evaluated:
        // evaluating a long chain of calls at every level is exponential.
        env.push(if cod.mentions(0) {
            cx.eval(arg)?
        } else {
            stitchwort_core::value::unused()
        });
        ty = cod;
    }
    Ok(Some(Ty::Term(ty, env)))
}

/// [`written_type`] as a term with the values of its free variables, for
/// the Bool reader (`reading.rs`), which looks for a test's function in it.
pub(crate) fn written_type_term(cx: &Ctx, term: &Term) -> Result<Option<(Rc<Term>, Vec<Value>)>> {
    Ok(match written_type(cx, term)? {
        Some(Ty::Term(t, env)) => Some((t, env)),
        _ => None,
    })
}

/// The type of the variable at `level` as written, with the values of its
/// free variables, if known.
pub(crate) fn written_at(cx: &Ctx, level: usize) -> Option<(Rc<Term>, Vec<Value>)> {
    match &cx.written[level] {
        Some(Written::Here(t)) => Some((t.clone(), cx.env[..level].to_vec())),
        Some(Written::With(t, env)) => Some((t.clone(), env.clone())),
        None => None,
    }
}

/// The name noted for the unknown `ty` is, or was solved through
/// (`Elaborator::meta_names`): `Counts` for a lambda parameter's type solved with
/// `List Nat` where a `Counts` was expected (SW-858, D2092). Only while it
/// is the same type as `ty`'s solution, so a stale note never moves a
/// lookup to another namespace.
pub(crate) fn meta_name(cx: &Ctx, ty: &Value) -> Result<Option<Value>> {
    meta_name_in(cx.e, cx.level(), ty)
}

/// [`meta_name`] with `level` variables in scope.
pub(crate) fn meta_name_in(
    e: &crate::Elaborator,
    level: usize,
    ty: &Value,
) -> Result<Option<Value>> {
    if e.attempt.meta_names.borrow().is_empty() {
        return Ok(None);
    }
    let g = &e.ev();
    let mut value = ty.clone();
    let name = loop {
        let Value::Neutral(Head::Meta(m), spine) = &value else {
            return Ok(None);
        };
        let noted = (e.attempt.meta_names.borrow().iter().rev())
            .find(|(n, _)| n == m)
            .map(|(_, name)| name.clone());
        if let Some(name) = noted {
            break name;
        }
        let Some(solution) = g.meta_solution(*m) else {
            return Ok(None);
        };
        let mut applied = solution;
        for elim in spine.iter() {
            let stitchwort_core::value::Elim::App(arg, icit) = elim else {
                return Ok(None);
            };
            applied = stitchwort_core::value::apply_icit(g, applied, arg.clone(), *icit)?;
        }
        value = applied;
    };
    let same =
        stitchwort_core::value::conv(g, level, &force(g, name.clone())?, &force(g, ty.clone())?);
    Ok(matches!(same, Ok(true)).then_some(name))
}

/// Where the type-head view of a receiver starts: its type as written, else
/// a name noted for it ([`meta_name`]), else its type.
fn view_start(cx: &Ctx, rterm: &Term, rty: &Value) -> Result<Ty> {
    if let Some(ty) = written_type(cx, rterm)? {
        return Ok(ty);
    }
    Ok(Ty::Value(
        meta_name(cx, rty)?.unwrap_or_else(|| rty.clone()),
    ))
}

/// What `term`'s type is as written, to record for a variable bound to it
/// (a `let`), if known.
pub(crate) fn written_of(cx: &Ctx, term: &Term) -> Result<Option<Written>> {
    Ok(match written_type(cx, term)? {
        Some(Ty::Term(t, env)) => Some(Written::With(t, env)),
        _ => None,
    })
}

/// The key of the namespace `h` stands for.
/// The namespace dot notation looks in for a value of the type `global`
/// names, if it is a type with one: a data type, or a definition of a type
/// (`def Grid: Type`, a function returning one). The qualifier of a local
/// method (`local::define`).
pub(crate) fn global_namespace(cx: &Ctx, global: Global) -> Option<String> {
    match global {
        Global::Data(d) => Some(namespace(cx, TyHead::Data(d))),
        Global::Def(id) if cx.e.is_type_former(global) => Some(namespace(cx, TyHead::Def(id))),
        _ => None,
    }
}

/// For `(a < b).toText`, where `a < b` is a proposition that can be decided and
/// `Bool` has the method: how to call it.
fn of_bool_note(cx: &Ctx, recv: &Expr, field: &AstName) -> Option<String> {
    use stitchwort_core::registry::Builtin;
    let bool = crate::check::builtin_data(cx, Builtin::Bool).ok()?;
    let key = format!("{}.{}", namespace(cx, TyHead::Data(bool)), field.text);
    let Some((Global::Def(_), _)) = cx.e.scope.get(&key) else {
        return None;
    };
    let mut kept = cx.kept().open(cx.e, recv.span());
    let (term, ty) = crate::undo::for_a_hint(&mut kept, |cx| {
        Ok(crate::undo::only_to_say(cx, |cx| {
            crate::check::infer(cx, recv).ok()
        }))
    })
    .ok()
    .flatten()
    .flatten()?;
    let proposition = matches!(ty, Value::Sort(stitchwort_core::Sort::Prop));
    (proposition && crate::interfaces::decided(cx, &term)).then(|| {
        format!(
            "a comparison is a proposition unless a `Bool` is asked for, and `.{0}` is the \
             `Bool`'s: write it with its type, as in `(a < b: Bool).{0}`",
            field.text
        )
    })
}

fn namespace(cx: &Ctx, h: TyHead) -> String {
    match h {
        TyHead::Data(d) => cx.e.data_key(d),
        TyHead::Def(id) => {
            let def = cx.g().def(id);
            if def.path().starts_with("Std.") {
                def.path().to_string()
            } else {
                def.name().to_string()
            }
        }
        TyHead::Eq => format!("{}.Eq", scope::STD),
        TyHead::Function => format!("{}.Function", scope::STD),
    }
}

/// `e`, the error of `expr`, with a note if `expr` calls a method of a type
/// alias that hides one of the type it stands for
/// ([`other_method_note`]).
pub(crate) fn with_other_method(cx: &Ctx, expr: &Expr, e: Diagnostic) -> Diagnostic {
    let (head, args) = crate::check::spine(expr);
    match head {
        Expr::Field(recv, field, _) => {
            with_other_method_of(cx, recv, field, &args, Some(expr.span()), e)
        }
        // `routes.find` written with a local is one name.
        Expr::Var(name) => {
            let Some((local, method)) = name.text.rsplit_once('.') else {
                return e;
            };
            if cx.lookup(&name.text).is_some() || cx.lookup(local).is_none() {
                return e;
            }
            let part = |text: &str| AstName {
                text: text.into(),
                span: name.span,
            };
            let recv = Expr::Var(part(local));
            with_other_method_of(cx, &recv, &part(method), &args, Some(expr.span()), e)
        }
        _ => e,
    }
}

/// [`with_other_method`] for `recv.field args`, which is all of `whole` where
/// that is given.
#[inline(never)]
fn with_other_method_of(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
    whole: Option<Span>,
    e: Diagnostic,
) -> Diagnostic {
    // About one whole argument, or the call: not something inside an
    // argument, nor an error with a cause of its own (an unknown name). A
    // mismatch has no kind.
    let about = e.labels.first().is_some_and(|l| {
        whole == Some(l.span)
            || (args.iter()).any(
                |a| matches!(a, Arg::Explicit(a) | Arg::NamedExplicit(_, a) if a.span() == l.span),
            )
    });
    if e.kind != Kind::Other || !about || e.has_method_note() {
        return e;
    }
    match other_method_note(cx, recv, field) {
        Ok(Some(note)) => e.with_method_note(note),
        _ => e,
    }
}

/// Where `recv.field` is a function of a type alias, and the type the alias
/// stands for has one of that name too (`Http.Routes.find`, where an
/// `Http.Routes e` is a list of routes): which it is, and how to write the
/// other.
fn other_method_note(cx: &Ctx, recv: &Expr, field: &AstName) -> Result<Option<String>> {
    let Some(ty) = receiver_type(cx, recv, 8)? else {
        return Ok(None);
    };
    let Some((owner @ TyHead::Def(alias), f)) = find_quietly(cx, recv, field, ty) else {
        return Ok(None);
    };
    let g = cx.g();
    if !is_alias(&g, alias) {
        return Ok(None);
    }
    let Some(body) = stitchwort_core::value::body_seen(&g, alias) else {
        return Ok(None);
    };
    let arity = g.def(alias).arity();
    let env: Vec<Value> = (0..arity)
        .map(|k| Value::var_unmarked(cx.level() + k))
        .collect();
    for behind in heads(&g, Ty::Term(Term::peel_lams_rc(body, arity), env))? {
        let key = format!("{}.{}", namespace(cx, behind), field.text);
        let Some((Global::Def(other), _)) = cx.e.scope.get(&key) else {
            continue;
        };
        if other == f || receiver_place(cx, &params(&g, other), behind)?.is_none() {
            continue;
        }
        let this = format!("{}.{}", namespace(cx, owner), field.text);
        let (this, other) = (scope::display(&this), scope::display(&key));
        let receiver = match dotted(recv) {
            Some((name, _)) if !name.contains('%') && name != SECTION => name,
            _ => "(…)".to_string(),
        };
        return Ok(Some(format!(
            "`.{}` here is `{this}`, not `{other}`: a type's own functions come before those \
             of the type it stands for. For the other, write `{other} {receiver} …`",
            field.text
        )));
    }
    Ok(None)
}

/// How to show the receiver in messages.
fn shown(recv: &Expr) -> String {
    match recv {
        Expr::Var(n) if n.text == SECTION => "the section's argument".to_string(),
        Expr::Field(e, f, _) if matches!(&**e, Expr::Var(n) if n.text == SECTION) => {
            format!("`.{}`", f.text)
        }
        Expr::Var(n) if written(n) => format!("`{}`", n.text),
        Expr::Field(e, f, _) => match &**e {
            Expr::Var(n) if written(n) => format!("`{}.{}`", n.text, f.text),
            _ => "the value".to_string(),
        },
        _ => "the value".to_string(),
    }
}

/// Whether a variable is one the program wrote, not one elaboration made up
/// (`%N`, a value `|>` or an effect's stage bound, or a section's argument),
/// so that a message can show it.
fn written(name: &AstName) -> bool {
    !name.text.starts_with('%')
}

/// `recv.field args`: dot notation, or a field. Where the receiver's type
/// view meets an unknown before a namespace with `field`, the call waits
/// for it (K2).
pub(crate) fn infer_dot(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
) -> Result<(Term, Value)> {
    probe_members(cx, recv, field);
    let done = dot_or_block(cx, recv, field, args);
    match done.map_err(|e| with_other_method_of(cx, recv, field, args, None, e))? {
        Dotted::Done(term, ty) => Ok((term, ty)),
        Dotted::Blocked(blocked) => queue_call(cx, recv, field, args, Route::Dot, blocked),
    }
}

/// A dot call elaborated, or stopped where its receiver's type view met an
/// unknown.
enum Dotted {
    Done(Term, Value),
    Blocked(Box<Blocked>),
}

/// A dot call stopped at an unknown.
struct Blocked {
    /// The state before its receiver was elaborated.
    before: crate::undo::Snapshot,
    /// The unknown the view met.
    blocker: usize,
    /// The receiver, elaborated, with its implicit arguments inserted.
    receiver: (Term, Value),
    /// The error the call gives if it can't wait.
    error: Diagnostic,
}

/// `a.b.c` written as a name, and where it starts, if `e` is one.
fn dotted(e: &Expr) -> Option<(String, stitchwort_syntax::Span)> {
    match e {
        Expr::Var(n) => Some((n.text.to_string(), n.span)),
        Expr::Field(inner, f, _) => {
            let (written, span) = dotted(inner)?;
            Some((format!("{written}.{}", f.text), span))
        }
        _ => None,
    }
}

/// [`infer_dot`], with a stop at an unknown left to the caller.
fn dot_or_block(cx: &mut Ctx, recv: &Expr, field: &AstName, args: &[Arg]) -> Result<Dotted> {
    dot_or_block_knowing(cx, recv, field, args, None)
}

/// [`dot_or_block`], where the receiver is known to fail with an error if
/// that is given.
fn dot_or_block_knowing(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
    fails: Option<Box<FailedReceiver>>,
) -> Result<Dotted> {
    no_time(cx, recv, field)?;
    if field.text == crate::time::COST_SUFFIX
        && let Some((written, span)) = dotted(recv)
    {
        let name = AstName {
            text: format!("{written}.{}", field.text),
            span: span.to(field.span),
        };
        if let Some(cost) = crate::method_cost::infer(cx, &name) {
            let (term, ty) = crate::check::apply_args(cx, cost?, args)?;
            return Ok(Dotted::Done(term, ty));
        }
    }
    if let Some((key, id)) = helper_keyed(cx, recv, field) {
        if let Some(owner) = cx.e.proof_private_elsewhere(&key) {
            let span = dotted(recv).map_or(field.span, |(_, span)| span.to(field.span));
            return Err(cx.e.proof_private_error(span, &key, owner));
        }
        if let Some((f, home)) = cx.e.sealed_equation(id) {
            let span = dotted(recv).map_or(field.span, |(_, span)| span.to(field.span));
            return Err(cx.e.unfold_sealed_error(f, &home, span));
        }
        cx.e.note_dot(field, id);
        // `f.eq2`: the `f` is a use of the definition, which renaming it
        // must find. So is that of `f.eq.stops`.
        if let Some((written, _)) = dotted(recv) {
            cx.e.note_longest(&AstName {
                text: written,
                span: recv.span(),
            });
        }
        let head = (Term::Def(id), crate::kernel::def_ty(&cx.g(), id)?);
        let (term, ty) = crate::check::apply_args(cx, head, args)?;
        return Ok(Dotted::Done(term, ty));
    }
    // A branch's equation (`f.eq2.ifTrue`) that wasn't generated: why, not
    // a dot call on `f.eq2`.
    if let Expr::Field(..) = recv
        && let Some((written, span)) = dotted(recv)
        && let Some(d) = crate::equations::no_equation(
            cx.e,
            &AstName {
                text: format!("{written}.{}", field.text),
                span: span.to(field.span),
            },
        )
    {
        return Err(d);
    }
    let before = crate::undo::Snapshot::take(cx);
    let receiver = crate::unavoidable::receiver(cx, recv)?;
    let inferred = match fails {
        Some(failed) => Err(failed.again(cx)),
        None => infer_receiver(cx, recv, field),
    };
    let (rterm, rty) = inferred.map_err(|e| match &receiver {
        Some(receiver) => receiver.failed(cx, recv, e),
        None => e,
    })?;
    let (rterm, rty) = insert(cx, rterm, rty)?;
    let done = match dot_on(cx, recv, field, args, rterm.clone(), rty.clone()) {
        Err(e) if !crate::undo::fatal(&e) => {
            let in_every_way = of_signed_data(cx, recv, field, &rty)?;
            if (receiver.is_some() || in_every_way) && lacks_member(cx, recv, field, &rterm, &rty)?
            {
                if in_every_way {
                    return Err(e.with_certain());
                }
                if let Some(receiver) = &receiver {
                    return Err(receiver.lacks_member(cx, recv, &rterm, &rty, e)?);
                }
            }
            return Err(e);
        }
        done => done?,
    };
    Ok(match done {
        Ok((term, ty)) => Dotted::Done(term, ty),
        Err((blocker, error)) => Dotted::Blocked(Box::new(Blocked {
            before,
            blocker,
            receiver: (rterm, rty),
            error,
        })),
    })
}

/// Whether the receiver `recv`, of type `rty`, is of that data type in every
/// way of checking the declaration, as a signature says so ([`Signed`]). Its
/// functions are those in scope, the same in every way, so one that it lacks
/// ([`lacks_member`]) it lacks in all of them, and the error is certain
/// (SW-8849): trying the others took `noticedKeeps`, a proof of 40 lines, 476
/// million steps.
///
/// Not where the type is only worked out: `x => x.stock` may be wrong in one
/// way and right in the next, which has `x` of another type.
///
/// A receiver that may perform what a function given to it does, `xs.map f`, is
/// a computation in another way, whose type has functions of its own and is
/// that of a parameter some take. So it counts only if nothing in scope is
/// called `field`, whatever its type (SW-9297).
///
/// [`Signed`]: crate::signature_types::Signed
fn of_signed_data(cx: &Ctx, recv: &Expr, field: &AstName, rty: &Value) -> Result<bool> {
    let Value::Data(found, _) = force(&cx.g(), rty.clone())? else {
        return Ok(false);
    };
    let signed = signed_receiver(cx, recv)?;
    Ok(match signed.and_then(|signed| signed.data_or_result(cx)) {
        Some((d, performing)) => d == found && !(performing && named_anywhere(cx, &field.text)),
        None => false,
    })
}

/// Whether any function, field or local method in scope is called `field`.
fn named_anywhere(cx: &Ctx, field: &str) -> bool {
    // Only a failing declaration asks.
    let global = crate::reads::for_diagnostic(|| {
        (cx.e.scope.keys()).any(|key| key.rsplit('.').next() == Some(field))
    });
    global || cx.has_local_method(field)
}

/// What a signature says of `expr`'s type, where `expr` may be a dot call too,
/// `p.one` or `xs.map f`: one on a receiver of a data type by signature, of a
/// function in that type's own namespace that takes it first. The type's own
/// functions are looked at before all others, so it is that function in every
/// way of checking the declaration.
fn signed_receiver(cx: &Ctx, expr: &Expr) -> Result<Option<crate::signature_types::Signed>> {
    use crate::signature_types::{Signed, call};
    let mut calls = Vec::new();
    let mut expr = expr;
    let mut signed = loop {
        if let Some(signed) = Signed::of(cx, expr)? {
            break signed;
        }
        let (Expr::Field(recv, field, _), Some(arguments)) = call(expr) else {
            return Ok(None);
        };
        calls.push((recv, field, arguments));
        expr = recv;
    };
    for (recv, field, arguments) in calls.into_iter().rev() {
        let Some(d) = signed.data(cx) else {
            return Ok(None);
        };
        let ns = namespace(cx, TyHead::Data(d));
        let key = format!("{ns}.{}", field.text);
        if generator_method(&field.text).is_some()
            || crate::arrow_bind::is_bind(field)
            || field.text == "read"
            || helper(cx, recv, field).is_some()
            || cx.local_method(&ns, &field.text)?.is_some()
            || cx.e.tables.interfaces.contains_key(&d)
            || cx.e.tables.helper_keys.contains_key(&key)
        {
            return Ok(None);
        }
        let Some((Global::Def(id), _)) = cx.e.scope.get(&key) else {
            return Ok(None);
        };
        if receiver_place(cx, &params(&cx.g(), id), TyHead::Data(d))?.is_none() {
            return Ok(None);
        }
        signed = Signed::call_of(id, arguments + 1);
    }
    Ok(Some(signed))
}

/// Whether `recv.field`, whose receiver is `rterm` of type `rty`, fails
/// because no function is found for it, and not in what is done with one. Only
/// for a data type: a test fact is looked at as what it reads as too
/// ([`dot_on_reading`]).
fn lacks_member(cx: &Ctx, recv: &Expr, field: &AstName, rterm: &Term, rty: &Value) -> Result<bool> {
    if generator_method(&field.text).is_some()
        || !matches!(force(&cx.g(), rty.clone())?, Value::Data(..))
    {
        return Ok(false);
    }
    let start = view_start(cx, rterm, rty)?;
    Ok(find_or_block_with(cx, recv, field, start, true, true).is_err())
}

/// The dot call once its receiver is elaborated: its term and type, or the
/// unknown its type view met and the error that is.
fn dot_on(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
    rterm: Term,
    rty: Value,
) -> Result<std::result::Result<(Term, Value), (usize, Diagnostic)>> {
    dot_on_reading(cx, recv, field, args, rterm, rty, true)
}

/// [`dot_on`], looking `field` up on what a test fact reads as when it has
/// no such field itself, if `through_reading`.
fn dot_on_reading(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
    rterm: Term,
    rty: Value,
    through_reading: bool,
) -> Result<std::result::Result<(Term, Value), (usize, Diagnostic)>> {
    // `h.read`: a test fact as the proposition its test reads as
    // (docs/proposals/bool-as-proposition.md §6.8).
    if field.text == "read"
        && let Some(head) = crate::reading::dot_read(cx, &rterm, &rty, field.span)?
    {
        let written = Span {
            start: recv.span().start,
            ..field.span
        };
        crate::build::note_read(cx, written);
        let head = match args {
            [] => head,
            _ => crate::reading::as_function(cx, head)?,
        };
        return Ok(Ok(crate::check::apply_args(cx, head, args)?));
    }
    let (rterm, rty) = match generator_method(&field.text) {
        Some(_) => through_to_list(cx, recv, rterm, rty)?,
        None => (rterm, rty),
    };
    let start = view_start(cx, &rterm, &rty)?;
    // A test fact's reading is tried before the aliases' functions
    // (docs/proposals/alias-dot-lookup.md §5), so an alias can't change
    // which `.left` a fact means. The first look is quiet then: the error
    // that is reported comes from the last.
    let lookup = find_or_block_with(
        cx,
        recv,
        field,
        start.clone(),
        through_reading,
        !through_reading,
    );
    let (owner, f, key) = match lookup {
        Ok(Lookup::Found(owner, f, key)) => (owner, f, key),
        Ok(Lookup::Blocked(blocker, error)) => return Ok(Err((blocker, error))),
        Ok(Lookup::Method(method)) => {
            return method_bind(cx, recv, field, args, method, rterm, rty);
        }
        Ok(Lookup::Local(term, ty, at)) => {
            cx.e.note_local_method(field, at);
            return local_method_call(cx, recv, field, args, (term, ty), rterm, rty);
        }
        // A field of a test fact is the field of what it reads as: `h.left`
        // is `h.read.left` (§6.6), once. If the reading has no such field
        // either, the error is the fact's own.
        Err(e) if through_reading && e.is_unknown_field() => {
            let before = crate::undo::Snapshot::take(cx);
            if let Some((term, ty)) = crate::reading::read_fact(cx, &rterm, &rty)? {
                match dot_on_reading(cx, recv, field, args, term, ty, false) {
                    Err(again) if again.is_unknown_field() => before.restore(cx),
                    result => return result,
                }
            } else {
                before.restore(cx);
            }
            let e = match find_or_block(cx, recv, field, start) {
                Ok(Lookup::Found(owner, f, key)) => {
                    return dot_found(cx, recv, field, args, rterm, rty, owner, f, key);
                }
                Ok(Lookup::Blocked(blocker, error)) => return Ok(Err((blocker, error))),
                Ok(Lookup::Method(method)) => {
                    return method_bind(cx, recv, field, args, method, rterm, rty);
                }
                Ok(Lookup::Local(term, ty, at)) => {
                    cx.e.note_local_method(field, at);
                    return local_method_call(cx, recv, field, args, (term, ty), rterm, rty);
                }
                Err(e) if !e.is_unknown_field() => return Err(e),
                Err(e) => e,
            };
            let waiting = crate::reading::waiting_note(&cx.g(), cx.e, &rty)?;
            return Err(match waiting {
                Some(note) => e.with_note(note),
                None => e,
            });
        }
        Err(e) => return Err(e),
    };
    dot_found(cx, recv, field, args, rterm, rty, owner, f, key)
}

/// `let p <- e` as `Monad.flatMap e (p => rest)`, `method` being
/// `Monad.flatMap`: its dictionary is found as any method call's, and the
/// rest is checked against the interface's pure field type.
fn method_bind(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
    method: DefId,
    rterm: Term,
    rty: Value,
) -> Result<std::result::Result<(Term, Value), (usize, Diagnostic)>> {
    cx.e.note_dot(field, method);
    let piped = crate::check::Piped {
        term: crate::check::without_inferred_annotation(recv, rterm),
        ty: rty,
        span: recv.span(),
        origin: crate::check::PipeOrigin::Dot,
    };
    let all: Vec<Arg> = std::iter::once(Arg::Piped(&piped))
        .chain(args.iter().copied())
        .collect();
    let head = (Term::Def(method), crate::kernel::def_ty(&cx.g(), method)?);
    let (term, ty) = apply_args(cx, head, &all).map_err(crate::arrow_bind::pure_rest_note)?;
    let own = crate::check::own_dictionaries(&term);
    Ok(Ok((term, crate::check::found_dictionaries(cx, &own, ty)?)))
}

/// `recv.field args` where `.field` is the local method `head`
/// (docs/proposals/local-methods.md): `head recv args`, the receiver its
/// first explicit argument.
fn local_method_call(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
    head: (Term, Value),
    rterm: Term,
    rty: Value,
) -> Result<std::result::Result<(Term, Value), (usize, Diagnostic)>> {
    cx.e.note_local(cx, field, &head.1);
    let piped = crate::check::Piped {
        term: crate::check::without_inferred_annotation(recv, rterm),
        ty: rty,
        span: recv.span(),
        origin: crate::check::PipeOrigin::Dot,
    };
    let all: Vec<Arg> = std::iter::once(Arg::Piped(&piped))
        .chain(args.iter().copied())
        .collect();
    Ok(Ok(crate::check::apply_named_head(
        cx, head, &all, true, field.span,
    )?))
}

/// [`dot_on_reading`] once `.field` is found to be `f`, in `owner`'s
/// namespace.
#[allow(clippy::too_many_arguments)]
fn dot_found(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
    rterm: Term,
    rty: Value,
    owner: TyHead,
    f: DefId,
    key: String,
) -> Result<std::result::Result<(Term, Value), (usize, Diagnostic)>> {
    cx.e.note_dot(field, f);
    note_left_out(cx, field, f, args)?;
    // A recursive call of a definition with `decreasing` passes its proof
    // by name, which only the prefix form takes.
    if cx.decreasing_rec(Some(f)).is_some() {
        let proof_given = args
            .iter()
            .any(|a| matches!(a, Arg::Named(name, _) if &*name.text == "decreasing"));
        let label = if proof_given {
            "a recursive call with `[decreasing := …]` is written in prefix form"
        } else {
            "written this way, its measure can't be checked: `decreasing` follows recursive \
             calls in prefix form"
        };
        return Err(cx.error(
            "E-DECREASING",
            format!(
                "write this recursive call as `{} …`, not with a dot",
                cx.g().def(f).name()
            ),
            label,
        ));
    }
    // The call's implicit arguments are made here, not by `apply_args`, so
    // its dictionaries are found here (`check::found_dictionaries`).
    let (term, ty) = call(cx, recv, field, owner, f, &key, rterm, rty, args)?;
    let own = crate::check::own_dictionaries(&term);
    Ok(Ok((term, crate::check::found_dictionaries(cx, &own, ty)?)))
}

/// The `List` function a comprehension generator's method `field` calls
/// (`ast::generator_method`), whatever the receiver's type: one that isn't
/// a list is told so by the call, as when it was written in prefix form.
/// `None` for any other field.
fn generator_target(cx: &Ctx, field: &AstName) -> Option<Result<(TyHead, DefId, String)>> {
    let method = generator_method(&field.text)?;
    let key = format!("{}.List.{method}", scope::STD);
    let shown_key = scope::display(&key).to_string();
    let name = AstName {
        text: shown_key.clone(),
        span: field.span,
    };
    let list = match crate::check::builtin_data(cx, Builtin::List) {
        Ok(list) => list,
        Err(e) => return Some(Err(e)),
    };
    Some(match cx.e.scope.get(&key) {
        Some((Global::Def(id), _)) => Ok((TyHead::Data(list), id, shown_key)),
        Some((Global::Unchecked(item), _)) => Err(cx.e.unchecked(&name, item)),
        Some((Global::Pending(file, _), _)) => Err(cx.e.unloaded(&name, file)),
        Some((Global::Failed, _)) => Err(cx.e.failed_global(&name)),
        _ => Err(cx.e.unknown(&name, None)),
    })
}

/// Whether `ty` is a type variable: a rigid unknown, not a metavariable
/// still to be solved.
fn type_variable(cx: &Ctx, ty: &Value) -> Result<bool> {
    Ok(matches!(
        force(&cx.g(), ty.clone())?,
        Value::Neutral(Head::Var(..), _)
    ))
}

/// The error for a comprehension whose source's type `ty` is a type
/// variable, with the note saying to take a `ToList` dictionary as a
/// parameter; `None` for any other type. A type variable's items can't be
/// read without one, so the source can't be a list where the comprehension
/// is checked.
fn type_variable_source(cx: &mut Ctx, recv: &Expr, ty: &Value) -> Result<Option<Diagnostic>> {
    let forced = force(&cx.g(), ty.clone())?;
    if !matches!(forced, Value::Neutral(Head::Var(..), _)) {
        return Ok(None);
    }
    let shown = cx.show(&forced);
    let item = cx.fresh_meta();
    let item = cx.eval(&item)?;
    let error = Diagnostic::error("E-TYPE-MISMATCH", "type mismatch").with_label(
        recv.span(),
        format!("a comprehension reads from a list, but this has type `{shown}`"),
    );
    let error = error.with_note(
        "a source is a `List`, or a container whose type has a `ToList` instance (`Option`, \
         `NonEmptyList`, `Array`, `Vec`, `Set`, `Bag`, `Map`), read as the list of its items",
    );
    Ok(Some(error.with_note(format!(
        "`{shown}` is a type variable, so a comprehension can't read its items without a `ToList` \
         dictionary in scope; take one as a parameter, `[auto d: ToList {shown} {}]`",
        cx.show(&item)
    ))))
}

/// A comprehension generator's source, `rterm` of type `rty`, as the list
/// it goes through: a container of a type with a `ToList` instance (a
/// `NonEmptyList`, `Set`, `Map`, …) as the list of its items, the term its
/// `toList` gives (`check::to_list_by_instance`), and anything else as it
/// is, a list or a type not known yet. Any other data type is refused
/// here, saying what a source may be.
fn through_to_list(cx: &mut Ctx, recv: &Expr, rterm: Term, rty: Value) -> Result<(Term, Value)> {
    let item = cx.fresh_meta();
    let item = cx.eval(&item)?;
    let snapshot = crate::undo::Snapshot::take(cx);
    let list = crate::check::builtin_data(cx, Builtin::List)?;
    if let Some(term) = crate::check::to_list_by_instance(cx, rterm.clone(), &rty, &item)? {
        cx.e.note_read_as_list(recv.span());
        return Ok((term, Value::Data(list, vec![item].into())));
    }
    snapshot.restore(cx);
    let forced = force(&cx.g(), rty.clone())?;
    if let Some(error) = type_variable_source(cx, recv, &forced)? {
        return Err(error);
    }
    let Value::Data(d, _) = forced else {
        return Ok((rterm, rty));
    };
    if d == list {
        return Ok((rterm, rty));
    }
    let wanted = Value::Data(list, vec![item].into());
    let error = Diagnostic::error("E-TYPE-MISMATCH", "type mismatch").with_label(
        recv.span(),
        format!(
            "a comprehension reads from a list, but this has type `{}`",
            cx.show(&forced)
        ),
    );
    if let Some(note) = crate::check::not_spread_note(cx, &forced, &wanted)? {
        return Err(error.with_note(note));
    }
    let error = error.with_note(
        "a source is a `List`, or a container whose type has a `ToList` instance (`Option`, \
         `NonEmptyList`, `Array`, `Vec`, `Set`, `Bag`, `Map`), read as the list of its items",
    );
    Err(match crate::check::own_data(cx, &forced) {
        Some(name) => error.with_note(format!(
            "`{name}` is read once it has an instance, such as `instance \
             {name}.instToList: ToList {name} Item := {{ toList = … }}`"
        )),
        None => error,
    })
}

/// Whether `ty` is a data type other than `List`.
fn other_data_than_list(cx: &Ctx, ty: &Value) -> Result<bool> {
    let list = crate::check::builtin_data(cx, Builtin::List)?;
    Ok(matches!(force(&cx.g(), ty.clone())?, Value::Data(d, _) if d != list))
}

/// Which entry a queued dot call came in by, so that it is resumed by the
/// same one: an elaboration without postponement would have taken it.
#[derive(Clone, Copy)]
enum Route {
    /// [`infer_call`]: the prefix form where it stands for the call.
    Call,
    /// [`infer_dot`] directly (a `|>` or an effectful call's head).
    Dot,
}

/// An argument of a queued dot call, as written.
#[derive(Clone)]
enum OwnedArg {
    Explicit(Expr),
    Named(AstName, Expr),
    NamedExplicit(AstName, Expr),
}

impl OwnedArg {
    fn of(arg: &Arg) -> Option<OwnedArg> {
        Some(match arg {
            Arg::Explicit(e) => OwnedArg::Explicit((*e).clone()),
            Arg::Named(n, e) => OwnedArg::Named((*n).clone(), (*e).clone()),
            Arg::NamedExplicit(n, e) => OwnedArg::NamedExplicit((*n).clone(), (*e).clone()),
            // Elaborated already: not syntax to keep.
            Arg::Piped(_) | Arg::Default(_) => return None,
        })
    }

    fn arg(&self) -> Arg<'_> {
        match self {
            OwnedArg::Explicit(e) => Arg::Explicit(e),
            OwnedArg::Named(n, e) => Arg::Named(n, e),
            OwnedArg::NamedExplicit(n, e) => Arg::NamedExplicit(n, e),
        }
    }
}

/// K2 (docs/proposals/postponement.md §5.2, §5.5): `recv.field args` whose
/// receiver's type view met an unknown, the blocker, queued until that is
/// solved. Its receiver is kept by the rule of §5.5 (invariant 6):
/// - the blocker was made before the receiver was elaborated (a lambda's
///   parameter, a `let`): the receiver is undone and kept as syntax, and
///   the call is resumed from the start, by the entry it came in by, so the
///   prefix form or the dot form is chosen then, as it would be without
///   postponement;
/// - the receiver made the blocker (a chained `.field`, a record literal
///   waiting, an application): undoing it would leave nothing to solve the
///   blocker, so its term is kept. It was inferred with no expected type, so
///   it is what it would be at resume; what reads its type (implicit
///   arguments, the view, the call) is done again at resume.
///
/// Resumed, it may meet another unknown further along its view: it waits
/// again, on that one (§5.7, T4's second measure).
struct DotCall {
    recv: Expr,
    field: AstName,
    /// The call's identity: this copy of the syntax is another call than
    /// the one it was copied from ([`call_key`]).
    id: NodeId,
    args: Vec<OwnedArg>,
    route: Route,
    /// The receiver's term and type, if kept.
    kept: Option<(Term, Value)>,
    /// The call's type, as the placeholder has it.
    result: Value,
    /// Where it waits for the abilities of its receiver, a computation
    /// `{?e} List Nat` whose row nothing has said yet: that unknown, and
    /// the error of looking the field up on the computation itself.
    row: Option<(usize, Diagnostic)>,
    /// Where it stands, if a `Bool` is read as a proposition there
    /// ([`crate::queue::stands`]). Shared with the check it waits again as.
    /// Said right after it is queued, by what had it elaborated, so a restore
    /// that takes it back takes back the item too.
    place: Rc<Cell<Option<TestPlace>>>,
}

/// An unknown, to wait on.
fn on(blocker: usize) -> Value {
    Value::Neutral(Head::Meta(blocker), Default::default())
}

/// Queues the dot call `blocked` stopped (K2), by the receiver rule of
/// [`DotCall`]: the placeholder for it and its type. A call with an
/// argument elaborated already (piped in, or a default) doesn't wait: it is
/// the error it was.
fn queue_call(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
    route: Route,
    blocked: Box<Blocked>,
) -> Result<(Term, Value)> {
    let Some(args) = args.iter().map(OwnedArg::of).collect::<Option<Vec<_>>>() else {
        return Err(blocked.error);
    };
    let kept = keep_receiver(cx, blocked.before, blocked.blocker, blocked.receiver);
    let meta = cx.fresh_meta();
    let result = cx.eval(&meta)?;
    let call = DotCall {
        recv: recv.clone(),
        field: field.clone(),
        id: NodeId::fresh(),
        args,
        route,
        kept,
        result: result.clone(),
        row: None,
        place: Rc::default(),
    };
    let needs = on(blocked.blocker);
    let term = crate::queue::queue(cx, Rc::new(call), needs, result.clone(), blocked.error)?;
    Ok((term, result))
}

/// The receiver rule (§5.5): `None`, with the receiver undone, where the
/// blocker predates it; otherwise the receiver, kept.
fn keep_receiver(
    cx: &mut Ctx,
    before: crate::undo::Snapshot,
    blocker: usize,
    receiver: (Term, Value),
) -> Option<(Term, Value)> {
    if blocker < before.metas() {
        before.restore(cx);
        None
    } else {
        crate::queue::kept_receiver(cx, &before);
        Some(receiver)
    }
}

impl DotCall {
    /// How the call goes on after `error`, that of its field looked up on a
    /// kept receiver. If that is a computation left as written, which has no
    /// such field itself, and nothing has said yet what it performs, the call
    /// waits for its row: `(v.map f).reverse`, whose `v` got its type only
    /// now. The place that would have settled the row has been left, so it is
    /// decided with the other rows, at the end if nothing asks for more
    /// before (SW-9264).
    ///
    /// Only in a declaration's second check: the first's error is what has it
    /// checked again. Until the row is known, a try of the code as plain calls
    /// is still told that the computation won't do
    /// (`effects::computation_refused_later`), so what runs is as before.
    ///
    /// `before` is from before the field was looked up: a call that waits
    /// leaves nothing of the try.
    fn wait_for_row(
        &self,
        cx: &mut Ctx,
        before: crate::undo::Snapshot,
        error: Diagnostic,
    ) -> Result<crate::queue::Resumed> {
        if !error.is_unrun() || cx.e.decl.further.check() != crate::further::Check::Second {
            return Err(error);
        }
        let Some((_, ty)) = &self.kept else {
            return Err(error);
        };
        let Some(row) = crate::effects::unknown_row(cx, ty)? else {
            return Err(error);
        };
        before.restore(cx);
        let call = DotCall {
            recv: self.recv.clone(),
            field: self.field.clone(),
            id: NodeId::fresh(),
            args: self.args.clone(),
            route: self.route,
            kept: self.kept.clone(),
            result: self.result.clone(),
            row: Some((row, error)),
            place: self.place.clone(),
        };
        Ok(crate::queue::Resumed::WaitingAs(on(row), Rc::new(call)))
    }

    /// The call's `term`, of type `ty`, as a proposition, if it stands where one
    /// is read so: `term = True` if it is a `Bool`
    /// (docs/proposals/bool-as-proposition.md §4), and itself if it is a
    /// proposition that is a domain. The same term as where the receiver's type
    /// was known at once.
    fn as_proposition(&self, cx: &mut Ctx, term: &Term, ty: &Value) -> Result<Option<Term>> {
        let Some(place) = self.place.get() else {
            return Ok(None);
        };
        // A function type over a proposition and one over data are in the same
        // universe, so as a domain it doesn't matter which was taken.
        let as_domain = place == TestPlace::Domain
            && matches!(force(&cx.g(), self.result.clone())?, Value::Sort(_));
        match force(&cx.g(), ty.clone())? {
            Value::Sort(Sort::Prop) if as_domain => return Ok(Some(term.clone())),
            Value::Data(d, _) if cx.g().env.registry().is_data(Builtin::Bool, d) => {}
            _ => return Ok(None),
        }
        let stands = match place {
            TestPlace::Proposition => cx.unify(&Value::Sort(Sort::Prop), &self.result)?,
            TestPlace::Domain => as_domain,
        };
        match stands {
            true => crate::logic::true_prop(cx, term.clone()).map(Some),
            false => Ok(None),
        }
    }
}

impl crate::queue::Check for DotCall {
    fn stands(&self, place: TestPlace) {
        self.place.set(Some(place));
    }

    /// A waiting dot call's type is its method's result, which resuming it
    /// fixes: a comparison meeting that unknown meanwhile waits for it, as
    /// `f (Circle 4)` does for `f := (s) => s.size`, whose result type is
    /// `?r s`, with `?r` not applicable to a constructor call yet.
    fn settles_type(&self) -> bool {
        true
    }

    fn looks_up(&self) -> bool {
        true
    }

    fn waits_for_row(&self) -> bool {
        self.row.is_some()
    }

    fn default_priority(&self) -> Option<crate::queue::Priority> {
        (self.row.is_some()).then_some(crate::queue::Priority::EmptyRow)
    }

    /// The receiver's row has the default it would get at the end of the
    /// declaration, as a `match`'s scrutinee has (`matching.rs`).
    fn apply_default(&self, cx: &mut Ctx) -> Result<bool> {
        match &self.row {
            Some((m, _)) => crate::rows::default_row(cx, *m),
            None => Ok(false),
        }
    }

    fn stuck_error(&self, _e: &crate::Elaborator, _blocker: Option<usize>) -> Option<Diagnostic> {
        self.row.as_ref().map(|(_, error)| error.clone())
    }

    fn display(&self, _cx: &Ctx) -> Option<String> {
        // `let p <- e` waiting is shown as the call it stands for.
        let mut name = self.field.clone();
        if crate::arrow_bind::is_bind(&name) {
            name.text = crate::arrow_bind::shown_method(&name).to_string();
        }
        let field = Expr::Field(Box::new(self.recv.clone()), name, NodeId::fresh());
        let mut text = crate::queue::syntax(&field);
        for arg in &self.args {
            text.push(' ');
            text.push_str(&match arg {
                OwnedArg::Explicit(e) => crate::queue::atom(e),
                OwnedArg::Named(n, e) => format!("[{} := {}]", n.text, crate::queue::syntax(e)),
                OwnedArg::NamedExplicit(n, e) => {
                    format!("({} := {})", n.text, crate::queue::syntax(e))
                }
            });
        }
        Some(text)
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        let args: Vec<Arg> = self.args.iter().map(OwnedArg::arg).collect();
        let (recv, field) = (&self.recv, &self.field);
        let dotted = match &self.kept {
            None => match self.route {
                Route::Call => call_or_block(cx, recv, field, &self.id, &args)?,
                Route::Dot => dot_or_block(cx, recv, field, &args)?,
            },
            Some((rterm, rty)) => {
                let before = crate::undo::Snapshot::take(cx);
                // A type read while its row was unknown stays a computation's
                // until it is computed again.
                let rty = match &self.row {
                    Some(_) => cx.eval(&cx.quote_folded(rty)?)?,
                    None => rty.clone(),
                };
                let (rterm, rty) = insert(cx, rterm.clone(), rty)?;
                match dot_on(cx, recv, field, &args, rterm.clone(), rty.clone()) {
                    Err(e) => return self.wait_for_row(cx, before, e),
                    Ok(Ok((term, ty))) => Dotted::Done(term, ty),
                    Ok(Err((blocker, error))) => Dotted::Blocked(Box::new(Blocked {
                        before,
                        blocker,
                        receiver: (rterm, rty),
                        error,
                    })),
                }
            }
        };
        let (term, ty) = match dotted {
            Dotted::Done(term, ty) => (term, ty),
            // Further along the view, another unknown: wait on it, keeping
            // the receiver by the same rule. One that made this unknown now
            // (elaborated again from syntax, or given implicit arguments
            // here) is kept from now on, by a check that holds it.
            Dotted::Blocked(blocked) => {
                let needs = on(blocked.blocker);
                return Ok(
                    match keep_receiver(cx, blocked.before, blocked.blocker, blocked.receiver) {
                        None => crate::queue::Resumed::Waiting(needs),
                        Some(kept) => {
                            let call = DotCall {
                                recv: self.recv.clone(),
                                field: self.field.clone(),
                                id: NodeId::fresh(),
                                args: self.args.clone(),
                                route: self.route,
                                kept: Some(kept),
                                result: self.result.clone(),
                                row: None,
                                place: self.place.clone(),
                            };
                            crate::queue::Resumed::WaitingAs(needs, Rc::new(call))
                        }
                    },
                );
            }
        };
        // Its implicit arguments, as an inferred term's are before it is
        // compared with what is expected of it, unless that takes them.
        let (term, ty) = match force(&cx.g(), self.result.clone())? {
            Value::Neutral(Head::Meta(_), _) => (term, ty),
            Value::Pi(_, icit, ..) if icit.is_implicit() => (term, ty),
            _ => {
                let (term, ty) = insert(cx, term, ty)?;
                // None were inserted at the placeholder, so the item's own
                // term has them (invariant 8, §5.10's implicit arguments).
                debug_assert!(
                    !matches!(force(&cx.g(), ty.clone()), Ok(Value::Pi(_, icit, ..)) if icit.is_implicit()),
                    "a resumed call kept an implicit parameter its place doesn't take (invariant 8)"
                );
                (term, ty)
            }
        };
        if let Some(prop) = self.as_proposition(cx, &term, &ty)? {
            return Ok(crate::queue::Resumed::Done(prop));
        }
        if !cx.unify(&ty, &self.result)? {
            return Err(cx.mismatch(&self.result, &ty));
        }
        Ok(crate::queue::Resumed::Done(term))
    }
}

/// For hover on `field`, a dot call of `f` with `args`: the defaults it
/// used.
fn note_left_out(cx: &Ctx, field: &AstName, f: DefId, args: &[Arg]) -> Result<()> {
    if cx.e.present.nav.is_some() && cx.e.tables.param_defaults.contains_key(&f) {
        let head = (Term::Def(f), crate::kernel::def_ty(&cx.g(), f)?);
        crate::defaults::note_left_out(cx, field.span, &head, args);
    }
    Ok(())
}

/// The receiver `recv` of `recv.field`, inferred: as a computation that's
/// passed, not run, when it goes to a parameter of computation type
/// (stage 0 of docs/proposals/effect-polymorphism.md).
fn infer_receiver(cx: &mut Ctx, recv: &Expr, field: &AstName) -> Result<(Term, Value)> {
    if crate::effects::receiver_passed(cx, recv, field)? {
        crate::check::infer_unrun(cx, recv)
    } else {
        crate::known_arms::failing_once(cx, recv, None, |cx| infer(cx, recv))
    }
}

/// `f.go`, where `f` is a top-level definition (not a local variable) and
/// `go` one of its local definitions: that local definition, lifted
/// (docs/proposals/syntax-conveniences.md §3.6). This comes before dot
/// notation, which never finds a local definition.
pub(crate) fn helper(cx: &Ctx, recv: &Expr, field: &AstName) -> Option<DefId> {
    helper_keyed(cx, recv, field).map(|(_, id)| id)
}

/// The unknown `recv.field` would wait on (K2), with the error it gives if
/// that stays unknown: where the receiver's type can be read off without
/// elaborating it ([`receiver_type`]), and its view meets an unknown before
/// any namespace with a `field`, as for a lambda's parameter whose type a
/// later argument settles. Until then, whether the call performs isn't
/// known (`effects.rs`, `WaitingComp`).
pub(crate) fn lookup_blocker(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
) -> Result<Option<(usize, Diagnostic)>> {
    if generator_target(cx, field).is_some() || helper(cx, recv, field).is_some() {
        return Ok(None);
    }
    let Some(ty) = receiver_type(cx, recv, 8)? else {
        return Ok(None);
    };
    Ok(match find_or_block_with(cx, recv, field, ty, true, true) {
        Ok(Lookup::Blocked(blocker, error)) => Some((blocker, error)),
        _ => None,
    })
}

/// [`helper`], with the local definition's key.
fn helper_keyed(cx: &Ctx, recv: &Expr, field: &AstName) -> Option<(String, DefId)> {
    let key = format!("{}.{}", helper_owner(cx, recv)?, field.text);
    if !cx.e.tables.helper_keys.contains_key(&key) {
        return None;
    }
    match cx.e.scope.get(&key) {
        Some((Global::Def(id), _)) => Some((key, id)),
        _ => None,
    }
}

/// `E-NO-TIME` if `recv.field` is `f.time` for a definition whose time
/// function couldn't be made (`crate::time`).
fn no_time(cx: &Ctx, recv: &Expr, field: &AstName) -> Result<()> {
    // Not for a local variable: `record.time` is its field.
    let is_time = field.text == crate::time::SUFFIX || field.text == crate::time::FAIL_SUFFIX;
    if !is_time || helper_owner(cx, recv).is_none() {
        return Ok(());
    }
    let Some((written, span)) = dotted(recv) else {
        return Ok(());
    };
    let name = AstName {
        text: format!("{written}.{}", field.text),
        span: span.to(field.span),
    };
    match crate::time::no_time(cx.e, &name) {
        Some(d) => Err(d),
        None => Ok(()),
    }
}

/// The key of the definition `recv` names, if it's a top-level definition or
/// a local definition named from outside (`f.go`, for `f.go.inner`).
fn helper_owner(cx: &Ctx, recv: &Expr) -> Option<String> {
    match recv {
        Expr::Var(name) => {
            let name = crate::bound_names::outside(cx, &name.text)?;
            if cx.lookup(&name).is_some() || matches!(cx.local(&name), Ok(Some(_))) {
                return None;
            }
            match cx.e.resolve(&name) {
                crate::scope::Resolved::Found {
                    global: Global::Def(_),
                    key,
                    rest,
                    ..
                } if rest.is_empty() => Some(key.to_string()),
                _ => None,
            }
        }
        Expr::Field(inner, field, _) => {
            let key = format!("{}.{}", helper_owner(cx, inner)?, field.text);
            cx.e.tables.helper_keys.contains_key(&key).then_some(key)
        }
        _ => None,
    }
}

/// `T.f.update.g` where there's no such lemma: `T.f` is a definition (key
/// `owner`), so `.update` is part of a name, not dot notation.
fn no_update_lemma(cx: &Ctx, recv: &Expr, field: &AstName, owner: &str) -> Diagnostic {
    let shown_owner = scope::display(owner);
    let prefix = format!("{owner}.update.");
    let mut lemmas: Vec<String> =
        cx.e.tables
            .helper_keys
            .keys()
            .filter(|k| k.starts_with(&prefix))
            .map(|k| format!("`{}`", scope::display(k)))
            .collect();
    lemmas.sort();
    let note = if lemmas.is_empty() {
        format!(
            "update lemmas `T.f.update.g` exist for each shared field `f` of a data type \
             that isn't a record, and `{shown_owner}` isn't one"
        )
    } else {
        format!(
            "the update lemmas for `{shown_owner}` are {}, one for each shared field holding \
             data whose type mentions no other field",
            lemmas.join(", ")
        )
    };
    let span = match recv {
        Expr::Var(n) => n.span.to(field.span),
        _ => field.span,
    };
    Diagnostic::bare_unknown_name(format!("{shown_owner}.update…"))
        .with_label(span, "no such update lemma")
        .with_note(note)
}

/// What looking `.f` up in the type-head view found.
enum Lookup {
    /// `T.f`: the head, the function, and its name as shown.
    Found(TyHead, DefId, String),
    /// The view met an unknown at a type's head, the *blocker*, before any
    /// namespace with an `f`: the `.f` can wait on it (K2,
    /// docs/proposals/postponement.md §5.2), or else this is its error.
    Blocked(usize, Diagnostic),
    /// `let p <- e` through a `Monad` dictionary that isn't a global
    /// instance's record with a definition for `flatMap`: the interface's
    /// method, called with the receiver as its first explicit argument
    /// ([`crate::arrow_bind::Via::Method`]).
    Method(DefId),
    /// A local method in scope (docs/proposals/local-methods.md): its
    /// term in the current context, its type, and where its name is written.
    /// It takes the receiver as its first explicit argument.
    Local(Term, Value, Span),
}

/// Finds `T.f` for the receiver's type `ty`: the first head in the view
/// whose namespace has an `f`; `None` if a local method comes first.
fn find(cx: &Ctx, recv: &Expr, field: &AstName, ty: Ty) -> Result<Option<(TyHead, DefId, String)>> {
    match find_or_block(cx, recv, field, ty)? {
        Lookup::Found(h, f, key) => Ok(Some((h, f, key))),
        Lookup::Blocked(_, error) => Err(error),
        Lookup::Local(..) => Ok(None),
        Lookup::Method(_) => Err(cx.error(
            "E-BIND-TYPE",
            "`<-` here reads through a `Monad` dictionary, not a namespace",
            "read through `Monad.flatMap`",
        )),
    }
}

/// [`find`] for a caller that only asks whether there is such a member and
/// drops the error: a missing member's error is left without the near
/// misses and other namespaces it would list, which look through the whole
/// scope (SW-4498: a chain of `.read`s spent most of its time on them).
fn find_quietly(cx: &Ctx, recv: &Expr, field: &AstName, ty: Ty) -> Option<(TyHead, DefId)> {
    match find_or_block_with(cx, recv, field, ty, true, true) {
        Ok(Lookup::Found(h, f, _)) => Some((h, f)),
        _ => None,
    }
}

/// [`find`], or where the view met an unknown first, that unknown.
fn find_or_block(cx: &Ctx, recv: &Expr, field: &AstName, ty: Ty) -> Result<Lookup> {
    find_or_block_with(cx, recv, field, ty, false, true)
}

/// [`find_or_block`], with a missing member's error left bare if `quiet`
/// ([`find_quietly`]), and the visible aliases' functions tried after the
/// view if `aliases` ([`alias_fallback`]).
fn find_or_block_with(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    ty: Ty,
    quiet: bool,
    aliases: bool,
) -> Result<Lookup> {
    if let Some(target) = generator_target(cx, field) {
        let (owner, f, key) = target?;
        return Ok(Lookup::Found(owner, f, key));
    }
    // `f.unfold` for an opaque `f` that has none, read as a field of `f`
    // (docs/proposals/opaque-definitions.md §6.3).
    if let Expr::Var(owner) = recv {
        let name = AstName {
            text: format!("{}.{}", owner.text, field.text),
            span: owner.span.to(field.span),
        };
        if let Some(d) = crate::opaque::no_unfold_equation(cx.e, &name) {
            return Err(d);
        }
        if let Some(d) = crate::equations::no_equation(cx.e, &name) {
            return Err(d);
        }
        no_time(cx, recv, field)?;
        if let Some(d) = crate::equation_notes::unknown_equation(cx, &name) {
            // The method that the same words call on a variable.
            let method = match find_in_view(cx, recv, field, ty, true, aliases) {
                Ok(Lookup::Found(_, _, method)) => method,
                _ => return Err(d),
            };
            return Err(crate::equation_notes::method_not_equation(
                d,
                owner,
                &field.text,
                &method,
            ));
        }
    }
    let result = find_in_view(cx, recv, field, ty, quiet, aliases);
    if matches!(result, Ok(Lookup::Blocked(..)) | Err(_))
        && let Some(failed) = failed_receiver(cx, recv)
    {
        return Err(failed);
    }
    if matches!(&result, Err(e) if !crate::undo::fatal(e))
        && let Some((written, span)) = dotted(recv)
        && let Some(d) = crate::equation_notes::unknown_branch(
            cx,
            &AstName {
                text: format!("{written}.{}", field.text),
                span: span.to(field.span),
            },
        )
    {
        return Err(d);
    }
    result
}

/// For `f.x` with `f` a definition that failed, which has no `.unfold` or
/// other helpers: the error that `f` has errors, which goes without saying
/// beside them.
fn failed_receiver(cx: &Ctx, recv: &Expr) -> Option<Diagnostic> {
    let Expr::Var(owner) = recv else {
        return None;
    };
    if cx.lookup(&owner.text).is_some() || matches!(cx.local(&owner.text), Ok(Some(_))) {
        return None;
    }
    match cx.e.resolve(&owner.text) {
        crate::scope::Resolved::Found {
            global: Global::Def(id),
            rest,
            ..
        } if rest.is_empty()
            && cx.g().def(id).state() == stitchwort_core::globals::State::Failed =>
        {
            let key = stitchwort_core::globals::HashKey::Def(id);
            if cx.e.tables.is_unfinished(key) {
                crate::goals::note_used_unfinished(id);
                return Some(crate::goals::uses_unfinished(Some(owner.span)));
            }
            Some(crate::module::failed_name(owner))
        }
        _ => None,
    }
}

/// [`find_or_block`], once `recv` isn't an opaque definition's missing
/// `.unfold`.
fn find_in_view(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    mut ty: Ty,
    quiet: bool,
    aliases: bool,
) -> Result<Lookup> {
    let g = cx.g();
    let receiver_ty = ty.clone();
    let mut tried: Vec<TyHead> = Vec::new();
    loop {
        match step(&g, ty)? {
            // A section's argument whose type meets an unknown further along
            // its view (K3's sections wait before that, on the argument's
            // type itself): the `.field` waits, with the section's message.
            Step::Unknown(blocker) if matches!(recv, Expr::Var(n) if n.text == SECTION) => {
                return Ok(Lookup::Blocked(blocker, section_unknown(cx, field)));
            }
            Step::Unknown(blocker) if crate::arrow_bind::is_bind(field) => {
                return Ok(Lookup::Blocked(
                    blocker,
                    crate::arrow_bind::unknown(field, recv),
                ));
            }
            Step::Nothing(what) if crate::arrow_bind::is_bind(field) => {
                if what == "a type variable" {
                    match crate::arrow_bind::through_dictionary(cx, field, recv)? {
                        Some(Ok(method)) => return Ok(Lookup::Method(method)),
                        Some(Err(e)) => return Err(e),
                        None => {}
                    }
                }
                return Err(crate::arrow_bind::not_bindable(
                    cx.e, field, recv, what, false,
                ));
            }
            Step::Head(TyHead::Function, _) if crate::arrow_bind::is_bind(field) => {
                return Err(crate::arrow_bind::not_bindable(
                    cx.e,
                    field,
                    recv,
                    "a function",
                    false,
                ));
            }
            Step::Head(h, at) if crate::arrow_bind::is_bind(field) => {
                if let Some(e) = crate::arrow_bind::foreign_wrapper(cx.e, field) {
                    return Err(e);
                }
                let ns = namespace(cx, h);
                match crate::arrow_bind::method(field, recv, &ns) {
                    Some(Ok(key)) => {
                        let shown_key = scope::display(&key).to_string();
                        let name = AstName {
                            text: shown_key.clone(),
                            span: field.span,
                        };
                        return match cx.e.scope.get(&key) {
                            Some((Global::Def(id), _)) => Ok(Lookup::Found(h, id, shown_key)),
                            Some((Global::Unchecked(item), _)) => Err(cx.e.unchecked(&name, item)),
                            Some((Global::Pending(file, _), _)) => Err(cx.e.unloaded(&name, file)),
                            Some((Global::Failed, _)) => Err(cx.e.failed_global(&name)),
                            _ => Err(cx.e.unknown(&name, None)),
                        };
                    }
                    Some(Err(e)) => return Err(e),
                    None => {}
                }
                let what = crate::a_type(scope::display(&ns));
                // Through the type's `Monad` instance (lawful-monad.md §4.4):
                // its `flatMap` field's definition by name, which the
                // receiver must be able to come first in, else the method.
                if let TyHead::Data(d) = h {
                    match crate::arrow_bind::through_instance(cx.e, field, recv, d, &what) {
                        Some(Ok(crate::arrow_bind::Via::ByName(id, method))) => {
                            if receiver_place(cx, &params(&g, id), h)?.is_some() {
                                let shown_key = scope::display(g.def(id).path()).to_string();
                                return Ok(Lookup::Found(h, id, shown_key));
                            }
                            return Ok(Lookup::Method(method));
                        }
                        Some(Ok(crate::arrow_bind::Via::Method(method))) => {
                            return Ok(Lookup::Method(method));
                        }
                        Some(Err(e)) => return Err(e),
                        None => {}
                    }
                }
                if tried.contains(&h) {
                    return Err(blocked(cx, recv, field, &tried));
                }
                tried.push(h);
                match h {
                    TyHead::Def(id) => match unfold(&g, id, at)? {
                        Some(next) => ty = next,
                        None => {
                            let what = format!("`{}`", scope::display(&ns));
                            return Err(crate::arrow_bind::not_bindable(
                                cx.e, field, recv, &what, false,
                            ));
                        }
                    },
                    _ => {
                        let named = matches!(h, TyHead::Data(_));
                        return Err(crate::arrow_bind::not_bindable(
                            cx.e, field, recv, &what, named,
                        ));
                    }
                }
            }
            Step::Unknown(blocker) => {
                let error = cx
                    .error(
                        "E-CANNOT-INFER",
                        format!(
                            "can't tell what {} is, so can't look up `.{}`",
                            shown(recv),
                            field.text
                        ),
                        "its type isn't known yet here",
                    )
                    .with_kind(Kind::CannotInfer)
                    .with_note(format!(
                        "`.{}` is looked up in the namespace of the value's type, so that type \
                         must be known where it's used: annotate it, as in \
                         `(p: Person) => p.{}`, or write the function's full name",
                        field.text, field.text
                    ));
                return Ok(Lookup::Blocked(blocker, error));
            }
            Step::Nothing(_) | Step::Head(TyHead::Function, _)
                if field.text == "update"
                    && helper_owner(cx, recv).is_some()
                    && cx
                        .e
                        .scope
                        .get(&format!("{}.Function.update", scope::STD))
                        .is_none() =>
            {
                let owner = helper_owner(cx, recv).expect("just checked");
                return Err(no_update_lemma(cx, recv, field, &owner));
            }
            Step::Nothing(what) => {
                let error = cx
                    .error(
                        "E-NO-NAMESPACE",
                        format!(
                            "{} is {what}, which has no namespace to look `.{}` up in",
                            shown(recv),
                            field.text
                        ),
                        format!("`.{}` needs a value of a named type", field.text),
                    )
                    .with_note(
                        "dot notation finds a function by the type of the value before the \
                         `.`: a data type, a record, a definition of a type, an equality, or \
                         a function",
                    );
                return Err(match of_bool_note(cx, recv, field) {
                    Some(note) => error.with_note(note),
                    None => error,
                });
            }
            Step::Head(h, at) => {
                if tried.contains(&h) {
                    return Err(unrun_or(cx, recv, field, &tried, &receiver_ty, || {
                        blocked(cx, recv, field, &tried)
                    }));
                }
                tried.push(h);
                let ns = namespace(cx, h);
                // A local method is looked for first at each head; it can't
                // share a name with the type's own or an extension, which
                // its definition checks (`local::define`).
                if let Some((term, ty, at)) = cx.local_method(&ns, &field.text)? {
                    return Ok(Lookup::Local(term, ty, at));
                }
                let key = format!("{ns}.{}", field.text);
                let shown_key = scope::display(&key).to_string();
                // A field of a dictionary is its record's own projection, not
                // the method of that name (docs/proposals/interfaces.md §5.1).
                if let TyHead::Data(d) = h
                    && let Some(info) = cx.e.tables.interfaces.get(&d)
                    && let Some(i) = g.data(d).ctors()[0]
                        .fields
                        .iter()
                        .position(|(n, _)| **n == *field.text)
                {
                    return Ok(Lookup::Found(h, info.projections[i], shown_key));
                }
                // A local definition is never found by dot notation (§3.6).
                let mut found = match cx.e.tables.helper_keys.contains_key(&key) {
                    true => None,
                    false => cx.e.scope.get(&key),
                };
                let mut shown_key = shown_key;
                if found.is_none() {
                    match cx.e.visible_extension(&key) {
                        scope::Extension::Found(ext) => {
                            found = cx.e.scope.get(&ext);
                            shown_key = scope::display(&ext).to_string();
                        }
                        scope::Extension::Ambiguous(keys) => {
                            return Err(ambiguous_extension(cx, recv, field, &keys));
                        }
                        scope::Extension::Missing => {}
                    }
                }
                match found {
                    Some((Global::Def(id), _)) => {
                        cx.e.check_abstract_def(id, field.span)?;
                        return Ok(Lookup::Found(h, id, shown_key));
                    }
                    Some((Global::Unchecked(item), _)) => {
                        return Err(cx.e.unchecked(
                            &AstName {
                                text: shown_key,
                                span: field.span,
                            },
                            item,
                        ));
                    }
                    Some((Global::Failed, _)) => {
                        return Err(cx.e.failed_global(&AstName {
                            text: shown_key,
                            span: field.span,
                        }));
                    }
                    Some((Global::Pending(file, _), _)) => {
                        return Err(cx.e.unloaded(
                            &AstName {
                                text: shown_key,
                                span: field.span,
                            },
                            file,
                        ));
                    }
                    Some(_) => {
                        return Err(cx
                            .error(
                                "E-DOT-NO-RECEIVER",
                                format!("`{shown_key}` isn't a function to call with `.`"),
                                format!("`{shown_key}` is a constructor, type or operation"),
                            )
                            .with_note(format!("write it in full, `{shown_key} …`")));
                    }
                    None => {}
                }
                if let TyHead::Data(d) = h
                    && let Some(e) = cx.e.unfinished_record(d, field.span, "read a field of")
                {
                    return Err(e);
                }
                if let TyHead::Data(d) = h
                    && g.data(d).record()
                    && g.data(d).ctors()[0]
                        .fields
                        .iter()
                        .any(|(n, _)| **n == *field.text)
                {
                    if let Some(about) = proof_about_data(cx, d, &field.text) {
                        return Err(cx
                            .error(
                                "E-PROP-ELIM",
                                format!("can't take field `{}` out of a proof", field.text),
                                format!(
                                    "`{}` is a proposition, and `{}` is a proof about its data, \
                                     {about}",
                                    g.data(d).name(),
                                    field.text
                                ),
                            )
                            .with_note(format!(
                                "where a proof is wanted, a pattern gets it out with the data it \
                                 is about: `let {{ {}, .. }} := {}`",
                                field.text,
                                crate::queue::syntax(recv)
                            )));
                    }
                    return Err(cx.error(
                        "E-PROP-ELIM",
                        format!("can't take field `{}` out of a proof", field.text),
                        format!(
                            "`{}` is a proposition, and `{}` is data",
                            g.data(d).name(),
                            field.text
                        ),
                    ));
                }
                // A field some constructors have, that isn't shared
                // (docs/proposals/variant-fields.md §5.3).
                if let TyHead::Data(d) = h
                    && !g.data(d).record()
                    && let Some((message, note)) =
                        cx.e.unshared_member(d, &field.text, &shown(recv))
                {
                    let mut error = Diagnostic::unknown_field(message)
                        .with_label(field.span, format!("looked in {}", tried_list(cx, &tried)))
                        .with_note(note);
                    // `tail` is what most languages call the rest of a list;
                    // here it is only `Cons`'s field, and the function is `drop`.
                    if field.text == "tail"
                        && crate::check::builtin_data(cx, Builtin::List).is_ok_and(|l| l == d)
                    {
                        error = error.with_note(
                            "for the list without its first item, write `.drop 1`, which is \
                             `[]` for an empty list",
                        );
                    }
                    return Err(error);
                }
                match h {
                    TyHead::Def(id) => match unfold(&g, id, at)? {
                        Some(next) => ty = next,
                        None => {
                            return Err(unrun_or(cx, recv, field, &tried, &receiver_ty, || {
                                blocked(cx, recv, field, &tried)
                            }));
                        }
                    },
                    _ => {
                        let fallback = match aliases {
                            true => alias_fallback(cx, field, &tried, &receiver_ty)?,
                            false => Fallback::Nothing,
                        };
                        let bare = || Diagnostic::unknown_field("");
                        return match fallback {
                            Fallback::Found(alias, f, key) => {
                                Ok(Lookup::Found(TyHead::Def(alias), f, key))
                            }
                            Fallback::Ambiguous(_) | Fallback::Unsettled(_) if quiet => Err(bare()),
                            Fallback::Ambiguous(keys) => {
                                Err(ambiguous_alias(cx, recv, field, &receiver_ty, &keys))
                            }
                            Fallback::Unsettled(blocker) => Ok(Lookup::Blocked(
                                blocker,
                                unknown_member(cx, recv, field, &tried, receiver_ty),
                            )),
                            Fallback::Nothing if quiet => Err(bare()),
                            Fallback::Nothing => {
                                Err(unknown_member(cx, recv, field, &tried, receiver_ty))
                            }
                        };
                    }
                }
            }
        }
    }
}

/// The data fields that the field `field` of the record `d`, a proposition,
/// is about, as a message names them, where it is a proof itself: taken out by
/// its name, its type would name them outside the proof. `None` for a field of
/// data.
#[cold]
#[inline(never)]
fn proof_about_data(cx: &Ctx, d: DataId, field: &str) -> Option<String> {
    let g = cx.g();
    let ctor = &g.data(d).ctors()[0];
    let at = (ctor.fields.iter()).position(|(name, _)| **name == *field)?;
    let proof = |i: usize| matches!(ctor.field_sorts.get(i), Some(Sort::Prop));
    let about: Vec<String> = (0..at)
        .filter(|&i| !proof(i) && ctor.fields[at].1.mentions(at - 1 - i))
        .map(|i| format!("`{}`", ctor.fields[i].0))
        .collect();
    (proof(at) && !about.is_empty()).then(|| about.join(" and "))
}

/// A method section `.f` checked against `dom -> cod`, where `T.f` takes one
/// explicit parameter (so the receiver, which goes first, is also last): the
/// function `T.f` itself, not the lambda `x => T.f x` (docs/proposals/
/// method-sections.md §5, D506), so `xs.any .snd` and `xs.any Pair.snd` are
/// the same term and a proof restating one with the other still matches.
/// `None` where the section stays a lambda: it has arguments, the
/// section has chained fields, its argument's type isn't known yet, or the
/// partial application doesn't fit the expected type.
pub(crate) fn section_partial(
    cx: &mut Ctx,
    section: &Expr,
    dom: &Value,
    expected: &Value,
) -> Result<Option<Term>> {
    let Some((field, f, args)) = section_call(cx, section, dom)? else {
        return Ok(None);
    };
    let head = (Term::Def(f), crate::kernel::def_ty(&cx.g(), f)?);
    let snapshot = crate::undo::Snapshot::take(cx);
    let attempt = (|| -> Result<Option<Term>> {
        let (term, ty) = apply_args(cx, head, &args)?;
        let (term, ty) = insert(cx, term, ty)?;
        Ok(cx.unify(&ty, expected)?.then_some(term))
    })();
    match attempt {
        Ok(Some(term)) => {
            cx.e.note_dot(field, f);
            Ok(Some(term))
        }
        Ok(None) => {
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

/// The type of the function [`section_partial`] makes of `section`, as it is
/// before it is compared with an expected type; `None` where the section
/// stays a lambda. To be undone by the caller.
pub(crate) fn section_function_type(
    cx: &mut Ctx,
    section: &Expr,
    dom: &Value,
) -> Result<Option<Value>> {
    let Some((_, f, args)) = section_call(cx, section, dom)? else {
        return Ok(None);
    };
    let head = (Term::Def(f), crate::kernel::def_ty(&cx.g(), f)?);
    let (term, ty) = apply_args(cx, head, &args)?;
    Ok(Some(insert(cx, term, ty)?.1))
}

/// The partial application a method section on a `dom` is, if it is one: its
/// field, the function and the arguments before the receiver.
#[allow(clippy::type_complexity)]
fn section_call<'a>(
    cx: &mut Ctx,
    section: &'a Expr,
    dom: &Value,
) -> Result<Option<(&'a AstName, DefId, Vec<Arg<'a>>)>> {
    let Expr::Lam(names, body, _) = section else {
        return Ok(None);
    };
    let Some(field) = section.section_name() else {
        return Ok(None);
    };
    // `.f a b`: the section's field applied to explicit arguments, nothing
    // else (not a chain such as `.name.length`).
    let (head, written) = crate::check::spine(body);
    let recv = Expr::Var(names[0].clone());
    let Expr::Field(r, name, _) = head else {
        return Ok(None);
    };
    if !matches!(&**r, Expr::Var(v) if v.text == SECTION) || name.text != field.text {
        return Ok(None);
    }
    let Ok(Some((owner, f, _))) = find(cx, &recv, field, Ty::Value(dom.clone())) else {
        return Ok(None);
    };
    let g = cx.g();
    let all = params(&g, f);
    let Some((depth, k)) = receiver_place(cx, &all, owner)? else {
        return Ok(None);
    };
    if all[depth + 1..].iter().any(|p| p.icit == Icit::Explicit) {
        return Ok(None);
    }
    // The arguments in their places, the receiver's last (named-arguments.md
    // §4.4): every explicit parameter before it must be given.
    let sig = crate::named::signature(cx, g.def(f).ty_value())?;
    let Ok(slots) = crate::named::plan(cx, &sig, &written, Some(k)) else {
        return Ok(None);
    };
    if !matches!(slots.last(), Some(Slot::Receiver)) {
        return Ok(None);
    }
    let mut args: Vec<Arg> = Vec::new();
    for slot in &slots[..slots.len() - 1] {
        match slot {
            Slot::Given(arg) => args.push(*arg),
            _ => return Ok(None),
        }
    }
    Ok(Some((field, f, args)))
}

/// K3 (docs/proposals/postponement.md §5.2, §5.4): a method section `.f …`
/// checked against `dom -> cod` with `dom` still an unknown, as in `let g :=
/// .drop 1` or `List.map .position ds`, waits on `dom` and is checked against
/// the function type once `dom`'s head is known, from its syntax. The
/// section is nothing but a dot call on its argument, so it has nothing to
/// elaborate before `dom` is known: like a record literal (K1), it keeps
/// nothing elaborated (invariant 6). Checked whole rather than as the lambda
/// `x => x.f …` with a `.f` waiting inside (the note's first reading of K3),
/// so that it is what it is when `dom` is known from the start: the partial
/// application `T.f a…` where the receiver comes last (D506), not the lambda
/// around it. A section whose argument's type is known but whose view meets
/// an unknown further on is a lambda with a `.f` waiting inside (K2),
/// carrying the section's message ([`find_in_view`]).
struct Section {
    section: Expr,
    /// The function type it is checked against, as the placeholder has it.
    expected: Value,
}

impl crate::queue::Check for Section {
    fn looks_up(&self) -> bool {
        true
    }

    fn display(&self, _cx: &Ctx) -> Option<String> {
        Some(crate::queue::syntax(&self.section))
    }

    fn resume(&self, cx: &mut Ctx) -> Result<crate::queue::Resumed> {
        let term = crate::check::check(cx, &self.section, &self.expected)?;
        Ok(crate::queue::Resumed::Done(term))
    }
}

/// [`Section`]: `section` checked against `expected`, `dom -> cod`, queued
/// if `dom`'s head is an unknown, giving its placeholder; `None` otherwise.
pub(crate) fn queue_section(
    cx: &mut Ctx,
    section: &Expr,
    dom: &Value,
    expected: &Value,
) -> Result<Option<Term>> {
    queue_section_with(cx, section, dom, expected, section_unknown)
}

/// [`queue_section`], with the error to give if `dom` is never known.
pub(crate) fn queue_section_with(
    cx: &mut Ctx,
    section: &Expr,
    dom: &Value,
    expected: &Value,
    unknown: impl FnOnce(&Ctx, &AstName) -> Diagnostic,
) -> Result<Option<Term>> {
    let Value::Neutral(Head::Meta(blocker), _) = force(&cx.g(), dom.clone())? else {
        return Ok(None);
    };
    let field = section.section_name().expect("a section");
    let check = Section {
        section: section.clone(),
        expected: expected.clone(),
    };
    let error = unknown(cx, field);
    let term = crate::queue::queue(cx, Rc::new(check), on(blocker), expected.clone(), error)?;
    Ok(Some(term))
}

/// A method section whose argument's type isn't known: `let f := .drop 1`
/// with nothing to say what `f` is applied to.
fn section_unknown(cx: &Ctx, field: &AstName) -> Diagnostic {
    cx.error(
        "E-CANNOT-INFER",
        format!("can't tell what `.{}` is applied to", field.text),
        "the type of the value this section takes isn't known here",
    )
    .with_kind(Kind::CannotInfer)
    .with_note(format!(
        "`.{f} …` is `x => x.{f} …`, and `{f}` is looked up in the namespace of `x`'s \
         type, so that type must be known: pipe a value into it (`xs |> .{f} …`), pass it \
         where a function of a known type is expected, or annotate it, as in \
         `(.{f} …: List Nat -> List Nat)`",
        f = field.text
    ))
}

/// The namespaces tried, for messages: "`Price` or `Nat`". The types the
/// compiler writes for a computation's result (`CompD d e t` for `{e} t`, and
/// what an ability's operations give) are left out, unless nothing else was
/// tried.
fn tried_list(cx: &Ctx, tried: &[TyHead]) -> String {
    let generated = |h: TyHead| matches!(h, TyHead::Def(id) if cx.g().def(id).name().contains('%'));
    let shown: Vec<TyHead> = tried
        .iter()
        .copied()
        .filter(|h| !is_computation_head(cx, *h) && !generated(*h))
        .collect();
    let shown = if shown.is_empty() { tried } else { &shown };
    let names: Vec<String> = shown
        .iter()
        .map(|h| format!("`{}`", told(cx, *h)))
        .collect();
    names.join(" or ")
}

/// The namespace of `h` in a message: a type or a type function that this file
/// imports under another name by that name, else as it is declared.
fn told(cx: &Ctx, h: TyHead) -> String {
    let declaration = match h {
        TyHead::Data(d) if cx.g().env.registry().loaded_data(Builtin::UnitType) == Some(d) => {
            return "()".to_string();
        }
        TyHead::Data(d) => Declaration::Data(d),
        TyHead::Def(id) => Declaration::Def(id),
        TyHead::Eq | TyHead::Function => return scope::display(&namespace(cx, h)).to_string(),
    };
    (cx.e.renamed_here(declaration))
        .unwrap_or_else(|| scope::display(&namespace(cx, h)).to_string())
}

/// Whether `h` is one of the definitions a computation's type is written
/// with: `CompIn`, `CompD` or `Delay`.
fn is_computation_head(cx: &Ctx, h: TyHead) -> bool {
    let TyHead::Def(id) = h else {
        return false;
    };
    let g = cx.g();
    [
        g.env.registry().def(Builtin::CompIn),
        g.env.registry().def(Builtin::CompD),
        g.env.builtins().primitive_id(Primitive::Delay),
    ]
    .contains(&Some(id))
}

/// `E-AMBIGUOUS`: two namespaces this file imports with `(..)` each add
/// `.field` to the receiver's type.
fn ambiguous_extension(cx: &Ctx, recv: &Expr, field: &AstName, keys: &[String]) -> Diagnostic {
    let shown_keys: Vec<String> = keys
        .iter()
        .map(|k| format!("`{}`", scope::display(k)))
        .collect();
    let call = match recv {
        Expr::Var(n) if written(n) => format!("`{}.{}`", n.text, field.text),
        _ => format!("`.{}`", field.text),
    };
    let example = |function: &str| match recv {
        Expr::Var(n) if written(n) => format!("`{function} {} …`", n.text),
        _ => format!("`|> {function} …`"),
    };
    // A full name that this file wouldn't read as one is no way to say which.
    let way = match keys.iter().find(|key| cx.e.full_names_reach(key)) {
        Some(key) => format!(
            "write the one you mean in full, e.g. {}",
            example(scope::display(key))
        ),
        None => match keys.iter().find_map(|key| cx.e.import_of_namespace(key)) {
            Some((import, name)) => format!(
                "write the one you mean with its namespace, e.g. add `{import}` and write {}",
                example(&name)
            ),
            None => "import only the one you mean".to_string(),
        },
    };
    cx.error(
        "E-AMBIGUOUS",
        format!("{call} could mean {}", shown_keys.join(" or ")),
        "two imported namespaces add this function",
    )
    .with_note(format!("this file imports both; {way}"))
}

/// The view reached a definition that can't be unfolded further.
fn blocked(cx: &Ctx, recv: &Expr, field: &AstName, tried: &[TyHead]) -> Diagnostic {
    let last = tried.last().expect("a head was tried");
    if let TyHead::Def(id) = last
        && cx.e.has_error(*id)
    {
        cx.e.note_of_error_in(*id);
    }
    cx.error(
        "E-NO-NAMESPACE",
        format!(
            "{}'s type has no `{}`, and can't be unfolded any further",
            shown(recv),
            field.text
        ),
        format!("looked in {}", tried_list(cx, tried)),
    )
    .with_note(format!(
        "`{}` is stuck: its definition can't take a step while what it's applied to is unknown",
        scope::display(&namespace(cx, *last))
    ))
}

/// What the functions of the type aliases a file can see give for `.f`,
/// once the view has found nothing (D3941,
/// docs/proposals/alias-dot-lookup.md §3).
enum Fallback {
    /// `A.f`: the alias, the function, and its name as shown.
    Found(DefId, DefId, String),
    /// Several fit: their names as shown, sorted.
    Ambiguous(Vec<String>),
    /// Some fit, but one of them only by settling this unknown in the
    /// receiver's type: the call waits rather than choose an alias that
    /// would settle it.
    Unsettled(usize),
    Nothing,
}

/// `A.f` for `x.f` where `x`'s type doesn't mention the alias `A` but is
/// `A` (`barcodes.concat.fewest` with `type Barcode = List Stripe`): the
/// aliases visible by their short names, from this namespace or this
/// file's imports, whose `f` takes a value of the alias first and whose
/// parameter `x`'s type unifies with. One of this namespace's wins over
/// imported ones; two left are ambiguous. The call it makes is the prefix
/// form's, `A.f x`, so terms and hashes are as if that were written.
fn alias_fallback(
    cx: &Ctx,
    field: &AstName,
    tried: &[TyHead],
    receiver_ty: &Ty,
) -> Result<Fallback> {
    let (mut fits, unsettled) = alias_fits(cx, Some(&field.text), tried, receiver_ty)?;
    if fits.is_empty() {
        return Ok(Fallback::Nothing);
    }
    if let Some(blocker) = unsettled {
        return Ok(Fallback::Unsettled(blocker));
    }
    if fits.iter().any(|fit| fit.own) {
        fits.retain(|fit| fit.own);
    }
    if fits.len() == 1 {
        let fit = fits.remove(0);
        return Ok(Fallback::Found(fit.alias, fit.f, fit.shown));
    }
    let mut names: Vec<String> = fits.into_iter().map(|fit| fit.shown).collect();
    names.sort();
    Ok(Fallback::Ambiguous(names))
}

/// An alias's function that fits a receiver ([`alias_fits`]).
struct AliasFit {
    alias: DefId,
    f: DefId,
    /// Its name as written here.
    shown: String,
    /// Whether the alias is this namespace's own.
    own: bool,
    /// The function's name inside the alias's namespace, and its key.
    member: String,
    key: String,
}

/// The aliases' functions that fit a receiver of `receiver_ty`, whose view
/// has tried `tried`: those called `name`, or every one if it is `None`
/// (completion). The second is an unknown still in the receiver's type, if
/// one of them fits only by settling some.
fn alias_fits(
    cx: &Ctx,
    name: Option<&str>,
    tried: &[TyHead],
    receiver_ty: &Ty,
) -> Result<(Vec<AliasFit>, Option<usize>)> {
    if cx.e.unit.loading_prelude {
        return Ok((Vec::new(), None));
    }
    let g = cx.g();
    let level = cx.level();
    let tried_namespaces: Vec<String> = tried.iter().map(|h| namespace(cx, *h)).collect();
    // By name and head first, which needs no unification: a function `f`
    // of an alias taking the alias first, which unfolds to a head the view
    // has tried.
    let mut candidates: Vec<(DefId, DefId, usize, String, String, bool)> = Vec::new();
    // With a name, to the read recorder one question, [`Ask::AliasMembers`]:
    // the keys called that which the module can see, as it can their owner
    // (`Elaborator::alias_members_answer`). A key whose owner it can't see
    // is never a fit (its alias doesn't resolve below), so what is read of
    // it is left off the list, which would otherwise depend on what else
    // the session holds.
    let keys: Box<dyn Iterator<Item = &String>> = match name {
        Some(n) => {
            crate::reads::note(|| Ask::AliasMembers(n.to_string()), || [0; 32]);
            Box::new(cx.e.scope.keys_unrecorded())
        }
        None => Box::new(cx.e.scope.keys()),
    };
    for key in keys {
        // Every name there is comes here, at each dot call that finds nothing:
        // most end in another name, and are looked at no further.
        if name.is_some_and(|n| !key.ends_with(n)) {
            continue;
        }
        let Some((owner, member)) = key.rsplit_once('.') else {
            continue;
        };
        if name.is_some_and(|n| n != member)
            || member.starts_with('%')
            || owner.contains('%')
            || tried_namespaces.iter().any(|ns| ns == owner)
        {
            continue;
        }
        // A function the module can't see is never offered, even of an
        // alias it can: whether it is loaded depends on the run.
        if name.is_some() && !cx.e.alias_owner_visible(key) {
            continue;
        }
        let seen = name.is_none() || cx.e.alias_owner_visible(owner);
        let candidate = crate::reads::unrecorded_unless(seen, &cx.e.kernel.env, || {
            if cx.e.tables.helper_keys.contains_key(key) {
                return None;
            }
            let (Some((Global::Def(alias), _)), Some((Global::Def(f), _))) =
                (cx.e.scope.get(owner), cx.e.scope.get(key))
            else {
                return None;
            };
            if !is_alias(&g, alias) {
                return None;
            }
            let all = params(&g, f);
            let depth = all.iter().position(|p| p.icit == Icit::Explicit)?;
            let env: Vec<Value> = (0..depth).map(|j| Value::var_unmarked(level + j)).collect();
            let hs = heads(&g, Ty::Term(all[depth].ty.clone(), env)).ok()?;
            (hs.first() == Some(&TyHead::Def(alias)) && hs.iter().any(|h| tried.contains(h)))
                .then(|| (alias, f, depth, owner.to_string(), member.to_string(), seen))
        });
        candidates.extend(candidate);
    }
    if candidates.is_empty() {
        return Ok((Vec::new(), None));
    }
    let receiver = match receiver_ty {
        Ty::Value(value) => value.clone(),
        Ty::Term(term, env) => eval(&g, env, term)?,
    };
    let mut fits: Vec<AliasFit> = Vec::new();
    let mut unsettled = None;
    for (alias, f, depth, owner, member, seen) in candidates {
        let own =
            crate::reads::unrecorded_unless(seen, &cx.e.kernel.env, || -> Result<Option<_>> {
                let settles = match takes_receiver(cx, f, depth, &receiver)? {
                    Takes::No => return Ok(None),
                    Takes::AsItIs => None,
                    Takes::Settling(unknown) => Some(unknown),
                };
                let own = match cx.e.resolve_short(scope::short(&owner), false) {
                    scope::Resolved::Found {
                        global: Global::Def(id),
                        level,
                        ..
                    } if id == alias => match level {
                        scope::Level::Module => Some(true),
                        scope::Level::Import | scope::Level::Wildcard => Some(false),
                        _ => None,
                    },
                    _ => None,
                };
                Ok(own.map(|own| (own, settles)))
            })?;
        let Some((own, settling)) = own else {
            continue;
        };
        unsettled = unsettled.or(settling);
        let key = format!("{owner}.{member}");
        let shown = cx.e.shortest_written(&key);
        fits.push(AliasFit {
            alias,
            f,
            shown,
            own,
            member,
            key,
        });
    }
    Ok((fits, unsettled))
}

/// What `recv.` offers beyond its view's members: the aliases' functions
/// [`alias_fallback`] would call, each name once, and none that two imported
/// aliases both give (the call would be ambiguous) or while the receiver's
/// type is unsettled.
fn alias_members(
    cx: &Ctx,
    tried: &[TyHead],
    receiver_ty: &Ty,
) -> Result<Vec<(String, String, DefId)>> {
    let (mut fits, unsettled) = alias_fits(cx, None, tried, receiver_ty)?;
    if unsettled.is_some() {
        return Ok(Vec::new());
    }
    fits.sort_by(|a, b| a.member.cmp(&b.member));
    let mut out: Vec<(String, String, DefId)> = Vec::new();
    for group in fits.chunk_by(|a, b| a.member == b.member) {
        let own: Vec<&AliasFit> = group.iter().filter(|fit| fit.own).collect();
        let chosen: Vec<&AliasFit> = match own.is_empty() {
            true => group.iter().collect(),
            false => own,
        };
        if let [fit] = chosen[..] {
            out.push((fit.member.clone(), fit.key.clone(), fit.f));
        }
    }
    Ok(out)
}

/// Whether `id` is a type alias: a definition of a type whose body is a
/// type to unfold to, not a case tree, and not hidden (opaque).
fn is_alias(g: &Ev, id: DefId) -> bool {
    let def = g.def(id);
    let mut ty = def.ty().strip_loc();
    while let Term::Pi(_, _, _, cod, _) = ty {
        ty = cod.strip_loc();
    }
    if !matches!(ty, Term::Sort(_)) {
        return false;
    }
    stitchwort_core::value::body_seen(g, id).is_some_and(|body| {
        let inner = Term::peel_lams_rc(body, def.arity());
        !matches!(inner.strip_loc(), Term::Case(..) | Term::NumCase(..))
    })
}

/// Whether the file can name `alias`, whose key is `owner`, by its short name
/// alone, as [`alias_fits`] asks: its own namespace's, or an imported one.
fn sees_short(cx: &Ctx, owner: &str, alias: DefId) -> bool {
    matches!(
        cx.e.resolve_short(scope::short(owner), false),
        scope::Resolved::Found { global: Global::Def(id), .. } if id == alias
    )
}

/// Whether a function takes a receiver first ([`takes_receiver`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Takes {
    No,
    /// Whatever the unknowns in the receiver's type turn out to be: `Routes
    /// e`, which is `List (Route e)`, takes a `List (Route ?r)`.
    AsItIs,
    /// Only by settling this one, and perhaps others: `Barcode`, which is
    /// `List Stripe`, takes a `List ?a`.
    Settling(usize),
}

/// Whether `receiver` unifies with the type of `f`'s parameter at `depth`
/// (its first explicit one), with unknowns for the parameters before it.
/// What the comparison solved is taken back.
fn takes_receiver(cx: &Ctx, f: DefId, depth: usize, receiver: &Value) -> Result<Takes> {
    let g = cx.g();
    let all = params(&g, f);
    let mark = cx.e.attempt.mark();
    let unknowns = unsolved_all(cx, receiver);
    let result = (|| -> Result<Takes> {
        let mut env = Vec::with_capacity(depth);
        for _ in 0..depth {
            env.push(cx.eval(&cx.fresh_meta())?);
        }
        let param = eval(&g, &env, &all[depth].ty)?;
        if !crate::unify::unify(&cx.u_typed(), cx.level(), &param, receiver)? {
            return Ok(Takes::No);
        }
        // An unknown may have been given the function's own instead of the
        // other way round, which settles nothing as long as no two were
        // given the same.
        let mut left = Vec::new();
        for m in unknowns {
            let mut value = Value::Neutral(Head::Meta(m), Default::default());
            value = force(&g, value)?;
            match value {
                Value::Neutral(Head::Meta(now), _) if !left.contains(&now) => left.push(now),
                _ => return Ok(Takes::Settling(m)),
            }
        }
        Ok(Takes::AsItIs)
    })();
    cx.e.restore_attempt(mark);
    match result {
        Ok(takes) => Ok(takes),
        Err(e) if crate::undo::fatal(&e) => Err(e),
        Err(_) => Ok(Takes::No),
    }
}

/// An unknown not yet solved in `value`, if there is one.
fn unsolved_in(cx: &Ctx, value: &Value) -> Option<usize> {
    unsolved_all(cx, value).first().copied()
}

/// The unknowns not yet solved in `value`, each once. Not by reading it back:
/// a receiver's type may hold stand-ins for a call's implicit arguments
/// ([`receiver_type`]), which are no variables of the context.
fn unsolved_all(cx: &Ctx, value: &Value) -> Vec<usize> {
    (crate::check::unknowns_in(cx, value).into_iter().flatten())
        .filter_map(|(m, solution)| solution.is_none().then_some(m))
        .collect()
}

/// `E-AMBIGUOUS`: the functions of several visible aliases fit a value
/// whose type mentions none of them.
fn ambiguous_alias(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    receiver_ty: &Ty,
    names: &[String],
) -> Diagnostic {
    let g = cx.g();
    let shown_names: Vec<String> = names.iter().map(|n| format!("`{n}`")).collect();
    let ty = match receiver_ty {
        Ty::Value(value) => Some(value.clone()),
        Ty::Term(term, env) => eval(&g, env, term).ok(),
    };
    let what = match ty {
        Some(ty) => format!("{} has type `{}`", shown(recv), cx.show(&ty)),
        None => format!("{}'s type", shown(recv)),
    };
    let example = match recv {
        Expr::Var(n) if written(n) => format!("`{} {}`", names[0], n.text),
        _ => format!("`|> {}`", names[0]),
    };
    Diagnostic::error(
        "E-AMBIGUOUS",
        format!(
            "`.{}` could mean {}",
            field.text,
            scope::or_list(&shown_names)
        ),
    )
    .with_label(field.span, "the value's type is each of these aliases")
    .with_note(format!(
        "{what}, which names none of them, so `.{}` was looked up among the aliases this \
         file sees; write the one you mean in full, e.g. {example}, or annotate the value \
         with its alias",
        field.text
    ))
}

/// `E-UNKNOWN-FIELD`: the type has no field or function `field`. Lists a
/// record's fields, and near misses among the namespace's functions.
fn unknown_member(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    tried: &[TyHead],
    receiver_ty: Ty,
) -> Diagnostic {
    unrun_or(cx, recv, field, tried, &receiver_ty, || {
        unknown_member_worded(cx, recv, field, tried, receiver_ty.clone())
    })
}

/// The error for `recv.field`, which `tried` has nothing for: `otherwise`,
/// unless the receiver, of type `receiver_ty`, is a computation that nothing
/// has run. Then it is about the result, and marked
/// ([`Diagnostic::with_unrun`]): whoever meets it may have the error
/// of a run to report instead.
fn unrun_or(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    tried: &[TyHead],
    receiver_ty: &Ty,
    otherwise: impl FnOnce() -> Diagnostic,
) -> Diagnostic {
    // A blocked lookup carries it until the receiver's type is settled, and
    // then drops it: its scans count only if it is reported.
    crate::reads::for_diagnostic(|| match unrun_result(cx, tried, receiver_ty) {
        Ok(Some((ty, result))) => unrun_worded(cx, recv, field, &ty, result)
            .unwrap_or_else(otherwise)
            .with_unrun(),
        _ => otherwise(),
    })
}

/// The type of a receiver that is a computation left as written, and that of
/// its result. Only where the declaration has a call that can't be judged
/// before it is elaborated: every other computation is run where a field is
/// wanted of it, unless its type is written `Effect.Comp …`, whose fields are
/// that type's own.
fn unrun_result(cx: &Ctx, tried: &[TyHead], receiver_ty: &Ty) -> Result<Option<(Value, Value)>> {
    if !cx.e.decl.further.met_unjudged() {
        return Ok(None);
    }
    // A library file loaded before `Comp` has no computations.
    let Ok(comp) = crate::effects::data(cx, Builtin::Comp) else {
        return Ok(None);
    };
    if !(tried.iter()).all(|h| *h == TyHead::Data(comp) || is_computation_head(cx, *h)) {
        return Ok(None);
    }
    let ty = match receiver_ty {
        Ty::Term(term, _) if matches!(strip(term).spine().0, Term::Data(..)) => return Ok(None),
        Ty::Term(term, env) => eval(&cx.g(), env, term)?,
        Ty::Value(ty) => ty.clone(),
    };
    let parts = crate::effects::comp_parts(cx, &ty)?;
    Ok(parts.map(|(_, result)| (ty, result)))
}

/// The error for `recv.field` where `recv`, of type `ty`, is a computation
/// that nothing has run: the one its result, of type `result`, gets, or, if
/// that has a `field`, that it has to be run. `None` if that isn't known.
fn unrun_worded(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    ty: &Value,
    result: Value,
) -> Option<Diagnostic> {
    match find_in_view(cx, recv, field, Ty::Value(result), false, true) {
        Err(e) => return (!crate::undo::fatal(&e)).then_some(e),
        Ok(Lookup::Blocked(..)) => return None,
        Ok(_) => {}
    }
    let it = shown(recv);
    let name = &field.text;
    let value = if it.starts_with('`') {
        it.trim_matches('`')
    } else {
        "…"
    };
    Some(
        Diagnostic::unknown_field(format!(
            "{it} is a computation that hasn't been run, so it has no `{name}`"
        ))
        .with_label(
            field.span,
            format!(
                "only its result has a `{name}`: this has type `{}`",
                cx.show(ty)
            ),
        )
        .with_note(format!(
            "run it first, by giving its result a name: `let result := {value}`, then \
             `result.{name}`"
        )),
    )
}

fn unknown_member_worded(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    tried: &[TyHead],
    receiver_ty: Ty,
) -> Diagnostic {
    let g = cx.g();
    let last = *tried.last().expect("a head was tried");
    let ns = namespace(cx, last);
    let mut d = Diagnostic::unknown_field(format!(
        "`{}` has no field or function `{}`",
        told(cx, last),
        field.text
    ))
    .with_label(field.span, format!("looked in {}", tried_list(cx, tried)));
    let prefix = format!("{ns}.");
    let abstract_outside = matches!(last, TyHead::Data(dd) if cx.e.abstract_outside(dd).is_some());
    let mut near: Vec<(usize, String)> =
        cx.e.scope
            .keys()
            .filter_map(|k| {
                let member = k.strip_prefix(&prefix)?;
                if member.contains('.') || member.starts_with('%') {
                    return None;
                }
                // An abstract type's fields are hidden outside its home, so
                // suggesting one would name something the reader can't use.
                if abstract_outside && cx.e.scope.is_member(k) {
                    return None;
                }
                let distance = scope::edit_distance(member, &field.text);
                scope::near_miss(distance, &field.text).then(|| (distance, member.to_string()))
            })
            .collect();
    let wanted = cx.body_wants_proof();
    near.sort();
    let near =
        cx.e.filter_by_wanted(near, |(_, member)| format!("{prefix}{member}"), wanted);
    let mut elsewhere = elsewhere_taking(cx, field, tried, &receiver_ty);
    // A function that exists elsewhere is the better explanation (its own
    // note below), so a meaning-based guess would only be noise.
    let taken_elsewhere = elsewhere.is_some();
    let explained = taken_elsewhere || in_scope_taking(cx, field, tried).is_some();
    let meant = if explained {
        Vec::new()
    } else {
        scope::meaning_suggestions(&ns, &field.text, |full| cx.e.scope.get(full).is_some())
    };
    let meant =
        cx.e.filter_by_wanted(meant, |member| format!("{prefix}{member}"), wanted);
    if let Some(best) = meant.first() {
        let all: Vec<String> = meant.iter().map(|m| format!("`{m}`")).collect();
        d = d
            .with_note(format!("did you mean {}?", scope::or_list(&all)))
            .with_replacement(best.as_str());
    } else if let Some((_, best)) = near.first() {
        d = d
            .with_note(format!("did you mean `{best}`?"))
            .with_replacement(best.as_str());
    } else if !abstract_outside {
        let mut alike = if explained {
            Vec::new()
        } else {
            cx.e.otherwise_named(&ns, &field.text, wanted)
        };
        if alike.is_empty() {
            alike = continuing(cx, &prefix, field);
            // The type's own function goes before another's that wouldn't
            // take this value.
            if !alike.is_empty() {
                elsewhere = elsewhere.filter(|e| e.fits);
            }
        }
        if !alike.is_empty() {
            let alike: Vec<String> = alike.iter().map(|m| format!("`{m}`")).collect();
            d = d.with_note(format!("did you mean {}?", scope::or_list(&alike)));
        } else if !explained && let Some((full, more)) = of_any_type(cx, field) {
            let rest = if more { " …" } else { "" };
            let call = match recv {
                Expr::Var(n) if written(n) => format!("`{full} {}{rest}`", n.text),
                _ => format!("`|> {full}{rest}`"),
            };
            d = d.with_note(format!("`{full}` takes a value of any type: write {call}"));
        }
    }
    // A one-constructor type reads its fields with dots, as a record does
    // (`h.left` on `p ∧ q`).
    if let TyHead::Data(dd) = last
        && g.data(dd).ctors().len() == 1
        && cx.e.abstract_outside(dd).is_none()
    {
        let fields: Vec<String> = g.data(dd).ctors()[0]
            .fields
            .iter()
            .map(|(f, _)| format!("`{f}`"))
            .collect();
        d = d.with_note(if fields.is_empty() {
            "it has no fields".to_string()
        } else {
            format!("its fields are {}", fields.join(", "))
        });
        // Pairs read `.fst` and `.snd`, so a conjunction's fields are easy
        // to misname after them.
        if scope::display(&ns) == "And"
            && let Some(right) = match field.text.as_str() {
                "fst" => Some("left"),
                "snd" => Some("right"),
                _ => None,
            }
        {
            d = d
                .with_note(format!(
                    "a conjunction's fields are `left` and `right`, not `fst` and `snd`: write `.{right}`"
                ))
                .with_replacement(right);
        }
    }
    // `impossible` belongs to `Void` and `Empty`; an equation that can't hold
    // is a proof of neither, though `cases` closes a goal by it.
    if last == TyHead::Eq && field.text == "impossible" {
        d = d.with_note(
            "`impossible` is for a proof of `Void` or `Empty`, and this proves an equation. If \
             its two sides can never be equal, have it in scope under a name (`let clash := …`) \
             and write `cases` alone, without the name, for the proof",
        );
    }
    if field.text == "ext"
        && let TyHead::Data(dd) = last
        && let Some(note) = cx.e.ext_refusal(dd, &told(cx, last))
    {
        d = d.with_note(note);
    }
    // The derived enumeration index is left out of a module that declares
    // one of its names (docs/proposals/enum-index.md §5.2).
    if crate::derive_index::NAMES.contains(&field.text.as_str()) {
        let ty = cx.e.relative_to_root(&ns);
        let own = crate::derive_index::NAMES
            .iter()
            .filter(|n| **n != field.text)
            .map(|n| format!("{ty}.{n}"))
            .find(|full| cx.e.unit.module.items.iter().any(|i| &i.name == full));
        if let Some(own) = own {
            d = d.with_note(format!(
                "`{ty}` has no derived `{}` because this module declares its own `{own}`, and a module that does keeps its own names and gets none of the derived ones",
                field.text
            ));
        }
    }
    // An extension in a namespace this file doesn't import.
    let hidden = tried.iter().find_map(|h| {
        cx.e.hidden_extender_note(&format!("{}.{}", namespace(cx, *h), field.text))
    });
    if let Some((note, ns, item)) = hidden {
        return d.with_note(note).with_import(ns, item);
    }
    if last == TyHead::Function
        && let Ok(Some(note)) = apply_first(cx, recv, field, receiver_ty.clone())
    {
        d = d.with_note(note);
    }
    // Failing one the module sees, those of namespaces it doesn't import,
    // which a check of it alone hasn't loaded: their types are unknown, so
    // the note says what to look for. Writing the full path imports it.
    if !taken_elsewhere && cx.e.unit.module.closure.is_some() && !cx.e.only_tested() {
        let owner = scope::display(&ns);
        let owner = owner.rsplit('.').next().unwrap_or(owner);
        // Not an extension of a data type other than those looked in: it
        // may take a synonym of one, or a type the index can't tell.
        let mut maybe: Vec<(String, String)> = tried
            .iter()
            .flat_map(|h| {
                let target = format!("{}.{}", namespace(cx, *h), field.text);
                cx.e.session.project.ending_on(&target)
            })
            .collect();
        maybe.sort_by(|a, b| a.1.cmp(&b.1));
        maybe.dedup();
        for (home, key) in cx.e.unimported(maybe) {
            let call = match recv {
                Expr::Var(n) if written(n) => format!("`{key} {}`", n.text),
                _ => format!("`|> {key}`"),
            };
            d = d.with_note(format!(
                "`{key}`, in `{home}`, which this namespace doesn't import, may take a \
                 `{owner}`: if it does, write {call}"
            ));
        }
    }
    if let Some(Elsewhere {
        full,
        param_heads,
        more,
        import,
        fits: _,
    }) = elsewhere
    {
        let rest = if more { " …" } else { "" };
        let call = match recv {
            Expr::Var(n) if written(n) => format!("`{full} {}{rest}`", n.text),
            _ => format!("`|> {full}{rest}`"),
        };
        let alias = unmentioned_alias(cx, &param_heads, tried, receiver_ty);
        d = d.with_note(match alias {
            Some((alias, ty)) => format!(
                "{} has type `{ty}` here, which doesn't mention `{alias}`, so `.{}` was \
                 looked up in {}; `{full}` takes {}: write {call}, or annotate \
                 the value as `{alias}` where it's made",
                shown(recv),
                field.text,
                tried_list(cx, tried),
                crate::a_type(&alias)
            ),
            None => {
                let owner = scope::display(&ns);
                let owner = owner.rsplit('.').next().unwrap_or(owner);
                format!(
                    "`{full}` takes {} first: write {call}",
                    crate::a_type(owner)
                )
            }
        });
        if let Some((ns, name)) = import {
            d = d
                .with_note(format!(
                    "with `{name}` imported, `import {ns} ({name})`, `.{}` is found on this \
                     value as it is",
                    field.text
                ))
                .with_import(ns, name);
        }
    }
    if let Some(place) = in_scope_taking(cx, field, tried) {
        let owner = scope::display(&ns);
        let owner = owner.rsplit('.').next().unwrap_or(owner);
        let argument = match recv {
            Expr::Var(n) if written(n) => n.text.to_string(),
            _ => "…".to_string(),
        };
        let call = match place {
            None => format!("`{} {argument}`", field.text),
            Some(name) => format!("`{} …` with `{argument}` as its `{name}`", field.text),
        };
        d = d.with_note(format!(
            "`{}` is in scope but isn't in `{owner}`'s namespace: write {call}",
            field.text
        ));
    }
    d
}

/// For a `.field` that `Function` doesn't have, on a function: apply it
/// first. `h.flipped` on `h: ∀ (n: Nat) => n = n` means `(h n).flipped`.
fn apply_first(cx: &Ctx, recv: &Expr, field: &AstName, ty: Ty) -> Result<Option<String>> {
    let g = cx.g();
    let value = match ty {
        Ty::Term(term, env) => eval(&g, &env, &term)?,
        Ty::Value(value) => value,
    };
    let value = force(&g, value)?;
    let Value::Pi(name, _, _, _, _) = &value else {
        return Ok(None);
    };
    let argument = match name.to_string() {
        n if n.is_empty() || n == "_" || n.starts_with('%') => "x".to_string(),
        n => n,
    };
    let (whole, call) = match recv {
        Expr::Var(n) if written(n) => (format!("`{}`", n.text), n.text.to_string()),
        _ => ("it".to_string(), "…".to_string()),
    };
    if field.text == crate::time::COST_SUFFIX && helper_owner(cx, recv).is_some() {
        return Ok(Some(format!(
            "`M.cost` is what an interface's method `M` costs at an instance \
             (`Ord.compare.cost`), and {whole} isn't a method: the calls it makes are \
             `{call}.time`"
        )));
    }
    // `¬((a == b) = True)`: what it takes is a test fact, built from a proof
    // of what that reads as, so there is nothing to `.read`.
    if field.text == "read"
        && let Value::Pi(_, _, domain, _, _) = &value
        && crate::reading::test_fact(cx, domain)?.is_some()
    {
        return Ok(Some(format!(
            "{whole} takes a proof of `{}`, and a proof of what that says will do: apply it \
             without the `.read`, `{call} proof`",
            cx.show(domain)
        )));
    }
    // Not `cases::is_proposition`, which says yes where it can't tell, as of
    // `x => []`, whose type isn't all known.
    let proof = crate::patlet::proposition(cx, &value)?
        || crate::patlet::stuck(cx, &value)? && crate::patlet::stuck_proposition(cx, &value)?;
    let what = if proof {
        format!("{whole} is a proof for every `{argument}`")
    } else {
        format!("{whole} is a function")
    };
    Ok(Some(format!(
        "{what}: to use `.{f}` on what it gives, apply it first, `({call} {argument}).{f}`",
        f = field.text
    )))
}

/// A function found in another namespace, for a suggestion.
struct Elsewhere {
    /// The name as this file would write it.
    full: String,
    /// The heads of the first explicit parameter's type.
    param_heads: Vec<TyHead>,
    /// Whether explicit parameters follow the receiver's.
    more: bool,
    /// Where the parameter is an alias that the file doesn't see by its short
    /// name, and the call would be found if it did: the namespace to import
    /// it from, and the alias.
    import: Option<(String, String)>,
    /// Whether the parameter's whole type, not only its head, takes the
    /// receiver.
    fits: bool,
}

/// The functions of the namespace `prefix` (with its dot) whose names go on
/// from `field` by whole words, `joinWith` for `join`, if they are three at
/// most: more say little. Not the theorems about it.
fn continuing(cx: &Ctx, prefix: &str, field: &AstName) -> Vec<String> {
    const NAMED: usize = 3;
    let index = cx.e.library_index();
    let found: Vec<String> = cx
        .e
        .scope
        .keys()
        .filter(|key| {
            key.strip_prefix(prefix).is_some_and(|member| {
                !member.contains('.') && scope::continues_name(member, &field.text)
            }) && !cx.e.tables.helper_keys.contains_key(key)
                && match (&index, cx.e.scope.get(key)) {
                    // A library function is offered whether its file is
                    // loaded or not.
                    (Some(index), _) if index.owner(key).is_some() => index.is_written(key, true),
                    (_, Some((Global::Def(f), _))) => seen(cx, f),
                    _ => false,
                }
        })
        .map(|key| key[prefix.len()..].to_string())
        .collect();
    let mut found =
        cx.e.without_proofs(found, |member| format!("{prefix}{member}"));
    found.sort();
    if found.len() > NAMED {
        return Vec::new();
    }
    found
}

/// Whether the module sees `f` ([`crate::auto::visible`]), so that a note
/// doesn't depend on what else the run checked.
fn seen(cx: &Ctx, f: DefId) -> bool {
    let paused = cx.e.kernel.env.pause_reads();
    let seen = crate::auto::visible(cx.e, f);
    cx.e.kernel.env.resume_reads(paused);
    seen
}

/// A definition `U.field` in another namespace whose first explicit
/// parameter's type has one of `tried` as a head, so `x |> U.field` would
/// take the receiver: `Text.joinWith` for `.joinWith` on a `List`. Where
/// that parameter is an alias, it must also unify with the receiver's type
/// (as in [`alias_fallback`]), else the suggestion wouldn't check. The
/// first such name in order, as written in messages, one that takes the
/// receiver as it is before one that takes another `List`.
fn elsewhere_taking(
    cx: &Ctx,
    field: &AstName,
    tried: &[TyHead],
    receiver_ty: &Ty,
) -> Option<Elsewhere> {
    let suffix = format!(".{}", field.text);
    let tried_namespaces: Vec<String> = tried.iter().map(|h| namespace(cx, *h)).collect();
    let g = cx.g();
    let level = cx.level();
    let receiver = match receiver_ty {
        Ty::Value(value) => value.clone(),
        Ty::Term(term, env) => eval(&g, env, term).ok()?,
    };
    // With the receiver's type still unknown, what fits can't be told.
    let settled = unsolved_in(cx, &receiver).is_none();
    let mut found: Vec<(String, Elsewhere)> =
        cx.e.scope
            .keys()
            .filter_map(|key| {
                let owner = key.strip_suffix(&suffix)?;
                if owner.contains('%')
                    || tried_namespaces.iter().any(|ns| ns == owner)
                    || cx.e.tables.helper_keys.contains_key(key)
                {
                    return None;
                }
                let Some((Global::Def(f), _)) = cx.e.scope.get(key) else {
                    return None;
                };
                if !seen(cx, f) {
                    return None;
                }
                let all = params(&g, f);
                let depth = all.iter().position(|p| p.icit == Icit::Explicit)?;
                let env: Vec<Value> = (0..depth).map(|j| Value::var_unmarked(level + j)).collect();
                let hs = heads(&g, Ty::Term(all[depth].ty.clone(), env)).ok()?;
                if !hs.iter().any(|h| tried.contains(h)) {
                    return None;
                }
                let mut import = None;
                let takes = takes_receiver(cx, f, depth, &receiver).ok()?;
                let fits = !(settled && takes == Takes::No);
                if let Some(&TyHead::Def(alias)) = hs.first()
                    && is_alias(&g, alias)
                {
                    if !fits {
                        return None;
                    }
                    if takes == Takes::AsItIs
                        && !sees_short(cx, owner, alias)
                        && let Some((ns, name)) = owner.rsplit_once('.')
                    {
                        import = Some((ns.to_string(), name.to_string()));
                    }
                }
                let more = all[depth + 1..].iter().any(|p| p.icit == Icit::Explicit);
                Some((
                    scope::display(key).to_string(),
                    Elsewhere {
                        full: cx.e.shortest_written(key),
                        param_heads: hs,
                        more,
                        import,
                        fits,
                    },
                ))
            })
            .collect();
    found.sort_by(|a, b| (!a.1.fits, &a.0).cmp(&(!b.1.fits, &b.0)));
    found.into_iter().next().map(|(_, e)| e)
}

/// The one function `U.field` of another namespace whose first explicit
/// parameter is of a type it is given, as `Show.toSource`'s is: its name as
/// this file would write it, and whether it takes more. `None` if there are
/// several, as nothing says which is meant.
fn of_any_type(cx: &Ctx, field: &AstName) -> Option<(String, bool)> {
    let suffix = format!(".{}", field.text);
    let g = cx.g();
    let mut found = (cx.e.scope.keys()).filter_map(|key| {
        let owner = key.strip_suffix(&suffix)?;
        if owner.contains('%') || cx.e.tables.helper_keys.contains_key(key) {
            return None;
        }
        let Some((Global::Def(f), _)) = cx.e.scope.get(key) else {
            return None;
        };
        let all = params(&g, f);
        let first = all.iter().position(|p| p.icit == Icit::Explicit)?;
        let Term::Var(ix) = all[first].ty.strip_loc() else {
            return None;
        };
        let given = all.get(first.checked_sub(ix + 1)?)?;
        if !matches!(given.ty.strip_loc(), Term::Sort(_)) || !seen(cx, f) {
            return None;
        }
        let more = all[first + 1..].iter().any(|p| p.icit == Icit::Explicit);
        Some((cx.e.shortest_written(key), more))
    });
    let one = found.next()?;
    found.next().is_none().then_some(one)
}

/// When the function found elsewhere takes an alias (the first of
/// `param_heads` is a definition that unfolds to one of `tried`) and the
/// receiver's type doesn't mention it anywhere: the alias's name, and the
/// receiver's type as shown.
fn unmentioned_alias(
    cx: &Ctx,
    param_heads: &[TyHead],
    tried: &[TyHead],
    receiver_ty: Ty,
) -> Option<(String, String)> {
    let Some(&TyHead::Def(alias)) = param_heads.first() else {
        return None;
    };
    if tried.contains(&TyHead::Def(alias)) {
        return None;
    }
    let g = cx.g();
    let value = match receiver_ty {
        Ty::Value(value) => value,
        Ty::Term(term, env) => eval(&g, &env, &term).ok()?,
    };
    let term = crate::check::quote_folded(&g, cx.level(), &value).ok()?;
    if term
        .subterms()
        .any(|(t, _)| matches!(t, Term::Def(id) if *id == alias))
    {
        return None;
    }
    let name = scope::display(&namespace(cx, TyHead::Def(alias))).to_string();
    let name = name.rsplit('.').next().unwrap_or(&name).to_string();
    Some((name, cx.show(&value)))
}

/// Whether the bare name `field` is a definition in scope (not a local
/// variable) with an explicit parameter whose type has one of `tried` as a
/// head, so that the plain call could take the receiver: `Some(None)` if
/// that's its first explicit parameter, else `Some` of the parameter's name.
fn in_scope_taking(cx: &Ctx, field: &AstName, tried: &[TyHead]) -> Option<Option<String>> {
    if cx.lookup(&field.text).is_some() {
        return None;
    }
    let scope::Resolved::Found {
        global: Global::Def(f),
        rest,
        ..
    } = cx.e.resolve(&field.text)
    else {
        return None;
    };
    // Not the definition being checked: the plain call would be recursion.
    let module = &cx.e.unit.module;
    if !rest.is_empty()
        || (module.item.is_some() && module.def_items.get(&f) == module.item.as_ref())
    {
        return None;
    }
    let g = cx.g();
    let level = cx.level();
    let all = params(&g, f);
    let explicit = all
        .iter()
        .enumerate()
        .filter(|(_, p)| p.icit == Icit::Explicit);
    for (k, (depth, p)) in explicit.enumerate() {
        let env: Vec<Value> = (0..depth).map(|j| Value::var_unmarked(level + j)).collect();
        let takes = heads(&g, Ty::Term(p.ty.clone(), env))
            .is_ok_and(|hs| hs.iter().any(|h| tried.contains(h)));
        if takes {
            return Some((k > 0).then(|| p.name.to_string()));
        }
    }
    None
}

/// A parameter of `T.f`, from its signature as written.
struct Param {
    icit: Icit,
    name: stitchwort_core::Name,
    /// Its type, in the context of the parameters before it.
    ty: Rc<Term>,
}

/// `T.f`'s parameters, as far as its signature as written spells them out.
fn params(g: &Ev, f: DefId) -> Vec<Param> {
    let mut out = Vec::new();
    let mut ty = g.def(f).ty().clone();
    while let Term::Pi(name, icit, dom, cod, _) = ty.strip_loc() {
        out.push(Param {
            icit: *icit,
            name: name.clone(),
            ty: dom.clone(),
        });
        let next = (**cod).clone();
        ty = next;
    }
    out
}

/// The receiver's place among `params`: the first explicit parameter, as its
/// depth and its index among the explicit parameters (always 0), if its type
/// has `owner` as a head (D303, D306). Nothing searches for a later one.
fn receiver_place(cx: &Ctx, params: &[Param], owner: TyHead) -> Result<Option<(usize, usize)>> {
    let Some(depth) = params.iter().position(|p| p.icit == Icit::Explicit) else {
        return Ok(None);
    };
    let level = cx.level();
    let env: Vec<Value> = (0..depth).map(|k| Value::var_unmarked(level + k)).collect();
    let fits = heads(&cx.g(), Ty::Term(params[depth].ty.clone(), env))?.contains(&owner);
    Ok(fits.then_some((depth, 0)))
}

/// `L-RECEIVER-FIRST` (D307): the definition `f`, in the namespace of a
/// type `T`, takes an explicit `T`, but not as its first explicit
/// parameter, so neither `x.f` nor `x |> T.f` can pass it one. `None` if
/// it's not in a type's namespace, takes no `T`, or takes one first.
pub(crate) fn receiver_not_first(cx: &Ctx, f: DefId, span: Span) -> Result<Option<Diagnostic>> {
    let g = cx.g();
    // The key the namespace lookup uses, as `namespace` gives it: the path
    // in the library, the scope key elsewhere (`Meter.scale`, not
    // `Main.Meter.scale`).
    let def = g.def(f);
    let path = if def.path().starts_with("Std.") {
        def.path().to_string()
    } else {
        def.name().to_string()
    };
    // An extension is looked up in the namespace of the type it extends.
    let target = cx.e.scope.extended(&path).unwrap_or(&path);
    let Some((owner_key, name)) = target.rsplit_once('.') else {
        return Ok(None);
    };
    // A generated definition (`IO.%elim`) isn't written by anyone.
    if name.starts_with('%') {
        return Ok(None);
    }
    let params = params(&g, f);
    let level = cx.level();
    let mut first = true;
    for (depth, p) in params.iter().enumerate() {
        if p.icit != Icit::Explicit {
            continue;
        }
        let env: Vec<Value> = (0..depth).map(|k| Value::var_unmarked(level + k)).collect();
        let found = heads(&g, Ty::Term(p.ty.clone(), env))?
            .into_iter()
            .any(|h| scope::display(&namespace(cx, h)) == scope::display(owner_key));
        if found && first {
            return Ok(None);
        }
        if found {
            let ns = scope::display(owner_key)
                .rsplit('.')
                .next()
                .unwrap_or(owner_key)
                .to_string();
            let shown = scope::display(&path).to_string();
            let var = ns
                .chars()
                .next()
                .map(|c| c.to_lowercase().to_string())
                .unwrap_or_default();
            return Ok(Some(
                Diagnostic::warning(
                    "L-RECEIVER-FIRST",
                    format!(
                        "`{shown}` takes {} but not as its first parameter, so \
                         `{var}.{name}` and `{var} |> {shown}` won't work",
                        crate::a_type(&ns)
                    ),
                )
                .with_label(
                    span,
                    match &*p.name {
                        "_" | "" => format!("its `{ns}` comes after another parameter"),
                        name => format!("`{name}: {ns}` comes after another parameter"),
                    },
                )
                .with_note(format!(
                    "put the main value first{}, then the other arguments, then any \
                     functions; or, for a helper not meant to be called with `.` or `|>`, \
                     mark it `@[noReceiver]`",
                    match &*p.name {
                        "_" | "" => String::new(),
                        name => format!(" (`{name}`)"),
                    }
                )),
            ));
        }
        first = false;
    }
    Ok(None)
}

/// A function and the arguments it is applied to.
type PrefixForm<'a> = ((Term, Value), Vec<Arg<'a>>);

/// [`prefix_form`] on the heap, for a frame that nested calls stand on.
#[inline(never)]
pub(crate) fn boxed_prefix_form<'a>(
    cx: &mut Ctx,
    recv: &'a Expr,
    field: &AstName,
    id: &NodeId,
    args: &[Arg<'a>],
) -> Result<Option<Box<PrefixForm<'a>>>> {
    Ok(prefix_form(cx, recv, field, id, args)?.map(Box::new))
}

/// `recv.field args` checked against an expected type (SW-129): the call as
/// the prefix form `T.field recv a…`, so it's elaborated exactly as that
/// is, with the result compared with the expected type before `recv` is
/// checked in its parameter's place. Dot notation needs `recv`'s type only
/// for the head that names the namespace, so `recv` is inferred once here to
/// find it, and that is undone. `None` where the prefix form can't stand for
/// the call: a local definition's helper, named or piped arguments, or a
/// function whose first explicit parameter isn't the receiver's (an error
/// `call` reports).
pub(crate) fn prefix_form<'a>(
    cx: &mut Ctx,
    recv: &'a Expr,
    field: &AstName,
    id: &NodeId,
    args: &[Arg<'a>],
) -> Result<Option<PrefixForm<'a>>> {
    if helper(cx, recv, field).is_some() {
        return Ok(None);
    }
    let mut written: Vec<&'a Expr> = Vec::new();
    for arg in args {
        match arg {
            Arg::Explicit(e) => written.push(*e),
            // Put in place below, once the function is known.
            Arg::Named(..) | Arg::NamedExplicit(..) => {}
            Arg::Piped(_) | Arg::Default(_) => return Ok(None),
        }
    }
    let key = call_key(id);
    let cached = cx.e.caches.dot_heads.borrow().get(&key).copied();
    let (owner, f) = if let Some(found) = cached {
        let Some(found) = found else {
            return Ok(None);
        };
        found
    } else {
        let snapshot = crate::undo::Snapshot::take(cx);
        let mut fails = None;
        // `Ok(None)`: the receiver elaborated and its view met no unknown,
        // but has no such member (`h.read` on a test fact, a field of what
        // a fact reads as). That is kept like a found head, so a chain
        // `h.read.right.read…` doesn't infer every receiver again at each
        // level it is visited from: twice per level, exponential (SW-4498).
        let found = (|| -> Result<Option<(TyHead, DefId)>> {
            let (rterm, rty) = match infer_receiver(cx, recv, field) {
                Ok(found) => found,
                // `(rewrite p then t).flipped`: a `rewrite` has no type of
                // its own until it meets its goal, but it proves an
                // equation, so `flipped` is `Eq.flipped`, and the receiver
                // is checked against the flipped expected type
                // (SW-3609).
                Err(e)
                    if e.code == "E-REWRITE-NO-GOAL"
                        && field.text == "flipped"
                        && matches!(recv, Expr::Rewrite { .. }) =>
                {
                    return Ok(Some((
                        TyHead::Eq,
                        crate::check::builtin_def(cx, Builtin::EqFlipped)?,
                    )));
                }
                Err(e) => {
                    if snapshot.left_only_warnings(cx) {
                        let lasts = FailedReceiver::lasts(&e);
                        let left = lasts.then(|| snapshot.left_for_editor(cx)).flatten();
                        fails = Some((e.clone(), left));
                    }
                    return Err(e);
                }
            };
            let (rterm, rty) = insert(cx, rterm, rty)?;
            // A comprehension source of another data type is read through
            // its `ToList` instance, or refused, by the dot form
            // (`through_to_list`); a type variable's is refused there too,
            // since its items can only be read with a `ToList` dictionary.
            if generator_method(&field.text).is_some()
                && (other_data_than_list(cx, &rty)? || type_variable(cx, &rty)?)
            {
                return Ok(None);
            }
            let start = view_start(cx, &rterm, &rty)?;
            match find_or_block_with(cx, recv, field, start, true, true) {
                Ok(Lookup::Found(owner, f, _)) => Ok(Some((owner, f))),
                Ok(Lookup::Blocked(_, error)) => Err(error),
                Ok(Lookup::Method(_) | Lookup::Local(..)) => Ok(None),
                Err(e) if crate::undo::fatal(&e) => Err(e),
                Err(_) => Ok(None),
            }
        })();
        let mut said = snapshot.restore_saying(cx);
        match found {
            Ok(found) => {
                cx.e.caches.dot_heads.borrow_mut().insert(key, found);
                let Some(found) = found else {
                    return Ok(None);
                };
                found
            }
            Err(e) if crate::undo::fatal(&e) => return Err(said.with(e)),
            Err(_) => {
                mark_failed(cx, key, None);
                if let Some((e, left)) = fails {
                    FailedReceiver::note(cx, key, (e, said, left));
                }
                return Ok(None);
            }
        }
    };
    let g = cx.g();
    if receiver_place(cx, &params(&g, f), owner)?.is_none() {
        return Ok(None);
    }
    // A recursive call of a definition with `decreasing`: its stand-in
    // takes the proof by name, `[decreasing := …]`, as the prefix call does.
    if let Some(rec) = cx.decreasing_rec(Some(f))
        && let Some(defaults) = crate::defaults::of_head(cx, &rec.0)
    {
        cx.e.note_dot(field, f);
        let sig = crate::named::signature(cx, &rec.1)?.with_defaults(defaults);
        let mut full: Vec<Arg<'a>> = Vec::new();
        for slot in crate::named::plan(cx, &sig, args, Some(0))? {
            match slot {
                Slot::Receiver => full.push(Arg::Explicit(recv)),
                Slot::Given(arg) => full.push(arg),
                Slot::Missing(_) => return Ok(None),
            }
        }
        note_left_out(cx, field, f, args)?;
        return Ok(Some((rec, full)));
    }
    if args
        .iter()
        .all(|a| matches!(a, Arg::Explicit(_) | Arg::Named(..)))
        && let Some(rec) = cx.decreasing_rec(Some(f))
    {
        cx.e.note_dot(field, f);
        let full: Vec<Arg<'a>> = std::iter::once(Arg::Explicit(recv))
            .chain(args.iter().copied())
            .collect();
        return Ok(Some((rec, full)));
    }
    let mut full: Vec<Arg<'a>> = Vec::new();
    let defaults = crate::defaults::of_head(cx, &Term::Def(f));
    if crate::named::any(args) || defaults.is_some() {
        // Named arguments in their places, the receiver first in its
        // (named-arguments.md §4.4), and defaults in theirs; only if that's
        // a positional call.
        let mut sig = crate::named::signature(cx, g.def(f).ty_value())?;
        if let Some(defaults) = defaults {
            sig = sig.with_defaults(defaults);
        }
        let Ok(slots) = crate::named::plan(cx, &sig, args, Some(0)) else {
            return Ok(None);
        };
        for slot in slots {
            match slot {
                Slot::Receiver => full.push(Arg::Explicit(recv)),
                Slot::Given(arg @ (Arg::Explicit(_) | Arg::Default(_))) => full.push(arg),
                _ => return Ok(None),
            }
        }
    } else {
        full.push(Arg::Explicit(recv));
        full.extend(written.iter().map(|e| Arg::Explicit(e)));
    }
    cx.e.note_dot(field, f);
    note_left_out(cx, field, f, args)?;
    // A recursive call of a definition with `decreasing` (`decreasing.rs`).
    if let Some(rec) = cx.decreasing_rec(Some(f)) {
        return Ok(Some((rec, full)));
    }
    Ok(Some(((Term::Def(f), crate::kernel::def_ty(&g, f)?), full)))
}

/// `T.f` applied with the receiver as its first explicit argument, and the
/// written arguments after it (D303).
#[allow(clippy::too_many_arguments)]
fn call(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    owner: TyHead,
    f: DefId,
    key: &str,
    rterm: Term,
    rty: Value,
    args: &[Arg],
) -> Result<(Term, Value)> {
    let g = cx.g();
    let params = params(&g, f);
    if receiver_place(cx, &params, owner)?.is_none() {
        return Err(no_receiver(cx, recv, field, owner, f, key, &params));
    }
    let rterm = crate::check::without_inferred_annotation(recv, rterm);
    // Named arguments (docs/proposals/named-arguments.md §4.4): the receiver
    // fills the first explicit parameter, then the arguments fill theirs. If
    // that leaves nothing out before the last one given and names no
    // implicit parameter, it is the positional call with the arguments in
    // their places; otherwise the call is applied as any other, with the
    // receiver as an argument already elaborated.
    let ordered;
    let defaults = crate::defaults::of_head(cx, &Term::Def(f));
    let args = if crate::named::any(args) || defaults.is_some() {
        let mut sig = crate::named::signature(cx, g.def(f).ty_value())?;
        if let Some(defaults) = defaults {
            sig = sig.with_defaults(defaults);
        }
        let slots = crate::named::plan(cx, &sig, args, Some(0))?;
        let simple = slots.iter().all(|s| {
            matches!(
                s,
                Slot::Receiver | Slot::Given(Arg::Explicit(_) | Arg::Piped(_) | Arg::Default(_))
            )
        });
        if !simple {
            let piped = crate::check::Piped {
                term: rterm,
                ty: rty,
                span: recv.span(),
                origin: crate::check::PipeOrigin::Dot,
            };
            let slots: Vec<Slot> = (slots.into_iter())
                .map(|s| match s {
                    Slot::Receiver => Slot::Given(Arg::Piped(&piped)),
                    other => other,
                })
                .collect();
            let head = (Term::Def(f), crate::kernel::def_ty(&g, f)?);
            return crate::named::apply_slots(cx, head, &slots);
        }
        ordered = (slots.into_iter())
            .filter_map(|s| match s {
                Slot::Given(arg) => Some(arg),
                _ => None,
            })
            .collect::<Vec<_>>();
        &ordered[..]
    } else {
        args
    };
    // The implicit arguments before the receiver, then the receiver,
    // compared with its parameter before the written arguments are checked.
    let mut term = Term::Def(f);
    let mut ty = crate::kernel::def_ty(&g, f)?;
    loop {
        let Value::Pi(x, icit, dom, cod, _) = force(&g, ty.clone())? else {
            unreachable!("the receiver's parameter is in the signature");
        };
        if icit.is_implicit() {
            let meta = implicit_arg_for_call(cx, icit, &dom, next_argument(&term));
            // So a mismatch that names this unknown can say whose it is.
            note_origin(cx, &meta, &x, &term, Some((icit, &dom)));
            let value = cx.eval(&meta)?;
            term = Term::app_icit(term, meta, icit);
            ty = cod.apply(&g, value)?;
            continue;
        }
        if !cx.unify(&rty, &dom)? {
            let (wanted, has) = (cx.show(&dom), cx.show(&rty));
            let mut e = Diagnostic::error(
                "E-TYPE-MISMATCH",
                format!("{} doesn't fit `{key}`'s parameter", shown(recv)),
            )
            .with_label(
                recv.span(),
                format!("`{key}` expects `{wanted}` here, but this has type `{has}`"),
            );
            // An error that knew the unknown from the goal is then the one
            // reported (`check::compare`).
            if cx.shows_unknown(&[&wanted, &has], &[&dom, &rty]) {
                e = e.with_unknown_shown();
            }
            return Err(cx.with_other_abilities_help(e, &[&rty]));
        }
        // The receiver's value is computed only if the result type needs it
        // (docs/proposals/checker-evaluation.md).
        ty = cod.apply_lazy(&g, || eval(&g, &cx.env, &rterm))?;
        term = Term::app(term, rterm);
        break;
    }
    apply_args(cx, (term, ty), args)
}

/// `E-DOT-NO-RECEIVER`: `T.f`'s first explicit parameter isn't a `T`, so
/// dot notation has nowhere to put the receiver (D306). Nothing searches
/// for a later parameter.
fn no_receiver(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    owner: TyHead,
    f: DefId,
    key: &str,
    params: &[Param],
) -> Diagnostic {
    let g = cx.g();
    let ns = scope::display(&namespace(cx, owner)).to_string();
    let shown_ty = cx.show(g.def(f).ty_value());
    let (call, value) = match recv {
        Expr::Var(n) if written(n) => (
            format!("`{}.{}`", n.text, field.text),
            Some(n.text.to_string()),
        ),
        _ => (format!("`.{}`", field.text), None),
    };
    let there = match &value {
        Some(v) => format!("`{v}` there"),
        None => "the value there".to_string(),
    };
    // The call written in full, with the value in the first parameter of
    // the receiver's type, if there is one.
    let mut placed = false;
    // What the receiver's type is short for, where the first parameter is that:
    // `Sql.Stepping.Steps` of a `Sql.Steps`.
    let first = (params.iter())
        .find(|p| p.icit == Icit::Explicit)
        .and_then(|p| match p.ty.strip_loc().spine().0 {
            Term::Def(id) => Some(*id),
            _ => None,
        });
    let stands_for = first.filter(|first| match owner {
        TyHead::Def(short) => {
            let body = stitchwort_core::value::body_seen(&g, short);
            let of = body.map(|body| body.peel_lams(g.def(short).arity()).spine().0.clone());
            matches!(of, Some(Term::Def(id)) if id == *first)
        }
        _ => false,
    });
    let mut names: Vec<String> = Vec::new();
    let level = cx.level();
    for (depth, p) in params.iter().enumerate() {
        if p.icit != Icit::Explicit {
            continue;
        }
        let env: Vec<Value> = (0..depth).map(|k| Value::var_unmarked(level + k)).collect();
        let fits = !placed
            && value.is_some()
            && (stands_for.is_some()
                || heads(&g, Ty::Term(p.ty.clone(), env)).is_ok_and(|h| h.contains(&owner)));
        if fits {
            placed = true;
            names.push(value.clone().expect("checked above"));
        } else {
            names.push(p.name.to_string());
        }
    }
    let direct = if names.is_empty() {
        format!("`{key}`")
    } else {
        format!("`{key} {}`", names.join(" "))
    };
    if let Some(first) = stands_for {
        let first = scope::display(&namespace(cx, TyHead::Def(first))).to_string();
        let whole = match &value {
            Some(_) => call,
            None => format!("`(…).{}`", field.text),
        };
        return cx
            .error(
                "E-DOT-NO-RECEIVER",
                format!(
                    "`{key}` is written to take {} first, not {}, so {whole} can't call it",
                    crate::a_type(&first),
                    crate::a_type(&ns)
                ),
                format!("`{key}: {shown_ty}`"),
            )
            .with_note(format!(
                "`{ns}` is short for `{first}`, so the value fits, but dot notation takes only a \
                 function whose first argument is written as {}; call it directly: {direct}",
                crate::a_type(&ns)
            ));
    }
    cx.error(
        "E-DOT-NO-RECEIVER",
        format!(
            "`{key}` doesn't take {} first, so {call} can't put {there}",
            crate::a_type(&ns)
        ),
        format!("`{key}: {shown_ty}`"),
    )
    .with_note(format!(
        "dot notation passes the value as the first argument; call it directly: {direct}"
    ))
}

/// What `recv.field` calls, if that can be found without elaborating `recv`
/// (a variable, a definition without implicit parameters, a literal, or a
/// call whose result type is known from the function's type, such as
/// `w.toNat` in `w.toNat.orAbort`; [`receiver_type`]): for deciding whether
/// a call performs operations before elaborating it.
pub(crate) fn target(cx: &Ctx, recv: &Expr, field: &AstName) -> Result<Option<DefId>> {
    target_within(cx, recv, field, 8)
}

/// Whether `call`, a bracketed call of a method with parameter defaults
/// (`(x.f a) b`), is finished before it is given `after`, the arguments
/// after the brackets (docs/proposals/signature-defaults.md §6.3): where the
/// method takes no more of them, and a default is left out. Otherwise the
/// brackets say nothing, and `(x.f a) b` is `x.f a b`.
pub(crate) fn finishes(cx: &Ctx, call: &Expr, after: &[Arg]) -> Result<bool> {
    let (Expr::Field(recv, field, _), mut args) = crate::check::spine(call) else {
        return Ok(false);
    };
    if after.is_empty() {
        return Ok(false);
    }
    let Some(f) = target(cx, recv, field)? else {
        return Ok(false);
    };
    let Some(defaults) = crate::defaults::of_head(cx, &Term::Def(f)) else {
        return Ok(false);
    };
    args.extend(after.iter().copied());
    let sig = crate::named::signature(cx, cx.g().def(f).ty_value())?.with_defaults(defaults);
    Ok(crate::named::goes_past_the_end(cx, &sig, &args))
}

/// Whether the method call `recv.field piped args` says something of a
/// parameter with a default, so that it can't be `recv.field`, its defaults
/// filled, given the rest: it names one, or leaves one out and goes past the
/// header's parameters, which is refused
/// (docs/proposals/signature-defaults.md §6.3).
pub(crate) fn says_of_a_default(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
    piped: &crate::check::Piped,
    args: &[Arg],
) -> Result<bool> {
    if helper(cx, recv, field).is_some() {
        return Ok(false);
    }
    let Some(f) = target(cx, recv, field)? else {
        return Ok(false);
    };
    let Some(defaults) = crate::defaults::of_head(cx, &Term::Def(f)) else {
        return Ok(false);
    };
    let sig = crate::named::signature(cx, cx.g().def(f).ty_value())?.with_defaults(defaults);
    // A name that the function's result has too is that one's.
    let names_default = args.iter().any(|arg| match arg {
        Arg::NamedExplicit(name, _) => {
            let mut called = sig.params.iter().filter(|p| *p.name == *name.text);
            called.next().is_some_and(|p| p.default) && called.next().is_none()
        }
        _ => false,
    });
    if names_default {
        return Ok(true);
    }
    let all: Vec<Arg> = std::iter::once(Arg::Piped(piped))
        .chain(args.iter().copied())
        .collect();
    Ok(crate::named::goes_past_the_end(cx, &sig, &all))
}

/// The function `recv.field` calls, as [`target`] finds it, and the
/// receiver's place among its explicit parameters (`None` for a local
/// definition named from outside, whose receiver isn't an argument): for
/// telling whether the receiver and the arguments go to parameters of
/// computation type (`effects::passed_args`).
pub(crate) fn target_place(
    cx: &Ctx,
    recv: &Expr,
    field: &AstName,
) -> Result<Option<(DefId, Option<usize>)>> {
    // A generator's source is the `List` function's first explicit argument.
    if let Some(target) = generator_target(cx, field) {
        return Ok(target.ok().map(|(_, f, _)| (f, Some(0))));
    }
    if let Some(f) = helper(cx, recv, field) {
        return Ok(Some((f, None)));
    }
    let Some(ty) = receiver_type(cx, recv, 8)? else {
        return Ok(None);
    };
    let Some((owner, f)) = find_quietly(cx, recv, field, ty) else {
        return Ok(None);
    };
    let place = receiver_place(cx, &params(&cx.g(), f), owner)?;
    Ok(Some((f, place.map(|(_, k)| k))))
}

/// The function `recv.field` calls for a `recv` of the type `ty`.
pub(crate) fn target_on(cx: &Ctx, recv: &Expr, field: &AstName, ty: Value) -> Option<DefId> {
    find_quietly(cx, recv, field, Ty::Value(ty)).map(|(_, id)| id)
}

/// Whether [`target`] finds nothing for `recv.field` because the receiver's
/// type can't be read off, rather than because the type has no such method.
pub(crate) fn unread(cx: &Ctx, recv: &Expr, field: &AstName) -> Result<bool> {
    Ok(generator_target(cx, field).is_none() && receiver_type(cx, recv, 8)?.is_none())
}

fn target_within(cx: &Ctx, recv: &Expr, field: &AstName, depth: usize) -> Result<Option<DefId>> {
    if let Some(target) = generator_target(cx, field) {
        return Ok(target.ok().map(|(_, f, _)| f));
    }
    if helper(cx, recv, field).is_some() {
        return Ok(None);
    }
    Ok(match receiver_type(cx, recv, depth)? {
        Some(ty) => find_quietly(cx, recv, field, ty).map(|(_, id)| id),
        None => None,
    })
}

/// The type of `expr`'s value where it can be read off as a receiver's
/// ([`receiver_type`]), for its heads only (`bound_names`' module doc).
pub(crate) fn type_read_off(cx: &Ctx, expr: &Expr) -> Result<Option<Value>> {
    Ok(match receiver_type(cx, expr, 8)? {
        Some(Ty::Value(ty)) => Some(ty),
        Some(Ty::Term(term, env)) => Some(stitchwort_core::value::eval(&cx.g(), &env, &term)?),
        None => None,
    })
}

/// The type of the receiver `recv`, when it can be read off without
/// elaborating it: a variable's, a literal's (`" 4".toNatOrFail`), that of
/// either side of `a ++ b` (`(s ++ "").toNatOrFail`), an annotation's
/// ([`annotation_type`]), or a call's result
/// ([`call_result`]). A literal's is the type `infer` gives it with nothing
/// expected, so the call found is the one dot notation makes.
fn receiver_type(cx: &Ctx, recv: &Expr, depth: usize) -> Result<Option<Ty>> {
    receiver_type_in(cx, recv, depth, &[])
}

/// [`receiver_type`] for an expression inside a `let` body or a `match` arm:
/// `shadow` lists the names those bind, which `cx` doesn't know yet, so a
/// global of the same name must not be taken for them.
fn receiver_type_in(cx: &Ctx, recv: &Expr, depth: usize, shadow: &[String]) -> Result<Option<Ty>> {
    // Depth: one frame for each level of the receiver's written nesting (a
    // record update's base, brackets, an `if`'s branches, a `match`'s arms, a
    // `let`'s body, an `append`'s sides), and `depth` counts down from 8.
    use stitchwort_core::registry::Builtin;
    let g = cx.g();
    let data = |d: DataId| Some(Ty::Value(Value::Data(d, Vec::new().into())));
    let name = match recv {
        Expr::Var(name) => name,
        Expr::Str(..) | Expr::Include(..) | Expr::Interpolated(..) => {
            return Ok(data(crate::check::builtin_data(cx, Builtin::Text)?));
        }
        Expr::Char(..) => return Ok(data(crate::check::builtin_data(cx, Builtin::Char)?)),
        Expr::Num(..) => {
            bound_names::note_numeral();
            return Ok(data(crate::check::nat(cx)?));
        }
        Expr::Float(..) => {
            bound_names::note_numeral();
            return Ok(crate::numbers::decimal_receiver(cx).ok().and_then(data));
        }
        // A list literal is a `List` (its element type doesn't matter for
        // finding the namespace), as `infer` makes it.
        Expr::List(..) => return Ok(data(crate::check::builtin_data(cx, Builtin::List)?)),
        Expr::Ann(_, ty, _) => return annotation_type(cx, ty),
        // An update `{ p | f = e }` has `p`'s type.
        Expr::Record {
            base: Some(base), ..
        } if depth > 0 => return receiver_type_in(cx, base, depth - 1, shadow),
        // A range is a `List` (`a ..< b` is `List.range a b`).
        Expr::Binary(
            stitchwort_syntax::ast::BinOp::Range | stitchwort_syntax::ast::BinOp::RangeThrough,
            ..,
        ) => return Ok(data(crate::check::builtin_data(cx, Builtin::List)?)),
        Expr::Bracketed(inner, _) if depth > 0 => {
            return receiver_type_in(cx, inner, depth - 1, shadow);
        }
        // Either branch's type is the whole's (the branches have one type),
        // so the first that can be read off will do.
        Expr::If {
            then, otherwise, ..
        } if depth > 0 => {
            return match receiver_type_in(cx, then, depth - 1, shadow)? {
                Some(ty) => Ok(Some(ty)),
                None => receiver_type_in(cx, otherwise, depth - 1, shadow),
            };
        }
        // Either reading's value is the rest's, where a check's binder may
        // be in scope.
        Expr::IfLine { binder, rest, .. } if depth > 0 => {
            let mut inner = shadow.to_vec();
            inner.extend(binder.iter().map(|b| b.text.clone()));
            return receiver_type_in(cx, rest, depth - 1, &inner);
        }
        Expr::Match { alts, .. } if depth > 0 => {
            for alt in alts {
                let Some(body) = alt.body.as_ref() else {
                    continue;
                };
                let mut inner = shadow.to_vec();
                for pattern in &alt.patterns {
                    crate::autobind::pattern_vars(pattern, &mut inner);
                }
                if let Some(ty) = receiver_type_in(cx, body, depth - 1, &inner)? {
                    return Ok(Some(ty));
                }
            }
            return Ok(None);
        }
        // `(let x := e; x)` is `e`'s type, annotated or read off; any other
        // body is read with `x` shadowing a global of that name.
        Expr::Let {
            name,
            ty,
            value,
            body,
            ..
        } if depth > 0 => {
            if matches!(&**body, Expr::Var(n) if n.text == name.text) {
                return match ty {
                    Some(ty) => annotation_type(cx, ty),
                    None => receiver_type_in(cx, value, depth - 1, shadow),
                };
            }
            let mut inner = shadow.to_vec();
            inner.push(name.text.clone());
            return receiver_type_in(cx, body, depth - 1, &inner);
        }
        Expr::Binary(
            stitchwort_syntax::ast::BinOp::Append
            | stitchwort_syntax::ast::BinOp::Union
            | stitchwort_syntax::ast::BinOp::Intersect,
            a,
            b,
            _,
        ) if depth > 0 => {
            return match receiver_type_in(cx, a, depth - 1, shadow)? {
                Some(ty) => Ok(Some(ty)),
                None => receiver_type_in(cx, b, depth - 1, shadow),
            };
        }
        _ => return call_result(cx, recv, depth, shadow),
    };
    if shadow.contains(&name.text) {
        return Ok(None);
    }
    // A name bound inside the expression, before the `shadow` ones.
    if let Stands::Bound(bound) = bound_names::stands_for(&name.text) {
        bound_names::note_read(cx, &name.text);
        if let Known::Written(ty) = &bound.known {
            return annotation_type(cx, ty);
        }
        return Ok(match bound.ty {
            Some(ty) if !bound_names::stands_in(cx, &ty)? => Some(Ty::Value(ty)),
            _ => None,
        });
    }
    let Some(name) = bound_names::outside(cx, &name.text) else {
        return Ok(None);
    };
    if cx.local(&name)?.is_some() {
        return Ok(None);
    }
    Ok(Some(if let Some(level) = cx.lookup(&name) {
        match &cx.written[level] {
            Some(Written::Here(t)) => Ty::Term(t.clone(), cx.env[..level].to_vec()),
            Some(Written::With(t, env)) => Ty::Term(t.clone(), env.clone()),
            None => Ty::Value(
                meta_name(cx, &cx.types[level])?.unwrap_or_else(|| cx.types[level].clone()),
            ),
        }
    } else {
        match cx.e.named(&name) {
            // `NoSuchTool`: of its data type, whose head is all that finding
            // a namespace needs. One with explicit fields is a function.
            Some((Global::Ctor(data, c), _)) if !takes_fields(cx, *data, *c) => {
                Ty::Value(Value::Data(*data, Vec::new().into()))
            }
            // `NoSuchTool.next` before another dot is a call.
            None => return call_result(cx, recv, depth, shadow),
            // A kept type is glued: forced, so a type written through a
            // nickname shows its parameters.
            Some((Global::Def(id), _)) if !matches!(force(&g, g.def(*id).ty_value().clone())?, Value::Pi(_, i, _, _, _) if i.is_implicit()) => {
                Ty::Term(Rc::new(g.def(*id).ty().clone()), Vec::new())
            }
            _ => return Ok(None),
        }
    }))
}

/// Whether constructor `c` of the data type `d` takes explicit arguments.
fn takes_fields(cx: &Ctx, d: DataId, c: usize) -> bool {
    let g = cx.g();
    let ctor = &g.data(d).ctors()[c];
    (0..ctor.fields.len()).any(|k| !ctor.implicit.get(k).copied().unwrap_or(false))
}

/// `C.f`, which the parser reads as one name, where it is a method called on
/// `C`: `C` and `f`. `C` is a constructor without explicit fields or a
/// definition, nothing is named `C.f`, and `C`'s type has an `f` or `C`
/// performs an ability.
pub(crate) fn method_name(cx: &Ctx, name: &AstName) -> Option<(Expr, AstName)> {
    // Depth: through `receiver_type`, for `C`, which has a part less.
    let text = crate::bound_names::outside(cx, &name.text)?;
    let (receiver, field) = text.rsplit_once('.')?;
    if cx.lookup(&text).is_some() || matches!(cx.local(&text), Ok(Some(_))) {
        return None;
    }
    let crate::scope::Resolved::Found { global, rest, .. } = cx.e.resolve(&text) else {
        return None;
    };
    if !is_whole_value(cx, global) || rest.len() != 1 {
        return None;
    }
    let part = |text: &str| AstName {
        text: text.to_string(),
        span: name.span,
    };
    let (receiver, field) = (Expr::Var(part(receiver)), part(field));
    // A definition that performs is run first, and its value has the method.
    let runs = matches!(global, Global::Def(id)
        if matches!(crate::effects::def_performs_after(cx, id, 0), Ok(true)));
    let found = runs || matches!(target(cx, &receiver, &field), Ok(Some(_)));
    if found {
        (cx.e).note_parts_of(name, name.text.matches('.').count());
    }
    found.then_some((receiver, field))
}

/// Whether `global` alone is a value that a method may be called on: a
/// constructor without explicit fields, or a definition.
fn is_whole_value(cx: &Ctx, global: Global) -> bool {
    match global {
        Global::Ctor(d, c) => !takes_fields(cx, d, c),
        Global::Def(_) => true,
        _ => false,
    }
}

/// `e`, the error for the unknown name `name`, in the words of a dot call
/// that finds nothing if `name` is `C.f` where `C` is a value and its type
/// has no `f`: so `NoSuchTool.nothing` says what `r.nothing` says. Not where
/// `e` knows more, such as an import to add, nor for a function `C`, whose
/// `f` may be a local definition misspelt. The kind and what else `e`
/// carries stay an unknown name's, for whoever decides from them.
pub(crate) fn no_such_method(cx: &Ctx, name: &AstName, mut e: Diagnostic) -> Diagnostic {
    if !name.text.contains('.') || !e.notes.is_empty() {
        return e;
    }
    let Some(text) = crate::bound_names::outside(cx, &name.text) else {
        return e;
    };
    let Some((receiver, field)) = text.rsplit_once('.') else {
        return e;
    };
    let whole = matches!(cx.e.resolve(receiver), crate::scope::Resolved::Found { global, rest, .. }
        if rest.is_empty() && is_whole_value(cx, global));
    if !whole {
        return e;
    }
    let part = |text: &str| AstName {
        text: text.to_string(),
        span: name.span,
    };
    let (receiver, mut field) = (Expr::Var(part(receiver)), part(field));
    // Only the part after the dot, unless the name isn't written out there.
    if (name.span.end - name.span.start) as usize == name.text.len() {
        field.span.start = name.span.end - field.text.len() as u32;
    }
    let Ok(Some(ty)) = type_read_off(cx, &receiver) else {
        return e;
    };
    if matches!(force(&cx.g(), ty.clone()), Err(_) | Ok(Value::Pi(..))) {
        return e;
    }
    if let Err(found) = find_in_view(cx, &receiver, &field, Ty::Value(ty), false, true)
        && !crate::undo::fatal(&found)
    {
        let replacement = found.replacement_data().map(str::to_string);
        let found = found.into_data();
        e.code = found.code;
        e.message = found.message;
        e.labels = found.labels;
        e.notes = found.notes;
        e.detail_mut().replacement = replacement;
    }
    e
}

/// The type that [`annotation_type`] reads off `ty`, evaluated.
pub(crate) fn written_type_value(cx: &Ctx, ty: &Expr) -> Result<Option<Value>> {
    Ok(match annotation_type(cx, ty)? {
        Some(Ty::Value(ty)) => Some(ty),
        Some(Ty::Term(term, env)) => Some(eval(&cx.g(), &env, &term)?),
        None => None,
    })
}

/// The type written in the annotation `(e: T)`, when its head is a global
/// name: a data type (applied to anything), or a definition without
/// parameters (a nickname such as `type Grid := …`). The same head dot
/// notation finds from the elaborated annotation.
fn annotation_type(cx: &Ctx, ty: &Expr) -> Result<Option<Ty>> {
    let mut head = ty;
    let mut applied = false;
    while let Expr::App(f, _) = head {
        head = f;
        applied = true;
    }
    let Expr::Var(name) = head else {
        return Ok(None);
    };
    if cx.lookup(&name.text).is_some() || cx.local(&name.text)?.is_some() {
        return Ok(None);
    }
    let g = cx.g();
    Ok(match cx.e.named(&name.text) {
        Some((Global::Data(d), _)) => Some(Ty::Value(Value::Data(*d, Vec::new().into()))),
        // Forced, as a kept type is glued: a definition whose type is a
        // nickname for a function type has parameters.
        Some((Global::Def(id), _))
            if !applied && !matches!(force(&g, g.def(*id).ty_value().clone())?, Value::Pi(..)) =>
        {
            Some(Ty::Term(Rc::new(Term::Def(*id)), Vec::new()))
        }
        _ => None,
    })
}

/// The result type of the call `expr` (`f x`, `x.f`, `x.f y`), when it can be
/// read off the function's type without elaborating the call: only its head
/// matters, for finding a namespace. The function is a definition, a dot
/// call, or a variable (a parameter or `let`, `keys x`). `None` if it can't
/// (a lambda, a local definition, a result that's still a function or that
/// performs, for a variable, or too deep a chain).
fn call_result(cx: &Ctx, expr: &Expr, depth: usize, shadow: &[String]) -> Result<Option<Ty>> {
    if depth == 0 {
        return Ok(None);
    }
    // `x |> f y` is the call `f x y`.
    let (mut head, mut explicit) = match expr {
        Expr::Pipe(_, f) => (&**f, 1),
        _ => (expr, 0),
    };
    while let Expr::App(f, a) = head {
        if !matches!(**a, Expr::NamedArg(.., Bracket::Square)) {
            explicit += 1;
        }
        head = f;
    }
    let mut receiver = None;
    let method;
    // `(keys x).map f` must be found to call `List.map`, so that it's seen
    // to perform before it's elaborated: in a pure context, a callback that
    // fails (`(keys x).map halve`) is then `E-ABILITY` at the call, not a
    // type mismatch against `{Fail} List Nat` (SW-5146, SW-5169).
    // A local definition (`def build k := …` in a block) is called the same
    // way: its type is what the call's result is read from.
    // Names bound by an enclosing `let` or arm, which `cx` doesn't know
    // yet, can't be resolved here: they are not the globals of that name,
    // and a dot call's receiver is read without them.
    if match head {
        Expr::Var(name) => shadow.contains(&name.text),
        Expr::Field(..) => !shadow.is_empty(),
        _ => false,
    } {
        return Ok(None);
    }
    let named = match head {
        Expr::Var(name) => {
            if let Stands::Bound(bound) = bound_names::stands_for(&name.text) {
                bound_names::note_read(cx, &name.text);
                let Some(ty) = bound.ty else {
                    return Ok(None);
                };
                return Ok(match crate::effects::given(cx, ty, explicit)? {
                    Some(ty) if !bound_names::stands_in(cx, &ty)? => Some(Ty::Value(ty)),
                    _ => None,
                });
            }
            bound_names::outside(cx, &name.text)
        }
        _ => None,
    };
    let start = match &named {
        Some(name) => match cx.local(name)? {
            Some((_, ty)) => Some(ty),
            None => cx.lookup(name).map(|at| cx.types[at].clone()),
        },
        None => None,
    };
    if let Some(start) = start {
        let g = cx.g();
        let mut ty = start;
        let mut level = cx.level();
        let mut left = explicit;
        loop {
            match force(&g, ty)? {
                Value::Pi(_, icit, _, cod, binder) => {
                    if !icit.is_implicit() {
                        if left == 0 {
                            return Ok(None);
                        }
                        left -= 1;
                    }
                    ty = cod.open(&g, level, binder)?;
                    level += 1;
                }
                other if left == 0 && explicit > 0 => {
                    return Ok(match crate::effects::comp_parts_at(cx, level, &other)? {
                        Some(_) => None,
                        None => Some(Ty::Value(other)),
                    });
                }
                _ => return Ok(None),
            }
        }
    }
    let id = match (head, &named) {
        (Expr::Field(inner, f, _), _) if helper(cx, inner, f).is_none() => {
            explicit += 1;
            receiver = Some(&**inner);
            match target_within(cx, inner, f, depth - 1)? {
                Some(id) => id,
                None => return Ok(None),
            }
        }
        // Neither a variable nor a local definition, by `start`.
        (_, Some(name)) => {
            match cx.e.named(name) {
                Some((Global::Def(id), _)) => *id,
                // A constructor's call is of its data type, whose head is
                // all that finding a namespace needs: `(MkCount m).down`
                // in a function with abilities is seen to perform before
                // it's elaborated.
                Some((Global::Ctor(data, _), _)) if explicit > 0 => {
                    return Ok(Some(Ty::Value(Value::Data(*data, Vec::new().into()))));
                }
                // `NoSuchTool.next`, one name that is a dot call.
                None => {
                    method = match head {
                        Expr::Var(name) => method_name(cx, name),
                        _ => None,
                    };
                    let Some((inner, f)) = &method else {
                        return Ok(None);
                    };
                    explicit += 1;
                    receiver = Some(inner);
                    match target_within(cx, inner, f, depth - 1)? {
                        Some(id) => id,
                        None => return Ok(None),
                    }
                }
                _ => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    if explicit == 0 {
        return Ok(None);
    }
    let g = cx.g();
    // The result type as the function's declaration writes it, so that a
    // nickname (`Thunk`) is tried before what it stands for. The bound
    // variables are stand-ins: only the head matters.
    {
        let mut term = Rc::new(g.def(id).ty().clone());
        let mut env: Vec<Value> = Vec::new();
        let mut left = explicit;
        let mut level = cx.level();
        while let Term::Pi(_, icit, _, cod, _) = term.strip_loc() {
            if !icit.is_implicit() {
                if left == 0 {
                    break;
                }
                left -= 1;
            }
            env.push(Value::var_unmarked(level));
            level += 1;
            let cod = cod.clone();
            term = cod;
        }
        // A result that is a type parameter (`headOr`'s `a`) is read from the
        // receiver's type below.
        let generic = receiver.is_some() && matches!(term.strip_loc(), Term::Var(..));
        if left == 0 && !generic && !matches!(term.strip_loc(), Term::Pi(..)) {
            // A call that performs operations: the receiver is what it returns.
            let term = crate::effects::comp_result_term(cx, &term).unwrap_or(term);
            return Ok(Some(Ty::Term(term, env)));
        }
    }
    let mut ty = crate::kernel::def_ty(&g, id)?;
    let mut level = cx.level();
    // The type of the first explicit parameter (the receiver's place), and the
    // levels of the stand-ins for the parameters before it.
    let mut first = None;
    loop {
        match force(&g, ty)? {
            Value::Pi(_, icit, dom, cod, binder) => {
                if !icit.is_implicit() {
                    if explicit == 0 {
                        return Ok(None);
                    }
                    explicit -= 1;
                    if first.is_none() {
                        first = Some((*dom).clone());
                    }
                }
                ty = cod.open(&g, level, binder)?;
                level += 1;
            }
            other if explicit == 0 => {
                let value = match crate::effects::comp_parts_at(cx, level, &other)? {
                    Some((_, value)) => value,
                    None => other,
                };
                let value = match (receiver, first) {
                    (Some(recv), Some(first)) => generic_result(cx, recv, first, value, depth - 1)?,
                    _ => value,
                };
                return Ok(Some(Ty::Value(value)));
            }
            _ => return Ok(None),
        }
    }
}

/// A call's result `result` that is one of its type parameters, read off the
/// receiver's type: for `l.headOr d` with `l: List Text`, where `headOr` takes
/// a `List a`, `a` is `Text`. `receiver_param` is the receiver's parameter
/// type. Anything else is returned as it is.
fn generic_result(
    cx: &Ctx,
    recv: &Expr,
    receiver_param: Value,
    result: Value,
    depth: usize,
) -> Result<Value> {
    let g = cx.g();
    let Value::Neutral(Head::Var(wanted, _, _), spine) = &result else {
        return Ok(result);
    };
    if !spine.is_empty() {
        return Ok(result);
    }
    let Value::Data(d, formals) = force(&g, receiver_param)? else {
        return Ok(result);
    };
    let Some(index) = formals.iter().position(
        |f| matches!(f, Value::Neutral(Head::Var(l, _, _), s) if l == wanted && s.is_empty()),
    ) else {
        return Ok(result);
    };
    let Some(ty) = receiver_type(cx, recv, depth)? else {
        return Ok(result);
    };
    let ty = match ty {
        Ty::Value(v) => v,
        Ty::Term(term, env) => eval(&g, &env, &term)?,
    };
    Ok(match force(&g, ty)? {
        Value::Data(e, actuals) if e == d && actuals.len() == formals.len() => {
            actuals[index].clone()
        }
        _ => result,
    })
}

/// `recv.field args` inferred as its prefix form where that stands for it
/// (`prefix_form`), so the call is elaborated as the prefix call is
/// (SW-129); otherwise as dot notation makes it, [`infer_dot`].
pub(crate) fn infer_call(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    id: &NodeId,
    args: &[Arg],
) -> Result<(Term, Value)> {
    probe_members(cx, recv, field);
    let done = call_or_block(cx, recv, field, id, args);
    match done.map_err(|e| with_other_method_of(cx, recv, field, args, None, e))? {
        Dotted::Done(term, ty) => Ok((term, ty)),
        Dotted::Blocked(blocked) => queue_call(cx, recv, field, args, Route::Call, blocked),
    }
}

/// [`infer_call`], with a stop at an unknown left to the caller.
fn call_or_block(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    id: &NodeId,
    args: &[Arg],
) -> Result<Dotted> {
    // The arguments' checks stand on this frame, so the other ways are out of
    // line.
    if let Some(done) = known_to_fail(cx, recv, field, id, args) {
        return done;
    }
    let Some((head, full)) = prefix_form(cx, recv, field, id, args)? else {
        let fails = FailedReceiver::known(cx, call_key(id));
        return dot_or_block_knowing(cx, recv, field, args, fails);
    };
    // A recursive call of a definition with `decreasing` (its stand-in, a
    // variable) is wrong as its prefix form is: dot notation can't say more.
    let recursive = matches!(head.0, Term::Var(_));
    let snapshot = crate::undo::Snapshot::boxed(cx);
    match crate::check::apply_args(cx, head, &full) {
        Ok((term, ty)) => Ok(Dotted::Done(term, ty)),
        Err(e) if crate::undo::fatal(&e) || recursive => Err(e),
        Err(e) => prefix_form_failed(cx, (recv, field, id), args, snapshot, e),
    }
}

/// [`call_or_block`] of a call whose prefix form is known to fail.
#[inline(never)]
fn known_to_fail(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    id: &NodeId,
    args: &[Arg],
) -> Option<Result<Dotted>> {
    let key = call_key(id);
    let first = known_failure(cx, key)?;
    let fails = FailedReceiver::known(cx, key);
    Some(as_dot_notation(cx, recv, field, args, first, fails))
}

/// [`call_or_block`] where the prefix form failed with `e`.
#[allow(clippy::boxed_local)]
#[cold]
#[inline(never)]
fn prefix_form_failed(
    cx: &mut Ctx,
    (recv, field, id): (&Expr, &AstName, &NodeId),
    args: &[Arg],
    snapshot: Box<crate::undo::Snapshot>,
    e: Diagnostic,
) -> Result<Dotted> {
    let e = e.with_beside(snapshot.others(cx));
    mark_failed(cx, call_key(id), Some(e.clone()));
    let said = snapshot.restore_saying(cx);
    let done = as_dot_notation(cx, recv, field, args, Some(e), None);
    if done.is_err() {
        said.again(cx);
    }
    done
}

/// [`dot_or_block`] of a call whose prefix form failed with `first`. The call
/// is wrong either way: a receiver that doesn't fit is said so as dot notation
/// does (it names the receiver's parameter).
///
/// Dot notation compares the receiver with its parameter by unification alone,
/// where the prefix form checks it as any argument, which can find more
/// (`check::compare`). So it may stop at a receiver that does fit, and then
/// the error is `first`, of the argument that doesn't (SW-8754).
#[cold]
#[inline(never)]
fn as_dot_notation(
    cx: &mut Ctx,
    recv: &Expr,
    field: &AstName,
    args: &[Arg],
    first: Option<Diagnostic>,
    fails: Option<Box<FailedReceiver>>,
) -> Result<Dotted> {
    let fired = (first.as_ref()).map(|first| {
        crate::retries::fire(crate::retries::Site::DotNotation, Some(field.span), first)
    });
    let done = dot_or_block_knowing(cx, recv, field, args, fails);
    let Some(first) = first else {
        return done;
    };
    if let Some(fired) = fired
        && !matches!(done, Ok(Dotted::Blocked(_)))
    {
        fired.outcome(&done);
    }
    let all: Vec<Arg> = std::iter::once(Arg::Explicit(recv))
        .chain(args.iter().copied())
        .collect();
    crate::check::dot_error(&all, first, done)
}

/// Which dot call: the identity of its `Expr::Field`, or of the queue's
/// copy of it ([`DotCall`]). Every copy of syntax has a new identity, so an
/// entry is only ever found again by the node it was made for, never by
/// syntax made since that happens to look the same (SW-1800,
/// docs/proposals/syntax-node-ids.md).
pub(crate) type CallKey = NodeKey;

fn call_key(id: &NodeId) -> CallKey {
    id.key()
}

/// The metavariable state, which a failure is only valid in.
fn state(cx: &Ctx) -> (usize, usize) {
    (
        cx.metas().metas.borrow().len(),
        cx.metas().meta_trail.borrow().len(),
    )
}

/// Notes that the call's prefix form failed, with `error` if that is of the
/// form and not of the receiver it was looked up by.
fn mark_failed(cx: &Ctx, key: CallKey, error: Option<Diagnostic>) {
    let (m, t) = state(cx);
    (cx.e.caches.dot_failed.borrow_mut()).insert((key, m, t), error);
}

/// What [`mark_failed`] noted, if the prefix form failed in this state.
fn known_failure(cx: &Ctx, key: CallKey) -> Option<Option<Diagnostic>> {
    let (m, t) = state(cx);
    cx.e.caches.dot_failed.borrow().get(&(key, m, t)).cloned()
}

/// A receiver that failed while the head of its dot call was looked for
/// ([`prefix_form`]), which is undone. The call is then elaborated by dot
/// notation, which infers the same receiver again, with nothing expected of
/// it either ([`infer_receiver`]), from the state put back. So it fails with
/// the same error, which is given again instead (SW-8780). Otherwise each
/// receiver inside an argument of the last doubled the work.
///
/// Kept for that one call, in one place (`Caches::failed_receiver`), and not
/// handed on: a call checked against a type is looked at by
/// `check::propagate`, whose answer is only that the head isn't known, and
/// gets to dot notation several rules later, any of which may change what
/// the receiver is elaborated with. So it is compared:
///
/// - *The call*, by its node.
/// - *The solutions*: [`MetaStore::solved_state`], which is the same only if
///   they are, whatever was solved and undone in between.
/// - *All else that an attempt keeps* (unknowns, row constraints, automatic
///   arguments, queued checks, drafts): lists that only grow until something
///   is undone, so of the same lengths ([`AttemptMark`]). Any undoing empties
///   the place this is kept in (`Elaborator::restore_attempt`).
/// - *The context*, by its number ([`Ctx::identity`]).
/// - *The rules in force*, with which check it is, what a retry around it
///   forbids and how deep in a computation it is ([`Modes`]). `None` of them
///   where the declaration keeps more than they say; then nothing is kept.
///
/// The first time also leaves what it learnt of the calls in the receiver
/// (`Caches::dot_heads`, `Caches::dot_failed`). That says by which of two
/// ways each is elaborated, one of which had failed in that state, and so
/// doesn't make right what was wrong.
///
/// Not kept is an error that waits for more to be known or is for want of
/// room ([`Self::lasts`]), nor that of a receiver that left more than an error
/// and warnings (`Snapshot::left_only_warnings`), which is read once it has
/// failed for good: a helper drafted is there in the next attempt at the
/// body, and the errors of other arms are reported.
///
/// [`MetaStore::solved_state`]: crate::state::MetaStore::solved_state
/// [`AttemptMark`]: crate::state::AttemptMark
/// [`Modes`]: crate::known_arms::Modes
pub(crate) struct FailedReceiver {
    call: CallKey,
    solved: (u64, u64),
    attempt: crate::state::AttemptMark,
    context: u64,
    rules: crate::known_arms::Modes,
    error: Diagnostic,
    said: crate::undo::Said,
    /// What it had noted for the editor (SW-8840).
    left: Option<Rc<crate::nav::LeftForEditor>>,
}

impl FailedReceiver {
    /// Whether an error is about the code as it is.
    fn lasts(e: &Diagnostic) -> bool {
        matches!(e.kind, Kind::Other | Kind::Ability)
    }

    /// Keeps `error`, of the receiver of `call`, once that is undone.
    fn note(
        cx: &Ctx,
        call: CallKey,
        (error, said, left): (
            Diagnostic,
            crate::undo::Said,
            Option<Rc<crate::nav::LeftForEditor>>,
        ),
    ) {
        if Self::lasts(&error)
            && let Some(rules) = crate::known_arms::modes(cx)
        {
            *cx.e.caches.failed_receiver.borrow_mut() = Some(Box::new(FailedReceiver {
                call,
                solved: cx.metas().solved_state(),
                attempt: cx.e.attempt.mark(),
                context: cx.identity(),
                rules,
                error,
                said,
                left,
            }));
        }
    }

    /// Takes the one of `call`, if its receiver would be elaborated here as it
    /// was then.
    fn known(cx: &Ctx, call: CallKey) -> Option<Box<FailedReceiver>> {
        let failed = cx.e.caches.failed_receiver.take()?;
        (failed.call == call
            && failed.solved == cx.metas().solved_state()
            && failed.attempt == cx.e.attempt.mark()
            && failed.context == cx.identity()
            && crate::known_arms::modes(cx).is_some_and(|rules| rules == failed.rules))
        .then_some(failed)
    }

    /// The error, with what was said beside it.
    fn again(self, cx: &Ctx) -> Diagnostic {
        self.said.again(cx);
        if let Some(left) = &self.left {
            cx.e.note_left(left);
        }
        self.error
    }
}

// ---- completion -----------------------------------------------------------

/// The name an editor writes after a `.` to complete there, so that the
/// text parses ([`Elaborator::probe_members`]).
pub const DUMMY: &str = "stitchwortCompletion";

/// If completion asks what can follow `recv.` ([`Elaborator::probe_members`],
/// the editor having written a dummy name as `field`): notes it, by the
/// rule `recv.field` itself is looked up by. A namespace written before the
/// dot gives its members; a value, the functions of the namespaces its
/// type's view goes through that take it first, with the extensions
/// visible. Nothing else changes: the receiver is elaborated and undone.
pub(crate) fn probe_members(cx: &mut Ctx, recv: &Expr, field: &AstName) {
    if field.text.rsplit('.').next() != Some(DUMMY) || !cx.e.take_members_probe(field.span) {
        return;
    }
    let found = members_after(cx, recv).unwrap_or_default();
    cx.e.found_members(found);
}

fn members_after(cx: &mut Ctx, recv: &Expr) -> Result<Vec<crate::nav::ScopeName>> {
    if let Some((written, _)) = dotted(recv) {
        let first = written.split('.').next().unwrap_or_default();
        if cx.lookup(first).is_none() {
            let found: Vec<crate::nav::ScopeName> = (cx.e.namespace_members(&written).into_iter())
                .filter(|(_, key, _)| !cx.e.tables.helper_keys.contains_key(key))
                .filter(|(_, key, _)| !crate::equations::is_generated_name(&cx.g(), key))
                .filter_map(|(name, key, global)| match global {
                    Some(Global::Pending(at, crate::library::PendingKind::Def)) => {
                        pending_member(cx, name, &key, at, None)
                    }
                    Some(global) => Some(cx.e.scope_name(name, &key, global, false)),
                    None => Some(crate::nav::ScopeName {
                        name,
                        key: scope::display(&key).to_string(),
                        kind: "namespace",
                        ty: None,
                        own: false,
                        import: None,
                    }),
                })
                .collect();
            if !found.is_empty() {
                return Ok(found);
            }
        }
    }
    crate::undo::only_to_say(cx, |cx| receiver_members(cx, recv))
}

/// The member `name` of a library file that isn't loaded, for completion:
/// only what the file's source says for certain, as loading may find a name
/// the compiler makes not to exist, or, with `receiver` (the key of the
/// receiver's type), the function not to take it first.
fn pending_member(
    cx: &Ctx,
    name: String,
    key: &str,
    at: crate::library::PendingAt,
    receiver: Option<&str>,
) -> Option<crate::nav::ScopeName> {
    let library = cx.e.session.library.as_ref()?;
    let signature = library.index.pending_signature(at)?;
    if receiver.is_some_and(|owner| !signature.takes_first(owner)) {
        return None;
    }
    Some(crate::nav::ScopeName {
        name,
        kind: signature.kind,
        ty: None,
        own: false,
        key: scope::display(key).to_string(),
        import: None,
    })
}

/// The members `recv.` reaches, by its type.
fn receiver_members(cx: &mut Ctx, recv: &Expr) -> Result<Vec<crate::nav::ScopeName>> {
    let (rterm, rty) = infer(cx, recv)?;
    let (rterm, rty) = insert(cx, rterm, rty)?;
    let start = view_start(cx, &rterm, &rty)?;
    let g = cx.g();
    let mut out: Vec<crate::nav::ScopeName> = Vec::new();
    let tried = heads(&g, start)?;
    for h in tried.iter().copied() {
        let prefix = format!("{}.", namespace(cx, h));
        let member = |key: &str| {
            key.strip_prefix(prefix.as_str())
                .filter(|m| !m.contains('.') && !m.starts_with('%'))
                .map(str::to_string)
        };
        let mut keys: Vec<(String, String)> = (cx.e.scope.keys())
            .filter_map(|k| Some((member(k)?, k.clone())))
            .collect();
        for (extension, target, _) in cx.e.scope.all_extended() {
            if let Some(m) = member(target)
                && matches!(cx.e.visible_extension(target), scope::Extension::Found(e) if e == *extension)
            {
                keys.push((m, extension.clone()));
            }
        }
        // The type's own namespace before the extensions.
        keys.sort_by_key(|(name, key)| {
            (
                key.strip_suffix(name.as_str()) != Some(prefix.as_str()),
                name.clone(),
            )
        });
        for (name, key) in keys {
            if out.iter().any(|n| n.name == name) || cx.e.tables.helper_keys.contains_key(&key) {
                continue;
            }
            let Some((global, _)) = cx.e.scope.get(&key) else {
                continue;
            };
            if let Global::Pending(at, crate::library::PendingKind::Def) = global {
                let owner = prefix.trim_end_matches('.');
                out.extend(pending_member(cx, name, &key, at, Some(owner)));
                continue;
            }
            let fits = match global {
                Global::Def(id) => {
                    !crate::equations::is_generated_name(&g, &key)
                        && receiver_place(cx, &params(&g, id), h)?.is_some()
                }
                _ => false,
            };
            if fits {
                let mut found = cx.e.scope_name(name, &key, global, false);
                if let TyHead::Data(d) = h
                    && cx.e.kernel.data(d).record()
                    && (cx.e.kernel.data(d).ctors().iter())
                        .any(|c| c.fields.iter().any(|(f, _)| **f == *found.name))
                {
                    found.kind = "field";
                }
                out.push(found);
            }
        }
    }
    // Last: what the lookup falls back to once the view has nothing.
    for (name, key, f) in alias_members(cx, &tried, &Ty::Value(rty))? {
        if out.iter().any(|n| n.name == name) {
            continue;
        }
        out.push(cx.e.scope_name(name, &key, Global::Def(f), false));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use stitchwort_syntax::SourceMap;

    /// A copy of a dot call is another call, though it looks the same, at
    /// the same spans; the same node is the same call every time.
    #[test]
    fn a_copys_call_key_differs_and_the_same_nodes_does_not() {
        let mut sources = SourceMap::new();
        let file = sources.add("test", "x.f");
        let call = stitchwort_syntax::parse_expression(file, "x.f").expect("parses");
        let Expr::Field(_, _, id) = &call else {
            panic!("a field: {call:?}");
        };
        assert_eq!(call_key(id), call_key(id));
        let copy = call.clone();
        let Expr::Field(_, _, copied) = &copy else {
            unreachable!()
        };
        assert_ne!(call_key(id), call_key(copied));
    }
}
