//! `let p <- e` (D3823, docs/proposals/direct-style-option.md): the parser
//! lowers it to a dot call on `e` of a method only it can name
//! ([`BIND`], [`BIND_SOME`], [`BIND_OK`]), given the rest of the block as a
//! function. Dot notation finds the namespace from `e`'s type as for any
//! call, including waiting for that type to be known. On `Option` and
//! `Result` the method is the library's `flatMap` (or `map`), by full name,
//! so the kernel sees the call a person would write. On another type it is
//! found through the type's `Monad` instance (docs/proposals/lawful-monad.md
//! §4.4, SW-6436): the definition its `flatMap` field is, called by name so
//! the rest keeps its effects (D4028), or else the interface's method. A
//! program's own `flatMap` that isn't its instance's is never called by an
//! arrow.

use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{BIND, BIND_OK, BIND_SOME, Expr, MatchKind, Name as AstName};

use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{Elim, Head, apply_icit, eval, force, unfold_folded};
use stitchwort_core::{DataId, DefId, Term, Value};

use crate::Elaborator;
use crate::scope;

/// Whether `field` is one of the arrow's methods.
pub(crate) fn is_bind(field: &AstName) -> bool {
    [BIND, BIND_SOME, BIND_OK].contains(&field.text.as_str())
}

/// The method the arrow `field` stands for, for messages.
pub(crate) fn shown_method(field: &AstName) -> &'static str {
    if field.text == BIND { "flatMap" } else { "map" }
}

/// What the arrow `field` calls on a value of the type whose namespace is
/// `ns`: the library function's full name, `None` when `ns` is neither
/// `Option` nor `Result` (the caller may look through a definition of a
/// type first), or the error when the block's last line wraps its result
/// in the other type's constructor.
pub(crate) fn method(
    field: &AstName,
    recv: &Expr,
    ns: &str,
) -> Option<std::result::Result<String, Diagnostic>> {
    let option = format!("{}.Option", scope::STD);
    let result = format!("{}.Result", scope::STD);
    let (wrapper, other) = match ns {
        _ if ns == option => ("Some", "Ok"),
        _ if ns == result => ("Ok", "Some"),
        _ => return None,
    };
    let name = match field.text.as_str() {
        BIND => "flatMap",
        BIND_SOME if wrapper == "Some" => "map",
        BIND_OK if wrapper == "Ok" => "map",
        _ => return Some(Err(wrong_wrapper(field, recv, wrapper, other))),
    };
    Some(Ok(format!("{ns}.{name}")))
}

/// What `let p <- e` calls on a value of another type with a `Monad`
/// instance (lawful-monad.md §4.4).
pub(crate) enum Via {
    /// The definition the instance's `flatMap` field is, called by name as
    /// a dot call: `p => rest` is checked against the definition's own
    /// type, with its own row, so the rest may perform what the block may
    /// (§4.6; D4028). The instance's field holds it at the empty row. With
    /// it, the method, for a definition whose first explicit parameter
    /// can't take the receiver.
    ByName(DefId, DefId),
    /// `Monad.flatMap`, the interface's method: for a dictionary in scope,
    /// or an instance whose field is a lambda. The rest is checked against
    /// the field's type, a pure function.
    Method(DefId),
}

/// The library's `Monad`, once it's declared and loaded.
pub(crate) fn monad(e: &Elaborator) -> Option<DataId> {
    crate::interfaces::library_interface(e, &format!("{}.Monad", scope::STD))
}

/// `Monad`'s `flatMap` method.
fn flat_map_method(e: &Elaborator, monad: DataId) -> Option<(usize, DefId)> {
    let index =
        (e.ev().data(monad).ctors()[0].fields.iter()).position(|(n, _)| &**n == "flatMap")?;
    let method = *e.tables.interfaces.get(&monad)?.methods.get(index)?;
    Some((index, method))
}

/// How the arrow `field` reads a value whose type is the data type `d`,
/// through `d`'s `Monad` instance: `None` if `Monad` isn't loaded or `d` has
/// no valid instance. A block whose last line was written `Some r` or `Ok
/// r` gives an `Option` or a `Result`, not a `d`: that is `E-BIND-END`.
pub(crate) fn through_instance(
    e: &Elaborator,
    field: &AstName,
    recv: &Expr,
    d: DataId,
    shown: &str,
) -> Option<std::result::Result<Via, Diagnostic>> {
    let monad = monad(e)?;
    let info = e.tables.instances.get(&(monad, d))?;
    if !info.valid {
        return None;
    }
    if field.text != BIND {
        return Some(Err(not_wrapped(field, recv, shown)));
    }
    let (index, method) = flat_map_method(e, monad)?;
    Some(Ok(match field_definition(e, info.def, index) {
        Some(id) => Via::ByName(id, method),
        None => Via::Method(method),
    }))
}

/// The arrow through a `Monad` dictionary in scope, for a value whose type
/// is a type variable's (`m: f a` under `[monad: Monad f]`): `None` without
/// one.
pub(crate) fn through_dictionary(
    cx: &crate::check::Ctx,
    field: &AstName,
    recv: &Expr,
) -> crate::check::Result<Option<std::result::Result<DefId, Diagnostic>>> {
    let Some(monad) = monad(cx.e) else {
        return Ok(None);
    };
    if !crate::interfaces::local_dictionary(cx, monad)? {
        return Ok(None);
    }
    if field.text != BIND {
        return Ok(Some(Err(not_wrapped(field, recv, "a monad's value"))));
    }
    Ok(flat_map_method(cx.e, monad).map(|(_, method)| Ok(method)))
}

/// `e`, an error from checking `let p <- e; rest` as `Monad.flatMap e (p =>
/// rest)`, with a note when it is the rest performing an ability: the
/// interface's field takes a pure function, which the ability's own note
/// ("add it to the function's type") doesn't explain.
pub(crate) fn pure_rest_note(e: Diagnostic) -> Diagnostic {
    const START: &str = "the rest of a block after `<-` is the function passed";
    if e.code != "E-ABILITY" || e.notes.iter().any(|n| n.starts_with(START)) {
        return e;
    }
    e.with_note(
        "the rest of a block after `<-` is the function passed to the type's `flatMap`; here \
         that is `Monad.flatMap`, which takes a pure function, since the type's `Monad` \
         instance has no definition for it to call by name (its `flatMap` is a lambda) or the \
         value is read through a `Monad` dictionary. Write the instance's `flatMap` as a named \
         function whose callback may perform abilities, `(k: a → {e} M b): {e} M b`",
    )
}

/// The definition that field `index` of the instance `instance` is, by
/// name: what the instance computes to (under its own parameters) being a
/// record whose field is a definition applied only to implicit arguments,
/// as `Option.flatMap` at a row. So an instance written as a record literal
/// and one built by `Monad.fromFlatMap Logged.pure Logged.flatMap …` both
/// give the definition, as does one eta-expanded, `xs k => List.flatMap xs
/// k` (List's own). `None` for another lambda, or an instance that doesn't
/// compute to a record (it can't fail to, once checked, but the arrow then
/// just takes the method).
fn field_definition(e: &Elaborator, instance: DefId, index: usize) -> Option<DefId> {
    let g = e.ev();
    let mut found = eval(&g, &[], &Term::Def(instance)).ok()?;
    let mut level = 0;
    let mut ty: &Term = g.def(instance).ty();
    while let Term::Pi(_, icit, _, cod, _) = ty.strip_loc() {
        found = apply_icit(&g, found, Value::var_unmarked(level), *icit).ok()?;
        level += 1;
        ty = cod;
    }
    let found = force(&g, found).ok()?;
    let found = unfold_folded(&g, &found).ok()?.unwrap_or(found);
    let Value::Ctor(_, 0, fields) = found else {
        return None;
    };
    let mut field = force(&g, fields.get(index)?.clone()).ok()?;
    while let Value::Lam(_, icit, body, _) = &field
        && icit.is_implicit()
    {
        field = force(&g, body.apply(&g, Value::var_unmarked(level)).ok()?).ok()?;
        level += 1;
    }
    // An eta-expanded definition, `xs k => List.flatMap xs k`, is the
    // definition: its explicit parameters, passed straight on in order.
    let mut passed = Vec::new();
    while let Value::Lam(_, icit, body, _) = &field
        && !icit.is_implicit()
    {
        field = force(&g, body.apply(&g, Value::var_unmarked(level)).ok()?).ok()?;
        passed.push(level);
        level += 1;
    }
    let Value::Neutral(Head::Def(id), spine) = field else {
        return None;
    };
    let implicit = spine
        .iter()
        .take_while(|elim| matches!(elim, Elim::App(_, icit) if icit.is_implicit()))
        .count();
    let explicit = &spine[implicit..];
    let eta = explicit.len() == passed.len()
        && explicit.iter().zip(&passed).all(|(elim, level)| {
            matches!(elim, Elim::App(arg, icit) if !icit.is_implicit()
                && matches!(arg, Value::Neutral(Head::Var(l, ..), s) if l == level && s.is_empty()))
        });
    eta.then_some(id)
}

/// `E-BIND-END`: a block that reads a value of a type other than `Option`
/// and `Result` with `<-` ends in `Some …` or `Ok …`, which the parser took
/// for the wrapper of an `Option` or `Result` block.
fn not_wrapped(field: &AstName, recv: &Expr, shown: &str) -> Diagnostic {
    let wrapper = if field.text == BIND_SOME {
        "Some"
    } else {
        "Ok"
    };
    Diagnostic::error(
        "E-BIND-END",
        format!(
            "a block that reads {shown} with `<-` gives the same kind of value, but its last \
             line is `{wrapper} …`"
        ),
    )
    .with_label(recv.span(), format!("this is {shown}"))
    .with_label(field.span, "so the block gives one too")
    .with_note("end the block with such a value: `Monad.pure r`, or the type's own")
}

/// For a `map` the arrow calls because the block's last line was written
/// `Some r` or `Ok r`, an error if that name isn't the library's
/// constructor here: the parser took it to be, and dropped it.
pub(crate) fn foreign_wrapper(e: &Elaborator, field: &AstName) -> Option<Diagnostic> {
    let (name, builtin) = match field.text.as_str() {
        BIND_SOME => ("Some", Builtin::Some),
        BIND_OK => ("Ok", Builtin::ResultOk),
        _ => return None,
    };
    if e.names_builtin_ctor(name, builtin) {
        return None;
    }
    Some(
        Diagnostic::error(
            "E-BIND-END",
            format!(
                "the last line of a block with `<-` is `{name} …`, and `{name}` here isn't the \
                 library's constructor"
            ),
        )
        .with_label(field.span, "binds what an `Option` or `Result` holds")
        .with_note(format!(
            "write the library's in full, `Std.{}.{name} (…)`",
            if name == "Some" { "Option" } else { "Result" }
        )),
    )
}

/// `E-BIND-TYPE`: the value after `<-` is `what` (such as "a `Tree`"), of
/// no type `<-` reads, one without a `Monad` instance. `named` says it is a
/// named type, which could be given an instance, or whose instance is
/// declared with `Monad`, not imported here (as `List`'s is).
pub(crate) fn not_bindable(
    e: &Elaborator,
    field: &AstName,
    recv: &Expr,
    what: &str,
    named: bool,
) -> Diagnostic {
    let message = format!(
        "`<-` takes the value out of a type with a `Monad` instance, such as an `Option`, a \
         `Result` or a `List`, and this is {what}"
    );
    let d = Diagnostic::error("E-BIND-TYPE", message)
        .with_label(recv.span(), format!("this is {what}"))
        .with_label(field.span, "binds what a monad holds");
    if named && monad(e).is_none() {
        d.with_note(
            "`<-` reads such a value through its type's `Monad` instance, and `Monad` isn't \
             imported here: add `import Std (Monad)`",
        )
    } else if named {
        d.with_note(
            "to read it with `<-`, give its type a `Monad` instance (`Monad.fromFlatMap` builds \
             one); to name the value itself, write `let x := e`",
        )
    } else {
        d.with_note("to name the value itself, write `let x := e`")
    }
}

/// `E-BIND-TYPE`: the value after `<-` has a type that isn't known here.
pub(crate) fn unknown(field: &AstName, recv: &Expr) -> Diagnostic {
    Diagnostic::error(
        "E-BIND-TYPE",
        "can't tell what type the value after `<-` has, which says how it is read",
    )
    .with_label(recv.span(), "its type isn't known yet here")
    .with_label(field.span, "binds what a monad holds")
    .with_note("annotate it, as in `let x <- (e: Option Nat)`")
}

/// `e`, an error of a declaration whose bodies are `bodies`, with a note
/// when it is a mismatch at the last line of a block that follows a
/// `let p <- e`: that line gives the `Option` or `Result`, written out. The
/// mismatch is found where the line is checked, which may be well after
/// the arrow's call (as the expected type propagates into its arguments),
/// so the note is added here, once, rather than on each way there.
pub(crate) fn last_line_note(e: Diagnostic, bodies: &[&Expr]) -> Diagnostic {
    if e.code != "E-TYPE-MISMATCH" {
        return e;
    }
    let Some(at) = e.primary_span() else {
        return e;
    };
    let mut stack: Vec<&Expr> = bodies.to_vec();
    let mut children = Vec::new();
    let mut found = false;
    while let Some(expr) = stack.pop() {
        if let Expr::App(head, function) = expr
            && let Expr::Field(_, field, _) = &**head
            && field.text == BIND
            && last_line(function).is_some_and(|last| last.span() == at)
        {
            found = true;
            break;
        }
        children.clear();
        crate::proof_chain::sub_expressions(expr, &mut children);
        stack.extend(children.iter().copied());
    }
    if !found {
        return e;
    }
    let result = e.labels.iter().any(|l| l.message.contains("`Result"));
    let (shown, wrapper) = if result {
        ("a `Result`", "Ok")
    } else {
        ("an `Option`", "Some")
    };
    e.with_note(format!(
        "a block that reads {shown} with `<-` gives {shown}: write its last line as \
         `{wrapper} (…)`"
    ))
}

/// The last line of the block a bind's function gives, `p => …`: through
/// the `match` of a pattern parameter, and the block's `let`s, sequences and
/// local definitions. `None` for a nested arrow, whose own call says so.
fn last_line(function: &Expr) -> Option<&Expr> {
    let mut e = match function {
        Expr::Lam(_, body, _) => &**body,
        _ => return None,
    };
    loop {
        e = match e {
            Expr::Match {
                kind: MatchKind::Lambda | MatchKind::Let | MatchKind::ClauseArgument,
                alts,
                ..
            } if alts.len() == 1 => alts[0].body.as_ref()?,
            Expr::Let { body, .. } | Expr::LocalDefs { body, .. } => body,
            Expr::Seq(_, rest) | Expr::IfLine { rest, .. } => rest,
            Expr::App(head, _) if matches!(&**head, Expr::Field(_, f, _) if is_bind(f)) => {
                return None;
            }
            e => return Some(e),
        };
    }
}

/// `E-BIND-END`: a block that reads an `ns` (`Option` or `Result`) with
/// `<-` ends in an `ns` too, and its last line is `other …`.
fn wrong_wrapper(field: &AstName, recv: &Expr, wrapper: &str, other: &str) -> Diagnostic {
    let (shown, convert) = match wrapper {
        "Some" => (
            "an `Option`",
            "to read an `Option` in a block that gives a `Result`, make it one first: \
             `let x <- o.toResult \"why\"`",
        ),
        _ => (
            "a `Result`",
            "to read a `Result` in a block that gives an `Option`, make it one first: \
             `let x <- r.toOption`",
        ),
    };
    Diagnostic::error(
        "E-BIND-END",
        format!(
            "a block that reads {shown} with `<-` gives {shown}, but its last line is `{other} …`"
        ),
    )
    .with_label(recv.span(), format!("this is {shown}"))
    .with_label(field.span, format!("so the block gives {shown}"))
    .with_note(format!(
        "end the block with `{wrapper} (…)`, or another such value; {convert}"
    ))
}
