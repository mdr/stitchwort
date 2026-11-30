//! `let p <- e` (D3823, docs/proposals/direct-style-option.md): the parser
//! lowers it to a dot call on `e` of a method only it can name
//! ([`BIND`], [`BIND_SOME`], [`BIND_OK`]), given the rest of the block as a
//! function. Dot notation finds the namespace from `e`'s type as for any
//! call, including waiting for that type to be known; here the method is
//! looked up only on `Option` and `Result`, by the library's full names, so
//! the kernel sees the `flatMap` (or `map`) a person would write, and a
//! program's own `flatMap` is never called by an arrow.

use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{BIND, BIND_OK, BIND_SOME, Expr, MatchKind, Name as AstName};

use stitchwort_core::registry::Builtin;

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

/// `E-BIND-TYPE`: the value after `<-` is `what` (such as "a `List`"),
/// not an `Option` or a `Result`.
pub(crate) fn not_bindable(field: &AstName, recv: &Expr, what: &str, list: bool) -> Diagnostic {
    let d = Diagnostic::error(
        "E-BIND-TYPE",
        format!("`<-` takes the value out of an `Option` or a `Result`, and this is {what}"),
    )
    .with_label(recv.span(), format!("this is {what}"))
    .with_label(field.span, "binds what an `Option` or `Result` holds");
    if list {
        d.with_note("to go through a list's elements, write a comprehension: `[for x in xs => …]`")
    } else {
        d.with_note("to name the value itself, write `let x := e`")
    }
}

/// `E-BIND-TYPE`: the value after `<-` has a type that isn't known here.
pub(crate) fn unknown(field: &AstName, recv: &Expr) -> Diagnostic {
    Diagnostic::error(
        "E-BIND-TYPE",
        "can't tell whether the value after `<-` is an `Option` or a `Result`",
    )
    .with_label(recv.span(), "its type isn't known yet here")
    .with_label(field.span, "binds what an `Option` or `Result` holds")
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
                kind: MatchKind::Lambda | MatchKind::Let,
                alts,
                ..
            } if alts.len() == 1 => alts[0].body.as_ref()?,
            Expr::Let { body, .. } | Expr::LocalDefs { body, .. } => body,
            Expr::Seq(_, rest) => rest,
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
