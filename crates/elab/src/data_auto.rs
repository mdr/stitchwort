//! `auto` parameters on data types (docs/proposals/interfaces.md §7.5,
//! stage 4): `type Map (k: Type) (v: Type) [auto ord: Ord k] = …`.
//!
//! The kernel sees an ordinary parameter. The elaborator fills it in
//! wherever the type is written, as for a function's `auto` argument:
//! `Map Text Nat` is `Map Text Nat [ord := ?ord]` with an obligation for
//! `?ord: Ord Text`, which unification may solve first (an existing map's
//! type fixes it) or instance search solves after (§5.5). It can be given by
//! name, `Map k v [ord := Nat.descending]`, and in an instance head is
//! written as a variable, `Show (Map k v [ord := o])`, which matching fixes.

use std::rc::Rc;

use stitchwort_core::pretty::Declaration;
use stitchwort_core::value::{conv, force};
use stitchwort_core::{DataId, Icit, Name, ProofMark, Sort, Term, Value};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{self, Binder, Decl, Expr};

use crate::check::{Arg, Ctx, apply_args, check, implicit_arg};
use crate::{Elaborator, Global};

type Result<T> = std::result::Result<T, Diagnostic>;

impl Elaborator {
    /// An `auto` parameter of a data type (`interface` if it's an
    /// interface) must ask for an interface: nothing else is found by
    /// instance search (`E-DATA-AUTO`).
    pub(crate) fn check_data_auto(
        &self,
        cx: &mut Ctx,
        binder: &Binder,
        ty: &Term,
        interface: bool,
    ) -> Result<()> {
        let value = cx.eval(ty)?;
        if let Value::Data(i, _) = force(&cx.g(), value.clone())?
            && self.is_interface(i)
        {
            return Ok(());
        }
        let (whose, note) = if interface {
            (
                "an interface's",
                "an interface's `auto` parameter is found by instance search wherever the \
                 interface is written, like `[auto field: Field k]` in `interface VectorSpace \
                 (d k: Type) [auto field: Field k]`",
            )
        } else {
            (
                "a type's",
                "a type's `auto` parameter is found by instance search wherever the type is \
                 written, like `[auto ord: Ord k]`; a parameter that's always given is written \
                 `(x: T)`",
            )
        };
        Err(Diagnostic::error(
            "E-DATA-AUTO",
            format!(
                "{whose} `auto` parameter must ask for an interface, but `{}` isn't one",
                cx.show(&value)
            ),
        )
        .with_label(binder.ty.span(), "not an interface")
        .with_note(note))
    }

    /// For each of data type `decl`'s parameters (one per name), whether it's
    /// `auto`.
    pub(crate) fn data_auto_params(decl: &Decl) -> Vec<bool> {
        let Decl::Data { auto_params, .. } = decl else {
            unreachable!()
        };
        auto_params.clone()
    }

    /// Data types defined together share their parameters, so the same ones
    /// must be `auto` (`E-MUTUAL-PARAMETERS`).
    pub(crate) fn same_auto_params(first: &Decl, decl: &Decl) -> Result<()> {
        if Self::data_auto_params(first) == Self::data_auto_params(decl) {
            return Ok(());
        }
        let (Decl::Data { name: a, .. }, Decl::Data { name: b, .. }) = (first, decl) else {
            unreachable!()
        };
        Err(Diagnostic::error(
            "E-MUTUAL-PARAMETERS",
            format!(
                "`{}` and `{}` are defined together, so the same parameters must be `auto`",
                a.text, b.text
            ),
        )
        .with_label(b.span, format!("`{}` is declared here", b.text))
        .with_label(a.span, format!("`{}` is declared here", a.text)))
    }
}

/// `D args`, a data type applied to its parameters and indices: an `auto`
/// parameter takes a named argument written in its place, `[ord := e]`, or
/// is found like a function's `auto` argument.
pub(crate) fn data_app(cx: &mut Ctx, d: DataId, args: &[Arg]) -> Result<(Term, Value)> {
    let g = cx.g();
    let data = g.data(d);
    let auto = |k: usize| data.auto_params().get(k).copied().unwrap_or(false);
    if let Some(Arg::NamedExplicit(name, _)) =
        args.iter().find(|a| matches!(a, Arg::NamedExplicit(..)))
    {
        return Err(Diagnostic::unknown_name(format!(
            "`{}`'s parameters are given by position",
            cx.e.declared_told(Declaration::Data(d))
        ))
        .with_label(name.span, "a type's parameters can't be given by name"));
    }
    let all = data.params().len() + data.indices().len();
    let needed = (0..all).filter(|k| !auto(*k)).count();
    let given = args
        .iter()
        .take_while(|a| matches!(a, Arg::Explicit(_) | Arg::Named(..)))
        .filter(|a| matches!(a, Arg::Explicit(_)))
        .count();
    // In a search pattern, a type written with none or only the first of its
    // arguments is the type at any others: `Sql.Total` is `Sql.Total _ _`.
    let searching = cx.e.decl.search_rows.borrow().is_some();
    let open = searching && given == args.len();
    if given < needed && !open {
        return Err(cx.error(
            "E-ARITY",
            format!(
                "`{}` needs {needed} argument(s)",
                cx.e.declared_told(Declaration::Data(d))
            ),
            "here",
        ));
    }
    let mut env = Vec::new();
    let mut terms = Vec::new();
    let mut next = 0;
    for (k, (x, param_ty)) in data.params().iter().chain(data.indices()).enumerate() {
        let ty = stitchwort_core::value::eval(&g, &env, param_ty)?;
        let term = if auto(k) {
            match args.get(next) {
                Some(Arg::Named(name, value)) if *name.text == **x => {
                    next += 1;
                    check(cx, value, &ty)?
                }
                // An interface's own `auto` parameter is found, in an
                // instance's type too: it's determined by the instance for
                // the first argument, not a variable of the head.
                _ if cx.e.decl.in_instance_signature.get() && !cx.e.is_interface(d) => {
                    return Err(unwritten_in_head(cx, d, x));
                }
                _ if cx.e.is_interface(d) => {
                    let meta = implicit_arg(cx, Icit::Auto, &ty);
                    let needed = Value::Data(d, env.clone().into());
                    let note = format!(
                        "`{}` needs {}: add `[auto {x}: {}]` before it",
                        cx.show(&needed),
                        crate::a_type(&cx.show(&ty)),
                        cx.show(&ty)
                    );
                    // Only about a type variable can the fix be to ask.
                    let on_variable = match force(&g, ty.clone())? {
                        Value::Data(_, a) => matches!(
                            a.first().map(|a| force(&g, a.clone())).transpose()?,
                            Some(Value::Neutral(stitchwort_core::value::Head::Var(..), _))
                        ),
                        _ => false,
                    };
                    if on_variable
                        && let Some(ob) = cx.e.attempt.obligations.borrow_mut().last_mut()
                    {
                        ob.note = Some(note);
                    }
                    meta
                }
                _ => implicit_arg(cx, Icit::Auto, &ty),
            }
        } else {
            match args.get(next) {
                Some(Arg::Explicit(value)) => {
                    next += 1;
                    check(cx, value, &ty)?
                }
                Some(Arg::Named(name, _)) => return Err(misplaced_named(cx, d, name)),
                None if open => check(cx, &Expr::Hole(cx.span), &ty)?,
                _ => return Err(cx.error("E-ARITY", "data type parameters are explicit", "here")),
            }
        };
        env.push(cx.eval(&term)?);
        terms.push(term);
    }
    let head = (Term::data(d, terms), Value::Sort(data.sort()));
    match args.get(next) {
        Some(Arg::Named(name, _)) => Err(misplaced_named(cx, d, name)),
        _ => apply_args(cx, head, &args[next..]),
    }
}

/// A data type's name on its own where a type constructor is expected:
/// `Option` for `a => Option a` (lawful-monad.md §1.5 item 2). `None` for
/// anything else, including a type with `auto` parameters; elsewhere a
/// missing argument is still `E-ARITY`. A type given some of its arguments,
/// `Result e`, is `E-ARITY` here too: which argument is left open is said
/// with a lambda, `a => Result a e`, since the last one isn't always the one
/// meant.
pub(crate) fn type_former(cx: &mut Ctx, expr: &Expr) -> Result<Option<(Term, Value)>> {
    if !matches!(expr, Expr::Var(_) | Expr::App(..)) {
        return Ok(None);
    }
    let (head, args) = crate::check::spine(expr);
    let Expr::Var(name) = head else {
        return Ok(None);
    };
    let name: &ast::Name = name;
    if cx.lookup(&name.text).is_some() || cx.local(&name.text)?.is_some() {
        return Ok(None);
    }
    let Some((Global::Data(d), _)) = cx.e.named(&name.text) else {
        return Ok(None);
    };
    let d = *d;
    let g = cx.g();
    let data = g.data(d);
    let all: Vec<(Name, Term)> = data
        .params()
        .iter()
        .chain(data.indices())
        .cloned()
        .collect();
    if data.auto_params().iter().any(|a| *a) || args.len() >= all.len() {
        return Ok(None);
    }
    if !args.is_empty() {
        let shown = data
            .name()
            .rsplit('.')
            .next()
            .unwrap_or(data.name())
            .to_string();
        let vars: Vec<String> = all.iter().map(|(x, _)| x.to_string()).collect();
        return Err(cx
            .error(
                "E-ARITY",
                format!("`{shown}` needs {} argument(s)", all.len()),
                "a type constructor is expected here",
            )
            .with_note(format!(
                "a type with some of its arguments isn't a type constructor; say which one is \
                 left open with a lambda, as in `{} => {shown} {}`",
                vars[0],
                vars.join(" ")
            )));
    }
    cx.e.note_name(name);
    // The arguments, as the lambda's variables.
    let mark = cx.mark();
    let mut env = Vec::new();
    let mut binders = Vec::new();
    for (x, param_ty) in &all {
        let ty = stitchwort_core::value::eval(&g, &env, param_ty)?;
        binders.push((x.clone(), cx.quote_internal(&ty)?));
        cx.bind_hidden(x.clone(), ty);
        env.push(cx.last_var());
    }
    cx.reset(mark);
    let open = binders.len();
    let mut term = Term::data(d, (0..open).rev().map(Term::Var).collect());
    let mut ty = Term::Sort(data.sort());
    for (x, dom) in binders.into_iter().rev() {
        ty = Term::Pi(
            x.clone(),
            Icit::Explicit,
            Rc::new(dom),
            Rc::new(ty),
            ProofMark::Unknown,
        );
        term = Term::Lam(x, Icit::Explicit, Rc::new(term), ProofMark::Unknown);
    }
    let ty = cx.eval(&ty)?;
    Ok(Some((term, ty)))
}

/// `e`, that the type constructor `expr`, a data type's name on its own
/// ([`type_former`]), isn't one of the type `expected`: where the type takes
/// more arguments than are left open there, `Pair` for `Type → Type`, with a
/// note that gives the lambda.
#[cold]
pub(crate) fn former_mismatch(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
    e: Diagnostic,
) -> Diagnostic {
    let Expr::Var(name) = expr else {
        return e;
    };
    let Some((Global::Data(d), _)) = cx.e.named(&name.text) else {
        return e;
    };
    let d = *d;
    let g = cx.g();
    let data = g.data(d);
    let vars: Vec<String> = (data.params().iter().chain(data.indices()))
        .map(|(x, _)| x.to_string())
        .collect();
    let mark = cx.mark();
    let open = (1..vars.len())
        .find(|count| matches!(ends_in_sort(cx, expected.clone(), *count), Ok(true)));
    cx.reset(mark);
    let Some(open) = open else {
        return e;
    };
    e.with_note(format!(
        "`{0}` takes {1} arguments; say which {2} left open with a lambda, as in `{3} => {0} {4}`",
        name.text,
        vars.len(),
        if open == 1 { "one is" } else { "ones are" },
        vars[..open].join(" "),
        vars.join(" ")
    ))
}

/// `E-ARITY` for a data type's name on its own where a function to a type or
/// a proposition is wanted, such as a rule `Shop → Prop` given the record
/// `Fair`: the arguments aren't there to be written, so the note gives the
/// lambda. `None` for anything else, and where the name is a type
/// constructor as it stands ([`type_former`], which is tried first).
pub(crate) fn former_as_function(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
) -> Result<Option<Diagnostic>> {
    let (Expr::Var(name), Value::Pi(_, Icit::Explicit, ..)) = (expr, expected) else {
        return Ok(None);
    };
    if cx.lookup(&name.text).is_some() || cx.local(&name.text)?.is_some() {
        return Ok(None);
    }
    let Some((Global::Data(d), _)) = cx.e.named(&name.text) else {
        return Ok(None);
    };
    let d = *d;
    let g = cx.g();
    let data = g.data(d);
    let params: Vec<String> = data
        .params()
        .iter()
        .chain(data.indices())
        .map(|(x, _)| x.to_string())
        .collect();
    if params.is_empty() || data.auto_params().iter().any(|a| *a) {
        return Ok(None);
    }
    let mark = cx.mark();
    let to_sort = ends_in_sort(cx, expected.clone(), params.len());
    cx.reset(mark);
    let needs = format!(
        "`{}` needs {} argument(s)",
        cx.e.declared_told(Declaration::Data(d)),
        params.len()
    );
    if !to_sort? {
        // Written for a function that makes a value of it: `numbers.map Box`.
        // In a search pattern it is the type at any arguments, and a `new`
        // type's name is that function (`new_type_alone`).
        if cx.e.decl.search_rows.borrow().is_some() || cx.e.new_type_alone(&name.text).is_some() {
            return Ok(None);
        }
        let written = Term::Data(d, Vec::new());
        let a_type = Value::Sort(Sort::Type(0));
        let note = cx.type_as_function_note(&written, Some(expected), &a_type);
        return Ok(note.map(|note| {
            cx.error("E-ARITY", needs, "a function is expected here")
                .with_note(note)
        }));
    }
    let vars = params.join(" ");
    Ok(Some(
        cx.error("E-ARITY", needs, "a function is expected here")
            .with_note(format!(
                "a type's name on its own isn't a function: write `({vars} => {} {vars})`",
                name.text
            )),
    ))
}

/// `E-ARITY` for a data type given only its first arguments where a function to
/// a type or a proposition is wanted, `List.All (Near 3) xs` with a record
/// `Near (one other: Nat)`: a `def` may be given so, a data type only in a
/// lambda, which the note writes. `None` for anything else.
#[inline(never)]
pub(crate) fn partly_applied(
    cx: &mut Ctx,
    expr: &Expr,
    expected: &Value,
) -> Result<Option<Diagnostic>> {
    if !matches!(
        (expr, expected),
        (Expr::App(..), Value::Pi(_, Icit::Explicit, ..))
    ) || cx.e.decl.search_rows.borrow().is_some()
    {
        return Ok(None);
    }
    let (head, args) = crate::check::spine(expr);
    let Expr::Var(name) = head else {
        return Ok(None);
    };
    if cx.lookup(&name.text).is_some() || cx.local(&name.text)?.is_some() {
        return Ok(None);
    }
    let Some((Global::Data(d), _)) = cx.e.named(&name.text) else {
        return Ok(None);
    };
    let d = *d;
    let g = cx.g();
    let data = g.data(d);
    let params: Vec<&Name> = (data.params().iter().chain(data.indices()))
        .map(|(x, _)| x)
        .collect();
    if args.len() >= params.len()
        || data.auto_params().iter().any(|a| *a)
        || !args.iter().all(|a| matches!(a, Arg::Explicit(_)))
    {
        return Ok(None);
    }
    let mark = cx.mark();
    let to_sort = ends_in_sort(cx, expected.clone(), params.len() - args.len());
    cx.reset(mark);
    if !to_sort? {
        return Ok(None);
    }
    let mut written = name.text.clone();
    for arg in &args {
        if let Arg::Explicit(arg) = arg {
            written = format!("{written} {}", crate::queue::atom(arg));
        }
    }
    // A parameter that the arguments use too needs another name.
    let free: Vec<String> = (params[args.len()..].iter())
        .map(|x| {
            let taken = |x: &str| {
                let word = |c: char| !(c.is_alphanumeric() || c == '_');
                written.split(word).any(|w| w == x)
            };
            let mut x = x.to_string();
            while taken(&x) {
                x.push('2');
            }
            x
        })
        .collect();
    let free = free.join(" ");
    Ok(Some(
        cx.error(
            "E-ARITY",
            format!(
                "`{}` needs {} argument(s)",
                cx.e.declared_told(Declaration::Data(d)),
                params.len()
            ),
            format!("only {} given", args.len()),
        )
        .with_note(format!(
            "a type given some of its arguments isn't a function of the others, as a `def` is: \
             write `({free} => {written} {free})`"
        )),
    ))
}

/// Whether `ty` is a function of `count` written arguments whose result is
/// `Type` or `Prop`. Leaves the variables standing for them bound.
fn ends_in_sort(cx: &mut Ctx, mut ty: Value, count: usize) -> Result<bool> {
    let g = cx.g();
    for _ in 0..count {
        let Value::Pi(x, Icit::Explicit, dom, result, _) = force(&g, ty)? else {
            return Ok(false);
        };
        cx.bind_hidden(x, (*dom).clone());
        ty = result.apply(&g, cx.last_var())?;
    }
    Ok(matches!(force(&g, ty)?, Value::Sort(_)))
}

/// `E-INSTANCE-HEAD`: in an instance's type, a data type's `auto` parameter
/// is a head variable, written `[ord := o]`, never found (§7.5).
fn unwritten_in_head(cx: &Ctx, d: DataId, x: &stitchwort_core::Name) -> Diagnostic {
    let name = cx.g().data(d).name();
    cx.error(
        "E-INSTANCE-HEAD",
        format!(
            "in an instance's type, `{name}`'s `auto` parameter `{x}` is written as a variable"
        ),
        format!("write `[{x} := o]` among `{name}`'s parameters here"),
    )
    .with_note(format!(
        "the instance is then for every `{x}`; where it's used, `o` is the one in the type it's \
         used at, not found again"
    ))
}

/// A named argument to a data type that isn't one of its `auto` parameters
/// in its place.
fn misplaced_named(cx: &Ctx, d: DataId, name: &stitchwort_syntax::ast::Name) -> Diagnostic {
    let data = cx.g().data(d);
    let is_auto = data
        .params()
        .iter()
        .zip(data.auto_params())
        .any(|((x, _), a)| *a && **x == *name.text);
    let message = if is_auto {
        format!(
            "`[{} := …]` goes in its place among `{}`'s parameters, as declared",
            name.text,
            data.name()
        )
    } else {
        format!(
            "`{}` has no `auto` parameter named `{}`",
            data.name(),
            name.text
        )
    };
    Diagnostic::unknown_name(message).with_label(name.span, "here")
}

/// A note for a type mismatch between two applications of the same data
/// type that differ only in its `auto` parameters: `Map Nat Nat [ord := a]`
/// and `Map Nat Nat [ord := b]` are different types (§7.5).
pub(crate) fn auto_mismatch_note(cx: &Ctx, expected: &Value, found: &Value) -> Option<String> {
    let g = cx.g();
    let (Value::Data(d, a), Value::Data(e, b)) = (
        force(&g, expected.clone()).ok()?,
        force(&g, found.clone()).ok()?,
    ) else {
        return None;
    };
    let data = g.data(d);
    if d != e || !data.auto_params().contains(&true) || a.len() != b.len() {
        return None;
    }
    let level = cx.level();
    let mut differing = Vec::new();
    for (k, (x, y)) in a.iter().zip(&b).enumerate() {
        if conv(&g, level, x, y).ok()? {
            continue;
        }
        if data.auto_params().get(k) != Some(&true) {
            return None;
        }
        differing.push(data.params()[k].0.clone());
    }
    let x = differing.first()?;
    Some(format!(
        "the `{x}` dictionaries differ: `{}`'s `{x}` is part of its type, so a value built with \
         one is a different type from one built with another (they're compared as whole \
         dictionaries, not just their functions)",
        data.name()
    ))
}
