//! The shape `comprehension` looks for (docs/proposals/comprehensions.md
//! §6): a `flatMap` whose lambda's body is a `map`, `flatMap` or
//! `filterMap` over a lambda, nested to any depth, in the forms a
//! comprehension lowers to the identical term (§4.1). The lint reports a
//! nest only if it has such a rewrite, so every report has a fix that
//! keeps every hash; a nest written some other way (`.filter p |> .map f`
//! inside the `flatMap`, a `let` between the generators) is left alone.

use stitchwort_core::registry::Builtin;
use stitchwort_syntax::Span;
use stitchwort_syntax::ast::{Expr, MatchKind};

use crate::proof_chain::sub_expressions;

/// Which of the library's list functions a call is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListFn {
    Map,
    FlatMap,
    FilterMap,
}

/// How a list function was written, for the caller to say whether it is the
/// library's `List.…`.
#[derive(Clone, Copy, Debug)]
pub enum Head<'a> {
    /// `xs.map …` or `xs |> .map …`: the span of the field's name.
    Field(Span),
    /// `List.map xs …` or `xs |> List.map …`.
    Name(&'a str),
}

/// One qualifier of the comprehension.
#[derive(Debug)]
pub enum Qualifier<'a> {
    /// `p in xs`, or `some p in xs`; the pattern is the span of its text.
    Generator {
        pattern: Span,
        source: &'a Expr,
        some: bool,
    },
    Guard(&'a Expr),
}

/// The comprehension a nest of calls is.
#[derive(Debug)]
pub struct Comprehension<'a> {
    pub qualifiers: Vec<Qualifier<'a>>,
    pub result: &'a Expr,
    /// The calls of the nest inside the outermost, which the lint doesn't
    /// report again.
    pub inner: Vec<*const Expr>,
}

struct Call<'a> {
    which: ListFn,
    receiver: &'a Expr,
    function: &'a Expr,
}

/// `expr` as a call of a list function with a function argument.
fn call<'a>(expr: &'a Expr, is_library: &dyn Fn(ListFn, Head) -> bool) -> Option<Call<'a>> {
    fn which(name: &str) -> Option<ListFn> {
        match name {
            "map" => Some(ListFn::Map),
            "flatMap" => Some(ListFn::FlatMap),
            "filterMap" => Some(ListFn::FilterMap),
            _ => None,
        }
    }
    // `List.map`, as a person writes it. A comprehension's own calls are
    // `Std.List.map`, so a comprehension is never a nest.
    fn listed(name: &str) -> Option<ListFn> {
        which(name.strip_prefix("List.")?)
    }
    match expr {
        Expr::App(head, function) => match &**head {
            Expr::Field(receiver, name, _) => {
                let which = which(&name.text)?;
                is_library(which, Head::Field(name.span)).then_some(Call {
                    which,
                    receiver,
                    function,
                })
            }
            Expr::App(name, receiver) => {
                let Expr::Var(name) = &**name else {
                    return None;
                };
                let which = listed(&name.text)?;
                is_library(which, Head::Name(&name.text)).then_some(Call {
                    which,
                    receiver,
                    function,
                })
            }
            _ => None,
        },
        Expr::Pipe(receiver, rhs) => {
            let Expr::App(name, function) = &**rhs else {
                return None;
            };
            let Expr::Var(name) = &**name else {
                return None;
            };
            let which = listed(&name.text)?;
            is_library(which, Head::Name(&name.text)).then_some(Call {
                which,
                receiver,
                function,
            })
        }
        _ => None,
    }
}

/// What a generator's function gives.
enum Function<'a> {
    /// `x => body`, or `p => body` for a pattern.
    Plain { pattern: Span, body: &'a Expr },
    /// `match some | p if c => e`: the guard's condition, and `e`.
    Some {
        pattern: Span,
        guard: Option<&'a Expr>,
        value: &'a Expr,
    },
}

fn function<'a>(function: &'a Expr, ctor: &dyn Fn(&Expr, Builtin) -> bool) -> Option<Function<'a>> {
    let Expr::Lam(names, body, _) = function else {
        return None;
    };
    let [name] = &names[..] else {
        return None;
    };
    if !name.text.starts_with('%') {
        return Some(Function::Plain {
            pattern: name.span,
            body,
        });
    }
    let Expr::Match {
        scrutinees,
        alts,
        kind,
        ..
    } = &**body
    else {
        return None;
    };
    let [scrutinee] = &scrutinees[..] else {
        return None;
    };
    if scrutinee.name.is_some() || !matches!(&scrutinee.expr, Expr::Var(v) if v.text == name.text) {
        return None;
    }
    let first = alts.first()?;
    let [pattern] = &first.patterns[..] else {
        return None;
    };
    match kind {
        MatchKind::Lambda | MatchKind::Generator if alts.len() == 1 && first.guard.is_none() => {
            Some(Function::Plain {
                pattern: pattern.span(),
                body: first.body.as_ref()?,
            })
        }
        MatchKind::ClauseSome if alts.len() == 2 => {
            let Some(Expr::App(some, value)) = &first.body else {
                return None;
            };
            if !ctor(some, Builtin::Some) {
                return None;
            }
            let guard = match &first.guard {
                None => None,
                Some(g) if g.binder.is_none() => Some(&g.cond),
                Some(_) => return None,
            };
            Some(Function::Some {
                pattern: pattern.span(),
                guard,
                value,
            })
        }
        _ => None,
    }
}

/// The comprehension `expr` is, if it is a `flatMap` nest with a rewrite
/// that is the same term. `is_library` says whether a list function is the
/// library's (the lint resolves names; the fix, which the lint's report
/// already vouches for, says yes), and `ctor` whether an expression names
/// the built-in constructor.
pub fn comprehension<'a>(
    expr: &'a Expr,
    is_library: &dyn Fn(ListFn, Head) -> bool,
    ctor: &dyn Fn(&Expr, Builtin) -> bool,
) -> Option<Comprehension<'a>> {
    let outer = call(expr, is_library)?;
    if outer.which != ListFn::FlatMap {
        return None;
    }
    let mut found = Comprehension {
        qualifiers: Vec::new(),
        result: expr,
        inner: Vec::new(),
    };
    let mut current = outer;
    loop {
        match (current.which, function(current.function, ctor)?) {
            (ListFn::FlatMap, Function::Plain { pattern, mut body }) => {
                found.qualifiers.push(Qualifier::Generator {
                    pattern,
                    source: current.receiver,
                    some: false,
                });
                // `if c then rest else []` is a guard between generators.
                while let Expr::If {
                    binder: None,
                    cond,
                    then,
                    otherwise,
                    ..
                } = body
                    && matches!(&**otherwise, Expr::List(items, _) if items.is_empty())
                {
                    found.qualifiers.push(Qualifier::Guard(cond));
                    body = then;
                }
                found.inner.push(body as *const Expr);
                current = call(body, is_library)?;
            }
            (ListFn::Map, Function::Plain { pattern, body }) => {
                found.qualifiers.push(Qualifier::Generator {
                    pattern,
                    source: current.receiver,
                    some: false,
                });
                found.result = body;
                return Some(found);
            }
            (
                ListFn::FilterMap,
                Function::Some {
                    pattern,
                    guard,
                    value,
                },
            ) => {
                found.qualifiers.push(Qualifier::Generator {
                    pattern,
                    source: current.receiver,
                    some: true,
                });
                found.qualifiers.extend(guard.map(Qualifier::Guard));
                found.result = value;
                return Some(found);
            }
            (ListFn::FilterMap, Function::Plain { pattern, mut body }) => {
                // `if c then Some e else None`, with more `if`s inside.
                let mut guards = Vec::new();
                while let Expr::If {
                    binder: None,
                    cond,
                    then,
                    otherwise,
                    ..
                } = body
                    && ctor(otherwise, Builtin::None)
                {
                    guards.push(Qualifier::Guard(cond));
                    body = then;
                }
                let Expr::App(some, value) = body else {
                    return None;
                };
                if guards.is_empty() || !ctor(some, Builtin::Some) {
                    return None;
                }
                found.qualifiers.push(Qualifier::Generator {
                    pattern,
                    source: current.receiver,
                    some: false,
                });
                found.qualifiers.extend(guards);
                found.result = value;
                return Some(found);
            }
            _ => return None,
        }
    }
}

/// Whether `expr` reads the same on one line: nothing in it takes its
/// meaning from the column it starts at.
pub fn layout_free(expr: &Expr) -> bool {
    let mut stack = vec![expr];
    let mut children = Vec::new();
    while let Some(e) = stack.pop() {
        if !matches!(
            e,
            Expr::Var(_)
                | Expr::Num(..)
                | Expr::Float(..)
                | Expr::Str(..)
                | Expr::Char(..)
                | Expr::App(..)
                | Expr::Field(..)
                | Expr::Lam(..)
                | Expr::Binary(..)
                | Expr::Pipe(..)
                | Expr::Tuple(..)
                | Expr::List(..)
                | Expr::Record { .. }
                | Expr::Unit(_)
                | Expr::Ann(..)
                | Expr::If { .. }
                | Expr::Neg(..)
                | Expr::NamedArg(..)
                | Expr::Spread(..)
                | Expr::Bracketed(..)
                | Expr::Interpolated(..)
        ) {
            return false;
        }
        children.clear();
        sub_expressions(e, &mut children);
        stack.extend(children.iter().copied());
    }
    true
}
