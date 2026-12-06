//! List comprehensions, `[for p in xs, let q := e, if c => result]`
//! (docs/proposals/comprehensions.md §4.1): the calls of the library's
//! `List.flatMap`, `List.map` and `List.filterMap` a person would write, by
//! their full names, so a program's own functions of those names aren't
//! picked up. Each is a dot call on the source of a method only a
//! generator can name ([`FOR_MAP`] and the others), which the elaborator
//! takes to the `List` function, reading a `NonEmptyList` source through
//! its `toList` first. The last generator is a `map`, or a `filterMap` when guards
//! follow it or its pattern is marked `some`; each earlier one is a
//! `flatMap`, and so is the last when the result is a spread, `=> ..e`
//! (§4.7), which drops a combination as an earlier generator does, with
//! `[]`. The kernel sees only the calls.
//!
//! The pieces the lowering makes up (the calls, lambdas, `if`s and the
//! `match` of a pattern) span the whole comprehension, which is a node of
//! the lossless tree; the alternative `some` adds is empty, at the end of
//! the `some`, which tells `W-MATCH-TOTAL` it is a comprehension's
//! ([`rest_at`]).

use crate::Span;
use crate::ast::{
    Alt, Expr, FOR_FILTER_MAP, FOR_FLAT_MAP, FOR_MAP, Guard, MatchKind, Name, NodeId, Pattern,
    Scrutinee,
};
use crate::lexer::Tok;
use crate::tree::{Element, Node, NodeKind};

use super::access::required;
use super::binding::{Stmt, bind_let, clause_some, library_var};
use super::repeats::{RepeatPlace, equate_repeats, no_repeat};
use super::{Lower, Lowering, Unsupported};

/// One qualifier of a comprehension.
enum Qualifier {
    /// `p in xs`, or `some p in xs` with the span of its `some`.
    Generator {
        pattern: Pattern,
        source: Expr,
        some: Option<Span>,
    },
    Guard(Guard),
    Let(Box<Stmt>),
}

/// Where the alternative a generator's `some` adds has its body: the end of
/// the `some`. A `match some`'s has it at the start of its keywords, so
/// `W-MATCH-TOTAL` can tell the two apart and word itself for each.
pub fn rest_at(some: Span) -> Span {
    Span::point(some.file, some.end)
}

impl<'f> Lower<'f> {
    /// `[for … => result]`, or the item `for … => result` among others: the
    /// calls its qualifiers stand for.
    #[inline(never)]
    pub(super) fn comprehension(&self, node: Node<'f>) -> Lowering<Expr> {
        let kind = NodeKind::Comprehension;
        let whole = required(node.span(), kind, "tokens")?;
        let mut qualifiers = Vec::new();
        for child in node.child_nodes() {
            qualifiers.push(match child.kind() {
                NodeKind::Generator => self.generator(child)?,
                NodeKind::Guard => Qualifier::Guard(self.guard(child)?),
                NodeKind::Let => Qualifier::Let(Box::new(self.let_line(child)?)),
                _ => break,
            });
        }
        let result = required(node.after(&Tok::FatArrow), kind, "its result")?;
        let (result, spread) = match result {
            Element::Node(spread) if spread.kind() == NodeKind::Spread => {
                let list = required(spread.after(&Tok::DotDot), kind, "its list")?;
                (self.expr(list)?, true)
            }
            result => (self.expr(result)?, false),
        };
        if !matches!(qualifiers.first(), Some(Qualifier::Generator { .. })) {
            return Err(Unsupported::Missing(kind, "a generator"));
        }
        self.nest(node, qualifiers, result, spread, whole)
    }

    /// `p in xs` or `some p in xs`.
    fn generator(&self, node: Node<'f>) -> Lowering<Qualifier> {
        let kind = NodeKind::Generator;
        let mut parts = node.children().peekable();
        let first = required(parts.peek().copied(), kind, "a pattern")?;
        let some = match first {
            Element::Leaf(leaf)
                if matches!(leaf.tok(), Tok::Lower(w) if w == "some")
                    && node.children().nth(1).is_some_and(
                        |next| !matches!(next, Element::Leaf(l) if *l.tok() == Tok::KwIn),
                    ) =>
            {
                parts.next();
                Some(leaf.span())
            }
            _ => None,
        };
        let pattern = required(parts.next(), kind, "a pattern")?;
        let pattern = self.pattern(pattern)?;
        // With `some` the pattern is an arm's, where a repeat compares.
        if some.is_none() {
            no_repeat(std::slice::from_ref(&pattern), RepeatPlace::For)?;
        }
        let source = required(node.after(&Tok::KwIn), kind, "its list")?;
        Ok(Qualifier::Generator {
            pattern,
            source: self.expr(source)?,
            some,
        })
    }
}

impl<'f> Lower<'f> {
    /// The calls for `qualifiers` (the first a generator) around `result`, a
    /// list joined in for each combination when `spread` (`=> ..result`).
    /// A comprehension's generators are read in a loop, so their number is not
    /// bounded by the parser's nesting limit; each is one level of the result,
    /// so the stack bounds it here too.
    fn nest(
        &self,
        node: Node<'f>,
        mut qualifiers: Vec<Qualifier>,
        result: Expr,
        spread: bool,
        whole: Span,
    ) -> Lowering<Expr> {
        if self.stack.exceeded() {
            return Err(self.too_deep(node));
        }
        let next = qualifiers[1..]
            .iter()
            .position(|q| matches!(q, Qualifier::Generator { .. }))
            .map_or(qualifiers.len(), |i| i + 1);
        let inner = qualifiers.split_off(next);
        let mut own = qualifiers.into_iter();
        let Some(Qualifier::Generator {
            pattern,
            source,
            some,
        }) = own.next()
        else {
            unreachable!("a comprehension's qualifiers start with a generator")
        };
        let mut mids: Vec<Qualifier> = own.collect();
        let guarded = mids.iter().any(|q| matches!(q, Qualifier::Guard(_)));
        // The last generator of a spread joins its results in, as an earlier
        // one does, so it is lowered as one.
        let last = inner.is_empty() && !spread;
        // What a combination a guard or `some` drops gives instead.
        let at = rest_at(some.unwrap_or(whole));
        let failure = if last {
            library_var("Std.Option.None", at)
        } else {
            Expr::List(Vec::new(), at)
        };
        let (method, success) = match (last, some.is_some() || guarded) {
            (true, false) => (FOR_MAP, result),
            (true, true) => (FOR_FILTER_MAP, clause_some(result, whole)),
            (false, _) if inner.is_empty() => (FOR_FLAT_MAP, result),
            (false, _) => (FOR_FLAT_MAP, self.nest(node, inner, result, spread, whole)?),
        };
        let function_arg = match some {
            None => bound(pattern, within(mids, success, &failure, whole), whole),
            Some(keyword) => {
                // `match some | p if c => …`: a guard straight after the
                // generator is the alternative's, as a hand-written one is.
                let guard = match mids.first() {
                    Some(Qualifier::Guard(_)) => match mids.remove(0) {
                        Qualifier::Guard(guard) => Some(guard),
                        _ => unreachable!("matched as a guard"),
                    },
                    _ => None,
                };
                let mut patterns = [pattern];
                let guard = equate_repeats(&mut patterns, guard, false)?;
                let [pattern] = patterns;
                let body = within(mids, success, &failure, whole);
                let kind = if last {
                    MatchKind::ClauseSome
                } else {
                    MatchKind::Clause
                };
                let arg = Name {
                    text: "%arg0".to_string(),
                    span: keyword,
                };
                let alts = vec![
                    Alt {
                        span: whole,
                        patterns: vec![pattern],
                        guard,
                        body: Some(body),
                    },
                    Alt {
                        span: Span::point(whole.file, whole.end),
                        patterns: vec![Pattern::Wildcard(keyword)],
                        guard: None,
                        body: Some(failure),
                    },
                ];
                let matched = Expr::Match {
                    scrutinees: vec![Scrutinee {
                        name: None,
                        expr: Expr::Var(arg.clone()),
                    }],
                    alts,
                    span: whole,
                    kind,
                };
                Expr::Lam(vec![arg], Box::new(matched), whole)
            }
        };
        let method = Name {
            text: method.to_string(),
            span: whole,
        };
        Ok(Expr::App(
            Box::new(Expr::Field(Box::new(source), method, NodeId::fresh())),
            Box::new(function_arg),
        ))
    }
}

/// `success` under `mids`, the `let`s and guards between a generator and the
/// next: each `let` binds for what follows, and each guard is an `if` whose
/// `else` is `failure`.
fn within(mids: Vec<Qualifier>, success: Expr, failure: &Expr, whole: Span) -> Expr {
    mids.into_iter()
        .rev()
        .fold(success, |rest, qualifier| match qualifier {
            Qualifier::Let(stmt) => bind_let(*stmt, rest),
            Qualifier::Guard(guard) => Expr::If {
                binder: guard.binder,
                cond: Box::new(guard.cond),
                then: Box::new(rest),
                otherwise: Box::new(failure.clone()),
                span: whole,
            },
            Qualifier::Generator { .. } => unreachable!("generators are split off"),
        })
}

/// The function of the elements `pattern` binds, giving `body`: `x => body`
/// for a name, as written by hand, and otherwise a one-alternative `match`
/// on its parameter, as a lambda with a pattern is.
fn bound(pattern: Pattern, body: Expr, whole: Span) -> Expr {
    match pattern {
        Pattern::Var(ref name) => Expr::Lam(vec![name.clone()], Box::new(body), whole),
        Pattern::Wildcard(span) => {
            let name = Name {
                text: "_".to_string(),
                span,
            };
            Expr::Lam(vec![name], Box::new(body), whole)
        }
        pattern => {
            let arg = Name {
                text: "%arg0".to_string(),
                span: pattern.span(),
            };
            let matched = Expr::Match {
                scrutinees: vec![Scrutinee {
                    name: None,
                    expr: Expr::Var(arg.clone()),
                }],
                alts: vec![Alt {
                    span: whole,
                    patterns: vec![pattern],
                    guard: None,
                    body: Some(body),
                }],
                span: whole,
                kind: MatchKind::Generator,
            };
            Expr::Lam(vec![arg], Box::new(matched), whole)
        }
    }
}
