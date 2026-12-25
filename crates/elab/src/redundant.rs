//! `W-REDUNDANT`: an arm, or an alternative of an or-pattern, that is never
//! chosen because earlier arms match every value it matches. A compiled case
//! tree has a leaf for each place an arm is chosen, so an arm that's the
//! source of no leaf (and no absurd node) is redundant. The arms a case on
//! an indexed family drops because their constructor can't be there are
//! leaves of the tree, so they're left to `W-UNREACHABLE` (`families.rs`).

use stitchwort_syntax::ast::{self, Pattern};
use stitchwort_syntax::{Diagnostic, Span};

use crate::{Elaborator, Row, Tree};

pub(crate) const CODE: &str = "W-REDUNDANT";

impl Elaborator {
    /// Warns about each of `rows` (the arms as written, before or-patterns
    /// are expanded), and each alternative of their or-patterns, that no
    /// node of `tree` comes from. Arms that share a span were made by the
    /// compiler, which can't point at them, and are left alone. With
    /// `let_else`, the rows are a `let p := e else x`'s, whose second is
    /// the `else`.
    pub(crate) fn warn_redundant(&self, rows: &[Row], tree: &Tree, let_else: bool) {
        let mut chosen = Vec::new();
        arm_spans(tree, &mut chosen);
        let reached = |outer: Span| chosen.iter().any(|&span| within(span, outer));
        let mut found = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            let shared =
                (rows.iter().enumerate()).any(|(k, other)| k != i && other.span == row.span);
            if shared || row.span == Span::NOWHERE {
                continue;
            }
            if !reached(row.span) {
                if let_else && i == 1 {
                    found.push(else_never_reached(rows, row));
                    continue;
                }
                if let Some(warning) = never_reached_rest(row) {
                    found.push(warning);
                    continue;
                }
                self.note_lint_redundant_arm(row.span);
                let mut warning = Diagnostic::warning(
                    CODE,
                    "this arm can never be chosen: earlier arms match everything it matches",
                )
                .with_label(patterns_span(row), "never chosen");
                let pats: Vec<&Pattern> = row.pats.iter().map(|p| &**p).collect();
                let covering = rows[..i].iter().find(|earlier| {
                    earlier.guard.is_none()
                        && (earlier.pats.iter().zip(&pats)).all(|(general, p)| subsumes(general, p))
                });
                warning = match covering {
                    Some(earlier) => warning.with_label(
                        patterns_span(earlier),
                        "this arm matches everything it does",
                    ),
                    None => warning.with_note("the earlier arms together cover it"),
                };
                found.push(warning);
                continue;
            }
            for (j, pattern) in row.pats.iter().enumerate() {
                let top_level = |alternative: &Pattern| {
                    rows[..i].iter().find(|earlier| {
                        earlier.guard.is_none()
                            && (earlier.pats.iter().enumerate()).all(|(c, general)| {
                                let p = if c == j { alternative } else { &*row.pats[c] };
                                subsumes(general, p)
                            })
                    })
                };
                redundant_alternatives(pattern, &reached, Some(&top_level), &mut found);
            }
        }
        let mut warnings = self.attempt.lambda_warnings.borrow_mut();
        for warning in found {
            let span = warning.primary_span();
            let known =
                (warnings.iter()).any(|w| w.code == warning.code && w.primary_span() == span);
            if !known {
                warnings.push(warning);
            }
        }
    }
}

/// `W-MATCH-TOTAL`: the last arm of a `match some` or `matches`, which the
/// parser added, for the values no written arm matches, when there are
/// none. It has an empty span and a pattern `_` at the keyword.
fn never_reached_rest(row: &Row) -> Option<Diagnostic> {
    let (Some(Pattern::Wildcard(keyword)), Some(rhs)) = (row.pats.last().map(|p| &**p), row.rhs)
    else {
        return None;
    };
    if row.span.start != row.span.end || *keyword == Span::NOWHERE {
        return None;
    }
    // A comprehension's `some p in xs` adds `_ => None` (or `_ => []`) with
    // its body at the end of the `some`; `match some` at its start.
    let comprehension = |at: Span| keyword.start < keyword.end && at.start == keyword.end;
    let (gives, instead) = match rhs {
        ast::Expr::Var(rest) if comprehension(rest.span) => ("", ""),
        ast::Expr::List(items, at) if items.is_empty() && comprehension(*at) => ("", ""),
        ast::Expr::Var(rest) => match &*rest.text {
            "Std.Option.None" => ("`None`", "`match` and `map`"),
            "Std.Bool.False" => ("`False`", "`match`"),
            _ => return None,
        },
        _ => return None,
    };
    if gives.is_empty() {
        return Some(
            Diagnostic::warning(
                "W-MATCH-TOTAL",
                "every element matches this pattern, so `some` never leaves one out",
            )
            .with_label(*keyword, "the pattern matches every element")
            .with_note("leave out `some`"),
        );
    }
    Some(
        Diagnostic::warning(
            "W-MATCH-TOTAL",
            format!("every value matches an arm, so this never gives {gives}"),
        )
        .with_label(*keyword, "the arms cover every case")
        .with_note(format!("write {instead} instead")),
    )
}

/// The span from an arm's first pattern to its last, or the arm's own.
/// `W-REDUNDANT` for the `else` of a `let p := e else x` whose pattern
/// matches every value.
fn else_never_reached(rows: &[Row], row: &Row) -> Diagnostic {
    let mut warning = Diagnostic::warning(
        CODE,
        "this `else` can never happen: the pattern matches every value",
    )
    .with_label(row.span, "never happens");
    if let Some(first) = rows.first() {
        warning = warning.with_label(patterns_span(first), "matches every value");
    }
    warning.with_note("remove the `else` and its value: a `let` binds a pattern that can't fail")
}

fn patterns_span(row: &Row) -> Span {
    match (row.pats.first(), row.pats.last()) {
        (Some(first), Some(last)) if first.span().file == last.span().file => {
            first.span().to(last.span())
        }
        _ => row.span,
    }
}

/// Whether `inner` lies within `outer`.
fn within(inner: Span, outer: Span) -> bool {
    inner.file == outer.file && outer.start <= inner.start && inner.end <= outer.end
}

/// The spans of the arms (or alternatives) a compiled match's leaves and
/// absurd nodes come from.
fn arm_spans(tree: &Tree, out: &mut Vec<Span>) {
    match tree {
        Tree::Leaf {
            span, alternatives, ..
        } => {
            out.push(*span);
            out.extend(alternatives.iter().map(|p| p.span()));
        }
        Tree::Absurd { span, .. } => out.push(*span),
        Tree::Missing { .. } => {}
        Tree::Guard {
            leaf, otherwise, ..
        } => {
            arm_spans(leaf, out);
            arm_spans(otherwise, out);
        }
        Tree::Case { branches, .. } => branches.iter().for_each(|(_, t)| arm_spans(t, out)),
        Tree::NumCase { arms, default, .. } => {
            arms.iter().for_each(|(_, t)| arm_spans(t, out));
            arm_spans(default, out);
        }
        Tree::FinNumbers { numbers, .. } => numbers.subtrees().for_each(|t| arm_spans(t, out)),
    }
}

/// An earlier arm that matches everything the arm does with an alternative
/// in place of its or-pattern (for an or-pattern that is a whole column).
type Covering<'f, 'r> = Option<&'f dyn Fn(&Pattern) -> Option<&'r Row<'r>>>;

/// Warns about each alternative of the or-patterns in `pattern` that no
/// node of the tree comes from, and looks inside those that some do.
fn redundant_alternatives<'r>(
    pattern: &Pattern,
    reached: &dyn Fn(Span) -> bool,
    covering: Covering<'_, 'r>,
    out: &mut Vec<Diagnostic>,
) {
    let inside =
        |p: &Pattern, out: &mut Vec<Diagnostic>| redundant_alternatives(p, reached, None, out);
    match pattern {
        Pattern::Or(alternatives, _) => {
            for (a, alternative) in alternatives.iter().enumerate() {
                if reached(alternative.span()) {
                    inside(alternative, out);
                    continue;
                }
                let mut warning = Diagnostic::warning(
                    CODE,
                    "this alternative can never be chosen: earlier arms or alternatives match \
                     everything it matches",
                )
                .with_label(alternative.span(), "never chosen");
                let sibling = alternatives[..a]
                    .iter()
                    .find(|earlier| subsumes(earlier, alternative));
                if let Some(earlier) = sibling {
                    warning = warning.with_label(
                        earlier.span(),
                        "this alternative matches everything it does",
                    );
                } else if let Some(row) = covering.and_then(|find| find(alternative)) {
                    warning = warning
                        .with_label(patterns_span(row), "this arm matches everything it does");
                } else {
                    warning =
                        warning.with_note("the earlier arms and alternatives together cover it");
                }
                out.push(warning);
            }
        }
        Pattern::Ctor(_, args, _) => args.iter().for_each(|p| inside(p, out)),
        Pattern::Tuple(a, b, _) | Pattern::Cons(a, b, _) => {
            inside(a, out);
            inside(b, out);
        }
        Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
            fields.iter().for_each(|(_, p)| inside(p, out))
        }
        Pattern::Named(_, p, _) => inside(p, out),
        Pattern::Prefix { rest, .. } => inside(rest, out),
        Pattern::Var(_)
        | Pattern::TextRest(_)
        | Pattern::Wildcard(_)
        | Pattern::Absurd(_)
        | Pattern::Num(..)
        | Pattern::NegNum(..)
        | Pattern::Char(..)
        | Pattern::Text(..)
        | Pattern::Nil(_) => {}
    }
}

/// Whether `general` matches every value `specific` does, as far as can be
/// told from the patterns as written: `false` when unsure.
pub(crate) fn subsumes(general: &Pattern, specific: &Pattern) -> bool {
    use Pattern::*;
    match (general, specific) {
        (Var(_) | Wildcard(_), _) => true,
        (_, Or(alternatives, _)) => alternatives.iter().all(|p| subsumes(general, p)),
        (Or(alternatives, _), _) => alternatives.iter().any(|p| subsumes(p, specific)),
        (Num(m, _), Num(n, _)) | (NegNum(m, _), NegNum(n, _)) => m == n,
        (Char(a, _), Char(b, _)) => a == b,
        (Text(a, _), Text(b, _)) => a == b,
        (Prefix { .. }, Text(b, _)) => {
            let (start, rest) = general.prefix_start().expect("a prefix");
            b.strip_prefix(start.as_str())
                .is_some_and(|tail| match rest {
                    Text(t, _) => t == tail,
                    other => matches!(other, Var(_) | Wildcard(_)),
                })
        }
        (Prefix { .. }, Prefix { .. }) => {
            let (a, rest) = general.prefix_start().expect("a prefix");
            let (b, _) = specific.prefix_start().expect("a prefix");
            b.starts_with(a.as_str()) && matches!(rest, Var(_) | Wildcard(_))
        }
        (Nil(_), Nil(_)) => true,
        (Ctor(c, xs, _), Ctor(d, ys, _)) => {
            c.text == d.text
                && xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(x, y)| subsumes(x, y))
        }
        (Tuple(a, b, _), Tuple(c, d, _)) | (Cons(a, b, _), Cons(c, d, _)) => {
            subsumes(a, c) && subsumes(b, d)
        }
        _ => false,
    }
}
