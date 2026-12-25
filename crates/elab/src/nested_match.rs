//! The arm of an inner `match` that was meant for the `match` around it, for
//! a label and a note on the outer one's missing cases (SW-8026):
//!
//! ```text
//! match colour with
//! | Red => match found with | None => 0 | Some n => n
//! | Green => 1
//! ```
//!
//! An arm belongs to the nearest `match` before it that isn't in brackets,
//! so `Green` is an arm of `match found`, and `match colour` has only `Red`.
//! The outer `match` is checked first, so its missing cases are the error,
//! before the inner one's types are known: what an arm can be of is told
//! from the patterns of the arms beside it.

use stitchwort_core::DataId;
use stitchwort_core::collections::HashSet;
use stitchwort_core::registry::Builtin;
use stitchwort_syntax::ast::{Alt, Expr, MatchKind, Pattern};
use stitchwort_syntax::{Diagnostic, NESTED_MATCH_NOTE, NestedArm, Span};

use crate::redundant::subsumes;
use crate::{Elaborator, Row};

/// What a pattern says of the type of what it matches.
#[derive(Clone, Copy, PartialEq)]
enum Head {
    /// Nothing: a variable, `_`, or a constructor that isn't known.
    Any,
    Data(DataId),
    Number,
    Char,
    Text,
    Tuple,
    Record,
}

/// Which `match` an arm of an inner one was meant for.
enum Whose {
    /// The one it belongs to, or that can't be told.
    Inner,
    /// The outer one: it fits only that one, or fits both and only that one
    /// lacks it.
    Outer,
    /// It fits both, and both lack it.
    Either,
}

/// An arm's patterns, and whether it has a condition.
type Arm<'a> = (Vec<&'a Pattern>, bool);

impl Elaborator {
    /// `d`, an error for the `match` at `span` whose arms are `rows` (the
    /// first `skip` patterns of each not the arm's own): if it is for missing
    /// cases, with a label and a note on the first arm of a `match` at the end
    /// of the last of them that is the outer one's by its patterns, and with
    /// [`stitchwort_syntax::Detail::nested_arm`].
    #[cold]
    pub(crate) fn with_nested_arm(
        &self,
        d: Diagnostic,
        rows: &[Row],
        skip: usize,
        span: Span,
    ) -> Diagnostic {
        let missing = d.missing_words().is_some() || d.missing_data().is_some();
        if !missing || d.primary_span() != Some(span) {
            return d;
        }
        let Some((nested, patterns)) = self.nested_arm(rows, skip) else {
            return d;
        };
        let mut d = match patterns {
            Some(patterns) => d
                .with_label(patterns, "this arm belongs to the inner `match`")
                .with_note(NESTED_MATCH_NOTE),
            None => d,
        };
        d.detail_mut().nested_arm = Some(nested);
        d
    }

    /// The arms that a `match` at the end of the last of `rows` took, and the
    /// patterns of the one to label.
    fn nested_arm(&self, rows: &[Row], skip: usize) -> Option<(NestedArm, Option<Span>)> {
        let outer: Vec<Arm> = (rows.iter())
            .map(|row| {
                let own = row.pats.iter().skip(skip).map(|p| &**p).collect();
                (own, row.guard.is_some())
            })
            .collect();
        let last = rows.last()?;
        let at_end = matches_at_end(last.rhs?);
        let (whole, _) = *at_end.first()?;
        let mut nested = NestedArm {
            inner: whole,
            around: last.span,
            taken: None,
            rest_fits: false,
            either: Vec::new(),
        };
        for (_, alts) in at_end.iter().rev() {
            let inner: Vec<Arm> = (alts.iter())
                .map(|alt| (alt.patterns.iter().collect(), alt.guard.is_some()))
                .collect();
            for i in 1..inner.len() {
                let arm = &inner[i].0;
                let patterns = arm.first()?.span().to(arm.last()?.span());
                match self.whose(&outer, &inner[..i], arm) {
                    Whose::Inner => {}
                    Whose::Either => nested.either.push((alts[i].span, patterns)),
                    Whose::Outer => {
                        nested.taken = Some(alts[i].span);
                        nested.rest_fits = (inner[i + 1..].iter())
                            .all(|(arm, _)| self.fits(&self.heads(&outer), arm));
                        return Some((nested, Some(patterns)));
                    }
                }
            }
        }
        (!nested.either.is_empty()).then_some((nested, None))
    }

    /// Whose an arm with patterns `arm` is, after the arms `inner` of its
    /// `match`, which is in the last of the arms `outer`.
    fn whose(&self, outer: &[Arm], inner: &[Arm], arm: &[&Pattern]) -> Whose {
        let of_outer = self.heads(outer);
        if !self.fits(&of_outer, arm) {
            return Whose::Inner;
        }
        if self.fits(&self.heads(inner), arm) {
            return match (self.covered(outer, arm), self.covered(inner, arm)) {
                (true, _) => Whose::Inner,
                (false, true) => Whose::Outer,
                (false, false) => Whose::Either,
            };
        }
        // That it can be the outer one's is seen, not only not ruled out.
        let seen = (of_outer.iter().zip(arm))
            .any(|(of, pattern)| *of != Head::Any && self.head(pattern) != Head::Any);
        if seen { Whose::Outer } else { Whose::Inner }
    }

    /// Whether `arm` can be one of a `match` whose arms have the heads `of`.
    fn fits(&self, of: &[Head], arm: &[&Pattern]) -> bool {
        of.len() == arm.len()
            && (of.iter().zip(arm)).all(|(of, pattern)| !self.differ(*of, self.head(pattern)))
    }

    /// What the arms say of each thing they match.
    fn heads(&self, arms: &[Arm]) -> Vec<Head> {
        let columns = arms.first().map_or(0, |(patterns, _)| patterns.len());
        (0..columns)
            .map(|j| {
                (arms.iter().filter_map(|(patterns, _)| patterns.get(j)))
                    .map(|p| self.head(p))
                    .find(|head| *head != Head::Any)
                    .unwrap_or(Head::Any)
            })
            .collect()
    }

    fn head(&self, mut pattern: &Pattern) -> Head {
        loop {
            pattern = match pattern {
                Pattern::Named(_, inner, _) => inner,
                Pattern::Or(alternatives, _) if !alternatives.is_empty() => &alternatives[0],
                _ => break,
            };
        }
        match pattern {
            Pattern::Var(_)
            | Pattern::Wildcard(_)
            | Pattern::Absurd(_)
            | Pattern::TextRest(_)
            | Pattern::Named(..)
            | Pattern::Or(..) => Head::Any,
            Pattern::Num(..) | Pattern::NegNum(..) => Head::Number,
            Pattern::Char(..) => Head::Char,
            Pattern::Text(..) | Pattern::Prefix { .. } => Head::Text,
            Pattern::Ctor(name, ..) | Pattern::CtorFields { ctor: name, .. } => {
                (self.ctor_data_named(&name.text)).map_or(Head::Any, Head::Data)
            }
            Pattern::Tuple(..) => Head::Tuple,
            Pattern::Nil(_) | Pattern::Cons(..) => {
                let list = self.kernel.env.registry().loaded_data(Builtin::List);
                list.map_or(Head::Any, Head::Data)
            }
            Pattern::Record { .. } => Head::Record,
        }
    }

    /// Whether patterns with these heads can't match values of one type:
    /// `false` when unsure.
    fn differ(&self, a: Head, b: Head) -> bool {
        match (a, b) {
            (Head::Any, _) | (_, Head::Any) => false,
            (Head::Data(d), Head::Data(e)) => d != e,
            (Head::Data(d), literal) | (literal, Head::Data(d)) => {
                let registry = self.kernel.env.registry();
                let written = match literal {
                    Head::Number => &[Builtin::Nat, Builtin::Int, Builtin::Fin][..],
                    Head::Text => &[Builtin::List][..],
                    _ => &[],
                };
                // The other types with literals, pairs and records have one
                // constructor.
                self.kernel.data(d).ctors().len() != 1
                    && !written.iter().any(|b| registry.is_data(*b, d))
            }
            (a, b) => a != b,
        }
    }

    /// Whether the arms `earlier` match everything `arm` does: `false` when
    /// unsure.
    fn covered(&self, earlier: &[Arm], arm: &[&Pattern]) -> bool {
        let unguarded = || {
            (earlier.iter())
                .filter(|(_, guarded)| !guarded)
                .map(|(p, _)| p)
        };
        if unguarded().any(|general| {
            general.len() == arm.len() && general.iter().zip(arm).all(|(g, p)| subsumes(g, p))
        }) {
            return true;
        }
        // Together they have every constructor, whatever its fields.
        let mut seen = HashSet::default();
        let mut data = None;
        for patterns in unguarded() {
            let [pattern] = patterns[..] else {
                return false;
            };
            let alternatives = match pattern {
                Pattern::Or(alternatives, _) => &alternatives[..],
                one => std::slice::from_ref(one),
            };
            for pattern in alternatives {
                let open = |p: &Pattern| matches!(p, Pattern::Var(_) | Pattern::Wildcard(_));
                let name = match pattern {
                    Pattern::Ctor(name, fields, _) if fields.iter().all(open) => {
                        name.text.rsplit('.').next().unwrap_or(&name.text)
                    }
                    Pattern::Nil(_) => "[]",
                    Pattern::Cons(first, rest, _) if open(first) && open(rest) => "[_, .._]",
                    _ => continue,
                };
                if let Head::Data(d) = self.head(pattern) {
                    data = Some(d);
                    seen.insert(name);
                }
            }
        }
        data.is_some_and(|d| seen.len() == self.kernel.data(d).ctors().len())
    }
}

/// Each `match` that `expr` ends with, not in brackets, outermost first,
/// with its arms: a `|` after `expr` would be read as the last one's.
pub fn matches_at_end(expr: &Expr) -> Vec<(Span, &[Alt])> {
    let end = expr.span().end;
    let mut found = Vec::new();
    let mut next = Some(expr);
    while let Some(expr) = next {
        if let Expr::Match {
            alts,
            kind: MatchKind::Match | MatchKind::Clause,
            ..
        } = expr
        {
            found.push((expr.span(), &alts[..]));
        }
        // Brackets end after what is in them.
        let mut inside = Vec::new();
        crate::proof_chain::sub_expressions(expr, &mut inside);
        next = inside.into_iter().rev().find(|e| e.span().end == end);
    }
    found
}
