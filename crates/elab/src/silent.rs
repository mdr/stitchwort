//! The conditions in scope that a proof written under them can't use, for a
//! note on the errors of `arithmetic` and `byFacts` that says what to write
//! instead, as `E-AUTO-STUCK` does for `auto` (`auto::how_to_write`):
//!
//! - the left side of `&&` or `||` read as a `Bool` (`n == 5 && …`,
//!   `!(7 <= n) && …`, `n ∈ xs && …`), which tells the right side nothing;
//! - the test of an `if` read as a `Bool`, for a proof its branches are
//!   checked without it;
//! - the left side of an `∧` or `∨` of propositions, a named condition's
//!   (`if h: n <= 5 && …`) or a statement's, each side of which stands on
//!   its own.
//!
//! What to say is decided by the condition as written and the goal's
//! variables, never by the error.

use std::rc::Rc;
use stitchwort_core::collections::HashSet;

use stitchwort_core::registry::Builtin;
use stitchwort_core::{Term, Value, pretty};
use stitchwort_syntax::Diagnostic;
use stitchwort_syntax::ast::{BinOp, Expr};

use crate::Ctx;
use crate::auto::{NEGATED_INSTEAD, side_instead, sides_instead};
use crate::check::Result;
use crate::logic::Logic;

/// Where a condition is that says nothing to a proof under it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Place {
    /// The left side of an `&&` or `||` on `Bool`s; the proof is in the
    /// right side.
    Left,
    /// The test of an `if`; the proof is in a branch.
    Test,
    /// The left side of an `∧` (`and`) or `∨` of propositions; the proof is
    /// in the right side.
    Side { and: bool },
}

/// How a `Bool` on the left of `&&` or `||` can be written as a proposition.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Rewording {
    /// `!(a < b)`: the opposite comparison.
    Opposite,
    /// `a == b`: `a = b`.
    Equation,
    /// No other way in general.
    None,
}

/// One such condition, and those around it.
pub(crate) struct Silent {
    place: Place,
    /// Whether it is in the condition of an `if h: …`.
    named: bool,
    /// The condition, in the context of the first `vars` variables.
    condition: Term,
    vars: usize,
    /// The condition as written, where that is short.
    written: Option<String>,
    rewording: Rewording,
    /// [`known_without_name`] of it.
    known_without_name: bool,
    around: Option<Rc<Silent>>,
}

/// All that a note on a [`Silent`] says or is chosen by.
pub(crate) struct Said {
    place: Place,
    named: bool,
    vars: usize,
    written: Option<String>,
    rewording: Rewording,
    known_without_name: bool,
    /// The variables that the condition mentions.
    mentions: Vec<usize>,
    /// The condition, where it is shown.
    shown: Option<Term>,
}

impl Said {
    /// [`Said::shown`].
    pub(crate) fn shown_mut(&mut self) -> Option<&mut Term> {
        self.shown.as_mut()
    }
}

impl Silent {
    /// What notes on it and those around it say, with what `lasting` makes of a
    /// term in the context of so many variables; `None` if that is nothing.
    pub(crate) fn said(&self, lasting: &dyn Fn(&Term, usize) -> Option<Term>) -> Option<Vec<Said>> {
        let mut all = Vec::new();
        let mut next = Some(self);
        while let Some(silent) = next {
            let Silent {
                place,
                named,
                condition,
                vars,
                written,
                rewording,
                known_without_name,
                around,
            } = silent;
            all.push(Said {
                place: *place,
                named: *named,
                vars: *vars,
                written: written.clone(),
                rewording: *rewording,
                known_without_name: *known_without_name,
                mentions: mentioned(condition, *vars),
                shown: match written {
                    Some(_) => None,
                    None => Some(lasting(condition, *vars)?),
                },
            });
            next = around.as_deref();
        }
        Some(all)
    }
}

/// The variables that `term` mentions, in the context of the first `vars`.
fn mentioned(term: &Term, vars: usize) -> Vec<usize> {
    let mut levels: Vec<usize> = crate::matching::free_levels(term, vars)
        .into_iter()
        .collect();
    levels.sort_unstable();
    levels.dedup();
    levels
}

/// What the values that `let`s gave mention, which [`mentions`] looks through.
pub(crate) fn mentioned_by_lets(cx: &Ctx) -> Vec<Vec<usize>> {
    let of = |(level, given): (usize, &Option<Rc<crate::check::LetDef>>)| match given {
        Some(given) => mentioned(&given.value, level),
        None => Vec::new(),
    };
    cx.lets.iter().enumerate().map(of).collect()
}

impl Said {
    pub(crate) fn same(&self, other: &Said) -> bool {
        let Said {
            place,
            named,
            vars,
            written,
            rewording,
            known_without_name,
            mentions,
            shown,
        } = self;
        (place, named, vars, written) == (&other.place, &other.named, &other.vars, &other.written)
            && (rewording, known_without_name, mentions)
                == (&other.rewording, &other.known_without_name, &other.mentions)
            && match (shown, &other.shown) {
                (None, None) => true,
                (Some(a), Some(b)) => stitchwort_core::value::same_term(a, b),
                _ => false,
            }
    }
}

/// `f`, checking what is under `condition` (elaborated from `expr` in `cx`).
pub(crate) fn under<T>(
    cx: &mut Ctx,
    place: Place,
    expr: &Expr,
    condition: &Term,
    f: impl FnOnce(&mut Ctx) -> T,
) -> T {
    let around = enter(cx, place, expr, condition);
    let result = f(cx);
    cx.silent = around;
    result
}

/// [`under`]'s start: notes the condition, and gives what `cx.silent` was, to
/// put back. For a caller that a deep `∨` stands on, which shouldn't hold
/// what this takes.
#[inline(never)]
pub(crate) fn enter(
    cx: &mut Ctx,
    place: Place,
    expr: &Expr,
    condition: &Term,
) -> Option<Rc<Silent>> {
    let around = cx.silent.clone();
    let silent = Rc::new(Silent {
        place,
        named: cx.named_condition,
        condition: condition.clone(),
        vars: cx.level(),
        written: written(cx, expr),
        rewording: rewording(cx, expr),
        known_without_name: known_without_name(cx, expr, condition),
        around,
    });
    cx.silent.replace(silent)
}

/// Whether the right side of `&&` or `||` would know `expr`, the left side
/// of a named condition read as the proposition `prop`, if the condition had
/// no name. It would where `expr` is read as a proposition there too, and
/// not where it is a `Bool`, which tells it nothing: a test of type `Bool`,
/// whose `prop` is `test = True`, and what is a proposition only where one
/// is wanted, a connective or a membership.
pub(crate) fn known_without_name(cx: &Ctx, expr: &Expr, prop: &Term) -> bool {
    let expr = unbracketed(expr);
    match expr {
        Expr::Binary(BinOp::In, ..) => false,
        _ if crate::logic::classify(cx, expr).is_some() => false,
        _ => {
            let is_true = |side: &Term| {
                matches!(side, Term::Ctor(d, c, _)
                    if cx.g().env.registry().ctor(Builtin::True) == Some((*d, *c)))
            };
            !matches!(prop, Term::Eq(_, _, right) if is_true(right))
        }
    }
}

fn rewording(cx: &Ctx, expr: &Expr) -> Rewording {
    let negated = |inner: &Expr| {
        matches!(
            unbracketed(inner),
            Expr::Binary(
                BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::EqEq | BinOp::Ne(_),
                ..
            )
        )
    };
    let expr = unbracketed(expr);
    match crate::logic::classify(cx, expr) {
        // Each side of a named condition stands on its own, however written.
        _ if cx.named_condition => Rewording::None,
        Some(Logic::Not(inner, _)) if negated(inner) => Rewording::Opposite,
        None if matches!(expr, Expr::Binary(BinOp::EqEq, ..)) => Rewording::Equation,
        _ => Rewording::None,
    }
}

/// `expr` as written, where that is short ([`crate::omega::written`]), with
/// `!`, `∈` and `∉`.
fn written(cx: &Ctx, expr: &Expr) -> Option<String> {
    let expr = unbracketed(expr);
    let member = |expr: &Expr, sign: &str| match unbracketed(expr) {
        Expr::Binary(BinOp::In, elem, container, _) => Some(format!(
            "{} {sign} {}",
            crate::omega::written(elem)?,
            crate::omega::written(container)?
        )),
        _ => None,
    };
    match crate::logic::classify(cx, expr) {
        Some(Logic::Not(inner, _)) => match unbracketed(inner) {
            Expr::Binary(BinOp::In, ..) => member(inner, "∉"),
            inner => Some(format!("!({})", crate::omega::written(inner)?)),
        },
        _ => member(expr, "∈").or_else(|| crate::omega::written(expr)),
    }
}

fn unbracketed(mut expr: &Expr) -> &Expr {
    while let Expr::Bracketed(inner, _) = expr {
        expr = inner;
    }
    expr
}

/// `error`, of `tactic` failing to prove `goal` from the facts in scope,
/// with a note on the nearest condition in scope that it couldn't use and
/// that shares a variable with the goal, if there is one.
pub(crate) fn noted(cx: &Ctx, tactic: &str, goal: &Value, error: Diagnostic) -> Diagnostic {
    if cx.silent.is_none() {
        return error;
    }
    match note(cx, tactic, goal) {
        Ok(Some(note)) => error.with_note(note),
        // The note is only help: what it can't work out leaves the error.
        Ok(None) | Err(_) => error,
    }
}

fn note(cx: &Ctx, tactic: &str, goal: &Value) -> Result<Option<String>> {
    let goal = cx.quote_folded(goal)?;
    let wanted: HashSet<usize> = crate::matching::free_levels(&goal, cx.level())
        .into_iter()
        .collect();
    let mut next = cx.silent.as_deref();
    while let Some(silent) = next {
        if mentions(cx, silent, &wanted)? {
            return Ok(Some(silent.text(cx, tactic)?));
        }
        next = silent.around.as_deref();
    }
    Ok(None)
}

/// Whether `silent`'s condition mentions one of the variables `wanted`, by
/// level: itself, or through what a `let` or a `match` made of one it
/// mentions.
fn mentions(cx: &Ctx, silent: &Silent, wanted: &HashSet<usize>) -> Result<bool> {
    let mut seen = HashSet::default();
    let mut work = crate::matching::free_levels(&silent.condition, silent.vars);
    while let Some(level) = work.pop() {
        if wanted.contains(&level) {
            return Ok(true);
        }
        if !seen.insert(level) {
            continue;
        }
        match &cx.lets[level] {
            Some(given) => work.extend(crate::matching::free_levels(&given.value, level)),
            None => {
                let now = cx.quote_folded(&cx.env[level])?;
                work.extend(crate::matching::free_levels(&now, cx.level()));
            }
        }
    }
    Ok(false)
}

impl Silent {
    fn text(&self, cx: &Ctx, tactic: &str) -> Result<String> {
        let shown = self.shown(cx)?;
        Ok(match self.place {
            Place::Left => {
                let instead = match self.rewording {
                    Rewording::Opposite => NEGATED_INSTEAD.to_string(),
                    Rewording::Equation => {
                        "write it with `=` instead of `==`, and the right side knows it".to_string()
                    }
                    Rewording::None => format!(
                        "test it on its own, `if h: {shown} then … else …`, whose branches know \
                         it as `h`"
                    ),
                };
                format!(
                    "the left side, `{shown}`, is a `Bool` here, which tells `{tactic}` nothing: \
                     {instead}"
                )
            }
            Place::Test => format!(
                "the test, `{shown}`, is a `Bool` here, which tells `{tactic}` nothing: name it, \
                 `if h: {shown}`, and a proof can use `h`"
            ),
            Place::Side { and } => {
                let (before, every_and, known) = self.sides();
                let side = if before > 1 {
                    "a side before this one"
                } else {
                    "the left side"
                };
                let unknown = match and {
                    true => format!("`{tactic}` doesn't know {side}, `{shown}`"),
                    false => format!("`{tactic}` doesn't know that {side}, `{shown}`, is false"),
                };
                let whose = if self.named {
                    " of a named condition"
                } else {
                    ""
                };
                let instead = match before > 1 {
                    true => sides_instead(self.named, known, every_and),
                    false => side_instead(self.named, known, and, &shown),
                };
                format!("{unknown}: each side{whose} is a proposition on its own; {instead}")
            }
        })
    }

    /// How many sides of the `∧`s and `∨`s around the proof are before it,
    /// from this one out, whether each is joined by an `∧`, and whether each
    /// would be known without the condition's name.
    fn sides(&self) -> (usize, bool, bool) {
        let (mut count, mut every_and, mut known) = (0, true, true);
        let mut next = Some(self);
        while let Some(silent) = next
            && let Place::Side { and } = silent.place
        {
            count += 1;
            every_and &= and;
            known &= silent.known_without_name;
            next = silent.around.as_deref();
        }
        (count, every_and, known)
    }

    fn shown(&self, cx: &Ctx) -> Result<String> {
        if let Some(written) = &self.written {
            return Ok(written.clone());
        }
        let g = cx.g();
        let here = self.condition.shift(&g, cx.level() - self.vars, 0)?;
        Ok(pretty::term_for_message_in(
            &g,
            cx.e,
            &cx.shown_names(false),
            &here,
        ))
    }
}
