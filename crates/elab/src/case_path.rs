//! The way to one case of a `cases`, as its messages show it: the splits
//! that led there, each an assignment (`xs.length = 0`). Display only: no
//! term and no verdict depends on anything here, and all of it is computed
//! aside, so that a proof's own budget doesn't either.

use crate::check::Ctx;
use stitchwort_core::Name;
use stitchwort_core::pretty;
use stitchwort_core::term::Term;
use stitchwort_core::value::{Value, force, quote_as_written_shown};

/// The longest one side of a step may be, in characters, before its inner
/// parts are shown as `…`: a step is about a line at most.
const SIDE: usize = 90;

/// One split on the way to a case: the equation at a level of its context.
struct Step {
    level: usize,
    /// The equation's sides, or its whole type if it isn't an equation.
    sides: Vec<Side>,
    /// Whether the two sides compute to the same thing by now, which says
    /// nothing: a later split decided what this one split on.
    trivial: bool,
}

/// A value read back in the ways it may be shown.
struct Side {
    /// With a call that steps at once written as what it steps to, as
    /// messages show terms.
    shown: Term,
    /// With every call as it was written, if no part of that is a function
    /// the compiler made.
    written: Option<Term>,
}

impl Side {
    fn read(cx: &Ctx, value: &Value) -> Option<Side> {
        let g = cx.g();
        let taken = cx.with_taken_proofs(value);
        let value = taken.as_ref().unwrap_or(value);
        let made = |t: &Term| matches!(t, Term::Def(id) if g.def(*id).name().contains('%'));
        Some(Side {
            shown: pretty::shown(&g, cx.level(), value).ok()?,
            written: quote_as_written_shown(&g, cx.level(), value)
                .ok()
                .filter(|t| !t.subterms().any(|(t, _)| made(t))),
        })
    }

    /// The shorter of the two ways, at most [`SIDE`] characters of it. A
    /// call can be shorter than what it steps to (`Sql.is id`, a record of
    /// functions) or longer (`if True then x else y`).
    fn print(&self, cx: &Ctx, names: &[Name]) -> String {
        let g = cx.g();
        let limited = |t: &Term, limit| pretty::side_term_for_message_in(&g, cx.e, names, t, limit);
        // Long enough to tell which is shorter where either is of a length
        // anyone would read.
        let whole = |t: &Term| limited(t, 4 * SIDE);
        let shown = whole(&self.shown);
        let (term, text) = match self.written.as_ref().map(|t| (t, whole(t))) {
            Some((t, text)) if text.chars().count() < shown.chars().count() => (t, text),
            _ => (&self.shown, shown),
        };
        if text.chars().count() <= SIDE || pretty::full_terms() {
            return text;
        }
        limited(term, SIDE)
    }
}

/// What the equations at `levels` say, oldest first, so that the split
/// nearest the case is last. `beside`: what the message shows next to the
/// path, whose variables keep their names.
///
/// Left out are the steps that say nothing: one whose sides are the same by
/// now, and one that says what a variable the compiler named (`head✝`) is,
/// where nothing else shown mentions it (a split puts the constructor in the
/// variable's place everywhere). A field the compiler named that nothing
/// else mentions is written `_`: `f x = Some _`. If every step is one of
/// those, all are shown, so that a path is empty only before any split.
///
/// Each step is read and printed on a budget of its own
/// ([`crate::assume::side_limits`]), and is `…` where that isn't enough.
pub(crate) fn shown(cx: &Ctx, levels: &[usize], beside: &[&Value]) -> Vec<String> {
    let budget = &cx.g().machine.budget;
    let aside = crate::assume::side_limits;
    let steps: Vec<Step> = (levels.iter())
        .map(|&l| {
            budget
                .aside(aside(), || read(cx, l))
                .unwrap_or_else(|| Step {
                    level: l,
                    sides: Vec::new(),
                    trivial: false,
                })
        })
        .collect();
    let mut mentions = vec![0usize; cx.level()];
    for side in steps.iter().filter(|s| !s.trivial).flat_map(|s| &s.sides) {
        count(&side.shown, &mut mentions);
    }
    for value in beside {
        let read = budget.aside(aside(), || pretty::shown(&cx.g(), cx.level(), value).ok());
        match read {
            Some(term) => count(&term, &mut mentions),
            // Unread, it may mention any of them.
            None => mentions.iter_mut().for_each(|n| *n += 2),
        }
    }
    let unnamed = |l: usize| cx.names[l].contains('✝') && mentions[l] <= 1;
    let says_something = |step: &Step| {
        let names_a_variable = match &step.sides[..] {
            [left, _] => variable(cx, &left.shown).is_some_and(unnamed),
            _ => false,
        };
        !step.trivial && (!names_a_variable || crate::cases::is_fallback(cx, step.level))
    };
    let mut kept: Vec<&Step> = steps.iter().filter(|s| says_something(s)).collect();
    if kept.is_empty() {
        kept = steps.iter().collect();
    }
    let mut names = cx.shown_names(false);
    for step in &kept {
        if let [_, right] = &step.sides[..] {
            let mut fields = Vec::new();
            constructor_fields(cx, &right.shown, &mut fields);
            for l in fields.into_iter().filter(|&l| unnamed(l)) {
                names[l] = "_".into();
            }
        }
    }
    (kept.into_iter())
        .map(|step| {
            let text = budget.aside(aside(), || match &step.sides[..] {
                [] => "…".to_string(),
                sides => (sides.iter())
                    .map(|side| side.print(cx, &names))
                    .collect::<Vec<_>>()
                    .join(" = "),
            });
            match crate::cases::is_fallback(cx, step.level) {
                true => format!("{text} (fallback)"),
                false => text,
            }
        })
        .collect()
}

fn read(cx: &Ctx, level: usize) -> Option<Step> {
    let ty = &cx.types[level];
    Some(match force(&cx.g(), ty.clone()).ok()? {
        Value::Eq(_, a, b) => Step {
            level,
            sides: vec![Side::read(cx, &a)?, Side::read(cx, &b)?],
            trivial: cx.conv_now(&a, &b).unwrap_or(false),
        },
        _ => Step {
            level,
            sides: vec![Side::read(cx, ty)?],
            trivial: false,
        },
    })
}

/// Adds the times `term` mentions each variable of its context.
fn count(term: &Term, mentions: &mut [usize]) {
    let level = mentions.len();
    for (t, binders) in term.subterms() {
        if let Term::Var(i) | Term::Case(i, ..) | Term::NumCase(i, ..) = t
            && let Some(l) = (i.checked_sub(binders)).and_then(|i| level.checked_sub(i + 1))
        {
            mentions[l] += 1;
        }
    }
}

/// The level of the variable that `term` is, if it is one.
fn variable(cx: &Ctx, term: &Term) -> Option<usize> {
    match term.strip_loc() {
        Term::Var(i) => cx.level().checked_sub(i + 1),
        _ => None,
    }
}

/// The variables that are whole fields of the constructors `term` is made
/// of: `x` and `xs` in `Some [x, ..xs]`.
fn constructor_fields(cx: &Ctx, term: &Term, out: &mut Vec<usize>) {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if let Term::Ctor(_, _, args) = term.strip_loc() {
            for arg in args.iter() {
                out.extend(variable(cx, arg));
                pending.push(arg);
            }
        }
    }
}
