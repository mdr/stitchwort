//! A name written twice among the binders of one pattern, one arm's
//! patterns, or one lambda's parameters (docs/proposals/equality-patterns.md).
//!
//! In an arm (a `match` arm, a definition's arm, a clause lambda's arm, a
//! `some p in xs` generator) a repeat means "these parts are equal": the
//! first occurrence binds, each later one becomes a hidden binder, and the
//! arm's condition starts with the equations, so it is the guard written
//! by hand (§2.1). Where a pattern can't fail (`let`, a lambda, a `for`
//! generator without `some`, a `match induct` case, a handler clause) it is
//! `E-PATTERN-REPEAT` (D3948), as it is, for now, in an arm with a named
//! condition, an absurd arm, or inside one alternative of an or-pattern
//! (§2.5, §2.8). Names bound outside the arm (a header's parameters, an
//! enclosing `let` or `match`) are not counted (D3947): they stay hidden,
//! which `L-SHADOW` reports.

use crate::Diagnostic;
use crate::ast::{BinOp, Expr, Guard, Name, Pattern, REPEAT_PREFIX, Repeat};

use super::{Lowering, Unsupported};

/// Where the binders were written, which decides the message.
#[derive(Clone, Copy)]
pub(crate) enum RepeatPlace {
    /// An arm whose condition is named, `if h: c`.
    NamedGuard,
    /// An arm with an absurd pattern `()` and no body.
    Absurd,
    /// One alternative of an or-pattern.
    Alternative,
    Let,
    Lambda,
    /// `p in xs` without `some`.
    For,
    /// A `match induct` case's binders.
    Induct,
    /// A handler clause's argument, when it is taken apart, and its
    /// continuation.
    HandlerClause,
}

/// `E-PATTERN-REPEAT` at the first name in `patterns` (left to right,
/// depth first) that an earlier one in them already binds. An or-pattern's
/// alternatives each bind the same names (`E-OR-PATTERN-BINDS`), so they
/// count once; a repeat inside one alternative is still one.
pub(crate) fn no_repeat(patterns: &[Pattern], place: RepeatPlace) -> Lowering<()> {
    let mut seen = Vec::new();
    for pattern in patterns {
        if let Some((first, again)) = repeat_in(pattern, &mut seen) {
            return Err(repeated(first, again, place));
        }
    }
    Ok(())
}

/// The same for names written as plain binders: a lambda's parameters, a
/// `match induct` case's binders. `_` and the lowering's own `%` names
/// never repeat.
pub(crate) fn no_repeated_name<'n>(
    names: impl IntoIterator<Item = &'n Name>,
    place: RepeatPlace,
) -> Lowering<()> {
    let mut seen = Vec::new();
    for name in names {
        if let Some(first) = see(name, &mut seen) {
            return Err(repeated(first, name, place));
        }
    }
    Ok(())
}

/// `name` added to `seen`, or the earlier binder of its name.
fn see<'p>(name: &'p Name, seen: &mut Vec<&'p Name>) -> Option<&'p Name> {
    if name.text == "_" || name.text.starts_with('%') {
        return None;
    }
    if let Some(first) = seen.iter().find(|s| s.text == name.text) {
        return Some(first);
    }
    seen.push(name);
    None
}

/// The first repeat in `p` against `seen` and itself, as (first, again);
/// otherwise `p`'s names are added to `seen`.
// Depth: the recursion follows the pattern's written nesting, which lowering it
// bounded by stack (`Lower::node_pattern`) in larger frames than these. A list
// or tuple pattern's right spine, as long as its items and built in a loop, is
// walked in one.
fn repeat_in<'p>(mut p: &'p Pattern, seen: &mut Vec<&'p Name>) -> Option<(&'p Name, &'p Name)> {
    while let Pattern::Tuple(first, rest, _) | Pattern::Cons(first, rest, _) = p {
        if let Some(found) = repeat_in(first, seen) {
            return Some(found);
        }
        p = rest;
    }
    match p {
        Pattern::Var(name) => see(name, seen).map(|first| (first, name)),
        Pattern::Ctor(_, args, _) => args.iter().find_map(|p| repeat_in(p, seen)),
        Pattern::Named(_, p, _) => repeat_in(p, seen),
        Pattern::Prefix { rest, .. } => repeat_in(rest, seen),
        Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
            fields.iter().find_map(|(_, p)| repeat_in(p, seen))
        }
        Pattern::Or(alternatives, _) => {
            let before = seen.len();
            let mut first_names = Vec::new();
            for (i, alternative) in alternatives.iter().enumerate() {
                seen.truncate(before);
                if let Some(found) = repeat_in(alternative, seen) {
                    return Some(found);
                }
                if i == 0 {
                    first_names = seen[before..].to_vec();
                }
            }
            // Keep the first alternative's names, as each binds the same.
            // They are saved, not walked again, so nested or-patterns cost
            // linear time, not exponential.
            seen.truncate(before);
            seen.extend(first_names);
            None
        }
        _ => None,
    }
}

fn repeated(first: &Name, again: &Name, place: RepeatPlace) -> Unsupported {
    let x = &first.text;
    let (message, note) = match place {
        RepeatPlace::NamedGuard => (
            format!("`{x}` is written twice in an arm whose condition is named"),
            format!(
                "a repeat adds `{x} = {x}2` to the arm's condition, which the name would cover \
                 only in part; write the equation into the named condition yourself, as in \
                 `| ({x}, {x}2) if h: {x} = {x}2 ∧ … => …`"
            ),
        ),
        RepeatPlace::Absurd => (
            format!("`{x}` is written twice in an arm with no body"),
            format!(
                "the comparison would test nothing, as the arm has no values to match; give \
                 the second `{x}` its own name"
            ),
        ),
        RepeatPlace::Alternative => (
            format!("`{x}` is written twice in one alternative of this or-pattern"),
            format!(
                "an arm has one condition, and the second `{x}` would exist in only one \
                 alternative; give it its own name and compare in a condition, or split the \
                 alternatives into arms of their own"
            ),
        ),
        RepeatPlace::Let => (
            format!("`{x}` is written twice in this pattern, but a `let` can't fail"),
            format!(
                "the second `{x}` would hide the first; give each its own name, or use `match` \
                 to say what happens when they differ"
            ),
        ),
        RepeatPlace::Lambda => (
            format!("`{x}` is written twice in this lambda's parameters, which can't fail"),
            format!(
                "the second `{x}` would hide the first; give each its own name, or use `match` \
                 to say what happens when they differ"
            ),
        ),
        RepeatPlace::For => (
            format!(
                "`{x}` is written twice in this generator's pattern, but a `for` without `some` \
                 keeps every element"
            ),
            format!(
                "the second `{x}` would hide the first; give each its own name, and to keep \
                 only the elements whose parts are equal, add a condition after the generator, \
                 as in `(a, a2) in pairs if a = a2`"
            ),
        ),
        RepeatPlace::Induct => (
            format!("`{x}` is written twice in this case's binders"),
            format!(
                "the second `{x}` would hide the first; each binder names a different part of \
                 the case, so give each its own name"
            ),
        ),
        RepeatPlace::HandlerClause => (
            format!("`{x}` is written twice in this handler clause"),
            format!(
                "a clause's argument has to match every value, so a repeat can't compare two \
                 parts, and one `{x}` would hide the other; give each its own name"
            ),
        ),
    };
    Unsupported::Invalid(Box::new(
        Diagnostic::error("E-PATTERN-REPEAT", message)
            .with_label(again.span, "written again here")
            .with_label(first.span, "first written here")
            .with_note(note),
    ))
}

/// An arm's patterns with each later occurrence of a name renamed to a
/// hidden binder, and the arm's condition: the equations "first = later",
/// in the order written, then `guard`'s condition, joined with `&&`. The
/// equations come first so the user's condition may assume them. `no_body`
/// is an arm with no body: an absurd arm, or a `matches` arm.
pub(crate) fn equate_repeats(
    patterns: &mut [Pattern],
    guard: Option<Guard>,
    no_body: bool,
) -> Lowering<Option<Guard>> {
    let mut found = Found::default();
    for pattern in patterns.iter_mut() {
        found.walk(pattern)?;
    }
    let Some(repeat) = found.repeats.first() else {
        return Ok(guard);
    };
    if no_body && patterns.iter().any(has_absurd) {
        return Err(repeated(&repeat.first, &repeat.later, RepeatPlace::Absurd));
    }
    if guard.as_ref().is_some_and(|g| g.binder.is_some()) {
        return Err(repeated(
            &repeat.first,
            &repeat.later,
            RepeatPlace::NamedGuard,
        ));
    }
    // Each equation is written at the later occurrence, so the editor reads
    // its `first` as a reference to the first binder from there.
    let equations = found.repeats.iter().map(|r| {
        let at = r.later.span;
        let first = Name {
            text: r.first.text.clone(),
            span: at,
        };
        Expr::Binary(
            BinOp::Eq,
            Box::new(Expr::Var(first)),
            Box::new(Expr::Var(r.hidden.clone())),
            at,
        )
    });
    let user = guard.as_ref().map(|g| g.cond.clone());
    let cond = equations
        .chain(user)
        .reduce(|a, b| {
            let at = b.span();
            Expr::Binary(BinOp::And, Box::new(a), Box::new(b), at)
        })
        .expect("at least one repeat");
    let span = match &guard {
        Some(g) => g.span,
        None => repeat.later.span,
    };
    Ok(Some(Guard {
        binder: None,
        cond,
        span,
        repeats: found.repeats,
    }))
}

/// Whether `p` has an absurd pattern `()` in it.
// Depth: the recursion follows the pattern's written nesting, bounded by
// `Lower::node_pattern`'s stack guard; a list or tuple pattern's right spine
// is walked in a loop, so its length has no stack bound.
fn has_absurd(mut p: &Pattern) -> bool {
    while let Pattern::Tuple(first, rest, _) | Pattern::Cons(first, rest, _) = p {
        if has_absurd(first) {
            return true;
        }
        p = rest;
    }
    match p {
        Pattern::Absurd(_) => true,
        Pattern::Ctor(_, args, _) => args.iter().any(has_absurd),
        Pattern::Named(_, p, _) => has_absurd(p),
        Pattern::Prefix { rest, .. } => has_absurd(rest),
        Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
            fields.iter().any(|(_, p)| has_absurd(p))
        }
        Pattern::Or(alternatives, _) => alternatives.iter().any(has_absurd),
        _ => false,
    }
}

/// The names seen so far in one arm's patterns, and the repeats found.
#[derive(Default, Clone)]
struct Found {
    seen: Vec<Name>,
    repeats: Vec<Repeat>,
}

impl Found {
    // Depth: as `has_absurd`; the right spine of a list or tuple is a loop.
    fn walk(&mut self, mut p: &mut Pattern) -> Lowering<()> {
        while let Pattern::Tuple(first, rest, _) | Pattern::Cons(first, rest, _) = p {
            self.walk(first)?;
            p = rest;
        }
        match p {
            Pattern::Var(name) => self.name(name),
            Pattern::Ctor(_, args, _) => {
                for arg in args {
                    self.walk(arg)?;
                }
            }
            Pattern::Named(_, p, _) => self.walk(p)?,
            Pattern::Prefix { rest, .. } => self.walk(rest)?,
            Pattern::Record { fields, .. } | Pattern::CtorFields { fields, .. } => {
                for (_, p) in fields {
                    self.walk(p)?;
                }
            }
            Pattern::Or(alternatives, _) => {
                // A repeat inside one alternative is refused for now: the
                // hidden binder would exist in that alternative only.
                for alternative in alternatives.iter() {
                    if let Some((first, again)) = repeat_in(alternative, &mut Vec::new()) {
                        return Err(repeated(first, again, RepeatPlace::Alternative));
                    }
                }
                // Each alternative binds the same names, so each renames
                // the same later occurrences, to the same hidden binders.
                let before = self.clone();
                for (i, alternative) in alternatives.iter_mut().enumerate() {
                    let mut each = before.clone();
                    each.walk(alternative)?;
                    if i == 0 {
                        *self = each;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn name(&mut self, name: &mut Name) {
        if name.text == "_" || name.text.starts_with('%') {
            return;
        }
        let Some(first) = self.seen.iter().find(|s| s.text == name.text) else {
            self.seen.push(name.clone());
            return;
        };
        let k = 1 + self
            .repeats
            .iter()
            .filter(|r| r.first.text == name.text)
            .count();
        let hidden = Name {
            text: format!("{REPEAT_PREFIX}{k}.{}", name.text),
            span: name.span,
        };
        self.repeats.push(Repeat {
            first: first.clone(),
            later: name.clone(),
            hidden: hidden.clone(),
        });
        *name = hidden;
    }
}
