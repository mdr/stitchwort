//! `E-PATTERN-REPEAT`: a name written twice among the binders of one
//! pattern, one arm's patterns, or one lambda's parameters
//! (docs/proposals/equality-patterns.md, stage 1).
//!
//! Where a pattern can't fail (`let`, a lambda, a `for` generator without
//! `some`, a `match induct` case) the error is permanent. In an arm it is
//! for now (D3948): a repeat there will mean "these parts are equal", and
//! until then the error finds existing code where the second name hides
//! the first. Names bound outside the arm (a header's parameters, an
//! enclosing `let` or `match`) are not counted (D3947): they stay hidden,
//! which `L-SHADOW` reports.

use crate::Diagnostic;
use crate::ast::{Name, Pattern};

use super::{Lowering, Unsupported};

/// Where the binders were written, which decides the message.
#[derive(Clone, Copy)]
pub(crate) enum RepeatPlace {
    /// A `match` arm, a definition's arm, a clause lambda's arm, or a
    /// `some p in xs` generator.
    Arm,
    Let,
    Lambda,
    /// `p in xs` without `some`.
    For,
    /// A `match induct` case's binders.
    Induct,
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
            for alternative in alternatives {
                seen.truncate(before);
                if let Some(found) = repeat_in(alternative, seen) {
                    return Some(found);
                }
            }
            // Keep the first alternative's names, as each binds the same.
            seen.truncate(before);
            alternatives
                .first()
                .and_then(|first| repeat_in(first, seen))
        }
        _ => None,
    }
}

fn repeated(first: &Name, again: &Name, place: RepeatPlace) -> Unsupported {
    let x = &first.text;
    let (message, note) = match place {
        RepeatPlace::Arm => (
            format!("`{x}` is written twice in this arm's patterns"),
            format!(
                "the second `{x}` would hide the first; if the parts may differ, give the second \
                 its own name; to match only when they are equal, compare them in a condition, \
                 as in `| Exactly c, Exactly c2 if c = c2 => …`"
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
    };
    Unsupported::Invalid(Box::new(
        Diagnostic::error("E-PATTERN-REPEAT", message)
            .with_label(again.span, "written again here")
            .with_label(first.span, "first written here")
            .with_note(note),
    ))
}
