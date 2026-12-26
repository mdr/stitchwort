//! Arms that a `match` at the end of another's last arm took from it
//! (SW-8026, SW-8375). The elaborator, which finds them
//! ([`stitchwort_syntax::NestedArm`]), has no source text; here are the parts
//! that need it: which arms are lined up with the outer `match`'s, and the
//! edits that leave the outer `match` with its arms. Every edit is tried on
//! the text and parsed again, since a `match` inside it takes any arm it can.

use std::borrow::Cow;

use stitchwort_syntax::ast::Expr;
use stitchwort_syntax::{Diagnostic, NESTED_MATCH_NOTE, NestedArm, SourceMap, Span};

/// An insertion: where, by byte, and what.
pub(crate) type Insertion = (usize, String);

/// `diagnostic` as it is shown: for an arm that either `match` could have,
/// written in the column of the outer one's arms, with a label and a note
/// that say whose it is.
pub fn explained<'d>(sources: &SourceMap, diagnostic: &'d Diagnostic) -> Cow<'d, Diagnostic> {
    let found = (diagnostic.nested_arm_data())
        .filter(|nested| nested.taken.is_none())
        .and_then(|nested| lined_up(sources, nested));
    match found {
        Some(patterns) => Cow::Owned(
            (diagnostic.clone())
                .with_label(
                    patterns,
                    "this arm belongs to the inner `match`; it is lined up with the outer one's \
                     arms",
                )
                .with_note(NESTED_MATCH_NOTE),
        ),
        None => Cow::Borrowed(diagnostic),
    }
}

/// The patterns of the first arm of `nested` that either `match` could have
/// and that starts its line in the column of the outer one's arms.
pub(crate) fn lined_up(sources: &SourceMap, nested: &NestedArm) -> Option<Span> {
    let text = &sources.get(nested.around.file).text;
    let column = |arm: Span| {
        let before = text.get(..arm.start as usize)?;
        let line = &before[before.rfind('\n').map_or(0, |i| i + 1)..];
        (line.trim().is_empty()).then(|| line.chars().count())
    };
    let outer = column(nested.around)?;
    (nested.either.iter())
        .find(|(arm, _)| column(*arm) == Some(outer))
        .map(|(_, patterns)| *patterns)
}

/// The insertions that put what is before `nested`'s taken arm in brackets,
/// so that this arm and those after it are the ones of the `match` at
/// `from..to` in `text`; `None` where that can't be done safely.
pub(crate) fn give_back(
    text: &str,
    from: usize,
    to: usize,
    nested: &NestedArm,
) -> Option<Vec<Insertion>> {
    let taken = nested.taken.filter(|_| nested.rest_fits)?.start as usize;
    let count = Outer::parse(text, from, to, &[])?.arms.len();
    let insertions = brackets(text, nested.inner.start as usize, taken)?;
    let after = Outer::parse(text, from, to, &insertions)?;
    // Both brackets are before the arm.
    (after.arms.get(count) == Some(&(taken - from + 2))).then_some(insertions)
}

/// The insertions that add the `added` arms `new` at `at` to the `match` at
/// `from..to` in `text`: with brackets around a `match` that its last arm
/// ends with, if that one would take them; `None` if it would all the same.
pub(crate) fn add(
    text: &str,
    (from, to): (usize, usize),
    (at, new): Insertion,
    added: usize,
) -> Option<Vec<Insertion>> {
    match Outer::parse(text, from, to, &[]) {
        Some(before) if before.inner.is_some() => add_checked(text, (from, to), (at, new), added),
        _ => Some(vec![(at, new)]),
    }
}

/// Where the first arm of the `match` at `from..to` in `text` starts.
pub(crate) fn first_arm(text: &str, from: usize, to: usize) -> Option<usize> {
    let first = *Outer::parse(text, from, to, &[])?.arms.first()?;
    Some(from + first)
}

/// [`add`], and `None` where the `match` with the arms can't be read back.
pub(crate) fn add_checked(
    text: &str,
    (from, to): (usize, usize),
    (at, new): Insertion,
    added: usize,
) -> Option<Vec<Insertion>> {
    let plain = vec![(at, new.clone())];
    let before = Outer::parse(text, from, to, &[])?;
    let has_them = |insertions: &[Insertion]| {
        Outer::parse(text, from, to.max(at), insertions)
            .is_some_and(|after| after.arms.len() == before.arms.len() + added)
    };
    if has_them(&plain) {
        return Some(plain);
    }
    let mut insertions = brackets(text, from + before.inner?, to)?;
    insertions.push((at, new));
    has_them(&insertions).then_some(insertions)
}

/// `(` at `start`, and `)` after the last token before `end`.
fn brackets(text: &str, start: usize, end: usize) -> Option<Vec<Insertion>> {
    let file = SourceMap::new().next_id();
    let tokens = stitchwort_syntax::lex_recovering(file, text).tokens;
    let last = (tokens.iter().rev()).find(|token| token.span.end as usize <= end)?;
    let close = last.span.end as usize;
    (start < close).then(|| vec![(start, "(".to_string()), (close, ")".to_string())])
}

/// A `match`, or the arms of a definition, read from text.
struct Outer {
    /// Where each arm's `|` is, from the start of the text read.
    arms: Vec<usize>,
    /// Where the outermost `match` that the last arm ends with starts.
    inner: Option<usize>,
}

impl Outer {
    /// `text[from..to]` with `insertions`, in order, made in it.
    fn parse(text: &str, from: usize, to: usize, insertions: &[Insertion]) -> Option<Outer> {
        let line = text.get(..from)?.rfind('\n').map_or(0, |i| i + 1);
        // Where it stands: the arms' layout is read by column.
        let mut read: String = text[line..from].chars().map(|_| ' ').collect();
        if text[from..].starts_with('|') {
            read.insert_str(0, "match\n");
        }
        let base = read.len();
        let mut done = from;
        for (at, new) in insertions {
            read.push_str(text.get(done..*at)?);
            read.push_str(new);
            done = *at;
        }
        read.push_str(text.get(done..to.max(done))?);
        let file = SourceMap::new().next_id();
        let expr = stitchwort_syntax::parse_expression(file, &read).ok()?;
        let mut body = &expr;
        while let Expr::Lam(_, inner, _) = body {
            body = inner;
        }
        let Expr::Match { alts, .. } = body else {
            return None;
        };
        let last = alts.last()?.body.as_ref()?;
        Some(Outer {
            arms: (alts.iter())
                .map(|alt| (alt.span.start as usize).checked_sub(base))
                .collect::<Option<_>>()?,
            inner: (stitchwort_elab::matches_at_end(last).first())
                .and_then(|(span, _)| (span.start as usize).checked_sub(base)),
        })
    }
}
