//! What to say of a proof that takes long because a recursion on a number
//! written in the program is unfolded a step at a time (SW-8747): `pages 1000`
//! in a statement computes to a thousand pages, where `pages most` stays the
//! call it is. The evaluator notes which definition counts down, and from what
//! ([`Countdown`]); the program's text says where the number is written.

use crate::unify::NumbersApart;
use stitchwort_core::budget::Countdown;
use stitchwort_syntax::{Span, Tok, lex_recovering, literals_of, recorded_sources};

/// How many places the note names.
const PLACES: usize = 2;

/// The note for the proof of the theorem declared at `theorem`, if a
/// definition counted down in it from a number over
/// [`stitchwort_core::budget::COUNTDOWN_OVER`]. `name` gives a definition's
/// name by its index.
pub(crate) fn note(
    countdown: &Countdown,
    theorem: Span,
    name: impl FnOnce(usize) -> Option<String>,
) -> Option<String> {
    let (definition, from) = countdown.from()?;
    let name = name(definition).filter(|name| !name.contains('%'))?;
    let mut places = written_at(from, theorem);
    let more = places.len() > PLACES;
    places.truncate(PLACES);
    let mut places = places.join(" and ");
    if more {
        places.push_str(" among others");
    }
    // A number that the program doesn't write was computed, or was met after
    // the count began.
    let start = match places.is_empty() {
        true => format!("at least {from}"),
        false => format!("{from}, written at {places}"),
    };
    Some(format!(
        "`{name}` is unfolded a step at a time, counting down from {start}; if the proof \
         doesn't need that number, prove it for any number, as a parameter, or name the number \
         with `opaque def`, which stays folded"
    ))
}

/// The note for a declaration that ran out comparing two calls that differ in
/// a large number (SW-8985). It doesn't say that they aren't equal: a
/// definition may give the same for both, after all those steps.
pub(crate) fn numbers_apart_note(
    apart: &NumbersApart,
    name: impl FnOnce(usize) -> Option<String>,
) -> Option<String> {
    let name = name(apart.definition.0).filter(|name| !name.contains('%'))?;
    let [m, n] = (apart.numbers.each_ref()).map(|n| match apart.added {
        true => format!("… + {n}"),
        false => n.to_string(),
    });
    Some(format!(
        "two calls of `{name}` were compared whose numbers differ, `{m}` and `{n}`, which may \
         take a step for each unit; if they are meant to be the same number, one of them is wrong"
    ))
}

/// The note for the theorem declared at `theorem`, which recursed too deeply,
/// if it writes a product whose first factor is a sum with a number over
/// `over` in it: of `(x + 1000000) * y`, a million `y`s are added one at a
/// time, where `y * (x + 1000000)` waits for `y` (SW-3874).
pub(crate) fn sum_multiplied_note(theorem: Span, over: u64) -> Option<String> {
    let sources = recorded_sources();
    let text = &sources.file(theorem.file)?.text;
    let sum = sum_multiplied(theorem, text, over)?;
    let shown = text.get(sum.start as usize..sum.end as usize)?;
    let shown = shown.split_whitespace().collect::<Vec<_>>().join(" ");
    let place = sources.place(sum)?;
    Some(format!(
        "a product of `Nat`s is computed by its first factor, so that of `{shown}`, written at \
         {place}, takes as many steps as the number in it says; with the sum second, \
         `… * {shown}`, it stays as it is written"
    ))
}

/// The first sum in brackets, with a number over `over` as a term of it, that
/// is multiplied by something: the brackets and what is in them.
fn sum_multiplied(theorem: Span, text: &str, over: u64) -> Option<Span> {
    let tokens = lex_recovering(theorem.file, text).tokens;
    // Of each bracket open: where it starts, and whether a `+` and a large
    // number stand in it, not in one inside it.
    let mut open: Vec<(u32, bool, bool)> = Vec::new();
    let within = |span: &Span| theorem.start <= span.start && span.end <= theorem.end;
    for (i, token) in tokens.iter().enumerate() {
        if !within(&token.span) {
            continue;
        }
        match &token.tok {
            Tok::LParen | Tok::LBracket | Tok::LBrace => {
                open.push((token.span.start, false, false))
            }
            Tok::RParen | Tok::RBracket | Tok::RBrace => {
                let (start, plus, large) = open.pop()?;
                let multiplied = tokens.get(i + 1).is_some_and(|next| next.tok == Tok::Star);
                if plus && large && multiplied && token.tok == Tok::RParen {
                    return Some(Span {
                        start,
                        ..token.span
                    });
                }
            }
            Tok::Plus => {
                if let Some((_, plus, _)) = open.last_mut() {
                    *plus = true;
                }
            }
            Tok::Num(n) if *n > over.into() => {
                if let Some((_, _, large)) = open.last_mut() {
                    *large = true;
                }
            }
            _ => {}
        }
    }
    None
}

/// Where the program writes `number`: in the theorem declared at `theorem`,
/// or else anywhere outside the library, that theorem's file first.
fn written_at(number: u64, theorem: Span) -> Vec<String> {
    let sources = recorded_sources();
    let in_file = |file| match sources.file(file) {
        Some(source) => literals_of(file, &source.text, number),
        None => Vec::new(),
    };
    let mut found = in_file(theorem.file);
    let inside = |span: &Span| theorem.start <= span.start && span.end <= theorem.end;
    if found.iter().any(inside) {
        found.retain(inside);
    } else {
        for file in sources.files() {
            let own = (sources.file(file)).is_some_and(|f| !f.name.starts_with("std/"));
            if own && file != theorem.file {
                found.extend(in_file(file));
            }
        }
    }
    (found.into_iter())
        .filter_map(|span| sources.place(span))
        .collect()
}

#[cfg(test)]
mod tests {
    use stitchwort_core::budget::Budget;
    use stitchwort_syntax::SourceMap;

    use super::*;

    #[test]
    fn a_sum_with_a_large_number_is_found_where_it_is_the_first_factor() {
        let found = |text: &str| {
            let file = SourceMap::new().add("a.sw", text);
            let all = Span {
                file,
                start: 0,
                end: text.len() as u32,
            };
            sum_multiplied(all, text, 100)
                .map(|at| text[at.start as usize..at.end as usize].to_string())
        };
        let sum = Some("(x + 1000)".to_string());
        assert_eq!(found("theorem t: (y + 1) * (x + 1000) * y = y := h\n"), sum);
        assert_eq!(
            found("theorem t: f (1000, (x + 7) * y) + 1000 = y := h\n"),
            None
        );
        assert_eq!(
            found("theorem t: y * (x + 1000) = f (1000 * x) * y := h\n"),
            None
        );
    }

    #[test]
    fn the_number_is_found_where_the_program_writes_it() {
        stitchwort_syntax::record_sources();
        let mut sources = SourceMap::new();
        sources.add("std/List/List.sw", "def a := 1000\n");
        sources.add("b.sw", "def b := f 1000\n");
        let text = "def c := 1000\ntheorem t: g 1000 := x 7\n";
        let file = sources.add("a.sw", text);
        let at = |from: &str| {
            let start = text.find(from).unwrap();
            Span {
                file,
                start: start as u32,
                end: (start + text[start..].find('\n').unwrap()) as u32,
            }
        };
        assert_eq!(written_at(1000, at("theorem")), ["a.sw:2:14"]);
        // Not in the theorem: the program's others, and never the library's.
        assert_eq!(written_at(7, at("def c")), ["a.sw:2:24"]);
        let budget = Budget::default();
        for n in (101..=1000).rev() {
            budget.note_countdown(0, n);
        }
        let note = note(&budget.countdown(), at("theorem"), |_| Some("g".into())).unwrap();
        assert!(
            note.starts_with(
                "`g` is unfolded a step at a time, counting down from 1000, written at \
                 a.sw:2:14; if"
            ),
            "{note}"
        );
    }
}
