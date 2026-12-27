//! What to say of a proof that takes long because a recursion on a number
//! written in the program is unfolded a step at a time (SW-8747): `pages 1000`
//! in a statement computes to a thousand pages, where `pages most` stays the
//! call it is. The evaluator notes which definition counts down, and from what
//! ([`Countdown`]); the program's text says where the number is written.

use stitchwort_core::budget::Countdown;
use stitchwort_syntax::{Span, literals_of, recorded_sources};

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
