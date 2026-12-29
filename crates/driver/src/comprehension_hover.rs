//! The hover on the `for` of a list comprehension: the calls it stands for
//! (docs/proposals/comprehensions.md §4.1), written out from the source's
//! pieces the way the lowering nests them, so goals, hovers and errors show
//! the library's functions and not the sugar (D3796).
//!
//! It reads the editor's tokens, not a syntax tree, so it also answers in a
//! file that doesn't parse as a whole yet. Only that a source is a
//! `NonEmptyList` or another container, read through its `toList`, isn't in the
//! text: that is taken from the types the last check recorded.

use stitchwort_syntax::{SourceMap, Tok, Token, lex_recovering};

use crate::at::{Hover, offset_at, position_at, reference_at};
use crate::live::{FileAnswers, Place};

/// The library's containers with a `ToList` instance, which is their own
/// `toList`. Of another type the printed name doesn't say whether it is a
/// synonym of a list, so its source is shown as written.
const CONTAINERS: &[&str] = &[
    "NonEmptyList",
    "Option",
    "Array",
    "Set",
    "Map",
    "Bag",
    "Vec",
    "Bytes",
];

/// Whether the source of a generator, some tokens, is one of [`CONTAINERS`].
type IsContainer<'a> = &'a dyn Fn(&[Token]) -> bool;

/// One qualifier, as source text.
enum Qualifier {
    Generator {
        pattern: String,
        source: String,
        some: bool,
    },
    Guard(String),
    Let(String),
}

/// The hover for a cursor on a comprehension's `for`, if it is on one.
pub fn hover_for(
    file: &FileAnswers,
    place: &Place,
    text: &str,
    line: u32,
    character: u32,
) -> Option<Hover> {
    hover_with(text, line, character, &|source| {
        type_of(file, place, text, source).is_some_and(|ty| {
            let head = ty.split([' ', '\n']).next().unwrap_or_default();
            CONTAINERS.contains(&head)
        })
    })
}

/// The type of the expression that `source` is, as the last check recorded it:
/// a name's by its reference.
fn type_of(file: &FileAnswers, place: &Place, text: &str, source: &[Token]) -> Option<String> {
    let (first, last) = (source.first()?, source.last()?);
    let (line, column) = position_at(text, first.span.start as usize);
    let (end_line, end_column) = position_at(text, last.span.end as usize);
    let range = [line, column, end_line, end_column];
    if let Some((_, ty, _)) = file.exprs.iter().find(|(r, _, _)| *r == range) {
        return Some(ty.clone());
    }
    reference_at(file, place, line, column)
        .filter(|r| r.range == range)?
        .ty
}

fn hover_with(text: &str, line: u32, character: u32, is_container: IsContainer) -> Option<Hover> {
    let at = offset_at(text, line, character);
    let tokens = tokens_of(text);
    let index = tokens.iter().position(|t| {
        t.tok == Tok::KwFor && t.span.start as usize <= at && at <= t.span.end as usize
    })?;
    let (_, calls) = expansion(text, &tokens, index, is_container)?;
    let (start_line, start_col) = position_at(text, tokens[index].span.start as usize);
    let (end_line, end_col) = position_at(text, tokens[index].span.end as usize);
    Some(Hover {
        range: [start_line, start_col, end_line, end_col],
        markdown: format!(
            "```stitchwort\n{calls}\n```\nA list comprehension: it stands for these calls."
        ),
    })
}

/// Every comprehension of `text` that no other contains: its byte range
/// (`[` to `]`) and the source of the calls it stands for, which can be
/// pasted in its place.
pub fn expansions(text: &str) -> Vec<(std::ops::Range<usize>, String)> {
    let tokens = tokens_of(text);
    let mut found: Vec<(std::ops::Range<usize>, String)> = Vec::new();
    for index in 1..tokens.len() {
        if tokens[index].tok == Tok::KwFor
            && let Some((range, calls)) = expansion(text, &tokens, index, &|_| false)
            && found.last().is_none_or(|(last, _)| last.end <= range.start)
        {
            found.push((range, calls));
        }
    }
    found
}

/// The byte ranges of the keywords a comprehension is written with: its
/// `for`, each generator's `some` (a `some` that is not before an `in`) and
/// `in`. Only a `for` straight after a `[` starts one, so a `some` elsewhere
/// (`f(a, some x in s)`) is not found.
pub fn keyword_spans(text: &str) -> Vec<std::ops::Range<usize>> {
    let tokens = tokens_of(text);
    let mut found = Vec::new();
    let range = |t: &Token| t.span.start as usize..t.span.end as usize;
    for index in 1..tokens.len() {
        if tokens[index].tok != Tok::KwFor || tokens[index - 1].tok != Tok::LBracket {
            continue;
        }
        found.push(range(&tokens[index]));
        let mut depth = 0usize;
        // The start of the qualifier being read, and whether its `in` is seen.
        let mut start = Some(index + 1);
        let mut seen_in = false;
        for i in index + 1..tokens.len() {
            if let Some(from) = start.take() {
                seen_in = false;
                if matches!(&tokens[from].tok, Tok::Lower(w) if w == "some")
                    && tokens.get(from + 1).is_some_and(|t| t.tok != Tok::KwIn)
                {
                    found.push(range(&tokens[from]));
                }
            }
            match tokens[i].tok {
                Tok::LParen | Tok::LBracket | Tok::LBrace | Tok::InterpOpen => depth += 1,
                Tok::RParen | Tok::RBracket | Tok::RBrace | Tok::InterpClose => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                }
                Tok::Comma if depth == 0 => start = Some(i + 1),
                Tok::FatArrow if depth == 0 => break,
                Tok::KwIn if depth == 0 && !seen_in => {
                    seen_in = true;
                    found.push(range(&tokens[i]));
                }
                _ => {}
            }
        }
    }
    found.sort_by_key(|r| r.start);
    found.dedup();
    found
}

fn tokens_of(text: &str) -> Vec<Token> {
    let mut sources = SourceMap::new();
    let id = sources.add("hover", "");
    lex_recovering(id, text).tokens
}

/// The comprehension whose `for` is `tokens[index]`: its range and calls.
fn expansion(
    text: &str,
    tokens: &[Token],
    index: usize,
    is_container: IsContainer,
) -> Option<(std::ops::Range<usize>, String)> {
    if index == 0 || tokens[index - 1].tok != Tok::LBracket {
        return None;
    }
    let (qualifiers, result, close) = split(text, tokens, index + 1, is_container)?;
    let mut calls = String::new();
    nest(&qualifiers, &result, 0, &mut calls)?;
    let range = tokens[index - 1].span.start as usize..tokens[close].span.end as usize;
    Some((range, calls))
}

/// The text of `tokens[from..to]`, on one line.
fn words(text: &str, tokens: &[Token]) -> String {
    match (tokens.first(), tokens.last()) {
        (Some(first), Some(last)) => text[first.span.start as usize..last.span.end as usize]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
        _ => String::new(),
    }
}

/// The qualifiers and the result of the comprehension whose tokens start at
/// `from` (just after its `for`), up to its closing `]`.
fn split(
    text: &str,
    tokens: &[Token],
    from: usize,
    is_container: IsContainer,
) -> Option<(Vec<Qualifier>, Result, usize)> {
    let mut depth = 0usize;
    let mut pieces: Vec<&[Token]> = Vec::new();
    let mut piece = from;
    let mut result = None;
    for (i, token) in tokens.iter().enumerate().skip(from) {
        match token.tok {
            Tok::LParen | Tok::LBracket | Tok::LBrace | Tok::InterpOpen => depth += 1,
            Tok::RParen | Tok::RBrace | Tok::InterpClose => depth = depth.checked_sub(1)?,
            Tok::RBracket if depth == 0 => {
                let a = result?;
                let (qualifiers, result) = finish(text, &pieces, &tokens[a..i], is_container)?;
                return Some((qualifiers, result, i));
            }
            Tok::RBracket => depth -= 1,
            Tok::Comma if depth == 0 && result.is_none() => {
                pieces.push(&tokens[piece..i]);
                piece = i + 1;
            }
            Tok::FatArrow if depth == 0 && result.is_none() => {
                pieces.push(&tokens[piece..i]);
                result = Some(i + 1);
                piece = i + 1;
            }
            _ => {}
        }
    }
    None
}

/// The result: its text, and whether it is a spread, `=> ..e`, with `e`'s.
struct Result {
    text: String,
    spread: bool,
}

/// Reads `pieces` (the qualifiers) and the result tokens up to the `]`.
fn finish(
    text: &str,
    pieces: &[&[Token]],
    result: &[Token],
    is_container: IsContainer,
) -> Option<(Vec<Qualifier>, Result)> {
    let mut qualifiers = Vec::new();
    for piece in pieces {
        qualifiers.push(match piece.first()?.tok {
            Tok::KwLet => Qualifier::Let(words(text, piece)),
            Tok::KwIf => Qualifier::Guard(words(text, &piece[1..])),
            _ => {
                let some = matches!(&piece[0].tok, Tok::Lower(w) if w == "some")
                    && piece.get(1).is_some_and(|t| t.tok != Tok::KwIn);
                let from = usize::from(some);
                let at = piece.iter().position(|t| t.tok == Tok::KwIn)?;
                let from_list = &piece[at + 1..];
                let written = words(text, from_list);
                let source = match (is_container(from_list), from_list) {
                    (true, [_]) => format!("{written}.toList"),
                    (true, _) => format!("({written}).toList"),
                    (false, _) => written,
                };
                Qualifier::Generator {
                    pattern: words(text, &piece[from..at]),
                    source,
                    some,
                }
            }
        });
    }
    if !matches!(qualifiers.first(), Some(Qualifier::Generator { .. })) {
        return None;
    }
    let spread = result.first().is_some_and(|t| t.tok == Tok::DotDot);
    let result = Result {
        text: words(text, &result[usize::from(spread)..]),
        spread,
    };
    Some((qualifiers, result))
}

/// Generators nested deeper than this are not shown: the text indents each
/// one further, and a comprehension has one generator per comma in its
/// source, so its length is not bounded by the parser's nesting limit.
const MAX_SHOWN_GENERATORS: usize = 64;

/// Writes the calls for `qualifiers` around `result`, as `nest` in
/// `stitchwort_syntax::lower::comprehension` builds them.
fn nest(qualifiers: &[Qualifier], result: &Result, indent: usize, out: &mut String) -> Option<()> {
    // Depth: `indent` counts the generators entered, and stops at `MAX_SHOWN_GENERATORS`.
    if indent >= MAX_SHOWN_GENERATORS {
        return None;
    }
    let Some(Qualifier::Generator {
        pattern,
        source,
        some,
    }) = qualifiers.first()
    else {
        return None;
    };
    let next = qualifiers[1..]
        .iter()
        .position(|q| matches!(q, Qualifier::Generator { .. }))
        .map_or(qualifiers.len(), |i| i + 1);
    let (mids, inner) = (&qualifiers[1..next], &qualifiers[next..]);
    // A spread's last generator is a `flatMap`, as an earlier one is.
    let last = inner.is_empty() && !result.spread;
    let guarded = mids.iter().any(|q| matches!(q, Qualifier::Guard(_)));
    let failure = if last { "None" } else { "[]" };
    let pad = "  ".repeat(indent + 1);
    let function = match (last, *some || guarded) {
        (true, false) => "Std.List.map",
        (true, true) => "Std.List.filterMap",
        (false, _) => "Std.List.flatMap",
    };
    out.push_str(&format!("{function} ({source})"));
    let plain = pattern
        .chars()
        .all(|c| c.is_alphanumeric() || c == '_' || c == '\'');
    // A guard straight after a `some` generator is its alternative's.
    let (alternative_guard, mids) = match (some, mids.first()) {
        (true, Some(Qualifier::Guard(cond))) => (format!(" if {cond}"), &mids[1..]),
        _ => (String::new(), mids),
    };
    let later_guard = mids.iter().any(|q| matches!(q, Qualifier::Guard(_)));
    // `match some` supplies the `Some` and the failing case itself.
    let sugar = *some && last && !later_guard;
    out.push_str(&match (*some, plain) {
        (false, true) => format!(" ({pattern} =>\n{pad}"),
        (false, false) => format!(" (({pattern}) =>\n{pad}"),
        (true, _) if sugar => format!(" (match some | {pattern}{alternative_guard} =>\n{pad}"),
        (true, _) => format!(" (match | {pattern}{alternative_guard} =>\n{pad}"),
    });
    let mut body = if last {
        if sugar || !(*some || guarded) {
            result.text.clone()
        } else {
            format!("Some ({})", result.text)
        }
    } else if inner.is_empty() {
        result.text.clone()
    } else {
        let mut deeper = String::new();
        nest(inner, result, indent + 1, &mut deeper)?;
        deeper
    };
    for mid in mids.iter().rev() {
        body = match mid {
            Qualifier::Let(line) => format!("{line}; {body}"),
            Qualifier::Guard(cond) => format!("if {cond} then ({body}) else {failure}"),
            Qualifier::Generator { .. } => return None,
        };
    }
    if *some && !sugar {
        body.push_str(&format!(" | _ => {failure}"));
    }
    out.push_str(&body);
    out.push(')');
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shown(text: &str) -> String {
        let character = text.find("for").unwrap() as u32 + 1;
        hover_with(text, 0, character, &|_| false).unwrap().markdown
    }

    #[test]
    fn keywords_of_a_comprehension_only() {
        fn words(text: &str) -> Vec<&str> {
            keyword_spans(text).into_iter().map(|r| &text[r]).collect()
        }
        assert_eq!(
            words("[for x in xs, some y in f x, if x < 2 => y]"),
            ["for", "in", "some", "in"]
        );
        assert_eq!(words("[for some in xs => some]"), ["for", "in"]);
        assert_eq!(words("f(a, some x in s)"), Vec::<&str>::new());
    }

    #[test]
    fn a_plain_generator_is_a_map() {
        assert!(shown("[for x in xs => x + 1]").contains("Std.List.map (xs) (x =>\n  x + 1)"));
    }

    #[test]
    fn two_generators_and_a_guard() {
        let hover = shown("[for x in xs, y in ys, if x < y => (x, y)]");
        assert!(hover.contains("Std.List.flatMap (xs) (x =>"), "{hover}");
        assert!(hover.contains("Std.List.filterMap (ys) (y =>"), "{hover}");
        assert!(hover.contains("if x < y then"), "{hover}");
        assert!(hover.contains("Some ((x, y))"), "{hover}");
    }

    #[test]
    fn a_spread_result_is_a_flat_map() {
        let hover = shown("[for x in xs, if x > 0 => ..f x]");
        assert!(
            hover.contains("Std.List.flatMap (xs) (x =>\n  if x > 0 then (f x) else [])"),
            "{hover}"
        );
    }

    #[test]
    fn not_on_a_for_there_is_nothing() {
        assert!(hover_with("[for x in xs => x]", 0, 10, &|_| false).is_none());
        assert!(hover_with("for x in xs", 0, 1, &|_| false).is_none());
    }
}
