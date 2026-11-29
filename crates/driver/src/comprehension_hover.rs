//! The hover on the `for` of a list comprehension: the calls it stands for
//! (docs/proposals/comprehensions.md §4.1), written out from the source's
//! pieces the way the lowering nests them, so goals, hovers and errors show
//! the library's functions and not the sugar (D3796).
//!
//! It reads the editor's tokens, not a syntax tree, so it also answers in a
//! file that doesn't parse as a whole yet.

use stitchwort_syntax::{SourceMap, Tok, Token, lex_recovering};

use crate::at::{Hover, offset_at, position_at};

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
pub fn hover_for(text: &str, line: u32, character: u32) -> Option<Hover> {
    let at = offset_at(text, line, character);
    let mut sources = SourceMap::new();
    let id = sources.add("hover", "");
    let tokens = lex_recovering(id, text).tokens;
    let range = |t: &Token| t.span.start as usize..t.span.end as usize;
    let index = tokens
        .iter()
        .position(|t| t.tok == Tok::KwFor && range(t).start <= at && at <= range(t).end)?;
    if index == 0 || tokens[index - 1].tok != Tok::LBracket {
        return None;
    }
    let (qualifiers, result) = split(text, &tokens, index + 1)?;
    let mut calls = String::new();
    nest(&qualifiers, &result, 0, &mut calls)?;
    let (start_line, start_col) = position_at(text, range(&tokens[index]).start);
    let (end_line, end_col) = position_at(text, range(&tokens[index]).end);
    Some(Hover {
        range: [start_line, start_col, end_line, end_col],
        markdown: format!(
            "```stitchwort\n{calls}\n```\nA list comprehension: it stands for these calls."
        ),
    })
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
fn split(text: &str, tokens: &[Token], from: usize) -> Option<(Vec<Qualifier>, String)> {
    let mut depth = 0usize;
    let mut pieces: Vec<&[Token]> = Vec::new();
    let mut piece = from;
    let mut result = None;
    for (i, token) in tokens.iter().enumerate().skip(from) {
        match token.tok {
            Tok::LParen | Tok::LBracket | Tok::LBrace | Tok::InterpOpen => depth += 1,
            Tok::RParen | Tok::RBrace | Tok::InterpClose => depth = depth.checked_sub(1)?,
            Tok::RBracket if depth == 0 => {
                let (a, b) = result?;
                return finish(text, &pieces, &tokens[a..b]);
            }
            Tok::RBracket => depth -= 1,
            Tok::Comma if depth == 0 && result.is_none() => {
                pieces.push(&tokens[piece..i]);
                piece = i + 1;
            }
            Tok::FatArrow if depth == 0 && result.is_none() => {
                pieces.push(&tokens[piece..i]);
                result = Some((i + 1, tokens.len()));
                piece = i + 1;
            }
            _ => {}
        }
    }
    None
}

/// Reads `pieces` (the qualifiers) and the result tokens up to the `]`.
fn finish(text: &str, pieces: &[&[Token]], result: &[Token]) -> Option<(Vec<Qualifier>, String)> {
    let end = result.iter().position(|t| t.tok == Tok::RBracket)?;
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
                Qualifier::Generator {
                    pattern: words(text, &piece[from..at]),
                    source: words(text, &piece[at + 1..]),
                    some,
                }
            }
        });
    }
    if !matches!(qualifiers.first(), Some(Qualifier::Generator { .. })) {
        return None;
    }
    Some((qualifiers, words(text, &result[..end])))
}

/// Writes the calls for `qualifiers` around `result`, as `nest` in
/// `stitchwort_syntax::lower::comprehension` builds them.
fn nest(qualifiers: &[Qualifier], result: &str, indent: usize, out: &mut String) -> Option<()> {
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
    let last = inner.is_empty();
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
    out.push_str(&match (*some, plain) {
        (false, true) => format!(" ({pattern} =>\n{pad}"),
        (false, false) => format!(" (match | {pattern} =>\n{pad}"),
        (true, _) => format!(" (match some | {pattern} =>\n{pad}"),
    });
    let mut body = String::new();
    for mid in mids {
        match mid {
            Qualifier::Let(line) => body.push_str(&format!("{line}\n{pad}")),
            Qualifier::Guard(cond) => body.push_str(&format!("if {cond} then\n{pad}")),
            Qualifier::Generator { .. } => return None,
        }
    }
    if last {
        let wrapped = if *some || guarded {
            format!("Some ({result})")
        } else {
            result.to_string()
        };
        body.push_str(&wrapped);
    } else {
        nest(inner, result, indent + 1, &mut body)?;
    }
    // Each guard's else branch, innermost last.
    for mid in mids.iter().rev() {
        if matches!(mid, Qualifier::Guard(_)) {
            body.push_str(&format!("\n{pad}else {failure}"));
        }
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
        hover_for(text, 0, character).unwrap().markdown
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
    fn not_on_a_for_there_is_nothing() {
        assert!(hover_for("[for x in xs => x]", 0, 10).is_none());
        assert!(hover_for("for x in xs", 0, 1).is_none());
    }
}
