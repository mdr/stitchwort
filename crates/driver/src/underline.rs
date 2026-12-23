//! Widens an underline that stops inside brackets its expression opened.

use stitchwort_syntax::{Diagnostic, FileId, Tok, lex};

/// A recursive call's span ends at its last argument's, inside the brackets
/// written around that argument, so `f (g (x + 1))` is underlined up to
/// `x + 1`. Extends each `E-TERMINATION` label over the closing brackets of
/// what it opened; `text` is the text of a file.
pub fn close_termination_labels<'a>(
    diagnostics: &mut [Diagnostic],
    text: impl Fn(FileId) -> Option<&'a str>,
) {
    for d in diagnostics.iter_mut() {
        if d.code != "E-TERMINATION" {
            continue;
        }
        for label in &mut d.labels {
            let span = &mut label.span;
            let Some(Ok(tokens)) = text(span.file).map(|t| lex(span.file, t)) else {
                continue;
            };
            let mut open = 0usize;
            for token in tokens.iter().skip_while(|t| t.span.start < span.start) {
                let inside = token.span.start < span.end;
                match token.tok {
                    Tok::LParen | Tok::LBracket | Tok::LBrace => open += 1,
                    Tok::RParen | Tok::RBracket | Tok::RBrace if open > 0 => {
                        open -= 1;
                        if !inside {
                            span.end = token.span.end;
                        }
                    }
                    _ if !inside => break,
                    _ => {}
                }
                if !inside && open == 0 {
                    break;
                }
            }
        }
    }
}
