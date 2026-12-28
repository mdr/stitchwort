//! The names that a program's file with a syntax error seems to declare, and
//! doesn't, so that a use of one leads to the syntax error, rather than to a
//! library's declaration of the same name (SW-8851).

use std::collections::BTreeSet;

use stitchwort_syntax::ast::{FailedKind, Module};
use stitchwort_syntax::{Diagnostic, FileId, Span};

use crate::Elaborator;
use crate::project::declared_in;

/// The names that file `file`, whose `text` has a syntax error and gave
/// `module`, seems to declare and doesn't, each with where it is written: those
/// of the declarations the parser gave up on, and the second word of any line
/// at the margin, for a declaration it didn't take for one (`typ Short`).
pub fn lost_names(module: &Module, file: FileId, text: &str) -> Vec<(String, Span)> {
    let declared: BTreeSet<String> = (declared_in(module).into_iter())
        .map(|(name, _)| name)
        .collect();
    let refused = (module.failed.iter())
        .filter(|failed| failed.kind != FailedKind::Test)
        .map(|failed| (failed.name.text.clone(), failed.name.span));
    let mut start = 0;
    let mut headers = Vec::new();
    for line in text.split_inclusive('\n') {
        headers.extend(header_name(line).map(|(at, name)| {
            let from = start + at;
            let span = Span {
                file,
                start: from as u32,
                end: (from + name.len()) as u32,
            };
            (name.to_string(), span)
        }));
        start += line.len();
    }
    (refused.chain(headers))
        .filter(|(name, _)| !declared.contains(name))
        .collect()
}

/// The second word of `line`, and where it starts, if the line starts at the
/// margin with a word that may be a declaration's keyword, right or misspelt,
/// and the second is a name.
fn header_name(line: &str) -> Option<(usize, &str)> {
    let first = line.split_whitespace().next()?;
    if !line.starts_with(first)
        || !first.chars().all(char::is_alphabetic)
        || matches!(first, "import" | "namespace" | "test")
    {
        return None;
    }
    let rest = line[first.len()..].trim_start();
    let word = rest.split_whitespace().next()?.trim_end_matches(':');
    let name = word.starts_with(char::is_alphabetic)
        && (word.chars()).all(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '.'));
    name.then_some((line.len() - rest.len(), word))
}

impl Elaborator {
    /// `d`, the error for `name`, which means nothing here, led to the syntax
    /// error that lost it: where a file of this namespace, or else of another
    /// that this file could import from, seems to declare it.
    pub(crate) fn lost_to_a_syntax_error(&self, name: &str, d: &Diagnostic) -> Option<Diagnostic> {
        if self.unit.loading_prelude {
            return None;
        }
        let own = self.current_namespace().unwrap_or_default();
        let (namespace, lost, at) = self
            .session
            .project
            .lost_name(own, name, &|namespace| self.brings(namespace))?;
        let whose = match namespace == own {
            true => "this namespace".to_string(),
            false => format!("`{namespace}`"),
        };
        Some(
            d.clone()
                .with_label(
                    at,
                    format!("`{lost}` is written here, in what didn't parse"),
                )
                .with_note(format!(
                    "{whose} has a syntax error, and seems to declare `{lost}`: fix that error \
                     first"
                )),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::header_name;

    #[test]
    fn a_header_is_a_word_at_the_margin_and_a_name() {
        for (line, name) in [
            ("typ Short where\n", Some((4, "Short"))),
            ("theorm  Shop.total: 1 = 1", Some((8, "Shop.total"))),
            ("def [beats] (n: Nat): Nat := n", None),
            ("  def inside: Nat := 1", None),
            ("import Std (Map)", None),
            ("-- a comment", None),
            ("type", None),
            ("", None),
        ] {
            assert_eq!(header_name(line), name, "{line}");
        }
    }
}
