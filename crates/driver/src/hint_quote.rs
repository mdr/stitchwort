//! The hints that show a rewrite (`L-COMPREHENSION`, `L-ARROW-LIST`),
//! made to quote the program's own names and expressions. The elaborator
//! reports them with template pieces (`[for p in xs, q in ys => e]`) since
//! it never sees source text; the driver, which has it, replaces the
//! template with the rewrite of the written code. Where a piece can't be
//! moved faithfully (a comment in it, a layout that depends on its column,
//! a `let` between the arrows, a pattern that isn't a name) the template
//! stays.

use stitchwort_elab::lint::{ARROW_LIST, COMPREHENSION};
use stitchwort_elab::lint_comprehension::layout_free;
use stitchwort_syntax::ast::{BIND, Expr};
use stitchwort_syntax::{Diagnostic, FileId, Span};

use crate::fixes::{bracket_range, comprehension_text, generator_source, on_one_line};

/// Rewrites the template in each `L-COMPREHENSION` and `L-ARROW-LIST` hint
/// among `diagnostics`; `text` is the text of a file.
pub fn quote_hints<'a>(diagnostics: &mut [Diagnostic], text: impl Fn(FileId) -> Option<&'a str>) {
    for d in diagnostics.iter_mut() {
        if d.code != COMPREHENSION && d.code != ARROW_LIST {
            continue;
        }
        let Some(span) = d.labels.first().map(|l| l.span) else {
            continue;
        };
        let Some(file) = text(span.file) else {
            continue;
        };
        let (from, to) = (span.start as usize, span.end as usize);
        let written = if d.code == COMPREHENSION {
            comprehension_text(file, from, to)
        } else {
            arrow_list_text(file, from, to)
        };
        let Some(written) = written else {
            continue;
        };
        if d.code == COMPREHENSION {
            d.message =
                format!("this nest of `flatMap`s is a list comprehension: write `{written}`");
            d.labels[0].message = format!("write `{written}`, without the lambdas");
        } else {
            d.message = format!(
                "this block reads a `List` with `<-`; a list comprehension says it directly: `{written}`"
            );
            d.labels[0].message = format!("could be `{written}`");
        }
    }
}

/// The comprehension the block of `<-` lines at `from..to` is: each arrow a
/// generator, each `if c then … else []` after them a guard, and the last
/// line `[e]` the result or another list a spread result.
fn arrow_list_text(text: &str, from: usize, to: usize) -> Option<String> {
    // The block's span starts at the first arrow's pattern, after its `let`.
    let before = text.get(..from)?.trim_end();
    let from = match before.strip_suffix("let") {
        Some(rest) if rest.is_empty() || rest.ends_with(char::is_whitespace) => before.len() - 3,
        _ => from,
    };
    let (from, to) = bracket_range(text, from, to)?;
    let line_start = text[..from].rfind('\n').map_or(0, |i| i + 1);
    let pad: String = text[line_start..from].chars().map(|_| ' ').collect();
    // A block of `let` lines parses only as a definition's body.
    let header = "def block: Unit :=\n";
    let padded = format!("{header}{pad}{}", text.get(from..to)?);
    let mut sources = stitchwort_syntax::SourceMap::new();
    let file = sources.add("fix", padded.clone());
    let module = stitchwort_syntax::parse_module(file, &padded).ok()?;
    let expr = module.decls.iter().find_map(|d| match d {
        stitchwort_syntax::ast::Decl::Equation { rhs, .. } => rhs.as_ref(),
        _ => None,
    })?;
    let written = |span: Span, layout_free: bool| {
        let (a, b) = bracket_range(&padded, span.start as usize, span.end as usize)?;
        on_one_line(padded.get(a..b)?, layout_free)
    };
    let mut parts = Vec::new();
    let mut at = expr;
    while let Expr::App(head, function) = at
        && let Expr::Field(source, field, _) = &**head
        && field.text == BIND
        && let Expr::Lam(names, body, _) = &**function
        && let [name] = &names[..]
        && !name.text.starts_with('%')
    {
        let source_text = generator_source(source, written(source.span(), layout_free(source))?);
        parts.push(format!("{} in {source_text}", written(name.span, true)?));
        at = body;
    }
    if parts.is_empty() {
        return None;
    }
    while let Expr::If {
        binder: None,
        cond,
        then,
        otherwise,
        ..
    } = at
        && matches!(&**otherwise, Expr::List(items, _) if items.is_empty())
    {
        parts.push(format!("if {}", written(cond.span(), layout_free(cond))?));
        at = then;
    }
    let result = match at {
        Expr::List(items, _)
            if let [item] = &items[..]
                && !matches!(item, Expr::Spread(..)) =>
        {
            written(item.span(), layout_free(item))?
        }
        // A `let` line between the arrows, or before the last, has no
        // generator to be.
        Expr::Let { .. } => return None,
        other => format!("..{}", written(other.span(), layout_free(other))?),
    };
    Some(format!("[for {} => {result}]", parts.join(", ")))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn quoted(text: &str, needle: &str) -> Option<String> {
        let from = text.find(needle)?;
        arrow_list_text(text, from, text.len() - 1)
    }

    #[test]
    fn arrows_quote_their_names_and_guard() {
        let text = "def f (xs: List Nat): List Nat :=\n  let low <- xs\n  let high <- xs.reverse\n  if low < high then [(low, high)] else []\n";
        assert_eq!(
            quoted(text, "low <-").as_deref(),
            Some("[for low in xs, high in xs.reverse, if low < high => (low, high)]")
        );
    }

    #[test]
    fn a_single_result_and_a_spread_result() {
        let single = "def f: Nat :=\n  let item <- items\n  [item.size]\n";
        assert_eq!(
            quoted(single, "item <-").as_deref(),
            Some("[for item in items => item.size]")
        );
        let spread = "def f: Nat :=\n  let x <- xs\n  List.replicate x x\n";
        assert_eq!(
            quoted(spread, "x <-").as_deref(),
            Some("[for x in xs => ..List.replicate x x]")
        );
    }

    #[test]
    fn a_let_between_the_arrows_keeps_the_template() {
        let text = "def f: Nat :=\n  let x <- xs\n  let n := x + 1\n  [n]\n";
        assert_eq!(quoted(text, "x <-"), None);
    }
}
