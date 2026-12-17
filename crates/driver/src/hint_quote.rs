//! The hints that show a rewrite (`L-COMPREHENSION`, `L-ARROW-LIST`,
//! `L-TO-SET`, `L-IS-EMPTY`, `L-OPTION-MAP`, `L-OR-FAIL`, `L-BOOL-COMPARE`
//! and `L-RANGE`), made to quote the program's own names and expressions. The elaborator
//! reports them with template pieces (`[for p in xs, q in ys => e]`) since
//! it never sees source text; the driver, which has it, replaces the
//! template with the rewrite of the written code. Where a piece can't be
//! moved faithfully (a comment in it, a layout that depends on its column,
//! a `let` between the arrows, a pattern that isn't a name) the template
//! stays.

use stitchwort_elab::lint::{
    ARROW_LIST, BOOL_COMPARE, COMPREHENSION, IS_EMPTY, OPTION_MAP, OR_FAIL, RANGE, TO_SET,
};
use stitchwort_elab::lint_comprehension::layout_free;
use stitchwort_syntax::ast::{BIND, Expr};
use stitchwort_syntax::{Diagnostic, FileId, Span};

use crate::fixes::{
    bracket_range, comprehension_text, generator_source, lint_new_text, on_one_line,
};

/// Rewrites the template in each `L-COMPREHENSION` and `L-ARROW-LIST` hint
/// among `diagnostics`; `text` is the text of a file.
pub fn quote_hints<'a>(diagnostics: &mut [Diagnostic], text: impl Fn(FileId) -> Option<&'a str>) {
    for d in diagnostics.iter_mut() {
        if ![
            COMPREHENSION,
            ARROW_LIST,
            TO_SET,
            IS_EMPTY,
            OPTION_MAP,
            OR_FAIL,
            BOOL_COMPARE,
            RANGE,
        ]
        .contains(&d.code)
        {
            continue;
        }
        let Some(span) = d.labels.first().map(|l| l.span) else {
            continue;
        };
        let Some(file) = text(span.file) else {
            continue;
        };
        let (from, to) = (span.start as usize, span.end as usize);
        if d.code != COMPREHENSION && d.code != ARROW_LIST {
            quote_rewrite(d, file, from, to);
            continue;
        }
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

/// Words a hint whose fix rewrites the code at `from..to` with the code as
/// written and its rewrite; the template stays if either is not on one
/// line, or the fix can't be made.
fn quote_rewrite(d: &mut Diagnostic, file: &str, from: usize, to: usize) {
    let Some(new) = lint_new_text(file, d.code, from, to) else {
        return;
    };
    let Some((a, b)) = bracket_range(file, from, to) else {
        return;
    };
    let old = file[a..b].trim();
    // The matches' messages don't repeat the whole `match`.
    let quotes_old = !matches!(d.code, OPTION_MAP | OR_FAIL);
    if new.contains('\n') || quotes_old && old.contains('\n') {
        return;
    }
    let label = format!("write `{new}`");
    d.message = match d.code {
        TO_SET => format!("write `{new}` for `{old}`"),
        IS_EMPTY => format!("`{old}` walks the whole list: write `{new}`"),
        OPTION_MAP => format!("this `match` on an `Option` is `{new}`"),
        OR_FAIL => {
            let ty = if d.message.contains("`Result`") {
                "a `Result`"
            } else {
                "an `Option`"
            };
            format!("this `match` on {ty} is `{new}`")
        }
        BOOL_COMPARE if old.starts_with("if") => {
            format!("`{old}` gives the two `Bool` literals: write `{new}`")
        }
        BOOL_COMPARE => format!("`{old}` compares a `Bool` with a literal: write `{new}`"),
        _ => format!("write `{old}` as the range `{new}`"),
    };
    d.labels[0].message = label;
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

    /// The hint `code` made for the code at `needle` in `text`, after
    /// quoting: its message and its label's.
    fn hint(code: &'static str, text: &str, needle: &str, template: &str) -> (String, String) {
        let from = text.find(needle).unwrap();
        let span = Span {
            file: FileId::SCRATCH,
            start: from as u32,
            end: (from + needle.len()) as u32,
        };
        let mut d = Diagnostic::hint(code, template.to_string()).with_label(span, "template");
        quote_hints(std::slice::from_mut(&mut d), |_| Some(text));
        let d = d.into_data();
        (d.message, d.labels[0].message.clone())
    }

    #[test]
    fn to_set_and_is_empty_quote_the_code() {
        let (m, l) = hint(
            TO_SET,
            "def a := Set.fromList (f x)\n",
            "Set.fromList (f x)",
            "t",
        );
        assert_eq!(m, "write `(f x).toSet` for `Set.fromList (f x)`");
        assert_eq!(l, "write `(f x).toSet`");
        let (m, l) = hint(IS_EMPTY, "def a := ys.length == 0\n", "ys.length == 0", "t");
        assert_eq!(
            m,
            "`ys.length == 0` walks the whole list: write `ys.isEmpty`"
        );
        assert_eq!(l, "write `ys.isEmpty`");
    }

    #[test]
    fn bool_compare_and_range_quote_the_code() {
        let (m, l) = hint(BOOL_COMPARE, "def a := ok == False\n", "ok == False", "t");
        assert_eq!(
            m,
            "`ok == False` compares a `Bool` with a literal: write `!ok`"
        );
        assert_eq!(l, "write `!ok`");
        let text = "def a := if c then True else False\n";
        let (m, _) = hint(BOOL_COMPARE, text, "if c then True else False", "t");
        assert_eq!(
            m,
            "`if c then True else False` gives the two `Bool` literals: write `c`"
        );
        let (m, l) = hint(
            RANGE,
            "def a := List.range 1 (n + 1)\n",
            "List.range 1 (n + 1)",
            "t",
        );
        assert_eq!(m, "write `List.range 1 (n + 1)` as the range `1 ..= n`");
        assert_eq!(l, "write `1 ..= n`");
        let (m, l) = hint(
            RANGE,
            "def a := List.rangeFrom (e - s) s\n",
            "List.rangeFrom (e - s) s",
            "t",
        );
        assert_eq!(m, "write `List.rangeFrom (e - s) s` as the range `s ..< e`");
        assert_eq!(l, "write `s ..< e`");
        let text = "def a := List.rangeFrom (n - (s + 2)) (s + 2)\n";
        let (m, _) = hint(RANGE, text, "List.rangeFrom (n - (s + 2)) (s + 2)", "t");
        assert_eq!(
            m,
            "write `List.rangeFrom (n - (s + 2)) (s + 2)` as the range `s + 2 ..< n`"
        );
    }

    #[test]
    fn matches_quote_their_rewrite() {
        let option = "def a (o: Option Nat) :=\n  match o with\n  | None => None\n  | Some x => Some (x + 1)\n";
        let from = option.find("match").unwrap();
        let needle = &option[from..option.len() - 1];
        let (m, l) = hint(
            OPTION_MAP,
            option,
            needle,
            "this `match` on an `Option` is `.map`",
        );
        assert_eq!(m, "this `match` on an `Option` is `o.map (x => x + 1)`");
        assert_eq!(l, "write `o.map (x => x + 1)`");
        // A tuple keeps its brackets: they are the tuple.
        let pair = "def a (o: Option Nat) :=\n  match o with\n  | None => None\n  | Some x => Some (x, x)\n";
        let from = pair.find("match").unwrap();
        let (m, _) = hint(OPTION_MAP, pair, &pair[from..pair.len() - 1], "t");
        assert_eq!(m, "this `match` on an `Option` is `o.map (x => (x, x))`");
        let result = "def a (r: Result Nat Text) :=\n  match r with\n  | Ok x => x\n  | Err e => Fail.fail e\n";
        let from = result.find("match").unwrap();
        let (m, _) = hint(
            OR_FAIL,
            result,
            &result[from..result.len() - 1],
            "this `match` on a `Result` is `.orFail`",
        );
        assert_eq!(m, "this `match` on a `Result` is `r.orFail`");
    }

    #[test]
    fn a_hint_the_fix_cannot_rewrite_keeps_its_template() {
        let (m, l) = hint(
            IS_EMPTY,
            "def a := ys.length == 1\n",
            "ys.length == 1",
            "template",
        );
        assert_eq!((m.as_str(), l.as_str()), ("template", "template"));
    }

    #[test]
    fn a_let_between_the_arrows_keeps_the_template() {
        let text = "def f: Nat :=\n  let x <- xs\n  let n := x + 1\n  [n]\n";
        assert_eq!(quoted(text, "x <-"), None);
    }
}
