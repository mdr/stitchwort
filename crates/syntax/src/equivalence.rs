//! Comparing syntax trees without their positions: a converted source must
//! parse to the tree the old declaration syntax read from the original
//! (docs/proposals/declaration-syntax.md §5.4, layer 8). For the parser's
//! tests, and for the converter's.
//!
//! Spans are left out, and so is the marker saying an equation was an arm
//! ([`Decl::Equation`]'s `arm`), which the old syntax never set, and the
//! hint's list of redundant brackets, which depends on the spacing of the
//! text (`f(x)` against `f (x)`) and leaves no trace in the declarations.
//! Nor does it matter how a type with attributes is spaced: [`Module::attributed`] keeps
//! its source and where it starts, and the type itself is a declaration.

use crate::SourceMap;
use crate::ast::{CHAIN, Decl, Module};
use crate::parser::{DEFAULT_STACK, parse_module_within};
use crate::source::{HIDE_SPANS, SPANS_FROM};

/// `module` printed without spans, arm markers, redundant-bracket notes or
/// the source kept for types with attributes:
/// two modules mean the same to everything after the parser when these are
/// equal.
pub fn shape(module: &Module) -> String {
    let mut module = module.clone();
    module.redundant_brackets.clear();
    module.attributed.clear();
    for decl in &mut module.decls {
        if let Decl::Equation { arm, .. } = decl {
            *arm = None;
        }
    }
    // Not `{:#?}`: that indents each line by its depth, and a tuple is as deep
    // as it is long, so a type of 1,000 components took 40 s to print.
    value_shape(&module)
}

/// `value` (a declaration, its equations, a file's imports) printed
/// without spans, as [`shape`] prints a module: two values with the same
/// shape are written the same, wherever they are in their files. For the
/// check cache's proof records, whose key leaves positions out.
pub fn value_shape<T: std::fmt::Debug + ?Sized>(value: &T) -> String {
    let hidden = HIDE_SPANS.with(|h| h.replace(true));
    let text = format!("{value:?}");
    HIDE_SPANS.with(|h| h.set(hidden));
    renumber_chains(&text)
}

/// `value`'s debug output with each span in `file` from `origin` on
/// printed as offsets from `origin`: two values with the same layout are
/// written the same, with the same text between their tokens but for
/// comments and spacing, wherever they start. For the check cache's proof
/// records, which keep positions relative to their theorem.
pub fn value_layout<T: std::fmt::Debug + ?Sized>(
    value: &T,
    file: crate::source::FileId,
    origin: u32,
) -> String {
    let from = SPANS_FROM.with(|s| s.replace(Some((file, origin))));
    let text = format!("{value:?}");
    SPANS_FROM.with(|s| s.set(from));
    renumber_chains(&text)
}

/// A chain of comparisons names its hidden binding by the middle
/// operand's offset ([`CHAIN`]), which moves with the text: number the
/// names by first appearance instead.
fn renumber_chains(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut seen: Vec<&str> = Vec::new();
    let mut rest = text;
    while let Some(at) = rest.find(CHAIN) {
        let (before, after) = rest.split_at(at + CHAIN.len());
        out.push_str(before);
        let digits = after.bytes().take_while(u8::is_ascii_digit).count();
        let (offset, tail) = after.split_at(digits);
        let index = seen.iter().position(|s| *s == offset).unwrap_or_else(|| {
            seen.push(offset);
            seen.len() - 1
        });
        out.push_str(&index.to_string());
        rest = tail;
    }
    out.push_str(rest);
    out
}

/// Parses `text` and gives its [`shape`], or the parse errors' messages.
pub fn parse_shape(text: &str) -> Result<String, String> {
    let mut sources = SourceMap::new();
    let file = sources.add("equivalence.sw", text);
    match parse_module_within(file, text, DEFAULT_STACK) {
        Ok(module) => Ok(shape(&module)),
        Err(errors) => Err(errors
            .iter()
            .map(|d| format!("{}: {}", d.code, d.message))
            .collect::<Vec<_>>()
            .join("\n")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tuple nests as deep as it is long: the text of its type once grew with
    /// the square of its length, and the time to print it faster (SW-9200).
    #[test]
    fn a_long_tuple_s_shape_grows_with_its_length() {
        let length = |components: usize| {
            let text = format!("def f (x: ({}Nat)): Nat := 0\n", "Nat, ".repeat(components));
            parse_shape(&text).unwrap().len()
        };
        let (short, long) = (length(100), length(400));
        assert!(long < 5 * short, "{short} then {long}");
    }
}
