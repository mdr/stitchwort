//! D3565: adjacent parameters of the same kind and the same type are
//! merged, `(a: Nat) (b: Nat)` into `(a b: Nat)`, in definition and theorem
//! headers, `∀` binders and lambdas (docs/proposals/formatter-style.md §4).
//! Adjacent bounded binders of a `∀` or an `∃` over the same range merge
//! the same way, `(a ∈ c) (b ∈ c)` into `(a b ∈ c)` (SW-6872).
//!
//! This is pass P4 of docs/proposals/fmt-passes.md §2: it returns the merges
//! as edits, which [`crate::passes::run`] applies and re-parses. The
//! compiler's tree keeps a group as one binder with several names; a type
//! that mentions a name of the group is never merged, since splitting
//! `(x y: P x)` would change which `x` the second type means.

use std::ops::Range;

use stitchwort_syntax::Tok;
use stitchwort_syntax::tree::{Element, Node, NodeKind, SyntaxFile};

use crate::passes::Edit;
use crate::printer::token_text_range;

/// A parameter in brackets, read from its node: `(a b: T)` or `[a: T]`.
struct Param {
    /// Its bracket: `(` or `[`.
    open: Tok,
    names: Vec<String>,
    /// The type's tokens' texts, to compare types by.
    ty: Vec<String>,
    /// The type's source text, from its first token to its last.
    ty_text: String,
    /// Its bytes in the source.
    range: Range<usize>,
}

/// Whether a comment sits inside the tokens `range` or after any of them.
/// A comment there stays put: no merge across or inside one.
fn commented(tree: &SyntaxFile, range: Range<usize>) -> bool {
    let trivia = tree.trivia();
    trivia[range.clone()].iter().any(|t| t.trailing.is_some())
        || trivia[range.start + 1..range.end]
            .iter()
            .any(|t| !t.leading.is_empty())
}

/// Reads a parameter that may be merged or split: names, a colon and a
/// type, no default, no `auto`, no attribute, and no comment inside.
fn param(tree: &SyntaxFile, text: &str, node: Node<'_>) -> Option<Param> {
    let tokens = tree.tokens();
    let range = node.token_range();
    if commented(tree, range.clone()) {
        return None;
    }
    let children: Vec<Element> = node.children().collect();
    let leaf_tok = |el: &Element| match el {
        Element::Leaf(leaf) => Some(&tokens[leaf.index()].tok),
        Element::Node(_) => None,
    };
    let open = leaf_tok(children.first()?)?.clone();
    let close = leaf_tok(children.last()?)?;
    if !matches!(
        (&open, close),
        (Tok::LParen, Tok::RParen) | (Tok::LBracket, Tok::RBracket)
    ) {
        return None;
    }
    let colon = children
        .iter()
        .position(|el| leaf_tok(el) == Some(&Tok::Colon))?;
    let mut names = Vec::new();
    for el in &children[1..colon] {
        match leaf_tok(el) {
            Some(Tok::Lower(name)) if name != "auto" => names.push(name.clone()),
            _ => return None,
        }
    }
    let ty_els = &children[colon + 1..children.len() - 1];
    if names.is_empty()
        || ty_els.is_empty()
        || ty_els
            .iter()
            .any(|el| matches!(el, Element::Node(n) if n.kind() == NodeKind::Default))
    {
        return None;
    }
    let first = match ty_els[0] {
        Element::Leaf(leaf) => leaf.index(),
        Element::Node(n) => n.token_range().start,
    };
    let last = range.end - 2;
    let ty = (first..=last)
        .map(|i| text[token_text_range(&tokens[i])].to_string())
        .collect();
    let ty_text = text[token_text_range(&tokens[first]).start..token_text_range(&tokens[last]).end]
        .to_string();
    let start = token_text_range(&tokens[range.start]).start;
    let end = token_text_range(&tokens[range.end - 1]).end;
    Some(Param {
        open,
        names,
        ty,
        ty_text,
        range: start..end,
    })
}

/// A bounded binder of a `∀` or `∃`, read from its node: `(a b ∈ c)`, or
/// `((a b: T) ∈ c)` with a written type.
struct Bounded {
    names: Vec<String>,
    /// The written type's tokens' texts and its source text, if any.
    ty: Option<(Vec<String>, String)>,
    /// `∈` or `in`, as written.
    keyword: String,
    /// The range's tokens' texts, to compare ranges by, and its source text.
    range_tokens: Vec<String>,
    range_text: String,
    /// Its bytes in the source.
    range: Range<usize>,
}

/// Reads a bounded binder that may be merged: names or one typed group
/// before the `∈`, and no comment inside.
fn bounded(tree: &SyntaxFile, text: &str, node: Node<'_>) -> Option<Bounded> {
    let tokens = tree.tokens();
    let range = node.token_range();
    if commented(tree, range.clone()) {
        return None;
    }
    let mut names = Vec::new();
    let mut ty = None;
    let mut keyword = None;
    for child in node.children().skip(1) {
        match child {
            Element::Leaf(leaf) => match &tokens[leaf.index()].tok {
                Tok::Lower(name) => names.push(name.clone()),
                Tok::KwIn => {
                    keyword = Some(leaf.index());
                    break;
                }
                _ => return None,
            },
            Element::Node(group) if group.kind() == NodeKind::LambdaParam && ty.is_none() => {
                let group = param(tree, text, group)?;
                if group.open != Tok::LParen {
                    return None;
                }
                names = group.names;
                ty = Some((group.ty, group.ty_text));
            }
            Element::Node(_) => return None,
        }
    }
    let keyword = keyword?;
    // The range runs from after the `∈` to before the closing `)`.
    let (first, last) = (keyword + 1, range.end - 2);
    if names.is_empty() || first > last || tokens[range.end - 1].tok != Tok::RParen {
        return None;
    }
    let range_tokens = (first..=last)
        .map(|i| text[token_text_range(&tokens[i])].to_string())
        .collect();
    let range_text = text
        [token_text_range(&tokens[first]).start..token_text_range(&tokens[last]).end]
        .to_string();
    Some(Bounded {
        names,
        ty,
        keyword: text[token_text_range(&tokens[keyword])].to_string(),
        range_tokens,
        range_text,
        range: token_text_range(&tokens[range.start]).start
            ..token_text_range(&tokens[range.end - 1]).end,
    })
}

/// Adjacent bounded binders of `node`, a `∀` or an `∃`, over the same
/// range and with the same written type (or none), merged: `(a ∈ c) (b ∈
/// c)` into `(a b ∈ c)`. The two are the same tree, since the compiler
/// lowers `(a b ∈ c)` to one binder and one premise per name, each with its
/// own copy of `c` under the binders before it (D3841), so the copies mean
/// what the separate ranges meant. Even so, a range or type that mentions a
/// name of the run is left apart, as for [`merge_parameters`]' groups, so
/// that a merged binder never reads as if its range came before its names.
fn merge_bounded(tree: &SyntaxFile, text: &str, node: Node<'_>, edits: &mut Vec<Edit>) {
    let mut run: Vec<Bounded> = Vec::new();
    let mut flush = |run: &mut Vec<Bounded>| {
        if run.len() >= 2 {
            let names: Vec<&str> = run
                .iter()
                .flat_map(|b| b.names.iter().map(String::as_str))
                .collect();
            let names = names.join(" ");
            let first = &run[0];
            let inner = match &first.ty {
                Some((_, ty)) => format!("({names}: {ty})"),
                None => names,
            };
            edits.push(Edit {
                range: first.range.start..run[run.len() - 1].range.end,
                text: format!("({inner} {} {})", first.keyword, first.range_text),
            });
        }
        run.clear();
    };
    for child in node.children() {
        let next = match child {
            Element::Node(n) if n.kind() == NodeKind::BoundedParam => bounded(tree, text, n),
            _ => None,
        };
        let Some(next) = next else {
            flush(&mut run);
            continue;
        };
        let joins = run.last().is_some_and(|last| {
            let mut names: Vec<&String> = run.iter().flat_map(|b| &b.names).collect();
            names.extend(&next.names);
            let ty_tokens = next.ty.iter().flat_map(|(ty, _)| ty);
            let mentions = next
                .range_tokens
                .iter()
                .chain(ty_tokens)
                .any(|t| names.contains(&t));
            last.ty.as_ref().map(|(ty, _)| ty) == next.ty.as_ref().map(|(ty, _)| ty)
                && last.range_tokens == next.range_tokens
                && text[last.range.end..next.range.start].trim().is_empty()
                && !mentions
        });
        if !joins {
            flush(&mut run);
        }
        run.push(next);
    }
    flush(&mut run);
}

fn bracket(open: &Tok) -> (&'static str, &'static str) {
    match open {
        Tok::LBracket => ("[", "]"),
        _ => ("(", ")"),
    }
}

/// Visits every node under `node`, children before their parent's next
/// sibling.
fn walk<'f>(node: Node<'f>, f: &mut impl FnMut(Node<'f>)) {
    f(node);
    for child in node.children() {
        if let Element::Node(child) = child {
            walk(child, f);
        }
    }
}

/// P4: the parameter groups in `text`, as edits, one per group made; empty
/// if there are none.
pub fn merge_parameters(tree: &SyntaxFile, text: &str) -> Vec<Edit> {
    let mut edits = Vec::new();
    for decl in tree.decls() {
        walk(decl, &mut |node| {
            if matches!(node.kind(), NodeKind::Forall | NodeKind::Exists) {
                merge_bounded(tree, text, node, &mut edits);
            }
            let kind = match node.kind() {
                NodeKind::Def | NodeKind::Theorem => NodeKind::Param,
                NodeKind::Forall | NodeKind::Exists | NodeKind::Lambda => NodeKind::LambdaParam,
                _ => return,
            };
            // Runs of adjacent parameters that merge, as (first, params).
            let mut run: Vec<Param> = Vec::new();
            let mut flush = |run: &mut Vec<Param>| {
                if run.len() >= 2 {
                    let (open, close) = bracket(&run[0].open);
                    let names: Vec<&str> = run
                        .iter()
                        .flat_map(|p| p.names.iter().map(String::as_str))
                        .collect();
                    let merged = format!("{open}{}: {}{close}", names.join(" "), run[0].ty_text);
                    let range = run[0].range.start..run[run.len() - 1].range.end;
                    edits.push(Edit {
                        range,
                        text: merged,
                    });
                }
                run.clear();
            };
            let mut previous_end = None;
            for child in node.children() {
                let next = match child {
                    Element::Node(n) if n.kind() == kind => param(tree, text, n),
                    _ => None,
                };
                let Some(next) = next else {
                    flush(&mut run);
                    previous_end = None;
                    continue;
                };
                let joins = run.last().is_some_and(|last: &Param| {
                    let mentions = |p: &Param, names: &[String]| {
                        p.ty.iter().any(|t| names.iter().any(|n| n == t))
                    };
                    let mut names: Vec<String> = run.iter().flat_map(|p| p.names.clone()).collect();
                    names.extend(next.names.clone());
                    last.open == next.open
                        && last.ty == next.ty
                        && previous_end
                            .is_some_and(|end| text[end..next.range.start].trim().is_empty())
                        && !mentions(&next, &names)
                });
                if !joins {
                    flush(&mut run);
                }
                previous_end = Some(next.range.end);
                run.push(next);
            }
            flush(&mut run);
        });
    }
    // A merge inside another's type or range, `(a ∈ f (∀ (x ∈ c) (y ∈ c)
    // => …)) (b ∈ …)`, waits for the next round, since edits mustn't
    // overlap and the outer one copies the inner text as written.
    edits.sort_by_key(|edit| edit.range.start);
    let mut outermost: Vec<Edit> = Vec::with_capacity(edits.len());
    for edit in edits {
        if outermost
            .last()
            .is_none_or(|outer| outer.range.end <= edit.range.start)
        {
            outermost.push(edit);
        }
    }
    outermost
}

#[cfg(test)]
mod tests {
    use stitchwort_syntax::SourceMap;

    use super::*;

    /// The text after the pass, and how many groups it made.
    fn merged(text: &str) -> (String, usize) {
        let file = SourceMap::new().add("t.sw", text);
        let tidied = crate::passes::run(file, text, &[merge_parameters]);
        (tidied.text, tidied.edits[0])
    }

    #[test]
    fn adjacent_parameters_of_one_type_merge() {
        let text = "def f (a: Nat) (b: Nat) [t: Type] [u: Type] (x: t): Nat := a\n\
                    theorem g ∀ (xs: List Nat) (ys: List Nat): xs = ys := h\n\
                    def h: Nat := forall (x: Nat) (y: Nat) => (p: Nat) (q: Nat) => x\n";
        let (merged, groups) = merged(text);
        assert_eq!(groups, 5);
        assert_eq!(
            merged,
            "def f (a b: Nat) [t u: Type] (x: t): Nat := a\n\
             theorem g ∀ (xs ys: List Nat): xs = ys := h\n\
             def h: Nat := forall (x y: Nat) => (p q: Nat) => x\n"
        );
    }

    #[test]
    fn adjacent_bounded_binders_over_one_range_merge() {
        let text = "def p (xs: List Nat): Prop := ∀ (a ∈ xs) (b ∈ xs) (c in xs) => a = b\n\
                    def q (xs: List Nat): Prop := ∃ (a ∈ xs) (b ∈ xs) => ∃ (n: Nat) (x ∈ xs) (y ∈ xs) => a = n\n\
                    def r: Prop := ∀ ((a: Int) ∈ [1, 2]) ((b: Int) ∈ [1, 2]) => a = b\n\
                    def s (xs: List Nat): Prop := ∀ (a b ∈ xs) (c ∈ xs) => a = c\n\
                    def t (xs: List Nat): Prop := ∀ (a ∈ f (∀ (x ∈ xs) (y ∈ xs) => x = y)) (b ∈ f (∀ (x ∈ xs) (y ∈ xs) => x = y)) => a = b\n";
        let (out, groups) = merged(text);
        assert_eq!(
            out,
            "def p (xs: List Nat): Prop := ∀ (a b c ∈ xs) => a = b\n\
             def q (xs: List Nat): Prop := ∃ (a b ∈ xs) => ∃ (n: Nat) (x y ∈ xs) => a = n\n\
             def r: Prop := ∀ ((a b: Int) ∈ [1, 2]) => a = b\n\
             def s (xs: List Nat): Prop := ∀ (a b c ∈ xs) => a = c\n\
             def t (xs: List Nat): Prop := ∀ (a b ∈ f (∀ (x y ∈ xs) => x = y)) => a = b\n"
        );
        // Six in the first round; the copied inner `∀` of `t` in the next.
        assert_eq!(groups, 7);
    }

    #[test]
    fn adjacent_typed_exists_binders_merge_like_forall_ones() {
        let text = "def p: Prop := ∃ (a: Nat) (b: Nat) => a = b\n\
                    def q: Prop := exists (a: Nat) (b: Nat) (c: Nat) => a = c\n\
                    def r: Prop := ∃ (a: Nat) (b: Int) => a = a\n\
                    def s (xs: List Nat): Prop := ∃ (a: Nat) (x ∈ xs) (y ∈ xs) => a = x\n";
        let (out, groups) = merged(text);
        assert_eq!(groups, 3);
        assert_eq!(
            out,
            "def p: Prop := ∃ (a b: Nat) => a = b\n\
             def q: Prop := exists (a b c: Nat) => a = c\n\
             def r: Prop := ∃ (a: Nat) (b: Int) => a = a\n\
             def s (xs: List Nat): Prop := ∃ (a: Nat) (x y ∈ xs) => a = x\n"
        );
    }

    #[test]
    fn the_guards_keep_bounded_binders_apart() {
        // Different ranges, a type on one only, different types, a range
        // mentioning a name of the run, a comment between, a binder between.
        let text = "def p: Prop := ∀ (a ∈ xs) (b ∈ ys) => a = b\n\
                    def q: Prop := ∀ ((a: Int) ∈ xs) (b ∈ xs) => a = b\n\
                    def r: Prop := ∀ ((a: Int) ∈ xs) ((b: Nat) ∈ xs) => a = b\n\
                    def s: Prop := ∀ (a ∈ f a) (b ∈ f a) => a = b\n\
                    def t: Prop := ∀ (a ∈ xs) -- a\n  (b ∈ xs) => a = b\n\
                    def u: Prop := ∀ (a ∈ xs) n (b ∈ xs) => a = b\n";
        let (out, groups) = merged(text);
        assert_eq!(groups, 0);
        assert_eq!(out, text);
    }

    #[test]
    fn the_guards_keep_parameters_apart() {
        // A type that mentions a name of the group, a comment between, a
        // default, an `auto`, different brackets, a constructor's fields.
        let text = "def f (x: P x) (y: P x): Nat := a\n\
                    def g (a: Nat) -- a\n  (b: Nat): Nat := a\n\
                    def h (a: Nat := 1) (b: Nat): Nat := a\n\
                    def i [auto e: Eq a] [auto f: Eq a]: Nat := 1\n\
                    def j (a: Nat) [b: Nat]: Nat := a\n\
                    type T = | C (a: Nat) (b: Nat)\n";
        let (out, groups) = merged(text);
        assert_eq!(groups, 0);
        assert_eq!(out, text);
    }
}
