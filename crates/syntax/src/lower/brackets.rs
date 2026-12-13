//! Brackets that change nothing: `f (x) y`, `a + (1)`. The brackets leave no
//! trace in the compiler's tree ([`Lower::paren`](super::Lower)), so the hint
//! `redundant-brackets` is found here, in the lossless tree, and carried on
//! [`crate::ast::Module::redundant_brackets`].
//!
//! A pair is redundant when it holds an atom (a name, a dotted name, a
//! literal, or something already in brackets of its own: a list, a record,
//! another pair of brackets, a tuple or an annotation) and stands as an
//! argument or an operand. Dropping the pair must keep the term, so nothing
//! else is reported:
//!
//! - a prefix operator's operand stays bracketed (`-(5)` is not the numeral
//!   `-5`), and so does a receiver (`(x).f`), a list item, a head (`(f) x`);
//! - a method section `(.f)` takes the arguments after it if unbracketed;
//! - `(at)` in a rewrite rule stays: `at` is reserved there;
//! - the pair must be written on one line with only blanks inside, and stand
//!   between blanks or other brackets, so that dropping it joins no tokens.

use crate::Span;
use crate::lexer::Tok;
use crate::tree::{Element, Node, NodeKind};

use super::Lower;

impl<'f> Lower<'f> {
    /// The brackets of the declaration at `root` that can be dropped, in
    /// source order.
    pub(super) fn redundant_brackets(&self, root: Node<'f>, found: &mut Vec<Span>) {
        if root.kind() == NodeKind::Error || !root.recoveries().is_empty() {
            return;
        }
        let mut stack = vec![(root, false)];
        // One buffer for every node's children: a fresh `Vec` per node cost
        // an allocation per level of a deeply nested expression.
        let mut children: Vec<Element<'f>> = Vec::new();
        while let Some((node, in_rule)) = stack.pop() {
            if node.kind() == NodeKind::Error {
                continue;
            }
            let operands = match node.kind() {
                NodeKind::App => Some(1),
                NodeKind::Binary
                | NodeKind::Chain
                | NodeKind::Membership
                | NodeKind::Range
                | NodeKind::Iff
                | NodeKind::Pipe => Some(0),
                _ => None,
            };
            children.clear();
            children.extend(node.children());
            if let Some(skip) = operands {
                for child in children.iter().skip(skip) {
                    if let Element::Node(paren) = child
                        && paren.kind() == NodeKind::Paren
                        && let Some(span) = self.redundant_pair(*paren)
                        && !(in_rule && is_at(*paren))
                    {
                        found.push(span);
                    }
                }
            }
            let in_rule = in_rule || node.kind() == NodeKind::RewriteRule;
            for child in children.iter().rev() {
                if let Element::Node(child) = child {
                    stack.push((*child, in_rule));
                }
            }
        }
    }

    /// The span of `paren` if it is a pair of brackets round an atom and
    /// nothing but blanks, written where dropping it is safe.
    fn redundant_pair(&self, paren: Node<'f>) -> Option<Span> {
        let span = paren.span()?;
        let mut parts = paren.children();
        let (Some(Element::Leaf(open)), Some(inner), Some(Element::Leaf(close)), None) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            return None;
        };
        if open.tok() != &Tok::LParen || close.tok() != &Tok::RParen {
            return None;
        }
        let atom = match &inner {
            Element::Leaf(leaf) => matches!(
                leaf.tok(),
                Tok::Lower(_)
                    | Tok::Upper(_)
                    | Tok::Num(_)
                    | Tok::Float(_)
                    | Tok::Str(_)
                    | Tok::Char(_)
            ),
            Element::Node(node) => is_atom_node(*node),
        };
        if !atom {
            return None;
        }
        let written = self.text.get(span.range())?;
        if written.contains('\n') || written.contains("--") {
            return None;
        }
        let before = self.text.get(..span.start as usize)?.chars().next_back();
        let after = self.text.get(span.end as usize..)?.chars().next();
        let open_before = before.is_none_or(|c| c.is_whitespace() || "([{,".contains(c));
        let close_after = after.is_none_or(|c| c.is_whitespace() || ")]},".contains(c));
        (open_before && close_after).then_some(span)
    }
}

/// Whether `paren` is `(at)`. After a rewrite rule `at` introduces the
/// location, so the brackets are what keep it an argument.
fn is_at(paren: Node<'_>) -> bool {
    paren
        .children()
        .any(|c| matches!(c, Element::Leaf(l) if matches!(l.tok(), Tok::Lower(n) if n == "at")))
}

/// Whether a node is an expression of one piece: a dotted name, or something
/// already bracketed.
fn is_atom_node(node: Node<'_>) -> bool {
    match node.kind() {
        NodeKind::Paren
        | NodeKind::Annotation
        | NodeKind::Tuple
        | NodeKind::Unit
        | NodeKind::List
        | NodeKind::Record => true,
        NodeKind::FieldAccess => {
            // A loop down the receivers, not a recursion: a chain of dots
            // can be as long as the source.
            let mut node = node;
            loop {
                let parts: Vec<Element<'_>> = node.children().collect();
                let [receiver, Element::Leaf(dot), Element::Leaf(field)] = parts.as_slice() else {
                    return false;
                };
                if dot.tok() != &Tok::Dot || !matches!(field.tok(), Tok::Lower(_) | Tok::Upper(_)) {
                    return false;
                }
                match receiver {
                    Element::Leaf(leaf) => {
                        return matches!(leaf.tok(), Tok::Lower(_) | Tok::Upper(_));
                    }
                    Element::Node(inner) if inner.kind() == NodeKind::FieldAccess => {
                        node = *inner;
                    }
                    Element::Node(_) => return false,
                }
            }
        }
        _ => false,
    }
}
