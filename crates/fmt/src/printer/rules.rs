//! The rule for each construct: how a node of the lossless tree becomes a
//! layout [`Doc`] (docs/proposals/formatter-style.md §2, S1 to S40).
//!
//! Spacing between two tokens on one line is the current formatter's
//! ([`crate::spacing`]); these rules only say where a construct may break
//! and how far each piece is indented. A node whose shape a rule doesn't
//! expect (one the parser never builds from a file without errors) makes
//! the whole file an internal error ([`Rules::unexpected`]), never a copy
//! of the source.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use super::token_text_range;
use stitchwort_syntax::tree::{Element, Leaf, Node, NodeKind, SyntaxFile};
use stitchwort_syntax::{Tok, Token, Trivia};

use super::WIDTH;

use super::engine::{self, Doc};
use crate::spacing::{Gap, Pair, Role, gap};

/// The width within which a type declaration's constructors or fields stay
/// on one line (S14, S15, D3605).
const TYPE_WIDTH: usize = 80;

/// Where the lines go that a construct breaks into, against the column of the
/// block it stands in: a line at that column or left of it ends what the
/// parser is reading, and one that is deeper may start a block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    /// At the block's column: a body, or what ends one on its line.
    Block,
    /// The same, in brackets.
    Paren,
    /// Deeper: a call's argument, an operand, a header.
    Inside,
}

pub(crate) struct Rules<'a> {
    /// The file's comments as rule N places them ([`crate::tidy`]): no
    /// comma has one, and a closer or record update's `|` has no trailing
    /// one (but for N's limits), so an element's line ends with a comment
    /// exactly when its last code token has one.
    trivia: &'a [Trivia],
    src: &'a str,
    tokens: &'a [Token],
    roles: Vec<Role>,
    /// Tokens before which an author's blank line with no comment below it
    /// is kept: the first token of an item of a vertical list (E4). A blank
    /// line above or below own-line comments is kept before any token.
    keep_blank: Vec<bool>,
    /// Tokens whose own-line comments the file prints, not the declaration:
    /// each declaration's first.
    file_comments: Vec<bool>,
    /// Tokens whose own-line comments an element starting with them prints
    /// outside its groups, so they don't break them: set while the element
    /// is built.
    hoisted: Vec<bool>,
    /// A token whose trailing comment is printed elsewhere: a record
    /// update's base, whose comment follows the `|` (S31).
    defer_trailing: Option<usize>,
    /// Set while calls must not hug their last argument.
    no_hug: bool,
    /// The token where the `let` header of the expression `let` being printed
    /// starts, and whether its value is a block of its own
    /// ([`Self::let_value_own_block`]).
    expr_let: Option<(usize, bool)>,
    /// The first token of an expression `let`'s value whose own comment
    /// breaks lines: its lambda body or `if` branches stay at the value's
    /// column, where the parser still reads the `let`'s `;`.
    safe_let_value: Option<usize>,
    /// Set while a declaration's header (parameters and result type) is
    /// built: no block encloses it, so a line there that starts deeper than
    /// the declaration opens one.
    in_header: bool,
    place: Place,
    /// How many alternatives (arms, clauses) the node being built is in.
    arm_depth: usize,
    /// Each call's hug (S23), by its first token, for a body after `:=`
    /// that opens on the line with it (S12).
    hugs: BTreeMap<usize, Doc>,
    /// A `match`'s doc with its head flat, by the match's first token, for a
    /// body that hugs the `:=` line.
    match_hugs: BTreeMap<usize, Doc>,
    /// A `calc`'s doc with `calc` and its first expression flat, by the
    /// calc's first token, for a body that joins the `:=` line.
    calc_hugs: BTreeMap<usize, Doc>,
    /// Start tokens of the `{ … }` fields of record types and interfaces,
    /// which join one line only within [`TYPE_WIDTH`].
    narrow_fields: BTreeSet<usize>,
    next_id: u32,
    /// For each closing bracket that may take a line of its own (own-line
    /// comments before it, a comment after it, or a `.field` after it),
    /// its opening bracket ([`Doc::CloserLine`]); for each such opening
    /// bracket, itself.
    commented_pair: Vec<Option<usize>>,
    /// Closing brackets that must start a line to keep a comment waiting
    /// before them inside their brackets (SW-4911).
    force_closer_line: BTreeSet<usize>,
    /// The `_`s in a `calc` step, outside brackets, with a relation after
    /// them: one that started a line would be the next step to the parser.
    step_like: BTreeSet<usize>,
    /// The first node whose shape no rule expects, and what was expected.
    unexpected: Option<String>,
}

/// Whether a token closes a bracket.
/// A run of a header's variables as a fill, except that the last line never
/// holds one variable alone when the line above could give it a companion
/// (SW-3193): that line's last variable moves down to it. `first` says the
/// run starts with the head, on the declaration's line; the other lines
/// start at the header's indentation, 4.
fn balanced_fill(items: Vec<Doc>, first: bool) -> Doc {
    let widths: Option<Vec<usize>> = items
        .iter()
        .map(|item| {
            let flat = engine::print(&Doc::flat(item.clone()), usize::MAX / 2);
            let simple = !item.forces_break() && !flat.text.contains('\n');
            simple.then(|| flat.text.chars().count())
        })
        .collect();
    let Some(widths) = widths else {
        return Doc::Fill(items);
    };
    // Where the greedy fill starts each line.
    let mut starts = vec![0];
    let mut column = if first { widths[0] } else { 4 + widths[0] };
    for (k, &width) in widths.iter().enumerate().skip(1) {
        if column + 1 + width > WIDTH {
            starts.push(k);
            column = 4 + width;
        } else {
            column += 1 + width;
        }
    }
    let [.., above, last] = starts[..] else {
        return Doc::Fill(items);
    };
    // The last line has one item; the line above, at least two, and the
    // moved item and the lone one must fit side by side.
    let lone = items.len() - 1;
    let moved = lone - 1;
    if last != lone || above + 1 >= last || 4 + widths[moved] + 1 + widths[lone] > WIDTH {
        return Doc::Fill(items);
    }
    let mut head = items;
    let tail = head.split_off(moved);
    Doc::concat([Doc::Fill(head), Doc::Line, Doc::Fill(tail)])
}

/// The `_`s that would read as a `calc` step at the start of a line
/// ([`Rules::step_like`]), in the `calc`s in `node`.
fn step_like_holes(node: Node<'_>, tokens: &[Token], found: &mut BTreeSet<usize>) {
    if node.kind() == NodeKind::CalcStep {
        let range = node.token_range();
        let mut depth = 0;
        for i in range.start + 1..range.end - 1 {
            let tok = &tokens[i].tok;
            if opener(tok) {
                depth += 1;
            } else if closer(tok) {
                depth -= 1;
            } else if depth == 0
                && *tok == Tok::Underscore
                && matches!(level(&tokens[i + 1].tok), Some(0 | 4))
            {
                found.insert(i);
            }
        }
    }
    for child in node.children() {
        if let Element::Node(child) = child {
            step_like_holes(child, tokens, found);
        }
    }
}

fn closer(tok: &Tok) -> bool {
    matches!(tok, Tok::RParen | Tok::RBracket | Tok::RBrace)
}

/// Whether a `.field` touches the closer at `i`: `(x -- c\n).field`.
fn glued_field(tokens: &[Token], i: usize) -> bool {
    tokens
        .get(i + 1)
        .is_some_and(|next| next.tok == Tok::Dot && next.span.start == tokens[i].span.end)
}

fn opener(tok: &Tok) -> bool {
    matches!(tok, Tok::LParen | Tok::LBracket | Tok::LBrace)
}

/// Operators that chain at one level (S27): a broken chain puts each of
/// them at the start of a line. `None` for a token that is no such
/// operator.
fn level(tok: &Tok) -> Option<u8> {
    use Tok::*;
    Some(match tok {
        Iff => 0,
        Arrow => 1,
        OrOr => 2,
        AndAnd => 3,
        Equals | EqEq | NotEq | Lt | Le | Gt | Ge => 4,
        PlusPlus => 5,
        Union => 6,
        Intersect => 7,
        Plus | Minus => 8,
        Star | Slash | Percent => 9,
        PipeGt => 10,
        Compose | ComposeForward => 11,
        _ => return None,
    })
}

impl<'a> Rules<'a> {
    pub(crate) fn new(file: &'a SyntaxFile, trivia: &'a [Trivia], src: &'a str) -> Self {
        let tokens = file.tokens();
        let mut file_comments = vec![false; tokens.len()];
        for decl in file.decls() {
            if let Some(start) = Some(decl.token_range().start).filter(|&s| s < tokens.len()) {
                file_comments[start] = true;
            }
        }
        let mut commented_pair = vec![None; tokens.len()];
        let mut open = Vec::new();
        for (i, token) in tokens.iter().enumerate() {
            if opener(&token.tok) {
                open.push(i);
            } else if closer(&token.tok)
                && let Some(o) = open.pop()
                && (!trivia[i].leading.is_empty()
                    || trivia[i].trailing.is_some()
                    || glued_field(tokens, i))
            {
                commented_pair[i] = Some(o);
                commented_pair[o] = Some(o);
            }
        }
        let mut step_like = BTreeSet::new();
        for decl in file.decls() {
            step_like_holes(decl, tokens, &mut step_like);
        }
        Rules {
            step_like,
            commented_pair,
            force_closer_line: BTreeSet::new(),
            trivia,
            src,
            tokens,
            roles: crate::spacing::roles(tokens),
            keep_blank: vec![false; tokens.len()],
            file_comments,
            hoisted: vec![false; tokens.len()],
            defer_trailing: None,
            no_hug: false,
            expr_let: None,
            safe_let_value: None,
            in_header: false,
            place: Place::Block,
            arm_depth: 0,
            hugs: BTreeMap::new(),
            match_hugs: BTreeMap::new(),
            calc_hugs: BTreeMap::new(),
            narrow_fields: BTreeSet::new(),
            next_id: 0,
            unexpected: None,
        }
    }

    fn fresh_id(&mut self) -> u32 {
        self.next_id += 1;
        self.next_id
    }

    // ---- Elements, tokens and the spaces between them.

    fn first(el: Element<'_>) -> usize {
        match el {
            Element::Leaf(leaf) => leaf.index(),
            Element::Node(node) => node.token_range().start,
        }
    }

    fn last(el: Element<'_>) -> usize {
        match el {
            Element::Leaf(leaf) => leaf.index(),
            Element::Node(node) => node.token_range().end - 1,
        }
    }

    fn tok(&self, el: Element<'_>) -> Option<&'a Tok> {
        match el {
            Element::Leaf(leaf) => Some(&self.tokens[leaf.index()].tok),
            Element::Node(_) => None,
        }
    }

    fn is_tok(&self, el: Element<'_>, want: &Tok) -> bool {
        self.tok(el) == Some(want)
    }

    fn kind(el: Element<'_>) -> Option<NodeKind> {
        match el {
            Element::Node(node) => Some(node.kind()),
            Element::Leaf(_) => None,
        }
    }

    /// The indentation of the source line holding byte `at`.
    fn line_indent_at(&self, at: usize) -> usize {
        let start = self.src[..at].rfind('\n').map_or(0, |k| k + 1);
        let line = &self.src[start..];
        line.len() - line.trim_start_matches(' ').len()
    }

    /// What goes between tokens `l` and `r` on one line.
    fn space(&self, l: usize, r: usize) -> Doc {
        let (left, right) = (&self.tokens[l], &self.tokens[r]);
        let (left_end, right_start) = (token_text_range(left).end, token_text_range(right).start);
        let pair = Pair {
            left: &left.tok,
            left_role: self.roles[l],
            right: &right.tok,
            right_role: self.roles[r],
            after: self.tokens.get(r + 1).map(|t| &t.tok),
            spaced: left_end < right_start,
        };
        match gap(&pair) {
            Gap::Rule(true) | Gap::Kept(true) | Gap::Copied(true) => Doc::text(" "),
            Gap::Rule(false) | Gap::Kept(false) | Gap::Copied(false) => Doc::Nil,
            Gap::Source => {
                let between = &self.src[left_end.min(right_start)..right_start];
                if between.contains('\n') {
                    Doc::text(" ")
                } else {
                    Doc::text(between)
                }
            }
        }
    }

    /// The space between two elements.
    fn space_el(&self, l: Element<'_>, r: Element<'_>) -> Doc {
        self.space(Self::last(l), Self::first(r))
    }

    /// Own-line comments and kept blank lines before token `i`.
    fn leading(&self, i: usize) -> Vec<Doc> {
        let trivia = &self.trivia[i];
        let keep = self.keep_blank[i];
        let mut parts = Vec::new();
        if self.hoisted[i] {
            return parts;
        }
        if !self.file_comments[i] && !trivia.leading.is_empty() && closer(&self.tokens[i].tok) {
            // Comments before a closing bracket are about its items: at their
            // indentation, with the bracket on a line of its own (S40).
            let mut comments = vec![Doc::LineStartHere];
            for (k, comment) in trivia.leading.iter().enumerate() {
                if k > 0 {
                    comments.push(Doc::HardLine);
                }
                if comment.blank_lines_before > 0 {
                    comments.push(Doc::Blank);
                }
                comments.push(Doc::text(&comment.text));
            }
            parts.extend([
                Doc::BreakParent,
                Doc::nest(2, Doc::concat(comments)),
                self.commented_pair[i].map_or(Doc::HardLine, Doc::CloserLine),
            ]);
        } else if !self.file_comments[i] && !trivia.leading.is_empty() {
            parts.push(Doc::BreakParent);
            parts.push(Doc::LineStart);
            for comment in &trivia.leading {
                if comment.blank_lines_before > 0 {
                    parts.push(Doc::Blank);
                }
                parts.push(Doc::text(&comment.text));
                parts.push(Doc::HardLine);
            }
            if trivia.blank_lines_before > 0 {
                parts.push(Doc::Blank);
            }
        } else if keep && trivia.blank_lines_before > 0 {
            parts.push(Doc::BreakParent);
            parts.push(Doc::Blank);
        }
        parts
    }

    /// The comment after token `i` on its line.
    fn trailing(&self, i: usize) -> Vec<Doc> {
        if self.defer_trailing == Some(i) {
            return Vec::new();
        }
        match &self.trivia[i].trailing {
            Some(comment) => vec![Doc::LineSuffix(comment.text.clone())],
            None => Vec::new(),
        }
    }

    /// A token's text: a text block (S33) moves with its line.
    fn token_text(&self, i: usize) -> Doc {
        let range = token_text_range(&self.tokens[i]);
        let text = &self.src[range.clone()];
        if text.contains('\n') {
            Doc::TextBlock {
                text: text.to_string(),
                src_indent: self.line_indent_at(range.start),
                least: self.text_block_least(i),
                hole: self.ends_at_hole(i),
            }
        } else {
            Doc::text(text)
        }
    }

    /// The least indentation of a non-blank line after the first, over
    /// every piece of the string literal token `i` is part of: a literal
    /// with `${…}` holes is split into `StrStart`, `StrMid` and `StrEnd`
    /// tokens, and its pieces must all be bounded alike.
    fn text_block_least(&self, i: usize) -> usize {
        if !matches!(
            self.tokens[i].tok,
            Tok::StrStart(_) | Tok::StrMid(_) | Tok::StrEnd(_)
        ) {
            let least = self.piece_least(i);
            return if least == usize::MAX { 0 } else { least };
        }
        // Each open literal on the stack holds the least indentation of its
        // pieces so far; a literal nested in a hole opens above it.
        let mut open: Vec<usize> = Vec::new();
        for (j, token) in self.tokens.iter().enumerate().take(i + 1) {
            let piece = matches!(
                token.tok,
                Tok::StrStart(_) | Tok::StrMid(_) | Tok::StrEnd(_)
            );
            if matches!(token.tok, Tok::StrStart(_)) {
                open.push(usize::MAX);
            }
            if piece && let Some(least) = open.last_mut() {
                *least = (*least).min(self.piece_least(j));
            }
            if matches!(token.tok, Tok::StrEnd(_)) && j < i {
                open.pop();
            }
        }
        let mut least = open.pop().unwrap_or(usize::MAX);
        // The rest of the literal after token `i`.
        let mut depth = 0;
        if !matches!(self.tokens[i].tok, Tok::StrEnd(_)) {
            for (j, token) in self.tokens.iter().enumerate().skip(i + 1) {
                match token.tok {
                    Tok::StrStart(_) => depth += 1,
                    Tok::StrMid(_) if depth == 0 => least = least.min(self.piece_least(j)),
                    Tok::StrEnd(_) if depth == 0 => {
                        least = least.min(self.piece_least(j));
                        break;
                    }
                    Tok::StrEnd(_) => depth -= 1,
                    _ => {}
                }
            }
        }
        if least == usize::MAX { 0 } else { least }
    }

    /// Whether token `i` is a literal's piece that a `${` follows, so that
    /// the last line of its text holds the `${` and is not blank.
    fn ends_at_hole(&self, i: usize) -> bool {
        matches!(self.tokens[i].tok, Tok::StrStart(_) | Tok::StrMid(_))
    }

    /// The least indentation of a non-blank line after the first in token
    /// `j`'s text, or `usize::MAX` if it has none. A line that a `${`
    /// starts counts one column less: the `${` is a token of its own, which
    /// in column 0 would end the declaration.
    fn piece_least(&self, j: usize) -> usize {
        let text = &self.src[token_text_range(&self.tokens[j])];
        let last = text.split('\n').count() - 1;
        let hole = self.ends_at_hole(j);
        text.split('\n')
            .enumerate()
            .skip(1)
            .filter(|&(k, line)| (hole && k == last) || !line.trim_matches([' ', '\r']).is_empty())
            .map(|(k, line)| {
                let text = line.trim_start_matches(' ');
                let starts_with_hole = hole && k == last && text.is_empty();
                (line.len() - text.len()).saturating_sub(usize::from(starts_with_hole))
            })
            .min()
            .unwrap_or(usize::MAX)
    }

    /// Whether the code before token `i`, closers aside, ends its line with
    /// a comment: one waiting to be written after the closers.
    fn ends_line_with_comment_before(&self, i: usize) -> bool {
        let mut j = i;
        while j > 0 {
            j -= 1;
            if self.trivia[j].trailing.is_some() {
                return self.defer_trailing != Some(j);
            }
            if !closer(&self.tokens[j].tok) {
                return false;
            }
        }
        false
    }

    /// The first closer of the run ending an element when the line ends with
    /// a comment before that run: starting the closer's line keeps the
    /// comment inside the brackets. `None` when the element doesn't end
    /// with a closer, or the closer has own-line comments already.
    fn closer_after_comment(&self, last: usize) -> Option<usize> {
        let mut j = last;
        while j > 0 && closer(&self.tokens[j].tok) {
            j -= 1;
        }
        (j < last
            && self.trivia[j].trailing.is_some()
            && self.defer_trailing != Some(j)
            && self.trivia[j + 1].leading.is_empty())
        .then_some(j + 1)
    }

    fn leaf(&self, leaf: Leaf<'_>) -> Doc {
        let i = leaf.index();
        let mut parts = self.leading(i);
        // A closer is printed before the comment waiting on the code before
        // it (S39), which is wrong when that leaves a second comment on the
        // line (N keeps a closer's own trailing comment only when the code
        // before it ends its line with one), or code that can't start a
        // line: the `.field` of `(x -- c\n).field`. The closer keeps the line
        // of its own it had, left of the lines inside its brackets as after
        // own-line comments (S40): at the indentation in force, which a
        // declaration's type shares with its contents, it would read as
        // their block's next line (SW-3962).
        if self.force_closer_line.contains(&i) && self.trivia[i].leading.is_empty() {
            // A comment waiting on the code before the closer ends its line
            // here, so the comment stays inside the brackets and the closer
            // can keep the next `|` or `=>` on its line (SW-4911). When a
            // break already put the closer at the start of its line, this
            // only moves that line, leaving no empty line before the closer.
            parts.push(Doc::CloserLine(i));
        } else if i > 0
            && closer(&self.tokens[i].tok)
            && self.trivia[i].leading.is_empty()
            && self.ends_line_with_comment_before(i)
            && (self.trivia[i].trailing.is_some() || glued_field(self.tokens, i))
        {
            parts.push(self.commented_pair[i].map_or(Doc::HardLine, Doc::CloserLine));
        }
        if opener(&self.tokens[i].tok) && self.commented_pair[i] == Some(i) {
            parts.push(Doc::Mark(i));
        }
        parts.push(self.token_text(i));
        parts.extend(self.trailing(i));
        Doc::concat(parts)
    }

    fn el(&mut self, el: Element<'_>) -> Doc {
        match el {
            Element::Leaf(leaf) => self.leaf(leaf),
            Element::Node(node) => {
                let first = node.token_range().start;
                let leading = self.leading(first);
                let saved = std::mem::replace(&mut self.hoisted[first], true);
                let doc = self.node(node);
                self.hoisted[first] = saved;
                // A comment puts the node's first line below where the
                // construct's own indentation would have it.
                let doc = if !self.trivia[first].leading.is_empty()
                    || self.ends_line_with_comment_before(first)
                {
                    Doc::displaced(doc)
                } else {
                    doc
                };
                Doc::concat([Doc::concat(leading), doc])
            }
        }
    }

    /// Whether own-line comments come before the element.
    fn has_leading(&self, el: Element<'_>) -> bool {
        !self.trivia[Self::first(el)].leading.is_empty()
    }

    /// Elements on one line, with the usual spaces between them.
    fn join(&mut self, els: &[Element<'_>]) -> Doc {
        let mut parts = Vec::new();
        for (k, &el) in els.iter().enumerate() {
            // A block of two or more lines always starts a line of its own
            // (S12, S17): inside brackets, below them at 2.
            if k > 0 && Self::kind(el) == Some(NodeKind::Block) {
                let block = self.el(el);
                parts.push(Doc::nest(2, Doc::concat([Doc::HardLine, block])));
                continue;
            }
            if k > 0 {
                parts.push(self.space_el(els[k - 1], el));
            }
            parts.push(self.el(el));
        }
        Doc::concat(parts)
    }

    fn mark_item(&mut self, el: Element<'_>) {
        self.keep_blank[Self::first(el)] = true;
    }

    /// Whether the element holds a text block.
    fn holds_text_block(&self, el: Element<'_>) -> bool {
        let (a, b) = (Self::first(el), Self::last(el));
        (a..=b).any(|i| self.src[token_text_range(&self.tokens[i])].contains('\n'))
    }

    /// The node's last token that is no closer or comma: under rule N the
    /// token whose trailing comment ends the node's line, printed after
    /// the closers and commas that follow it (S39).
    fn last_code(&self, first: usize, last: usize) -> usize {
        (first..=last)
            .rev()
            .find(|&i| {
                !matches!(
                    self.tokens[i].tok,
                    Tok::RParen | Tok::RBracket | Tok::RBrace | Tok::Comma
                )
            })
            .unwrap_or(first)
    }

    /// Whether a comment ends a line inside the node, with code after it:
    /// a vertical list holding one stays broken (S39), so the comment keeps
    /// describing its item's line. The one ending the node's own line
    /// ([`Self::comment_at_end`]) is printed after its closers and decides
    /// nothing here.
    fn holds_trailing_comment(&self, node: Node<'_>) -> bool {
        let range = node.token_range();
        let end = self.comment_at_end(Element::Node(node));
        range
            .clone()
            .any(|i| self.trivia[i].trailing.is_some() && Some(i) != end)
    }

    /// The token whose trailing comment ends the element's line, or `None`
    /// if it has none: its last code token's, or a closer's after it where
    /// rule N left one there (one that starts its line after a commented
    /// one).
    fn comment_at_end(&self, el: Element<'_>) -> Option<usize> {
        let (first, last) = (Self::first(el), Self::last(el));
        (self.last_code(first, last)..=last)
            .rev()
            .find(|&i| self.trivia[i].trailing.is_some())
    }

    /// Whether a comment ends the element's line.
    fn ends_with_comment(&self, el: Element<'_>) -> bool {
        self.comment_at_end(el).is_some()
    }

    /// Notes that `node` has a shape its rule doesn't expect and returns
    /// nothing to print: the printer then fails the file
    /// ([`Rules::take_unexpected`]).
    fn unexpected(&mut self, node: Node<'_>, expected: &str) -> Doc {
        if self.unexpected.is_none() {
            let at = token_text_range(&self.tokens[node.token_range().start]).start;
            let line = self.src[..at].matches('\n').count() + 1;
            self.unexpected = Some(format!(
                "a {:?} node at line {line} isn't {expected}",
                node.kind()
            ));
        }
        Doc::Nil
    }

    /// What the rules found unexpected, if anything, so the file is an
    /// internal error.
    pub(crate) fn take_unexpected(&mut self) -> Option<String> {
        self.unexpected.take()
    }

    // ---- Constructs.

    pub(crate) fn node(&mut self, node: Node<'_>) -> Doc {
        use NodeKind::*;
        let place = match node.kind() {
            // An arm's body on the arm's line is deeper than the block.
            Arm | HandlerClause | InductArm if self.before_semi(Element::Node(node)) => {
                Place::Inside
            }
            Def | Theorem | Instance | Test | Block | Arm | HandlerClause | InductArm => {
                Place::Block
            }
            Paren if self.place == Place::Block => Place::Paren,
            Paren | LetExpr | Let | If | IfLine | LetElse | Rewrite | Forall | Exists | Lambda
            | Match | Handle | Reify | Induct | ClauseLambda | Calc | Cases | Walk | Facts
            | Prefix => self.place,
            _ => Place::Inside,
        };
        self.placed(place, |rules| rules.node_in(node))
    }

    /// `build` with [`Self::place`] set.
    fn placed<T>(&mut self, place: Place, build: impl FnOnce(&mut Self) -> T) -> T {
        let saved = std::mem::replace(&mut self.place, place);
        let built = build(self);
        self.place = saved;
        built
    }

    fn node_in(&mut self, node: Node<'_>) -> Doc {
        use NodeKind::*;
        match node.kind() {
            Def | Theorem | Instance | Test | Rules => self.decl(node),
            DataType => self.data_type(node),
            RecordType | Interface | TypeSynonym | NewType => self.type_decl(node),
            Ability => self.ability(node),
            Import => self.import(node),
            Block => self.block(node),
            Let => self.let_line(node),
            App => self.app(node),
            Binary | Chain | Iff | Arrow | Pipe | FunctionType => self.chain(node),
            Forall | Exists => self.quantifier(node),
            LetExpr | Seq => self.sequence(node),
            Interpolated => self.interpolated(node),
            Interpolation => self.interpolation(node),
            PatternCtor => self.app(node),
            PatternOr => self.pattern_or(node),
            Lambda => self.lambda(node),
            If => self.if_(node),
            IfLine => self.if_line(node),
            LetElse => self.let_else(node),
            Match | Handle | Reify | Induct | ClauseLambda => self.alternatives(node),
            Arm | HandlerClause | InductArm => self.arm(node),
            List | Tuple | Record | Fields | PatternList | PatternTuple | PatternRecord
            | Attributes | RewriteRules => self.comma_bracket(node),
            Comprehension => self.comprehension(node),
            Paren => self.paren(node),
            Calc => self.calc(node),
            CalcStep => self.calc_step(node),
            Rewrite => self.rewrite(node),
            Constructor => self.constructor(node),
            Error => self.unexpected(node, "part of a file the parser accepts"),
            _ => {
                let children: Vec<Element> = node.children().collect();
                self.join(&children)
            }
        }
    }

    /// `p | q | …` (S22): on one line if it fits; otherwise each `|` ends
    /// its line and the next alternative continues at 2 more. A `|` that
    /// starts a line would start the next arm (the parser's `or_bar_ahead`).
    fn pattern_or(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        // A comment waiting before a closer that ends an alternative must
        // stay inside its brackets: after the closer it would end the line,
        // and the following `|` would start a new arm (SW-4911).
        let mut forced = Vec::new();
        for (k, &el) in children.iter().enumerate() {
            if !children
                .get(k + 1)
                .is_some_and(|&next| self.is_tok(next, &Tok::Pipe))
            {
                continue;
            }
            if let Some(close) = self.closer_after_comment(Self::last(el))
                && self.force_closer_line.insert(close)
            {
                forced.push(close);
            }
        }
        let mut parts = Vec::new();
        for (k, &el) in children.iter().enumerate() {
            if k > 0 {
                if self.is_tok(children[k - 1], &Tok::Pipe) {
                    parts.push(Doc::Line);
                } else {
                    parts.push(self.space_el(children[k - 1], el));
                }
            }
            parts.push(self.el(el));
        }
        for close in forced {
            self.force_closer_line.remove(&close);
        }
        Doc::group(Doc::nest(2, Doc::concat(parts)))
    }

    /// `( … )`. A bracketed `if` keeps its `else` lines under the `if`, not
    /// under the bracket (S19: the clauses start at the `if`'s column). A
    /// block opens below the bracket at 2 (S17), as a hugged one does
    /// ([`Self::last_argument`]): its lines go at the indentation in force,
    /// so after the bracket they would sit left of its first.
    fn paren(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        // No enclosing construct's alternative can follow before the closing
        // bracket, so a one-arm `match` may share the line (S20).
        let depth = std::mem::take(&mut self.arm_depth);
        let doc = self.paren_parts(&children);
        self.arm_depth = depth;
        doc
    }

    fn paren_parts(&mut self, children: &[Element<'_>]) -> Doc {
        let mut parts = Vec::new();
        for (k, &el) in children.iter().enumerate() {
            if Self::kind(el) == Some(NodeKind::Block) {
                let doc = self.el(el);
                parts.push(Doc::nest(2, Doc::concat([Doc::HardLine, doc])));
                continue;
            }
            if k > 0 {
                parts.push(self.space_el(children[k - 1], el));
            }
            let doc = self.el(el);
            parts.push(if Self::kind(el) == Some(NodeKind::If) {
                Doc::align(doc)
            } else {
                doc
            });
        }
        Doc::concat(parts)
    }

    /// `def`, `theorem`, `instance` and `test` (S6 to S13), at top level or
    /// in a block.
    fn decl(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let mut parts = Vec::new();
        let mut k = 0;
        // S5: an attribute above a declaration has its own line. In a block,
        // though, a second group on a line at the declaration's column starts
        // a new statement, which the parser refuses (SW-4912): keep the
        // groups on one line there, unless a comment needs a line of its own.
        let local = node.token_range().start != node.root().token_range().start;
        while let Some(&el) = children.get(k)
            && Self::kind(el) == Some(NodeKind::Attributes)
        {
            k += 1;
        }
        let groups = &children[..k];
        let joined = local
            && groups.len() > 1
            && groups.iter().enumerate().all(|(n, &el)| {
                (n == 0 || self.trivia[Self::first(el)].leading.is_empty())
                    && (n + 1 == groups.len() || self.comment_at_end(el).is_none())
            });
        if joined {
            parts.push(self.join(groups));
            parts.push(Doc::HardLine);
        } else {
            for (n, &el) in groups.iter().enumerate() {
                if n > 0 {
                    if local {
                        // A comment before a group keeps its line, indented past
                        // the block's column so the parser reads the group as a
                        // continuation of the local definition.
                        parts.push(Doc::nest(1, Doc::concat([Doc::HardLine, self.el(el)])));
                        continue;
                    }
                    parts.push(Doc::HardLine);
                }
                parts.push(self.el(el));
            }
            if k > 0 {
                parts.push(Doc::HardLine);
            }
        }
        if k > 0
            && let Some(&el) = children.get(k)
        {
            parts.push(self.comments_above(Self::first(el)));
        }
        let head_end = children[k..]
            .iter()
            .position(|&el| Self::kind(el).is_some())
            .map_or(children.len(), |p| k + p);
        let head: Vec<Element> = children[k..head_end].to_vec();
        let mut params = Vec::new();
        let mut result = None;
        let mut decreasing = None;
        let mut unfolding = None;
        let mut body = None;
        let mut arms = None;
        for &el in &children[head_end..] {
            match Self::kind(el) {
                Some(NodeKind::Param) => params.push(el),
                Some(NodeKind::ResultType) => result = Some(el),
                Some(NodeKind::Decreasing) => decreasing = Some(el),
                Some(NodeKind::Unfolding) => unfolding = Some(el),
                Some(NodeKind::Body) => body = Some(el),
                Some(NodeKind::Arms) => arms = Some(el),
                _ => {
                    return self.unexpected(
                        node,
                        "a declaration's head, parameters, result, clauses and body",
                    );
                }
            }
        }
        let id = self.fresh_id();
        // `unfolding` comes after `decreasing`, on a line of its own then.
        let (unfolding, unfolding_below) = match decreasing {
            Some(_) => (None, unfolding),
            None => (unfolding, None),
        };
        // A `match` in the header shares no alternative with its line when
        // arms follow: they would read as its own (SW-3582).
        let arms_follow = usize::from(arms.is_some());
        self.arm_depth += arms_follow;
        self.in_header = true;
        let header = self.placed(Place::Inside, |rules| {
            rules.header(&head, &params, result, unfolding)
        });
        self.in_header = false;
        self.arm_depth -= arms_follow;
        // A comment ending a line inside a parameter or the result type
        // makes the header span lines whatever fits, so the body goes below
        // it: a `calc`'s steps are measured from the line its keyword is on.
        let header_last = head
            .iter()
            .chain(&params)
            .chain(result.as_ref())
            .map(|&el| Self::last(el))
            .max()
            .unwrap_or(0);
        let header_first = Self::first(head[0]);
        let item_ends: Vec<usize> = head
            .iter()
            .chain(&params)
            .map(|&el| self.last_code(Self::first(el), Self::last(el)))
            .collect();
        // A comment after the last parameter is inside too when the result
        // follows it and the body's layout is measured from its line: the
        // `:` can't join the comment's line, so it starts the next, where
        // the body would hug it.
        let last_item_end = item_ends.last().copied();
        let layout_body = matches!(body, Some(Element::Node(body)) if {
            let rest: Vec<Element> = body.children().skip(1).collect();
            matches!(rest.as_slice(), [Element::Node(value)] if matches!(
                value.kind(),
                NodeKind::Match
                    | NodeKind::Induct
                    | NodeKind::Reify
                    | NodeKind::Handle
                    | NodeKind::ClauseLambda
                    | NodeKind::Calc
                    | NodeKind::If
                    | NodeKind::Block
            ))
        });
        // The head's words (`theorem name`) are joined by spaces, not by
        // breaks the layout chooses, so a comment after one is inside too.
        let head_words: Vec<usize> = head
            .iter()
            .take(head.len().saturating_sub(1))
            .map(|&el| Self::last(el))
            .collect();
        let comment_inside = (header_first..header_last).any(|i| {
            self.trivia[i].trailing.is_some()
                && (!item_ends.contains(&i)
                    || head_words.contains(&i)
                    || (layout_body && result.is_some() && last_item_end == Some(i)))
        });
        parts.push(Doc::IdGroup(
            id,
            Box::new(header.clone()),
            header.forces_break() || comment_inside,
        ));
        if let Some(decreasing) = decreasing {
            // S11: the measure on its own line at 4, `:=` alone below.
            self.in_header = true;
            let measure = self.placed(Place::Inside, |rules| rules.el(decreasing));
            self.in_header = false;
            parts.push(Doc::nest(4, Doc::concat([Doc::HardLine, measure])));
            if let Some(unfolding) = unfolding_below {
                let unfolding = self.el(unfolding);
                parts.push(Doc::nest(4, Doc::concat([Doc::HardLine, unfolding])));
            }
            if let Some(Element::Node(body)) = body {
                let inner: Vec<Element> = body.children().collect();
                let assign = self.el(inner[0]);
                parts.push(Doc::HardLine);
                parts.push(assign);
                let value = self.join(&inner[1..]);
                parts.push(Doc::nest(2, Doc::concat([Doc::HardLine, value])));
            }
        } else if let Some(Element::Node(body)) = body {
            let inner: Vec<Element> = body.children().collect();
            // A comment ending the header's line, or an own-line comment
            // before `:=`, leaves `:=` on a line of its own, indented; a
            // `calc`'s steps then go 2 in from that line, not from the
            // declaration, or they would line up with the `:=` and read as
            // another item (SW-5334, SW-5368).
            let assign_leading = self.has_leading(inner[0]);
            let assign_apart =
                assign_leading || (!comment_inside && self.trivia[header_last].trailing.is_some());
            let calc_after_comment = assign_apart
                && matches!(&inner[1..], [Element::Node(value)] if value.kind() == NodeKind::Calc);
            // An own-line comment before `:=` starts the `:=` line itself:
            // print it outside the displaced part, so that part starts at
            // the column the comment left, and the `calc`'s steps indent
            // from there.
            let (leading, assign) = if calc_after_comment && assign_leading {
                let first = Self::first(inner[0]);
                let leading = Doc::concat(self.leading(first));
                let assign =
                    Doc::concat([self.token_text(first), Doc::concat(self.trailing(first))]);
                (leading, assign)
            } else {
                (Doc::Nil, self.el(inner[0]))
            };
            let below_and_choice = self.body_after_in(&inner[1..], false, true);
            let (below, choice) = below_and_choice;
            parts.push(Doc::text(" "));
            let assigned = Doc::concat([
                assign,
                Doc::IfBroken {
                    id,
                    broken: Box::new(below),
                    flat: Box::new(choice),
                },
            ]);
            parts.push(leading);
            parts.push(if calc_after_comment {
                Doc::Displaced(Box::new(assigned))
            } else {
                assigned
            });
        }
        if let Some(Element::Node(arms)) = arms {
            let mut lines = Vec::new();
            self.arm_depth += 1;
            for arm in arms.children() {
                self.mark_item(arm);
                lines.push(Doc::HardLine);
                lines.push(self.el(arm));
            }
            self.arm_depth -= 1;
            parts.push(Doc::nest(2, Doc::concat(lines)));
        }
        Doc::concat(parts)
    }

    /// A header (S6 to S8): the head (`def name`, `theorem name ∀`), the
    /// parameters, and the result type or conclusion. On one line if it
    /// fits; otherwise the parameters fill lines at 4, each premise on a
    /// line of its own (D3564), and the conclusion on its own line at 4.
    fn header(
        &mut self,
        head: &[Element<'_>],
        params: &[Element<'_>],
        result: Option<Element<'_>>,
        unfolding: Option<Element<'_>>,
    ) -> Doc {
        let head_doc = self.join(head);
        let mut type_below = false;
        // A comment before the `:` (own-line, or ending the line before it)
        // leaves it to start a line, so its type stays on that line.
        let mut colon_apart = false;
        let mut colon_below_comment = false;
        let (colon, ty) = match result {
            Some(Element::Node(result)) => {
                let inner: Vec<Element> = result.children().collect();
                let first = Self::first(inner[0]);
                colon_below_comment = self.has_leading(inner[0]);
                colon_apart = !params.is_empty()
                    && (colon_below_comment || self.ends_line_with_comment_before(first));
                // A comment after the `:`, or a type that is a block of
                // lines, starts the type on a line of its own: joined to the
                // `:`, a block's first line would take the others as its
                // arguments (SW-3582).
                type_below = self.trivia[Self::last(inner[0])].trailing.is_some()
                    || inner
                        .get(1)
                        .is_some_and(|&el| Self::kind(el) == Some(NodeKind::Block));
                let colon = self.el(inner[0]);
                let ty = self.join(&inner[1..]);
                (Some(colon), Some(ty))
            }
            _ => (None, None),
        };
        let unfolding = unfolding.map(|el| self.el(el));
        if params.is_empty() {
            let mut parts = vec![head_doc];
            if let (Some(colon), Some(ty)) = (colon, ty) {
                parts.push(colon);
                if type_below {
                    // A comment break would start the type at the depth its
                    // own continuation lines use; it starts its own line
                    // instead, at 4, with the lines after it.
                    parts.push(Doc::nest(4, Doc::concat([Doc::HardLine, ty])));
                } else {
                    parts.push(Doc::text(" "));
                    parts.push(Doc::nest(4, ty));
                }
            }
            if let Some(unfolding) = unfolding {
                parts.push(Doc::nest(4, Doc::concat([Doc::Line, unfolding])));
            }
            return Doc::concat(parts);
        }
        // Runs of variables, each run a fill; each premise alone (D3564).
        let premises = self.premises(params);
        let mut runs: Vec<Doc> = Vec::new();
        let mut run: Vec<Doc> = vec![head_doc];
        let mut first_run = true;
        let last = params.len() - 1;
        let mut previous = head.last().copied();
        for (k, &param) in params.iter().enumerate() {
            let mut doc = self.el(param);
            if k == last
                && !colon_below_comment
                && let Some(colon) = &colon
            {
                doc = Doc::concat([doc, colon.clone()]);
            }
            // `def main()`: an empty `()` touching its name (or the one
            // before it) stays attached, as a call's does.
            let (first, end) = (Self::first(param), Self::last(param));
            let attached = end == first + 1
                && self.tokens[first].tok == Tok::LParen
                && previous.is_some_and(|prev| matches!(self.space_el(prev, param), Doc::Nil));
            previous = Some(param);
            if attached && !premises[k] && !run.is_empty() {
                let at = run.pop().expect("a run item");
                run.push(Doc::concat([at, doc]));
                continue;
            }
            if premises[k] {
                if !run.is_empty() {
                    runs.push(balanced_fill(std::mem::take(&mut run), first_run));
                    first_run = false;
                }
                runs.push(doc);
            } else if run.is_empty()
                && k > 0
                && premises[k - 1]
                && premises.get(k + 1).is_none_or(|&next| next)
                && let Some(premise) = runs.pop()
            {
                // A single variable between premises shares the line of
                // the premise before it, not a line of its own (D3571).
                runs.push(Doc::Fill(vec![premise, doc]));
            } else {
                run.push(doc);
            }
        }
        if !run.is_empty() {
            runs.push(balanced_fill(run, first_run));
        }
        let mut parts = Vec::new();
        for (k, run) in runs.into_iter().enumerate() {
            if k > 0 {
                parts.push(Doc::Line);
            }
            parts.push(run);
        }
        if let Some(ty) = ty {
            if colon_below_comment && let Some(colon) = colon {
                // Own-line comments make the `:` start a line at 4.
                parts.push(Doc::Line);
                parts.push(colon);
            }
            parts.push(match (colon_apart, type_below) {
                (false, _) => Doc::Line,
                (true, false) => Doc::text(" "),
                (true, true) => Doc::HardLine,
            });
            parts.push(ty);
        }
        if let Some(unfolding) = unfolding {
            parts.push(Doc::Line);
            parts.push(unfolding);
        }
        // The first run starts with the head, on the declaration's line.
        Doc::nest(4, Doc::concat(parts))
    }

    /// Which parameters are premises (D3564): the type has a relation or
    /// connective at its top, or at the end of its `→`/`∀` chain, or applies
    /// a capitalised name to an earlier parameter that is not a type.
    fn premises(&self, params: &[Element<'_>]) -> Vec<bool> {
        let mut earlier: Vec<&str> = Vec::new();
        let mut out = Vec::new();
        for &param in params {
            let Element::Node(param) = param else {
                out.push(false);
                continue;
            };
            let children: Vec<Element> = param.children().collect();
            let colon = children.iter().position(|&el| self.is_tok(el, &Tok::Colon));
            let names: Vec<&str> = children[..colon.unwrap_or(0)]
                .iter()
                .filter_map(|&el| match el {
                    Element::Leaf(leaf)
                        if matches!(self.tokens[leaf.index()].tok, Tok::Lower(_)) =>
                    {
                        Some(&self.src[leaf.text_range()])
                    }
                    _ => None,
                })
                .collect();
            let ty = colon.and_then(|c| children.get(c + 1).copied());
            let premise = ty.is_some_and(|ty| self.is_proposition(ty, &earlier));
            let is_type = ty.is_some_and(|ty| {
                matches!(self.tok(ty), Some(Tok::TypeU | Tok::Prop))
                    || Self::kind(ty) == Some(NodeKind::Universe)
            });
            if !is_type {
                earlier.extend(names);
            }
            out.push(premise);
        }
        out
    }

    fn is_proposition(&self, ty: Element<'_>, earlier: &[&str]) -> bool {
        let Element::Node(node) = ty else {
            return false;
        };
        let children: Vec<Element> = node.children().collect();
        match node.kind() {
            NodeKind::Binary => children
                .get(1)
                .and_then(|&op| self.tok(op))
                .is_some_and(|op| {
                    matches!(
                        op,
                        Tok::Equals
                            | Tok::NotEq
                            | Tok::Lt
                            | Tok::Le
                            | Tok::Gt
                            | Tok::Ge
                            | Tok::Subset
                            | Tok::Superset
                            | Tok::AndAnd
                            | Tok::OrOr
                            | Tok::EqEq
                    )
                }),
            NodeKind::Chain | NodeKind::Membership | NodeKind::Iff | NodeKind::Exists => true,
            NodeKind::Prefix => children
                .first()
                .is_some_and(|&el| self.is_tok(el, &Tok::Bang)),
            NodeKind::Arrow | NodeKind::FunctionType | NodeKind::Forall => children
                .last()
                .is_some_and(|&last| self.is_proposition(last, earlier)),
            NodeKind::Paren => children
                .get(1)
                .is_some_and(|&inner| self.is_proposition(inner, earlier)),
            NodeKind::App => {
                let capital = children.first().is_some_and(|&head| match head {
                    Element::Leaf(leaf) => {
                        let text = &self.src[leaf.text_range()];
                        let last = text.rsplit('.').next().unwrap_or(text);
                        last.starts_with(|c: char| c.is_ascii_uppercase())
                    }
                    Element::Node(_) => false,
                });
                capital
                    && children[1..].iter().any(|&arg| {
                        let mut found = false;
                        let (a, b) = (Self::first(arg), Self::last(arg));
                        for i in a..=b {
                            if let Tok::Lower(name) = &self.tokens[i].tok
                                && earlier.contains(&name.as_str())
                            {
                                found = true;
                            }
                        }
                        found
                    })
            }
            _ => false,
        }
    }

    /// Whether a `;` follows the element. It is then an expression `let`'s
    /// (`let x := e; body`), and the element ends the `let`'s value: a
    /// sequence's own `;` follows an operand, which takes in everything to
    /// its right. Nothing at the end of such an element may start a line
    /// that wasn't a block already: the parser would read a block there, and
    /// the `;` as a sequence's inside it (SW-8952).
    fn before_semi(&self, el: Element<'_>) -> bool {
        self.tokens
            .get(Self::last(el) + 1)
            .is_some_and(|t| t.tok == Tok::Semi)
    }

    /// Whether the element may not start a line where a body goes: it ends a
    /// `let`'s value ([`Self::before_semi`]), or would read as a `calc` step
    /// there ([`Self::step_like`]).
    fn stays_on_line(&self, el: Element<'_>) -> bool {
        self.before_semi(el) || self.step_like.contains(&Self::first(el))
    }

    /// Whether the element's last tokens are a block's: after an expression
    /// `let`'s value that ends so, only a `;` on a line of its own, left of
    /// the block, is the `let`'s (SW-8952).
    fn ends_in_block(&self, el: Element<'_>) -> bool {
        let mut last = Some(el);
        while let Some(Element::Node(node)) = last {
            if node.kind() == NodeKind::Block {
                return true;
            }
            last = node.children().last();
        }
        false
    }

    /// What follows a `:=` (S12, S17): the doc for a header that broke (the
    /// value below at 2), and the choice for one that didn't: on the line if
    /// all of it fits; on the line if it is a `match`, `calc`, comma bracket,
    /// text block or hug whose first line fits; else below.
    fn body_after(&mut self, value: &[Element<'_>]) -> (Doc, Doc) {
        self.body_after_in(value, false, false)
    }

    /// Whether the element is a sequence, or ends in one that nothing closes:
    /// `x => f v; y`. One in a block of its own is that block's.
    fn ends_in_sequence(el: Element<'_>) -> bool {
        let mut last = Some(el);
        while let Some(Element::Node(node)) = last {
            match node.kind() {
                NodeKind::Seq => return true,
                NodeKind::Block => return false,
                _ => last = node.children().last(),
            }
        }
        false
    }

    /// `body_after`, where `let_value` says the value is a `let`'s: a
    /// sequence there, or a value that ends in one, goes below, since its `;`
    /// on the `:=` line would read as the `let`'s own (SW-5370, SW-8972). A
    /// definition's or an arm's sequence body has no such `;` and joins the
    /// line. `decl_body` says it is a declaration's own `:=` body.
    fn body_after_in(
        &mut self,
        value: &[Element<'_>],
        let_value: bool,
        decl_body: bool,
    ) -> (Doc, Doc) {
        let doc = Doc::shared(self.join(value));
        let below = Doc::nest(2, Doc::concat([Doc::HardLine, doc.clone()]));
        // A comment ending the `:=` line (or `=>`) puts the value below
        // whatever else would fit: a hug assumes the value's first line is
        // the `:=` line.
        let after_comment = value.first().is_some_and(|&el| {
            let before = Self::first(el);
            before > 0 && self.trivia[before - 1].trailing.is_some()
        });
        if after_comment
            || value.first().is_some_and(|&el| {
                self.has_leading(el)
                    || Self::kind(el) == Some(NodeKind::Block)
                    || (let_value && Self::ends_in_sequence(el))
            })
        {
            return (below.clone(), below);
        }
        let stays = value.last().is_some_and(|&el| self.before_semi(el))
            || value.first().is_some_and(|&el| self.stays_on_line(el));
        let mut options = vec![Doc::flat(Doc::concat([Doc::text(" "), doc.clone()]))];
        if let [el] = value {
            let el = *el;
            let match_hug = match el {
                Element::Node(node)
                    if matches!(node.kind(), NodeKind::Match | NodeKind::Induct) =>
                {
                    self.match_hugs.get(&node.token_range().start).cloned()
                }
                _ => None,
            };
            // An `if` holding a text block never hugs: when its clauses
            // break (a block branch), `else` would start a line at the
            // declaration's own column, a new declaration to the parser.
            let opens = match_hug.is_none()
                && matches!(
                    Self::kind(el),
                    Some(
                        NodeKind::Reify
                            | NodeKind::ClauseLambda
                            | NodeKind::Calc
                            | NodeKind::List
                            | NodeKind::Record
                            | NodeKind::Tuple
                    )
                )
                || (self.holds_text_block(el) && Self::kind(el) != Some(NodeKind::If));
            // D3571: a record, list, tuple or hugging call goes below when
            // it fits on one line there; it hugs only when it can't.
            let hugs_after = matches!(
                Self::kind(el),
                Some(NodeKind::List | NodeKind::Record | NodeKind::Tuple)
            ) || matches!(el, Element::Node(node)
                if node.kind() == NodeKind::App
                    && self.hugs.contains_key(&node.token_range().start));
            if hugs_after && !stays {
                options.push(Doc::OneLineBelow(Box::new(doc.clone())));
            }
            if let Some(hug) = match_hug {
                // D3553, S12: a `match` joins the `:=` line only when its
                // whole `match … with` fits there; the scrutinee must not
                // wrap level with the arms.
                options.push(Doc::concat([Doc::text(" "), hug]));
            } else if let Element::Node(node) = el
                && node.kind() == NodeKind::Calc
                && let Some(hug) = self.calc_hugs.get(&node.token_range().start).cloned()
            {
                // `calc` joins the `:=` line only with its first expression
                // whole on it; one that wraps there goes below with the
                // calc, not split across the steps' column.
                options.push(Doc::concat([Doc::text(" "), hug]));
            } else if opens {
                options.push(Doc::concat([Doc::text(" "), doc.clone()]));
            } else if let Element::Node(node) = el
                && node.kind() == NodeKind::Lambda
            {
                // D3568: a lambda stays on the `:=` line, its body below
                // at 2, as a last-argument lambda hugs.
                let (_, open) = self.lambda_both(node);
                options.push(Doc::concat([Doc::text(" "), open]));
            } else if let Element::Node(node) = el
                && matches!(node.kind(), NodeKind::Forall | NodeKind::Exists)
                && {
                    let parts: Vec<Element> = node.children().collect();
                    parts.len() >= 2
                        && self.is_tok(parts[parts.len() - 2], &Tok::FatArrow)
                        && self.block_after_plain_arrow(&parts, parts.len() - 2)
                }
            {
                // As a lambda does: a quantifier over a block stays on the
                // `:=` line, its block below at 2 (SW-3981).
                options.push(Doc::concat([Doc::text(" "), doc.clone()]));
            } else if let Element::Node(node) = el
                && node.kind() == NodeKind::App
                && !(decl_body && Self::ends_in_clause_lambda(node))
                && let Some(hug) = self.hugs.get(&node.token_range().start).cloned()
            {
                // A hugged clause lambda's `|` clauses would sit at 2 under
                // the definition, where they read as the definition's own,
                // so such a call goes below the `:=` instead.
                options.push(Doc::concat([Doc::text(" "), hug]));
            }
        }
        if stays {
            let inline = Doc::concat([Doc::text(" "), doc]);
            options.push(inline.clone());
            return (inline, Doc::Choice(options));
        }
        options.push(below.clone());
        (below, Doc::Choice(options))
    }

    /// The head of a type, interface or ability, `type Name (a: A) (b: B)
    /// : Prop = ...`: where the binders don't fit they fill lines at 4,
    /// each whole, as a definition's parameters do (S6), never broken
    /// inside a binder's type. The `:` result sticks to the last binder.
    /// With a comment among the binders the plain join stands.
    fn binder_head(&mut self, els: &[Element<'_>]) -> Doc {
        let is_binder = |el: &Element<'_>| Self::kind(*el) == Some(NodeKind::Binder);
        let Some(start) = els.iter().position(is_binder) else {
            return self.join(els);
        };
        let mut end = start + els[start..].iter().take_while(|el| is_binder(el)).count();
        if start == 0 || self.comment_between(&els[start - 1..end]) {
            return self.join(els);
        }
        let mut items: Vec<Doc> = Vec::new();
        for k in start..end {
            let doc = self.el(els[k]);
            if k == start {
                let head = self.join(&els[..start]);
                let space = self.space_el(els[k - 1], els[k]);
                items.push(Doc::concat([head, space, doc]));
            } else {
                items.push(doc);
            }
        }
        if let Some(&result) = els.get(end)
            && Self::kind(result) == Some(NodeKind::ResultType)
        {
            let space = self.space_el(els[end - 1], result);
            let doc = self.el(result);
            let last = items.pop().expect("a binder");
            items.push(Doc::concat([last, space, doc]));
            end += 1;
        }
        let mut parts = vec![Doc::nest(4, balanced_fill(items, true))];
        if end < els.len() {
            parts.push(self.space_el(els[end - 1], els[end]));
            parts.push(self.join(&els[end..]));
        }
        Doc::concat(parts)
    }

    /// A data type (S14, D3566 (b), D3605): its constructors on one line if
    /// the whole declaration fits in [`TYPE_WIDTH`], otherwise one a line
    /// at 2.
    fn data_type(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let split = children
            .iter()
            .position(|&el| Self::kind(el) == Some(NodeKind::Constructor))
            .unwrap_or(children.len());
        let (attrs, rest) = self.split_attributes(&children[..split]);
        let head = self.binder_head(rest);
        let mut lines = Vec::new();
        for &ctor in &children[split..] {
            if Self::kind(ctor) != Some(NodeKind::Constructor) {
                return self.unexpected(node, "a head then constructors");
            }
            self.mark_item(ctor);
            lines.push(Doc::Line);
            lines.push(self.el(ctor));
        }
        if self.holds_trailing_comment(node) {
            lines.push(Doc::BreakParent);
        }
        Doc::concat([
            attrs,
            Doc::narrow_group(
                TYPE_WIDTH,
                Doc::concat([head, Doc::nest(2, Doc::concat(lines))]),
            ),
        ])
    }

    /// Attributes above a declaration, each on its own line (S5), and the
    /// rest.
    fn split_attributes<'e>(&mut self, els: &'e [Element<'e>]) -> (Doc, &'e [Element<'e>]) {
        let mut parts = Vec::new();
        let mut k = 0;
        while let Some(&el) = els.get(k)
            && Self::kind(el) == Some(NodeKind::Attributes)
        {
            parts.push(self.el(el));
            parts.push(Doc::HardLine);
            k += 1;
        }
        if k > 0
            && let Some(&el) = els.get(k)
        {
            parts.push(self.comments_above(Self::first(el)));
        }
        (Doc::concat(parts), &els[k..])
    }

    /// Own-line comments before token `i`, which starts a line at the
    /// indentation in force (a declaration's keyword after its attributes),
    /// each on a line of its own there; the token's own [`Self::leading`]
    /// no longer prints them. As a continuation, the declaration would be
    /// indented past its arms.
    fn comments_above(&mut self, i: usize) -> Doc {
        let mut parts = Vec::new();
        for comment in &self.trivia[i].leading {
            if comment.blank_lines_before > 0 {
                parts.push(Doc::Blank);
            }
            parts.push(Doc::text(&comment.text));
            parts.push(Doc::HardLine);
        }
        if !parts.is_empty() && self.trivia[i].blank_lines_before > 0 {
            parts.push(Doc::Blank);
        }
        self.hoisted[i] = true;
        Doc::concat(parts)
    }

    /// `| C fields`: the fields stay on its line (S14).
    fn constructor(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let mut parts = Vec::new();
        for (k, &el) in children.iter().enumerate() {
            if k > 0 {
                let space = self.space_el(children[k - 1], el);
                if Self::kind(el) == Some(NodeKind::Binder) {
                    parts.push(Doc::nest(4, Doc::concat([Doc::Line])));
                } else {
                    parts.push(space);
                }
            }
            parts.push(self.el(el));
        }
        Doc::group(Doc::concat(parts))
    }

    /// Record types, interfaces and type synonyms: a header, then `=` and
    /// a record's fields (S15) or a type (S6, S34).
    fn type_decl(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let (attrs, rest) = self.split_attributes(&children);
        let rest = rest.to_vec();
        if node.kind() == NodeKind::TypeSynonym
            && let Some((&Element::Node(body), head)) = rest.split_last()
            && body.kind() == NodeKind::Body
        {
            let head = self.binder_head(head);
            let inner: Vec<Element> = body.children().collect();
            let equals = self.el(inner[0]);
            let (_, choice) = self.body_after(&inner[1..]);
            return Doc::concat([attrs, head, Doc::text(" "), equals, choice]);
        }
        if matches!(node.kind(), NodeKind::RecordType | NodeKind::Interface) {
            for &el in &rest {
                if let Element::Node(fields) = el
                    && fields.kind() == NodeKind::Fields
                {
                    self.narrow_fields.insert(fields.token_range().start);
                }
            }
        }
        let doc = self.binder_head(&rest);
        Doc::concat([attrs, doc])
    }

    /// `ability A where` and one operation a line at 2 (S16).
    fn ability(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let (attrs, rest) = self.split_attributes(&children);
        let rest = rest.to_vec();
        let split = rest
            .iter()
            .position(|&el| Self::kind(el) == Some(NodeKind::AbilityOp))
            .unwrap_or(rest.len());
        let head = self.binder_head(&rest[..split]);
        let mut lines = Vec::new();
        for &op in &rest[split..] {
            self.mark_item(op);
            lines.push(Doc::HardLine);
            lines.push(self.el(op));
        }
        Doc::concat([attrs, head, Doc::nest(2, Doc::concat(lines))])
    }

    /// `import M (a, b)`: the list is a comma bracket (S2).
    fn import(&mut self, node: Node<'_>) -> Doc {
        self.comma_bracket(node)
    }

    /// A comma bracket (S31, D1012): on one line if it fits, otherwise one
    /// item a line at 2 with the closer on its own line. Whatever comes
    /// before the opener (`import M`) stays in front of it; a record
    /// update's `{ r |` stays on the opening line.
    fn comma_bracket(&mut self, node: Node<'_>) -> Doc {
        let narrow = node.kind() == NodeKind::Fields
            && self.narrow_fields.contains(&node.token_range().start);
        let content = self.comma_bracket_content(node);
        if narrow {
            Doc::narrow_group(TYPE_WIDTH, content)
        } else {
            Doc::group(content)
        }
    }

    /// `[for x in xs, if c => e]` (S41): on one line if it fits; otherwise
    /// `[ for ` and the first qualifier, each other qualifier on a line of
    /// its own under the first, the last ending in `=>`, and the result
    /// below the `for` at 2, the `]` after it. The lines are placed from the
    /// `[`, so they stay right of it wherever it is.
    fn comprehension(&mut self, node: Node<'_>) -> Doc {
        // As in `paren`.
        let depth = std::mem::take(&mut self.arm_depth);
        let doc = self.comprehension_parts(node);
        self.arm_depth = depth;
        doc
    }

    fn comprehension_parts(&mut self, node: Node<'_>) -> Doc {
        let mut children: Vec<Element> = node.children().collect();
        // A trailing comma, `[for x in xs => x,]`, is kept after the result.
        let comma = (children.len() > 2 && self.is_tok(children[children.len() - 2], &Tok::Comma))
            .then(|| children.remove(children.len() - 2));
        let n = children.len();
        let arrow = children
            .iter()
            .position(|&el| self.is_tok(el, &Tok::FatArrow));
        let Some(arrow) = arrow.filter(|&arrow| {
            arrow > 2
                && arrow + 3 == n
                && self.is_tok(children[0], &Tok::LBracket)
                && self.is_tok(children[1], &Tok::KwFor)
                && self.is_tok(children[n - 1], &Tok::RBracket)
        }) else {
            return self.unexpected(
                node,
                "a comprehension's `[for`, qualifiers, `=>`, result and `]`",
            );
        };
        let id = self.fresh_id();
        let space_if_broken = || Doc::IfBroken {
            id,
            broken: Box::new(Doc::text(" ")),
            flat: Box::new(Doc::Nil),
        };
        let mut qualifiers = Vec::new();
        for k in 2..=arrow {
            let el = children[k];
            if k > 2 {
                if self.is_tok(children[k - 1], &Tok::Comma) {
                    qualifiers.push(Doc::Line);
                } else {
                    qualifiers.push(self.space_el(children[k - 1], el));
                }
            }
            qualifiers.push(self.el(el));
        }
        let open = self.el(children[0]);
        let keyword = self.el(children[1]);
        let space = self.space_el(children[1], children[2]);
        let mut result = self.el(children[arrow + 1]);
        if let Some(comma) = comma {
            result = Doc::concat([result, self.el(comma)]);
        }
        let close = self.el(children[n - 1]);
        let content = Doc::align(Doc::concat([
            open,
            space_if_broken(),
            keyword,
            space,
            Doc::nest(6, Doc::concat(qualifiers)),
            Doc::nest(2, Doc::concat([Doc::Line, result])),
            space_if_broken(),
            close,
        ]));
        let hard = content.forces_break();
        Doc::IdGroup(id, Box::new(content), hard)
    }

    /// A comma bracket's parts, not yet grouped.
    fn comma_bracket_content(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let Some(open) = children
            .iter()
            .position(|&el| self.tok(el).is_some_and(opener))
        else {
            return self.join(&children);
        };
        let close = children.len() - 1;
        if close <= open || !self.tok(children[close]).is_some_and(closer) {
            return self.join(&children);
        }
        let brace = self.is_tok(children[open], &Tok::LBrace);
        let mut prefix = self.join(&children[..=open]);
        let mut inside = &children[open + 1..close];
        if inside.is_empty() {
            return self.join(&children);
        }
        // `{ r | …`: the record being updated stays with the opener.
        if brace
            && let Some(bar) = inside.iter().position(|&el| self.is_tok(el, &Tok::Pipe))
            && bar > 0
            && !inside[..bar].iter().any(|&el| self.is_tok(el, &Tok::Comma))
        {
            // A block's lines must share a column, so its first can't follow
            // the opener: it starts the line below at 2 (SW-4853).
            let block = Self::kind(inside[0]) == Some(NodeKind::Block);
            // A trailing comment on the base belongs to the `{ r |` line,
            // so it prints after the bar, not between the base and it
            // (SW-3487).
            let comment_at = self.comment_at_end(inside[bar - 1]);
            let saved = self.defer_trailing;
            if comment_at.is_some() {
                self.defer_trailing = comment_at;
            }
            let base = self.join(&inside[..=bar]);
            self.defer_trailing = saved;
            let comment = comment_at.map(|i| self.trailing(i)).unwrap_or_default();
            prefix = if block {
                Doc::concat([
                    prefix,
                    Doc::nest(2, Doc::concat([Doc::HardLine, base, Doc::concat(comment)])),
                ])
            } else {
                let space = self.space_el(children[open], inside[0]);
                Doc::concat([prefix, space, base, Doc::concat(comment)])
            };
            inside = &inside[bar + 1..];
        }
        // As in `paren`, now that a record update's own `|` is behind.
        let depth = std::mem::take(&mut self.arm_depth);
        let edge = if brace { Doc::Line } else { Doc::SoftLine };
        let doc = self.comma_items(node, &children, prefix, inside, edge);
        self.arm_depth = depth;
        doc
    }

    /// A comma bracket's `prefix`, the items `inside` it and its closer, with
    /// `edge` after the prefix and before the closer.
    fn comma_items(
        &mut self,
        node: Node<'_>,
        children: &[Element<'_>],
        prefix: Doc,
        inside: &[Element<'_>],
        edge: Doc,
    ) -> Doc {
        let close = children.len() - 1;
        // Items between commas. The last has no comma after it (tidy pass
        // P2); a bracket that ends in one has nothing to print.
        let mut items: Vec<(Vec<Element>, Option<Element>)> = Vec::new();
        let mut current = Vec::new();
        for &el in inside {
            if self.is_tok(el, &Tok::Comma) {
                items.push((std::mem::take(&mut current), Some(el)));
            } else {
                current.push(el);
            }
        }
        if current.is_empty() {
            return self.unexpected(node, "a bracket whose last item follows its last comma");
        }
        items.push((current, None));
        // D3572: a list of only plain values fills its lines, the bracket
        // staying on the first. A tuple pattern of only names and `_` does
        // too (proof-tuples.md §5: a proof of a long `∃`/`∧` chain is
        // opened by one tuple, whose one-per-line form would be taller than
        // the nested constructors it replaces).
        let pattern_names = node.kind() == NodeKind::PatternTuple;
        let plain = (node.kind() == NodeKind::List || pattern_names)
            && inside.len() == items.len() * 2 - 1
            && !self.holds_trailing_comment(node)
            && items.iter().all(|(item, _)| {
                matches!(item.as_slice(), [el @ Element::Leaf(_)]
                if !self.has_leading(*el)
                    && match self.tok(*el) {
                        Some(Tok::Lower(_)) => true,
                        Some(Tok::Underscore) => pattern_names,
                        Some(
                            Tok::Num(_)
                            | Tok::Float(_)
                            | Tok::Char(_)
                            | Tok::Str(_)
                            | Tok::Upper(_),
                        ) => !pattern_names,
                        _ => false,
                    })
            });
        // The first item of a list of only plain values is no item for blank
        // lines: filled, its blank line would write nothing mid-line but
        // still break the groups around it (SW-3963). `plain` also needs no
        // trailing comment, which `calm` can't see through; this doesn't.
        let all_plain = (node.kind() == NodeKind::List || pattern_names)
            && items.iter().all(|(item, _)| {
                matches!(item.as_slice(), [el @ Element::Leaf(_)]
                if !self.has_leading(*el)
                    && match self.tok(*el) {
                        Some(Tok::Lower(_)) => true,
                        Some(Tok::Underscore) => pattern_names,
                        Some(
                            Tok::Num(_)
                            | Tok::Float(_)
                            | Tok::Char(_)
                            | Tok::Str(_)
                            | Tok::Upper(_),
                        ) => !pattern_names,
                        _ => false,
                    })
            });
        if plain {
            let mut cells = Vec::new();
            for (k, (item, comma)) in items.iter().enumerate() {
                if k > 0 || !all_plain {
                    self.mark_item(item[0]);
                }
                let mut cell = vec![self.join(item)];
                if let Some(comma) = comma {
                    cell.push(self.el(*comma));
                }
                cells.push(Doc::concat(cell));
            }
            let closer_doc = self.el(children[close]);
            return Doc::concat([prefix, Doc::nest(2, Doc::Fill(cells)), closer_doc]);
        }
        let mut body = Vec::new();
        for (k, (item, comma)) in items.iter().enumerate() {
            if item.is_empty() {
                return self.unexpected(node, "a bracket with an item between each pair of commas");
            }
            if k > 0 || !all_plain {
                self.mark_item(item[0]);
            }
            body.push(if k == 0 { edge.clone() } else { Doc::Line });
            body.push(self.join(item));
            if let Some(comma) = comma {
                body.push(self.token_text(Self::first(*comma)));
            }
        }
        let closer_doc = self.el(children[close]);
        let mut parts = vec![prefix, Doc::nest(2, Doc::concat(body)), edge, closer_doc];
        if self.holds_trailing_comment(node) {
            parts.push(Doc::BreakParent);
        }
        Doc::concat(parts)
    }

    /// A block's lines, each at the block's column (S17).
    fn block(&mut self, node: Node<'_>) -> Doc {
        let mut parts = Vec::new();
        let mut lines = node.children().enumerate().peekable();
        while let Some((k, line)) = lines.next() {
            if k > 0 {
                self.mark_item(line);
                parts.push(Doc::HardLine);
            }
            // Only the last line can have an enclosing construct's next
            // alternative after it, which a one-line `match` there would
            // take as its own (S20).
            let depth = self.arm_depth;
            if lines.peek().is_some() {
                self.arm_depth = 0;
            }
            parts.push(self.el(line));
            self.arm_depth = depth;
        }
        Doc::concat(parts)
    }

    /// Whether an element holds a comment: one before its first token or
    /// after one of its tokens.
    fn holds_comment(&self, el: Element<'_>) -> bool {
        let (a, b) = (Self::first(el), Self::last(el));
        (a..=b).any(|i| self.trivia[i].trailing.is_some() || !self.trivia[i].leading.is_empty())
    }

    /// What follows a `let`'s `:=`; nothing where it has none.
    fn let_value<'n>(&self, node: Node<'n>) -> Vec<Element<'n>> {
        node.children()
            .skip_while(|&el| !self.is_tok(el, &Tok::ColonEq))
            .skip(1)
            .collect()
    }

    /// Whether an element holds an expression `let`.
    fn holds_let(el: Element<'_>) -> bool {
        matches!(el, Element::Node(node) if node.kind() == NodeKind::LetExpr
            || node.children().any(Self::holds_let))
    }

    /// Whether an expression `let`'s value is one whose own comment break
    /// the parser reads as a new block: a lambda's body after `=>`, or an
    /// `if`'s branch. Other values already break over comments on the
    /// `:=` line (SW-3574), so they stay there (SW-5204, SW-5367).
    fn let_value_breaks_over_comment(&self, value: &[Element<'_>]) -> bool {
        matches!(value, [el] if matches!(
            Self::kind(*el),
            Some(NodeKind::Lambda | NodeKind::If)
        ) && self.holds_comment(*el))
    }

    /// Whether an expression `let`'s value is printed as a block of its own,
    /// below the `:=`, with the `;` on a line left of it: where the value
    /// starts below for a comment, but would be a block there that takes the
    /// `;`, since it ends in a block or the `let` stands deeper than the
    /// block around it (SW-8960).
    fn let_value_own_block(&self, value: &[Element<'_>]) -> bool {
        let [el] = value else {
            return false;
        };
        let below = self.has_leading(*el)
            || (self.let_value_breaks_over_comment(value)
                && !Self::holds_let(*el)
                && !self.in_header);
        (Self::kind(*el) != Some(NodeKind::Block) || self.has_leading(*el))
            && (self.ends_line_with_comment_before(Self::first(*el))
                || (below
                    && (self.ends_in_block(*el)
                        || (self.place == Place::Inside && self.takes_semi(*el)))))
    }

    /// Whether a comment puts what `el` ends in on a line of its own after a
    /// `=>`, `then`, `else`, `:=` or `;`, where it is a block to the parser
    /// and takes the `;` after it. `safe_lambda` leaves out a lambda's own
    /// `=>`: its body starts at the value's column ([`Self::safe_let_value`]).
    /// Before a value that ends in a block of several lines, whose `;` has a
    /// line of its own, only a comment on the `let`'s line counts: what
    /// follows it would start in the `;`'s column.
    fn comment_before_end(&self, el: Element<'_>, safe_lambda: bool) -> bool {
        let block = self.ends_in_block(el);
        let (mut el, mut safe) = (el, safe_lambda);
        while let Element::Node(node) = el {
            if block
                && !matches!(
                    node.kind(),
                    NodeKind::Lambda
                        | NodeKind::Forall
                        | NodeKind::Exists
                        | NodeKind::Rewrite
                        | NodeKind::Cases
                        | NodeKind::Walk
                        | NodeKind::Facts
                        | NodeKind::Prefix
                )
            {
                return false;
            }
            let children: Vec<Element> = node.children().collect();
            let [.., before, last] = children[..] else {
                return false;
            };
            let opens = matches!(
                self.tok(before),
                Some(Tok::FatArrow | Tok::KwThen | Tok::KwElse | Tok::ColonEq | Tok::Semi)
            );
            if opens
                && Self::kind(last) != Some(NodeKind::Block)
                && !(safe && node.kind() == NodeKind::Lambda)
                && (self.has_leading(last) || self.ends_line_with_comment_before(Self::first(last)))
            {
                // A quantifier's body goes below at 2 for a comment above it.
                let deeper = matches!(node.kind(), NodeKind::Forall | NodeKind::Exists)
                    && self.has_leading(last);
                return if block {
                    !deeper
                } else {
                    self.takes_semi(last)
                };
            }
            safe = false;
            el = last;
        }
        false
    }

    /// Whether a `;` after the element, where that is a block's line, goes on
    /// with it as a sequence. The parser looks for one only after a whole
    /// expression, which a `calc` step without a proof and a `rewrite`'s last
    /// rule aren't.
    fn takes_semi(&self, el: Element<'_>) -> bool {
        use NodeKind::*;
        let Element::Node(node) = el else {
            return true;
        };
        let children: Vec<Element> = node.children().collect();
        let Some(&last) = children.last() else {
            return true;
        };
        let has = |tok: &Tok| children.iter().any(|&child| self.is_tok(child, tok));
        let whole = match node.kind() {
            Lambda | Forall | Exists | If | LetExpr | Match | Handle | Reify | Induct
            | ClauseLambda | Arm | HandlerClause | InductArm | Calc => {
                return self.takes_semi(last);
            }
            Rewrite | Cases | Walk | Facts if has(&Tok::KwThen) => return self.takes_semi(last),
            CalcStep if has(&Tok::ColonEq) => return self.takes_semi(last),
            Rewrite | RewriteRule | RewriteRules | CalcStep => false,
            _ => true,
        };
        let open = matches!(
            Self::kind(last),
            Some(
                Lambda
                    | Forall
                    | Exists
                    | If
                    | LetExpr
                    | Match
                    | Handle
                    | Reify
                    | Induct
                    | ClauseLambda
                    | Calc
                    | Rewrite
                    | Cases
                    | Walk
                    | Facts
                    | Arrow
                    | FunctionType
                    | RewriteRule
                    | RewriteRules
            )
        );
        if open { self.takes_semi(last) } else { whole }
    }

    /// Whether an expression `let`'s value starts below its `:=` because a
    /// comment is before it or breaks one of the two forms above, where
    /// the parser would read a block and lose the `;` after the value
    /// (SW-4917, SW-5204, SW-5367).
    fn let_value_comment_below(&self, node: Node<'_>) -> bool {
        let value = &self.let_value(node)[..];
        value.first().is_some_and(|&el| self.has_leading(el))
            || self.let_value_breaks_over_comment(value)
    }

    /// `let p := value` (S17): the value as a body after `:=` (S12).
    fn let_line(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let Some(assign) = children
            .iter()
            .position(|&el| self.is_tok(el, &Tok::ColonEq))
        else {
            return self.join(&children);
        };
        // As a header (S6): a value after a `let` line that broke goes below.
        let head = self.join(&children[..=assign]);
        // Read before the value is built: a `let` in the value sets it too.
        let expr_let = self
            .expr_let
            .filter(|&(start, _)| start == node.token_range().start);
        if let Some((_, true)) = expr_let {
            // The `;`'s line is 2 in from the `let`'s ([`Self::sequence`]).
            let value = self.placed(Place::Block, |rules| rules.join(&children[assign + 1..]));
            let value = Doc::nest(2, Doc::concat([Doc::HardLine, value]));
            return Doc::concat([head, value]);
        }
        let (below, choice) = self.body_after_in(&children[assign + 1..], true, false);
        // An expression `let`'s value never goes below a header that broke:
        // a value starting a line is a block, where the `;` after it
        // would be a sequence's, not the `let`'s.
        if expr_let.is_some() {
            // Not even when the value itself breaks over a comment: it
            // starts on the `:=` line and goes on below.
            let value = &children[assign + 1..];
            let comment_below = value.first().is_some_and(|&el| self.has_leading(el));
            // A value that holds a `let` of its own stays on the `:=` line.
            let comment_inside = self.let_value_breaks_over_comment(value)
                && !value.iter().any(|&el| Self::holds_let(el));
            let starts_below = comment_below
                || value.first().is_some_and(|&el| {
                    let first = Self::first(el);
                    Self::kind(el) == Some(NodeKind::Block)
                        || self.ends_line_with_comment_before(first)
                });
            if !starts_below {
                // In a header no block holds the `let`: a value starting its
                // own line there is a block, which takes the `;` (SW-5472).
                if comment_inside && !self.in_header {
                    // A comment inside the value (SW-5204, SW-5367) breaks
                    // a line in it. Starting the value below at the
                    // indentation in force makes that a line of the block
                    // rather than a new block: the `;` after it still
                    // belongs to the `let`. Its own breaks stay at that
                    // column too (`safe_let_value`).
                    let saved = self.safe_let_value.replace(Self::first(value[0]));
                    let value = self.join(value);
                    self.safe_let_value = saved;
                    return Doc::concat([head, Doc::HardLine, value]);
                }
                let value = self.join(value);
                return Doc::concat([head, Doc::text(" "), value]);
            }
            if comment_below {
                // An own-line comment between the `:=` and the value keeps
                // the value on the line below at the indentation in force,
                // where it is a continuation of the `:=` line rather than a
                // block: the `;` after it still belongs to the `let`
                // (SW-4917). The sequence leaves its later lines there too.
                return Doc::concat([head, Doc::HardLine, self.join(value)]);
            }
            return Doc::concat([head, choice]);
        }
        let id = self.fresh_id();
        let hard = head.forces_break();
        Doc::concat([
            Doc::IdGroup(id, Box::new(head), hard),
            Doc::IfBroken {
                id,
                broken: Box::new(below),
                flat: Box::new(choice),
            },
        ])
    }

    /// Whether an argument stays on the function's line in a broken call
    /// (D3567 (c)): a name, a literal, `_`, `?`, a dotted name or `f()`.
    fn simple(&self, el: Element<'_>) -> bool {
        match el {
            Element::Leaf(_) => true,
            Element::Node(node) => {
                let children: Vec<Element> = node.children().collect();
                match node.kind() {
                    NodeKind::FieldAccess => children.iter().all(|&c| self.simple(c)),
                    NodeKind::App => {
                        children.len() == 2
                            && matches!(children[0], Element::Leaf(_))
                            && Self::kind(children[1]) == Some(NodeKind::Unit)
                    }
                    NodeKind::Unit => true,
                    // `[]`, `{}`: literals.
                    NodeKind::List | NodeKind::Record | NodeKind::Tuple => children.len() == 2,
                    NodeKind::Prefix | NodeKind::PatternNegative => {
                        children.iter().all(|&c| matches!(c, Element::Leaf(_)))
                    }
                    _ => false,
                }
            }
        }
    }

    /// Whether a call's last argument is a bracketed clause lambda.
    fn ends_in_clause_lambda(node: Node<'_>) -> bool {
        node.children().last().is_some_and(|last| {
            matches!(last, Element::Node(paren) if paren.kind() == NodeKind::Paren
                && paren.children().any(|c| Self::kind(c) == Some(NodeKind::ClauseLambda)))
        })
    }

    /// Whether the last argument of a call can hug (S23): a lambda or clause
    /// lambda in brackets, a list, a record or a tuple.
    fn huggable(&self, el: Element<'_>) -> bool {
        match el {
            Element::Leaf(_) => false,
            Element::Node(node) => match node.kind() {
                NodeKind::List | NodeKind::Record | NodeKind::Tuple => true,
                NodeKind::Paren => node.children().any(|c| {
                    matches!(
                        Self::kind(c),
                        Some(NodeKind::Lambda | NodeKind::ClauseLambda | NodeKind::Block)
                    )
                }),
                _ => false,
            },
        }
    }

    /// The doc of a call's last argument, and its hug (S23): the same
    /// argument opening downwards. The parts are built once and shared.
    fn last_argument(&mut self, el: Element<'_>) -> (Doc, Option<Doc>) {
        let Element::Node(node) = el else {
            return (self.el(el), None);
        };
        if self.no_hug || !self.huggable(el) {
            return (self.el(el), None);
        }
        let first = node.token_range().start;
        let leading = Doc::concat(self.leading(first));
        let saved = std::mem::replace(&mut self.hoisted[first], true);
        let (normal, hug) = match node.kind() {
            NodeKind::Paren => {
                let inner: Vec<Element> = node.children().collect();
                let (mut normal, mut hug) = (Vec::new(), Vec::new());
                // As in `paren`.
                let depth = std::mem::take(&mut self.arm_depth);
                for (k, &el) in inner.iter().enumerate() {
                    if k > 0 {
                        let space = self.space_el(inner[k - 1], el);
                        normal.push(space.clone());
                        hug.push(space);
                    }
                    match el {
                        Element::Node(lambda) if lambda.kind() == NodeKind::Lambda => {
                            let (flat, open) = self.lambda_both(lambda);
                            normal.push(flat);
                            hug.push(open);
                        }
                        // A block opens below the bracket at 2 (S17).
                        Element::Node(block) if block.kind() == NodeKind::Block => {
                            let doc = self.el(el);
                            normal.pop();
                            hug.pop();
                            let below =
                                Doc::shared(Doc::nest(2, Doc::concat([Doc::HardLine, doc])));
                            normal.push(below.clone());
                            hug.push(below);
                        }
                        _ => {
                            let doc = Doc::shared(self.el(el));
                            normal.push(doc.clone());
                            hug.push(doc);
                        }
                    }
                }
                self.arm_depth = depth;
                (Doc::concat(normal), Doc::concat(hug))
            }
            _ => {
                let content = Doc::shared(self.comma_bracket_content(node));
                let hard = content.forces_break();
                (
                    Doc::Group(Box::new(content.clone()), hard),
                    Doc::Group(Box::new(content), true),
                )
            }
        };
        self.hoisted[first] = saved;
        // Displaced as `el` displaces a node, so a comment that puts the
        // argument on a line of its own indents its inside from there.
        let (normal, hug) = if !self.trivia[first].leading.is_empty()
            || self.ends_line_with_comment_before(first)
        {
            (Doc::displaced(normal), Doc::displaced(hug))
        } else {
            (normal, hug)
        };
        (
            Doc::concat([leading.clone(), normal]),
            Some(Doc::concat([leading, hug])),
        )
    }

    /// Docs of elements, joined on one line.
    fn join_docs(&self, els: &[Element<'_>], docs: &[Doc]) -> Doc {
        let mut parts = Vec::new();
        for (k, doc) in docs.iter().enumerate() {
            if k > 0 {
                parts.push(self.space_el(els[k - 1], els[k]));
            }
            parts.push(doc.clone());
        }
        Doc::concat(parts)
    }

    /// Whether the element must not start a line: a method section, `.f a`,
    /// would read as a field of the line before (S26), and `_` could read as
    /// the next step of a `calc` around it.
    fn section(&self, el: Element<'_>) -> bool {
        Self::kind(el) == Some(NodeKind::Section) || self.is_tok(el, &Tok::Underscore)
    }

    /// A call (S23, D3567 (c)): on one line if it fits; else hugging its
    /// last argument if that can and the line up to it fits; else the
    /// function and its leading simple arguments on the line and each other
    /// argument on its own line at 2.
    fn app(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let n = children.len();
        let mut docs: Vec<Doc> = Vec::with_capacity(n);
        for &child in &children[..n - 1] {
            let doc = self.el(child);
            docs.push(Doc::shared(doc));
        }
        let (last, hug) = self.last_argument(children[n - 1]);
        docs.push(Doc::shared(last));
        let all = self.join_docs(&children, &docs);
        let mut keep = 1;
        while keep < n
            && (self.simple(children[keep]) || self.section(children[keep]))
            && !self.ends_with_comment(children[keep - 1])
        {
            keep += 1;
        }
        if keep == n {
            return self.fill_call(&children, &docs).unwrap_or(all);
        }
        let mut options = vec![Doc::flat(all)];
        if let Some(hug) = hug {
            let front = self.join_docs(&children[..n - 1], &docs[..n - 1]);
            let space = self.space_el(children[n - 2], children[n - 1]);
            let hug = Doc::shared(Doc::concat([Doc::flat(front), space, hug]));
            self.hugs.insert(node.token_range().start, hug.clone());
            options.push(hug);
        }
        // D3569 for the leading plain arguments: when they alone pass the
        // width they fill lines at 4, and the other arguments follow at 4
        // too, so they don't sit left of the continuation.
        let fill_front = keep > 2 && !self.comment_between(&children[..keep]);
        let front_id = self.fresh_id();
        let front = if fill_front {
            let (function, fill) = self.call_fill(&children[..keep], &docs[..keep]);
            Doc::concat([function, Doc::IdGroup(front_id, Box::new(fill), false)])
        } else {
            self.join_docs(&children[..keep], &docs[..keep])
        };
        let mut rest = Vec::new();
        for k in keep..n {
            if self.section(children[k]) && !self.ends_with_comment(children[k - 1]) {
                rest.push(self.space_el(children[k - 1], children[k]));
            } else {
                rest.push(Doc::HardLine);
            }
            rest.push(docs[k].clone());
        }
        let rest = Doc::concat(rest);
        let rest = if fill_front {
            Doc::IfBroken {
                id: front_id,
                broken: Box::new(Doc::nest(4, rest.clone())),
                flat: Box::new(Doc::nest(2, rest)),
            }
        } else {
            Doc::nest(2, rest)
        };
        options.push(Doc::concat([front, rest]));
        Doc::Choice(options)
    }

    /// A call of plain arguments only (D3569): on one line if it fits,
    /// otherwise the arguments fill lines at 4 from the call's line, as many
    /// as fit. `None` where a comment inside makes the line breaks matter.
    fn fill_call(&self, children: &[Element<'_>], docs: &[Doc]) -> Option<Doc> {
        if self.comment_between(children) {
            return None;
        }
        let (function, fill) = self.call_fill(children, docs);
        Some(Doc::concat([function, fill]))
    }

    /// Whether a call's function is laid out on its own, not with the
    /// arguments: something in brackets that [`Self::lays_clauses`],
    /// `(match x with …)`, `((x => …))` or `(a + (match x with …))`, or a
    /// field or method of it, `(match x with …).f`.
    // Depth: a frame for each field written after the brackets, as the
    // printer's own rules take.
    fn bracketed_clauses(el: Element<'_>) -> bool {
        let Element::Node(node) = el else {
            return false;
        };
        match node.kind() {
            NodeKind::Paren | NodeKind::Annotation => node.children().any(Self::lays_clauses),
            NodeKind::FieldAccess => node.children().next().is_some_and(Self::bracketed_clauses),
            _ => false,
        }
    }

    /// Whether an expression is alternatives, a lambda, a quantifier, a
    /// block, a `calc` or a proof with a `then`, whose lines go in from where
    /// it starts, or an operator, call, annotation, field or brackets with
    /// one of those as an operand.
    // Depth: a frame for each node the printer's own rules go into.
    fn lays_clauses(el: Element<'_>) -> bool {
        let Element::Node(node) = el else {
            return false;
        };
        match node.kind() {
            NodeKind::Match
            | NodeKind::Induct
            | NodeKind::Reify
            | NodeKind::Handle
            | NodeKind::ClauseLambda
            | NodeKind::Lambda
            | NodeKind::Forall
            | NodeKind::Exists
            | NodeKind::Block
            | NodeKind::Calc
            | NodeKind::Rewrite
            | NodeKind::Cases
            | NodeKind::Walk
            | NodeKind::Facts => true,
            NodeKind::Paren
            | NodeKind::Annotation
            | NodeKind::Binary
            | NodeKind::Membership
            | NodeKind::Range
            | NodeKind::Pipe
            | NodeKind::Arrow
            | NodeKind::Iff
            | NodeKind::Seq
            | NodeKind::Prefix
            | NodeKind::App => node.children().any(Self::lays_clauses),
            NodeKind::FieldAccess => node.children().next().is_some_and(Self::lays_clauses),
            _ => false,
        }
    }

    /// A call's elements that fill lines at 4: its function if that is laid
    /// out on its own ([`Self::bracketed_clauses`]), whose lines would be
    /// indented as the fill's are if it were in it, and then the fill.
    fn call_fill(&self, children: &[Element<'_>], docs: &[Doc]) -> (Doc, Doc) {
        let fill = |docs: &[Doc]| Doc::nest(4, Doc::Fill(self.fill_items(children, docs)));
        if Self::bracketed_clauses(children[0]) {
            let mut beside = docs.to_vec();
            let function = std::mem::replace(&mut beside[0], Doc::Nil);
            // One that can go on one line does if it fits there, and a body
            // it doesn't fit after goes below: a fill measures its first item
            // whole, where the function alone would be measured up to its
            // first line break.
            let function = if function.forces_break() {
                function
            } else {
                Doc::Fill(vec![function])
            };
            (function, fill(&beside))
        } else {
            (Doc::Nil, fill(docs))
        }
    }

    /// The elements as the items of a fill. Pieces written with nothing
    /// between them (`f()`), and ones that mustn't start a line, are one
    /// item.
    fn fill_items(&self, children: &[Element<'_>], docs: &[Doc]) -> Vec<Doc> {
        let mut items = vec![docs[0].clone()];
        for k in 1..children.len() {
            let space = self.space_el(children[k - 1], children[k]);
            // A `_` or a method section can't start a line (see `section`),
            // so it stays on its predecessor's line.
            if matches!(space, Doc::Nil) || self.section(children[k]) {
                let last = items.pop().expect("an item");
                items.push(Doc::concat([last, space, docs[k].clone()]));
            } else {
                items.push(docs[k].clone());
            }
        }
        items
    }

    /// Whether a comment sits between the elements, so that their line
    /// breaks matter. A comment before only a child's closers and commas
    /// counts too: it prints at the end of the child's last line, as the
    /// same comment written after them does, so the layout must not depend
    /// on which side of them it was written (SW-3481, as SW-3462).
    fn comment_between(&self, children: &[Element<'_>]) -> bool {
        (1..children.len())
            .any(|k| self.has_leading(children[k]) || self.ends_with_comment(children[k - 1]))
    }

    /// The operands and operators of a chain at one level, flattened from
    /// the nesting the operators' grouping gives.
    fn chain_parts<'e>(&self, node: Node<'e>, lvl: Option<u8>, out: &mut Vec<Element<'e>>) {
        for child in node.children() {
            match child {
                Element::Node(inner)
                    if matches!(
                        inner.kind(),
                        NodeKind::Binary
                            | NodeKind::Pipe
                            | NodeKind::Arrow
                            | NodeKind::FunctionType
                    ) && self.level_of(inner) == lvl
                        && lvl.is_some() =>
                {
                    self.chain_parts(inner, lvl, out)
                }
                _ => out.push(child),
            }
        }
    }

    /// The level of a node's operator.
    fn level_of(&self, node: Node<'_>) -> Option<u8> {
        node.children().find_map(|el| self.tok(el).and_then(level))
    }

    /// An operator chain (S27, S29): on one line if it fits, otherwise
    /// each operator of its level starting a line at 2.
    fn chain(&mut self, node: Node<'_>) -> Doc {
        let lvl = match node.kind() {
            NodeKind::Chain | NodeKind::Iff => None,
            _ => self.level_of(node),
        };
        let mut parts = Vec::new();
        self.chain_parts(node, lvl, &mut parts);
        let Some((&first, rest)) = parts.split_first() else {
            return Doc::Nil;
        };
        // Alternatives that an operator continues are always broken into
        // lines: printed flat, the operator after the one arm would read as
        // part of that arm (SW-3680).
        let opens_arms = !rest.is_empty()
            && matches!(
                Self::kind(first),
                Some(
                    NodeKind::Match
                        | NodeKind::Induct
                        | NodeKind::Reify
                        | NodeKind::Handle
                        | NodeKind::ClauseLambda
                )
            );
        if opens_arms {
            self.arm_depth += 1;
        }
        let head = self.el(first);
        if opens_arms {
            self.arm_depth -= 1;
        }
        let mut tail = Vec::new();
        let mut k = 0;
        while k < rest.len() {
            let op = rest[k];
            let is_op = self
                .tok(op)
                .is_some_and(|t| level(t).is_some() || matches!(t, Tok::Iff));
            if !is_op || k + 1 >= rest.len() {
                // Not a binary operator shape: keep it on the line.
                let prev = if k == 0 { first } else { rest[k - 1] };
                tail.push(self.space_el(prev, op));
                tail.push(self.el(op));
                k += 1;
                continue;
            }
            let operand = rest[k + 1];
            tail.push(Doc::Line);
            let op_doc = self.el(op);
            tail.push(op_doc);
            let operand_doc = self.el(operand);
            if Self::kind(operand) == Some(NodeKind::Block) {
                // A block starts a line of its own, below its operator.
                tail.push(Doc::nest(2, Doc::concat([Doc::HardLine, operand_doc])));
            } else {
                tail.push(self.space_el(op, operand));
                tail.push(operand_doc);
            }
            k += 2;
        }
        // After alternatives, whose arms are at 2, the operators stay at the
        // chain's column, where they can't read as part of the last arm.
        let indent = match Self::kind(first) {
            Some(
                NodeKind::Match
                | NodeKind::Induct
                | NodeKind::Reify
                | NodeKind::Handle
                | NodeKind::ClauseLambda,
            ) => 0,
            _ => 2,
        };
        Doc::group(Doc::concat([head, Doc::nest(indent, Doc::concat(tail))]))
    }

    /// `∀ binders => body` (S28): the binders stay on the line, and the
    /// body follows `=>`, its own breaks at 2 from the quantifier's line;
    /// a body that doesn't start on that line (a `∃` chain too long for
    /// it) goes below at 2, where the next `∃` decides again for itself.
    fn quantifier(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let Some(arrow) = children
            .iter()
            .position(|&el| self.is_tok(el, &Tok::FatArrow))
            .filter(|&k| k + 2 == children.len())
        else {
            return self.join(&children);
        };
        // An `∃`'s binders never break, so a chain too long for its line
        // goes below `=>` rather than inside a binder; a `∀`'s may.
        let head = self.join(&children[..=arrow]);
        let head = Doc::shared(if node.kind() == NodeKind::Exists {
            Doc::flat(head)
        } else {
            head
        });
        let body = Doc::shared(self.el(children[arrow + 1]));
        let space = self.space_el(children[arrow], children[arrow + 1]);
        let below = Doc::concat([
            head.clone(),
            Doc::nest(2, Doc::concat([Doc::HardLine, body.clone()])),
        ]);
        // A block's lines start at the column it opens at, so one after `=>`
        // would sit at the quantifier's own indentation and its later lines
        // would read as new statements (SW-3981): it always goes below.
        if self.has_leading(children[arrow + 1]) || self.block_after_plain_arrow(&children, arrow) {
            return below;
        }
        // A block after a comment that ends the `=>` line goes 2 in, right of a
        // `;` that has a line of its own after it ([`Self::sequence`]).
        let block = Self::kind(children[arrow + 1]) == Some(NodeKind::Block);
        let inline = if block && self.before_semi(children[arrow + 1]) {
            Doc::concat([head, Doc::nest(2, Doc::concat([space, body]))])
        } else {
            Doc::concat([head, space, body])
        };
        let mut options = vec![Doc::flat(inline.clone()), inline];
        if !self.stays_on_line(children[arrow + 1]) {
            options.push(below);
        }
        Doc::Choice(options)
    }

    /// Whether the body after the `=>` at `arrow` is a block with no comment
    /// ending the `=>` line.
    fn block_after_plain_arrow(&self, children: &[Element<'_>], arrow: usize) -> bool {
        Self::kind(children[arrow + 1]) == Some(NodeKind::Block)
            && self.trivia[Self::last(children[arrow])].trailing.is_none()
    }

    /// `(let x := e; body)` and `a; b` (S18): on one line if they fit,
    /// otherwise a line break after each `;`, the parts lined up where the
    /// first starts, one column inside the bracket.
    fn sequence(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        // An expression `let` whose value waits below a comment keeps its
        // later lines at the value's own indentation, not at the `let`'s:
        // one at the `let`'s column would end the value's block and leave
        // the `;` without a body (SW-4917).
        let let_below = node.kind() == NodeKind::LetExpr
            && children
                .first()
                .is_some_and(|&el| matches!(el, Element::Node(header) if header.kind() == NodeKind::Let && self.let_value_comment_below(header)));
        // Inside another `let`'s value, a body on a line of its own would
        // take that `let`'s `;`.
        let body_stays = self.before_semi(Element::Node(node));
        let mut own_block = false;
        if node.kind() == NodeKind::LetExpr
            && let Some(&Element::Node(header)) = children.first()
            && header.kind() == NodeKind::Let
        {
            let value = self.let_value(header);
            own_block = self.let_value_own_block(&value)
                || value
                    .last()
                    .is_some_and(|&el| self.comment_before_end(el, let_below && !self.in_header));
        }
        let let_below = let_below && !own_block;
        // The `;` goes on a line of its own, and the header 2 further in.
        let semi_apart =
            node.kind() == NodeKind::LetExpr && (own_block || self.ends_in_block(children[0]));
        // The lines of a `let` that isn't lined up after its bracket go at the
        // block's column.
        let place = if (semi_apart && !own_block) || (body_stays && !let_below) {
            Place::Inside
        } else if let_below && (self.in_header || self.place == Place::Paren) {
            Place::Block
        } else {
            self.place
        };
        let body_place = if body_stays {
            Place::Inside
        } else if node.kind() == NodeKind::Seq {
            // Where it breaks, each part starts a line and so a block.
            Place::Block
        } else {
            self.place
        };
        let mut parts = Vec::new();
        for (k, &el) in children.iter().enumerate() {
            if k == 1
                && node.kind() == NodeKind::LetExpr
                && self.is_tok(el, &Tok::Semi)
                && semi_apart
            {
                let header = Doc::concat(std::mem::take(&mut parts));
                let semi = self.el(el);
                // The value goes 2 further in than the `;`'s line, so that a
                // block at its own indentation is right of the `;` too.
                parts.push(Doc::nest(2, header));
                parts.push(Doc::nest(2, Doc::concat([Doc::HardLine, semi])));
                continue;
            }
            if k > 0 {
                if self.is_tok(children[k - 1], &Tok::Semi) {
                    if body_stays && Self::kind(el) == Some(NodeKind::Block) {
                        let block = self.el(el);
                        parts.push(Doc::nest(2, Doc::concat([Doc::HardLine, block])));
                        continue;
                    }
                    // A `let` whose value waits below a comment keeps its
                    // body on the value's line: a break after this `;` would
                    // start the body at a line that ends the value's block
                    // (SW-4917). Breaks inside the body itself still work.
                    parts.push(if let_below || body_stays {
                        Doc::text(" ")
                    } else {
                        Doc::Line
                    });
                } else {
                    parts.push(self.space_el(children[k - 1], el));
                }
            }
            if k == 0
                && node.kind() == NodeKind::LetExpr
                && let Element::Node(header) = el
            {
                self.expr_let = Some((header.token_range().start, own_block));
                parts.push(self.placed(place, |rules| rules.el(el)));
                continue;
            }
            parts.push(self.placed(body_place, |rules| rules.el(el)));
        }
        let parts = Doc::concat(parts);
        // A `let` body may continue at the `let`'s own column; a plain
        // sequence's later lines may not (the parser reads the `;` as ending
        // the block), so where one starts a line they go in by 2. A `let`
        // whose value waits below a comment keeps the indentation in force
        // instead, where its value started (SW-4917).
        Doc::group(if node.kind() == NodeKind::Seq {
            Doc::align_inset(parts)
        } else if let_below {
            parts
        } else {
            Doc::align(parts)
        })
    }

    /// An interpolated text (S32): its pieces touch each other as written,
    /// each `${…}` on one line whatever its length.
    fn interpolated(&mut self, node: Node<'_>) -> Doc {
        let parts: Vec<Doc> = node.children().map(|el| self.el(el)).collect();
        Doc::concat(parts)
    }

    /// `${expr}`: on one line, whatever it holds, since the lexer ends
    /// neither a `"…"` nor a `"""` hole on a later line. Constructs that
    /// always break elsewhere (a `match` of several arms) can't here, so
    /// such a hole is its tokens, spaced as the usual rules say.
    fn interpolation(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let doc = Doc::flat(self.join(&children));
        if engine::print(&doc, usize::MAX / 2).text.contains('\n') {
            self.one_line(node.token_range())
        } else {
            doc
        }
    }

    /// The tokens of `range` side by side, with no layout.
    fn one_line(&self, range: Range<usize>) -> Doc {
        let start = range.start;
        Doc::concat(range.flat_map(|i| {
            let space = if i > start {
                self.space(i - 1, i)
            } else {
                Doc::Nil
            };
            [space, self.token_text(i)]
        }))
    }

    /// `params => body` (S30): the body after `=>` if it fits, otherwise
    /// below at 2. `open` forces the break (a hugged last argument).
    fn lambda(&mut self, node: Node<'_>) -> Doc {
        self.lambda_both(node).0
    }

    /// A lambda's parameters and `=>`: on the line if they fit, otherwise
    /// filling lines at 4 like a header's parameters (S22), `=>` after the
    /// last.
    fn lambda_head(&mut self, children: &[Element<'_>]) -> Doc {
        if children.len() < 3
            || self.comment_between(children)
            || children[..children.len() - 1]
                .iter()
                .any(|&el| self.ends_with_comment(el))
        {
            return self.join(children);
        }
        let docs: Vec<Doc> = children
            .iter()
            .map(|&el| Doc::shared(self.el(el)))
            .collect();
        let items = self.fill_items(children, &docs);
        Doc::nest(4, Doc::Fill(items))
    }

    /// A lambda, and the same lambda opened downwards (a hug, S23).
    fn lambda_both(&mut self, node: Node<'_>) -> (Doc, Doc) {
        let children: Vec<Element> = node.children().collect();
        let Some(arrow) = children
            .iter()
            .position(|&el| self.is_tok(el, &Tok::FatArrow))
        else {
            let doc = self.join(&children);
            return (doc.clone(), doc);
        };
        let head = Doc::shared(self.join(&children[..=arrow]));
        // An opened lambda keeps its parameters whole on one line: a tuple
        // pattern's brackets must not break to make the line fit.
        let open_head = Doc::shared(Doc::flat(head.clone()));
        // Only the lambda that may go below (not an opened one, whose line
        // up to the body must fit, or the choice would take it) breaks its
        // parameters.
        let filled = Doc::shared(self.lambda_head(&children[..=arrow]));
        let body = Doc::shared(self.join(&children[arrow + 1..]));
        // A body starting a line is a block, which a `;` right after it
        // would end as a sequence of its own (a `let` value's, `x => b; e`):
        // it stays after `=>` and breaks inside itself.
        let end = node.token_range().end;
        if (self.tokens.get(end).is_some_and(|t| t.tok == Tok::Semi)
            || self.step_like.contains(&Self::first(children[arrow + 1])))
            && Self::kind(children[arrow + 1]) != Some(NodeKind::Block)
        {
            if self.safe_let_value == Some(node.token_range().start) {
                // An expression `let`'s value breaks over a comment: its
                // body starts at the value's own column, where the parser
                // keeps reading the value rather than a new block
                // (SW-5367).
                let doc = Doc::concat([head, Doc::nest(0, Doc::concat([Doc::HardLine, body]))]);
                return (doc.clone(), doc);
            }
            let space = self.space_el(children[arrow], children[arrow + 1]);
            let doc = Doc::concat([head, space, body]);
            return (doc.clone(), doc);
        }
        let flat = Doc::group(Doc::concat([
            filled,
            Doc::nest(2, Doc::concat([Doc::Line, body.clone()])),
        ]));
        let open = Doc::concat([open_head, Doc::nest(2, Doc::concat([Doc::HardLine, body]))]);
        (flat, open)
    }

    /// `if` (S19): on one line if it fits, otherwise one clause a line at
    /// the `if`'s column, each branch after its keyword if it fits, else
    /// below at 2.
    fn if_(&mut self, node: Node<'_>) -> Doc {
        let mut clauses = Vec::new();
        let mut current = node;
        let mut else_prefix: Option<Element> = None;
        // An expression `let`'s value that breaks over a comment: keep each
        // branch on its keyword's line, so no branch starts a line at a
        // deeper column, which the parser would read as a new block
        // (SW-5204).
        let safe = self.safe_let_value == Some(node.token_range().start);
        let branch_sep = || if safe { Doc::text(" ") } else { Doc::Line };
        loop {
            let children: Vec<Element> = current.children().collect();
            let then = children
                .iter()
                .position(|&el| self.is_tok(el, &Tok::KwThen));
            let els = children
                .iter()
                .position(|&el| self.is_tok(el, &Tok::KwElse));
            let (Some(then), Some(els)) = (then, els) else {
                return self.unexpected(node, "an `if` with `then` and `else`");
            };
            if els != children.len() - 2 || then + 1 >= els {
                return self.unexpected(node, "a condition, `then`, a branch, `else`, a branch");
            }
            let mut head = Vec::new();
            if let Some(prefix) = else_prefix.take() {
                head.push(self.el(prefix));
                head.push(Doc::text(" "));
            }
            head.push(self.join(&children[..=then]));
            let branch = self.placed(Place::Block, |rules| rules.join(&children[then + 1..els]));
            let then_sep = if self.stays_on_line(children[then + 1]) {
                Doc::text(" ")
            } else {
                branch_sep()
            };
            clauses.push(Doc::group(Doc::concat([
                Doc::concat(head),
                Doc::nest(2, Doc::concat([then_sep, branch])),
            ])));
            let other = children[els + 1];
            // An `if` that a comment puts on the line after its `else`
            // starts a block there, which a later `else` at the chain's
            // column would end: it is the branch, with its own clauses.
            let starts_line =
                self.has_leading(other) || self.ends_line_with_comment_before(Self::first(other));
            match other {
                Element::Node(next) if next.kind() == NodeKind::If && !starts_line => {
                    else_prefix = Some(children[els]);
                    current = next;
                }
                _ => {
                    let else_doc = self.el(children[els]);
                    let stays =
                        self.stays_on_line(other) && Self::kind(other) != Some(NodeKind::Block);
                    // On the `else`'s line and nested, its lines are right of
                    // the block's column.
                    let place = if safe && !starts_line {
                        Place::Inside
                    } else {
                        self.place
                    };
                    let branch = self.placed(place, |rules| rules.el(other));
                    clauses.push(Doc::group(if stays && !safe {
                        Doc::concat([else_doc, Doc::text(" "), branch])
                    } else {
                        Doc::concat([else_doc, Doc::nest(2, Doc::concat([branch_sep(), branch]))])
                    }));
                    break;
                }
            }
        }
        let mut parts = Vec::new();
        // D3605: a chain with an `else if` is a table of cases, never one line.
        if clauses.len() > 2 {
            parts.push(Doc::BreakParent);
        }
        for (k, clause) in clauses.into_iter().enumerate() {
            if k > 0 {
                parts.push(Doc::Line);
            }
            parts.push(clause);
        }
        let doc = Doc::group(Doc::concat(parts));
        // Deeper than the block's column an `else` may be left of its line.
        if self.place == Place::Block {
            Doc::from_line(0, doc)
        } else {
            doc
        }
    }

    /// An `if` line, `if c then e` with no `else` (docs/proposals/early-exit.md
    /// §8): on one line if it fits, otherwise the branch below at 2. It is
    /// one line of its block, never joined to the next: with an `else` it
    /// would be another program.
    fn if_line(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let then = children
            .iter()
            .position(|&el| self.is_tok(el, &Tok::KwThen));
        let Some(then) = then.filter(|&then| then + 2 == children.len()) else {
            return self.unexpected(node, "an `if` line: a condition, `then`, a branch");
        };
        let head = self.join(&children[..=then]);
        let branch = self.join(&children[then + 1..]);
        Doc::group(Doc::concat([
            head,
            Doc::nest(2, Doc::concat([Doc::Line, branch])),
        ]))
    }

    /// `let p := e else x` (docs/proposals/early-exit.md §8): on one line if
    /// it fits, otherwise `else x` on the line below at 2, where it still
    /// continues the `let`.
    fn let_else(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let Some(keyword) = children
            .iter()
            .position(|&el| self.is_tok(el, &Tok::KwElse))
            .filter(|&k| k == 1 && children.len() == 3)
        else {
            return self.unexpected(node, "a `let … else`: a `let`, `else`, a value");
        };
        let line = self.join(&children[..keyword]);
        let otherwise = self.join(&children[keyword..]);
        Doc::group(Doc::concat([
            line,
            Doc::nest(2, Doc::concat([Doc::Line, otherwise])),
        ]))
    }

    /// `match`, `handle`, `match induct`, `match reify` and clause lambdas
    /// (S20, D3566): two or more alternatives one a line at 2; one may
    /// share the line.
    fn alternatives(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let split = children
            .iter()
            .position(|&el| {
                matches!(
                    Self::kind(el),
                    Some(NodeKind::Arm | NodeKind::HandlerClause | NodeKind::InductArm)
                )
            })
            .unwrap_or(children.len());
        let head = self.join(&children[..split]);
        let arms = &children[split..];
        // One alternative may share the line (S20), but not inside another
        // construct's alternative: the arms after it would read as its own.
        let many = arms.len() >= 2 || self.arm_depth > 0;
        let mut lines = Vec::new();
        self.arm_depth += 1;
        for &arm in arms {
            self.mark_item(arm);
            lines.push(if many { Doc::HardLine } else { Doc::Line });
            lines.push(self.el(arm));
        }
        self.arm_depth -= 1;
        let arms = Doc::nest(2, Doc::concat(lines));
        if matches!(node.kind(), NodeKind::Match | NodeKind::Induct) {
            // The form that hugs a `:=` line: its head can't wrap there.
            let hug = Doc::concat([Doc::flat(head.clone()), arms.clone()]);
            let hug = if many { hug } else { Doc::group(hug) };
            self.match_hugs.insert(node.token_range().start, hug);
        }
        let doc = Doc::concat([head, arms]);
        if many { doc } else { Doc::group(doc) }
    }

    /// `| patterns => body` (S21): the body after `=>` if it fits, else
    /// below at 2; a body that is a `match` always below, and one that opens
    /// downwards (a comma bracket, a hug) on the arm's line.
    fn arm(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let Some(arrow) = children
            .iter()
            .position(|&el| self.is_tok(el, &Tok::FatArrow))
        else {
            return self.join(&children);
        };
        // S22: a pattern too long for its line continues at +4 from the `|`,
        // as a header's parameters do, so it never lines up with the body.
        let head = Doc::nest(2, self.join(&children[..=arrow]));
        let value = &children[arrow + 1..];
        // Alternatives and `calc` steps need a column of their own.
        let below = value.len() == 1
            && matches!(
                Self::kind(value[0]),
                Some(
                    NodeKind::Match
                        | NodeKind::Induct
                        | NodeKind::Reify
                        | NodeKind::Handle
                        | NodeKind::ClauseLambda
                        | NodeKind::Calc
                )
            );
        if below {
            let body = self.join(value);
            if self.stays_on_line(value[0]) && !self.has_leading(value[0]) {
                return Doc::concat([head, Doc::text(" "), body]);
            }
            return Doc::concat([head, Doc::nest(2, Doc::concat([Doc::HardLine, body]))]);
        }
        // Otherwise as a body after `:=`: a comma bracket's opener ends the
        // arm's line (S31), as does a hug's (S23).
        let (_, body) = self.body_after(value);
        Doc::concat([head, body])
    }

    /// `calc e0` and its steps, one a line at 2 (S35).
    fn calc(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let split = children
            .iter()
            .position(|&el| Self::kind(el) == Some(NodeKind::CalcStep))
            .unwrap_or(children.len());
        // The first expression doesn't hug: what it opens downwards would
        // share the steps' column.
        let saved = std::mem::replace(&mut self.no_hug, true);
        let head = self.join(&children[..split]);
        self.no_hug = saved;
        let mut lines = Vec::new();
        for &step in &children[split..] {
            self.mark_item(step);
            lines.push(Doc::HardLine);
            lines.push(self.el(step));
        }
        let steps = Doc::nest(2, Doc::concat(lines));
        self.calc_hugs.insert(
            node.token_range().start,
            Doc::from_line(1, Doc::concat([Doc::flat(head.clone()), steps.clone()])),
        );
        Doc::from_line(1, Doc::concat([head, steps]))
    }

    /// `_ R e := proof` (S35): on one line if it fits, otherwise the proof
    /// below at 2, but for S12's exceptions.
    fn calc_step(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        let Some(assign) = children
            .iter()
            .position(|&el| self.is_tok(el, &Tok::ColonEq))
        else {
            return self.join(&children);
        };
        if assign == 0 {
            return self.join(&children);
        }
        // `_ R e` breaks at 4, as a header would, apart from the proof at 2.
        // The proof follows `:=` as a declaration's body does (S12), so a
        // hug opens on the step's line (D3567's sample).
        let relation = self.join(&children[..assign]);
        let space = self.space_el(children[assign - 1], children[assign]);
        let assign_doc = self.el(children[assign]);
        let (_, proof) = self.body_after(&children[assign + 1..]);
        if self.has_leading(children[assign]) {
            // A comment above the `:=` takes its own line, at 2 from the
            // step, and the `:=` follows it.
            let rest = Doc::concat([Doc::HardLine, assign_doc, proof]);
            return Doc::concat([Doc::nest(2, relation), Doc::nest(2, rest)]);
        }
        Doc::concat([Doc::nest(2, relation), space, assign_doc, proof])
    }

    /// `rewrite rules then body` (S36, D3668): on one line if it fits; otherwise the
    /// body below at 2, and if the rules don't fit on the `rewrite` line,
    /// one rule a line at 4 with `then` at the end of the last.
    fn rewrite(&mut self, node: Node<'_>) -> Doc {
        let children: Vec<Element> = node.children().collect();
        // Without `then`, the last rule is the proof, and the rules lay out
        // as they do before a `then` (D3668): a list that doesn't fit goes
        // one rule a line at 4. A single rule has nothing to break between.
        let then_at = children
            .iter()
            .rposition(|&el| self.is_tok(el, &Tok::KwThen));
        let rules_end = then_at.unwrap_or(children.len());
        if rules_end < 2
            || then_at.is_some_and(|at| at < 2)
            || (then_at.is_none() && !children[1..].iter().any(|&el| self.is_tok(el, &Tok::Comma)))
        {
            return self.join(&children);
        }
        let keyword = self.el(children[0]);
        let mut rules = Vec::new();
        let mut current: Vec<Element> = Vec::new();
        let mut items = Vec::new();
        for &el in &children[1..rules_end] {
            if self.is_tok(el, &Tok::Comma) {
                items.push((std::mem::take(&mut current), Some(el)));
            } else {
                current.push(el);
            }
        }
        items.push((current, None));
        for (k, (item, comma)) in items.iter().enumerate() {
            if item.is_empty() {
                return self
                    .unexpected(node, "a `rewrite` with a rule between each pair of commas");
            }
            if k > 0 {
                rules.push(Doc::Line);
            }
            rules.push(self.join(item));
            if let Some(comma) = comma {
                rules.push(self.el(*comma));
            }
        }
        let first_space = self.space_el(children[0], children[1]);
        let Some(then_at) = then_at else {
            return Doc::group(Doc::concat([
                keyword,
                first_space,
                Doc::nest(4, Doc::concat(rules)),
            ]));
        };
        let then_doc = self.el(children[then_at]);
        let body_stays = children[then_at + 1..]
            .last()
            .is_some_and(|&el| self.stays_on_line(el) && Self::kind(el) != Some(NodeKind::Block));
        let body = self.join(&children[then_at + 1..]);
        let rules = Doc::group(Doc::concat([
            keyword,
            first_space,
            Doc::nest(4, Doc::concat(rules)),
            Doc::text(" "),
            then_doc,
        ]));
        if body_stays {
            return Doc::group(Doc::concat([rules, Doc::text(" "), body]));
        }
        Doc::group(Doc::concat([
            rules,
            Doc::nest(2, Doc::concat([Doc::Line, body])),
        ]))
    }
}
