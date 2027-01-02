//! `stitchwort search`, stage 1 (SW-915; docs/proposals/search.md draft 3
//! §4, §8 S1b): finds the theorems, definitions and constructors whose type
//! fits a pattern, over the library and what the session loaded, and
//! reports them as text or as the JSON contract, version 1. The matching is
//! `stitchwort_elab::search`.
//!
//! A query is comma-separated parts (commas inside brackets or quotes don't
//! split):
//! - `"text"`: the full name contains `text`; with nothing but such parts, a
//!   declaration whose doc has the words is found too, after those;
//! - a name on its own (`List.length`, `Ord`): the type mentions it;
//! - a pattern, at most one: an expression or type in which `_` is any term,
//!   `?x` a named hole (each `?x` the same term), a lowercase name that
//!   means nothing in scope a named hole too (so a goal can be pasted), and
//!   a leading `⊢` (or `|-`) matches conclusions only.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use stitchwort_core::budget::Instant;
use stitchwort_core::collections::HashMap;
use stitchwort_core::{DataId, Ev};
use stitchwort_elab::LibraryIndex;
use stitchwort_elab::search::{
    Candidate, Found, Hit, Item, Kind, Mode, Opts, Pattern, Rows, SearchTier, Stats, Via,
};
use stitchwort_syntax::ast::{BinOp, Expr, Name};
use stitchwort_syntax::stack::StackLimit;
use stitchwort_syntax::{
    DEFAULT_STACK, Diagnostic, FileId, SourceMap, Span, parse_expression_within,
    parse_result_type_within,
};

use crate::driver::Session;

/// What `stitchwort search` was asked for, besides the query.
#[derive(Clone, Debug)]
pub struct Options {
    /// The two sides of conclusions stated as `=` or `Iff`, for `rewrite`
    /// (D2063): conditional equations included, their premises left open.
    pub rewrite: bool,
    /// The kinds of declaration searched (D2089: all, unless narrowed).
    pub kinds: Kinds,
    /// Also the library's hidden helpers (`%` in the name) and its
    /// `…Example` theorems.
    pub all: bool,
    /// How many results to show.
    pub limit: usize,
    /// Only declarations in these namespaces (`--in`, SW-993); none: all.
    pub within: Vec<String>,
    /// How long comparing may take: then what was found so far is the answer,
    /// with a warning. `None`: until every declaration is compared.
    pub time: Option<std::time::Duration>,
    /// Whether someone wrote the query, who may be told of another way to
    /// write it. Not one that `doc` makes of the name it was given.
    pub typed: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            rewrite: false,
            kinds: Kinds::default(),
            all: false,
            limit: 10,
            within: Vec::new(),
            time: None,
            typed: true,
        }
    }
}

/// Whether the declaration with full name `path` is in one of the
/// namespaces `within` (`--in`, SW-993): the namespace itself (`Std.List`
/// for `Std.List.lengthAppend`) or one inside it; with none given, every
/// declaration is.
pub fn in_namespaces(path: &str, within: &[String]) -> bool {
    within.is_empty()
        || (within.iter()).any(|ns| {
            path.strip_prefix(ns.as_str())
                .is_some_and(|rest| rest.starts_with('.'))
        })
}

/// The namespaces of `--in`, as they are in full: one that holds nothing,
/// where the library has one of that name, is the library's (`Sql` for
/// `Std.Sql`). And the warning if some still hold nothing, being misspelt or
/// not loaded.
pub(crate) fn resolve_within(g: &Ev, within: &[String]) -> (Vec<String>, Option<String>) {
    let holds = |ns: &str| {
        let ns = [ns.to_string()];
        (g.env.def_ids()).any(|d| in_namespaces(g.def(d).path(), &ns))
            || (g.env.data_ids()).any(|d| in_namespaces(g.data(d).path(), &ns))
    };
    let mut empty = Vec::new();
    let resolved = (within.iter())
        .map(|ns| {
            let library = format!("Std.{ns}");
            if holds(ns) {
                ns.clone()
            } else if holds(&library) {
                library
            } else {
                empty.push(ns.as_str());
                ns.clone()
            }
        })
        .collect();
    let warning = (!empty.is_empty()).then(|| {
        format!(
            "no declaration is in {}: --in takes a namespace in full (`Std.List`, `Aoc.Year2021.Day16`)",
            empty.join(" or ")
        )
    });
    (resolved, warning)
}

/// Which kinds of declaration are searched.
#[derive(Clone, Copy, Debug)]
pub struct Kinds {
    pub theorems: bool,
    pub definitions: bool,
    pub constructors: bool,
}

impl Default for Kinds {
    fn default() -> Kinds {
        Kinds {
            theorems: true,
            definitions: true,
            constructors: true,
        }
    }
}

impl Kinds {
    fn allows(self, kind: Kind) -> bool {
        match kind {
            Kind::Theorem => self.theorems,
            Kind::Definition => self.definitions,
            Kind::Constructor => self.constructors,
        }
    }

    fn names(self) -> Vec<&'static str> {
        [
            (self.theorems, Kind::Theorem),
            (self.definitions, Kind::Definition),
            (self.constructors, Kind::Constructor),
        ]
        .into_iter()
        .filter(|(on, _)| *on)
        .map(|(_, k)| k.name())
        .collect()
    }
}

/// Whether every namespace in `within` is `Std` or under it: then only
/// the library's declarations are candidates (`--in`, SW-4961).
pub fn within_library(within: &[String]) -> bool {
    !within.is_empty() && (within.iter()).all(|ns| ns == "Std" || ns.strip_prefix("Std.").is_some())
}

/// The words of the names a query's pattern and mentions write, each
/// segment of a qualified name apart (`"text"` parts aren't names): what a
/// project would have to declare to change the search. `None` if the query
/// doesn't parse.
pub fn query_words(text: &str) -> Option<BTreeSet<String>> {
    let query = parse(text).ok()?;
    let mut words = BTreeSet::new();
    for part in query.pattern.iter().chain(&query.mentions) {
        (part.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\''))).for_each(|w| {
            if !w.is_empty() {
                words.insert(w.to_string());
            }
        });
    }
    Some(words)
}

/// A query split into its parts.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Query {
    /// `"text"` parts.
    pub names: Vec<String>,
    /// Names on their own: the type must mention each.
    pub mentions: Vec<String>,
    /// The pattern, with each `?x` written `x`, and the named holes.
    pub pattern: Option<String>,
    pub holes: Vec<String>,
    /// A leading `⊢`: conclusions only.
    pub conclusion_only: bool,
}

/// Splits `text` into its parts. An error if it has two patterns, or none
/// of anything.
pub fn parse(text: &str) -> Result<Query, String> {
    let mut query = Query::default();
    for part in split_top(text) {
        let part = part.trim();
        if part.is_empty() {
            continue;
        }
        if part.len() >= 2 && part.starts_with('"') && part.ends_with('"') {
            query.names.push(part[1..part.len() - 1].to_string());
            continue;
        }
        let mut p = part;
        for prefix in ["⊢", "|-"] {
            if let Some(rest) = p.strip_prefix(prefix) {
                query.conclusion_only = true;
                p = rest.trim_start();
            }
        }
        if !query.conclusion_only && is_name(p) && !is_hole_name(p) {
            query.mentions.push(p.to_string());
            continue;
        }
        if query.pattern.is_some() {
            return Err(format!(
                "a query has at most one pattern; `{p}` is a second (separate parts with commas only between a pattern, names and \"text\")"
            ));
        }
        // `?x` becomes `x`, a named hole.
        let mut out = String::new();
        let mut chars = p.char_indices().peekable();
        while let Some((i, c)) = chars.next() {
            if c == '?' {
                let rest = &p[i + 1..];
                let len = rest
                    .char_indices()
                    .find(|(_, c)| !(c.is_alphanumeric() || *c == '_' || *c == '\''))
                    .map_or(rest.len(), |(j, _)| j);
                if len > 0 {
                    let name = &rest[..len];
                    if !query.holes.iter().any(|h| h == name) {
                        query.holes.push(name.to_string());
                    }
                    out.push_str(name);
                    for _ in 0..rest[..len].chars().count() {
                        chars.next();
                    }
                    continue;
                }
            }
            out.push(c);
        }
        query.pattern = Some(out);
    }
    if query.pattern.is_none() && query.names.is_empty() && query.mentions.is_empty() {
        return Err("the query is empty: give a pattern, a name, or \"text\"".into());
    }
    Ok(query)
}

/// At most this many readings of a pattern's overloaded operators are tried
/// (SW-927).
const MAX_RESOLUTIONS: usize = 32;

/// The warning for results found only with an equation premise substituted.
const SUBSTITUTED_WARNING: &str = "some results come after the pattern's equation premise was \
     dropped and its hole replaced by the other side of the equation (rewriting with the \
     premise does it); they are listed last";

/// An overloaded operator whose operands' type nothing in its own group
/// says: the byte range of the operand to ascribe, and the types to try it
/// at, besides leaving it as written.
struct Ambiguity {
    at: std::ops::Range<usize>,
    choices: &'static [&'static str],
}

/// A leaf that says nothing about its type: `_`, or a lowercase name (a
/// named hole, `?x` written `x`, or a name that becomes one).
fn says_nothing(expr: &Expr) -> bool {
    match expr {
        Expr::Hole(_) => true,
        Expr::Var(name) => is_hole_name(&name.text) && is_name(&name.text),
        _ => false,
    }
}

fn is_arith(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
    )
}

/// The leaves of the numeric group at `expr` (a tree of `+ - * / %`, prefix
/// `-`, and comparisons, as `numbers.rs` groups them), and whether it has
/// numeric syntax (an arithmetic operator or `<`, `<=`), which defaults it
/// to `Nat`.
fn numeric_group<'e>(expr: &'e Expr, leaves: &mut Vec<&'e Expr>) -> bool {
    match expr {
        Expr::Binary(op, a, b, _)
            if is_arith(*op)
                || matches!(
                    op,
                    BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::Ne(_) | BinOp::EqEq
                ) =>
        {
            let left = numeric_group(a, leaves);
            let right = numeric_group(b, leaves);
            left | right | is_arith(*op) | matches!(op, BinOp::Lt | BinOp::Le)
        }
        Expr::Neg(e, ..) => {
            numeric_group(e, leaves);
            true
        }
        other => {
            leaves.push(other);
            false
        }
    }
}

/// The leaves of the `++` chain at `expr`.
fn append_chain<'e>(expr: &'e Expr, leaves: &mut Vec<&'e Expr>) {
    match expr {
        Expr::Binary(BinOp::Append, a, b, _) => {
            append_chain(a, leaves);
            append_chain(b, leaves);
        }
        other => leaves.push(other),
    }
}

/// The overloaded operators of a pattern whose operands are all holes or
/// literals, left to right: `++` (lists, texts or bytes) and arithmetic and
/// comparisons (which default to `Nat`, and are tried at `Int` too).
fn ambiguities(expr: &Expr, out: &mut Vec<Ambiguity>) {
    let group = |leaves: &[&Expr], choices, out: &mut Vec<Ambiguity>| {
        let undecided = leaves
            .iter()
            .all(|l| says_nothing(l) || matches!(l, Expr::Num(..)));
        if undecided && let Some(first) = leaves.iter().find(|l| says_nothing(l)) {
            out.push(Ambiguity {
                at: first.span().range(),
                choices,
            });
        }
    };
    match expr {
        Expr::Binary(BinOp::Append, ..) => {
            let mut leaves = Vec::new();
            append_chain(expr, &mut leaves);
            group(&leaves, &["List _", "Text", "Std.Bytes"], out);
            for leaf in leaves {
                ambiguities(leaf, out);
            }
        }
        Expr::Neg(..) | Expr::Binary(..)
            if matches!(expr, Expr::Neg(..))
                || matches!(expr, Expr::Binary(op, ..) if is_arith(*op) || op_compares(*op)) =>
        {
            let mut leaves = Vec::new();
            if numeric_group(expr, &mut leaves) {
                group(&leaves, &["Int"], out);
            }
            for leaf in leaves {
                ambiguities(leaf, out);
            }
        }
        _ => parts(expr).into_iter().for_each(|e| ambiguities(e, out)),
    }
}

/// The expressions `expr` is made of, in the forms a pattern is written
/// with; none for another form.
fn parts(expr: &Expr) -> Vec<&Expr> {
    match expr {
        Expr::Binary(_, a, b, _)
        | Expr::App(a, b)
        | Expr::Arrow(a, b)
        | Expr::Tuple(a, b, _)
        | Expr::Pipe(a, b) => vec![a, b],
        Expr::Pi { dom, cod, .. } => vec![dom, cod],
        Expr::Bracketed(e, _)
        | Expr::NamedArg(_, e, ..)
        | Expr::Effect(_, e)
        | Expr::Ann(e, _, _)
        | Expr::Field(e, ..)
        | Expr::Lam(_, e, _)
        | Expr::TypedLam(_, _, _, e, _)
        | Expr::Spread(e, _) => vec![e],
        Expr::List(items, _) => items.iter().collect(),
        _ => Vec::new(),
    }
}

/// Refuses a query that can't be read, whatever the library and the project
/// hold: one that doesn't parse, or with a dot call on a hole that nothing
/// in it gives a type (`?xs.filter ?p`). For a command to ask before it
/// checks the library, which may take minutes; [`Session::search`] refuses
/// all of these too. The error's text is in `sources`; `stack` is the
/// session's `limits.stack`.
pub fn check_query(text: &str, stack: usize, sources: &mut SourceMap) -> Result<(), Diagnostic> {
    let query = parse(text).map_err(|m| Diagnostic::error("E-SEARCH-QUERY", m))?;
    for name in &query.mentions {
        parse_expression_within(sources.add("<search>", name), name, stack)?;
    }
    let Some(pattern) = &query.pattern else {
        return Ok(());
    };
    let expr = match parse_result_type_within(sources.add("<pattern>", pattern), pattern, stack) {
        Err(_) if sentence(text).is_some() => return Ok(()),
        read => read?,
    };
    match dots_on_unknowns(&expr, pattern)
        .iter()
        .find(|dot| dot.untyped(pattern, &query.holes))
    {
        Some(dot) => Err(dot.refusal(stack)),
        None => Ok(()),
    }
}

/// Refuses a query that misspells a name of the library
/// ([`LibraryIndex::misspelt`]), for a search of the library alone: a
/// project or a file may declare what the library doesn't. As
/// [`check_query`], which has accepted it, before the library is checked. A
/// name inside a form that [`parts`] doesn't take apart waits.
pub fn check_library_names(
    text: &str,
    stack: usize,
    sources: &mut SourceMap,
) -> Result<(), Diagnostic> {
    let Ok(query) = parse(text) else {
        return Ok(());
    };
    let mut exprs = Vec::new();
    for name in &query.mentions {
        exprs.push(parse_expression_within(
            sources.add("<search>", name),
            name,
            stack,
        )?);
    }
    if let Some(pattern) = &query.pattern {
        match parse_result_type_within(sources.add("<pattern>", pattern), pattern, stack) {
            Err(_) if sentence(text).is_some() => return Ok(()),
            read => exprs.push(read?),
        }
    }
    let mut left: Vec<&Expr> = exprs.iter().rev().collect();
    let mut names = Vec::new();
    while let Some(e) = left.pop() {
        if let Expr::Var(name) = e
            && name.text.contains('.')
        {
            names.push(name);
        }
        left.extend(parts(e).into_iter().rev());
    }
    if names.is_empty() {
        return Ok(());
    }
    let Ok(index) = LibraryIndex::standard(stack) else {
        return Ok(());
    };
    for name in names {
        if let Some(error) = index.misspelt(&name.text, name.span) {
            return Err(error);
        }
    }
    Ok(())
}

/// A dot call `x.field` in a pattern, `x` a `_` or a plain name.
struct DotOnUnknown<'e> {
    receiver: &'e Expr,
    field: &'e str,
    /// Of `x.field`, without the call's arguments.
    span: Span,
}

/// Every such call in `expr`, written `text`: not what another form is short
/// for (`[for x in _ => f x]`).
fn dots_on_unknowns<'e>(expr: &'e Expr, text: &str) -> Vec<DotOnUnknown<'e>> {
    let written = |field: &Name| {
        let at = field.span.range();
        text.get(at.clone()) == Some(&*field.text) && text[..at.start].ends_with('.')
    };
    let mut found = Vec::new();
    let mut left = vec![expr];
    while let Some(e) = left.pop() {
        if let Expr::Field(receiver, field, _) = e
            && matches!(**receiver, Expr::Hole(_) | Expr::Var(_))
            && written(field)
        {
            found.push(DotOnUnknown {
                receiver,
                field: &field.text,
                span: e.span(),
            });
        }
        left.extend(parts(e).into_iter().rev());
    }
    found
}

impl DotOnUnknown<'_> {
    /// Whether nothing in the pattern `text` can say what the receiver's type
    /// is: it is a `_`, or one of the named `holes`, written nowhere but
    /// before a dot.
    fn untyped(&self, text: &str, holes: &[String]) -> bool {
        let name = match self.receiver {
            Expr::Hole(_) => return true,
            Expr::Var(name) => &*name.text,
            _ => return false,
        };
        let in_word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
        holes.iter().any(|h| h == name)
            && text.match_indices(name).all(|(at, _)| {
                let after = &text[at + name.len()..];
                let mut next = after.chars();
                let dotted = next.next() == Some('.')
                    && next.next().is_some_and(|c| c.is_alphabetic() || c == '_');
                text[..at].ends_with(in_word) || after.starts_with(in_word) || dotted
            })
    }

    /// The error for it, with what to write instead: the library's functions
    /// that the call might mean, written in full. A search of each of them
    /// would be a different query, and slow for a name such as `map`.
    fn refusal(&self, stack: usize) -> Diagnostic {
        /// How many functions the note names.
        const NAMED: usize = 6;
        let field = self.field;
        let hole = match self.receiver {
            Expr::Var(name) => format!("?{}", name.text),
            _ => "_".to_string(),
        };
        let index = LibraryIndex::standard(stack).ok();
        let methods = (index.as_ref()).map_or(Vec::new(), |index| index.methods(field));
        let mut note = format!(
            "`.{field}` is looked up in the namespace of its receiver's type: write the \
             function's full name"
        );
        if methods.is_empty() {
            note.push_str(&format!(" (the library has no method `{field}`)"));
        } else {
            let named: Vec<String> = (methods.iter().take(NAMED))
                .map(|m| format!("`{m} {hole}`"))
                .collect();
            note.push_str(&format!(" for `{hole}.{field}`: {}", named.join(", ")));
            if methods.len() > NAMED {
                note.push_str(&format!(" or {} more", methods.len() - NAMED));
            }
        }
        note.push_str(&format!(
            ". Or give the hole its type, as in `({hole}: List _).{field}`"
        ));
        Diagnostic::cannot_infer(format!(
            "can't tell what `{hole}` is, so can't look up `.{field}`"
        ))
        .with_label(self.span, "nothing in the pattern says its type")
        .with_note(note)
    }
}

fn op_compares(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::Ne(_) | BinOp::EqEq
    )
}

/// `shown`, a pattern as printed, with its holes (`?N`) numbered in the
/// order they first appear: two readings that differ only in which
/// unknowns their elaboration made are the same pattern.
fn holes_renumbered(shown: &str) -> String {
    let mut seen: Vec<&str> = Vec::new();
    let mut out = String::with_capacity(shown.len());
    let mut rest = shown;
    while let Some(at) = rest.find('?') {
        out.push_str(&rest[..at]);
        let after = &rest[at + 1..];
        let digits = after.len() - after.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        if digits == 0 {
            out.push('?');
            rest = after;
            continue;
        }
        let hole = &after[..digits];
        let n = seen.iter().position(|h| *h == hole).unwrap_or_else(|| {
            seen.push(hole);
            seen.len() - 1
        });
        out.push_str(&format!("?{n}"));
        rest = &after[digits..];
    }
    out.push_str(rest);
    out
}

/// The readings of pattern `text` (SW-927): itself first, then with the
/// first hole of each overloaded operator's group ascribed each type it
/// may have (`(_: List _) ++ _`, `(_: Text) ++ _`), every combination, at
/// most [`MAX_RESOLUTIONS`]. A reading the surrounding structure rules out
/// (`List.length ((_: Text) ++ _)`) doesn't elaborate, and is dropped by
/// the caller; the ones that do are searched, and the results merged.
fn resolutions(expr: &Expr, text: &str) -> Vec<String> {
    let mut found = Vec::new();
    ambiguities(expr, &mut found);
    found.retain(|a| text.get(a.at.clone()).is_some());
    let mut readings: Vec<Vec<Option<&str>>> = vec![Vec::new()];
    for a in &found {
        let mut next = Vec::new();
        for reading in &readings {
            for choice in std::iter::once(None).chain(a.choices.iter().copied().map(Some)) {
                if next.len() < MAX_RESOLUTIONS {
                    let mut r = reading.clone();
                    r.push(choice);
                    next.push(r);
                }
            }
        }
        readings = next;
    }
    readings
        .into_iter()
        .map(|reading| {
            let mut out = text.to_string();
            let mut edits: Vec<(&std::ops::Range<usize>, &str)> = (found.iter())
                .zip(reading)
                .filter_map(|(a, c)| c.map(|c| (&a.at, c)))
                .collect();
            edits.sort_by_key(|(at, _)| std::cmp::Reverse(at.start));
            for (at, ty) in edits {
                let leaf = &text[at.clone()];
                out.replace_range(at.clone(), &format!("({leaf}: {ty})"));
            }
            out
        })
        .collect()
}

/// A qualified or plain name on its own.
fn is_name(text: &str) -> bool {
    !text.is_empty()
        && text.split('.').all(|seg| {
            let mut chars = seg.chars();
            chars
                .next()
                .is_some_and(|c| c.is_alphabetic() || c == '_' || c == '%')
                && chars.all(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == '%')
        })
}

/// The words of `text`, in lower case, if it is lowercase words and nothing
/// else (`insert or change`): as a pattern such a query is holes alone.
fn plain_words(text: &str) -> Option<Vec<String>> {
    let words: Vec<&str> = text.split_whitespace().collect();
    (!words.is_empty() && words.iter().all(|w| is_name(w) && is_hole_name(w)))
        .then(|| words.iter().map(|w| w.to_lowercase()).collect())
}

/// The words of `text`, in lower case, if it reads as a sentence (`add days to
/// a Date`): two or more words, or numbers, and nothing else, at least two of
/// them lowercase words of more than one letter, and the first not one that
/// begins an expression. `List Natt`, `Option a b` and `if x then y` are
/// expressions, as is anything with an operator, a bracket or a dot. Only for a
/// query that is refused as a pattern: `List.length xs` and `Option item` have
/// a meaning.
fn sentence(text: &str) -> Option<Vec<String>> {
    let text = text.trim();
    // A question.
    let text = text.strip_suffix('?').unwrap_or(text);
    let words: Vec<&str> = text.split_whitespace().collect();
    let is_word = |w: &&str| w.chars().all(char::is_alphanumeric);
    let prose = |w: &&&str| w.chars().count() > 1 && w.starts_with(char::is_lowercase);
    (words.iter().all(is_word)
        && words.iter().filter(prose).count() >= 2
        && !matches!(words[0], "if" | "match" | "let" | "do" | "handle"))
    .then(|| words.iter().map(|w| w.to_lowercase()).collect())
}

/// Words of a question that a name or a doc seldom has.
const LITTLE_WORDS: &[&str] = &[
    "a", "an", "and", "are", "by", "can", "do", "does", "for", "from", "how", "i", "in", "into",
    "is", "it", "of", "on", "or", "that", "the", "to", "what", "when", "which", "with",
];

/// Something looked for in names and docs: a `"text"` part, or a plain word.
struct Sought {
    /// What a name has to contain.
    text: String,
    /// Whether a name may have it in another case.
    any_case: bool,
    /// Its words, in lower case: a doc has them one after another, each the
    /// beginning of a word there.
    words: Vec<String>,
    /// For a plain word, what it may be a form of ([`base_forms`]).
    bases: Vec<String>,
}

/// The words that `word`, in lower case, may be a plural, an `-ed` or an `-ing`
/// form of by the rules of English spelling, and itself: `carry` for `carries`,
/// `map` for `mapping`, `merge` for `merged`. Some are no words (`cas` for
/// `cases`), which no other word is a form of either.
fn base_forms(word: &str) -> Vec<String> {
    let mut bases = vec![word.to_string()];
    if !word.is_ascii() || word.len() < 3 {
        return bases;
    }
    let vowel = |c: char| "aeiou".contains(c);
    if let Some(stem) = word.strip_suffix("ies").or(word.strip_suffix("ied"))
        && stem.len() > 1
    {
        bases.push(format!("{stem}y"));
    }
    if let Some(stem) = word.strip_suffix('s')
        && !stem.ends_with(['s', 'u', 'i'])
    {
        bases.push(stem.to_string());
        if let Some(stem) = stem.strip_suffix('e')
            && ["s", "x", "z", "ch", "sh"]
                .iter()
                .any(|end| stem.ends_with(end))
        {
            bases.push(stem.to_string());
        }
    }
    if let Some(stem) = word.strip_suffix("ing").or(word.strip_suffix("ed"))
        && stem.len() > 1
        && !(word.ends_with("eed"))
        && stem.contains(|c| vowel(c) || c == 'y')
    {
        bases.push(format!("{stem}e"));
        // `noted` is of `note`: of `not` it would be `notted`.
        let letters: Vec<char> = stem.chars().collect();
        let one_syllable = letters.iter().filter(|c| vowel(**c)).count() == 1;
        let doubles = matches!(letters[..], [.., v, last] if vowel(v) && !vowel(last))
            && one_syllable
            && !stem.ends_with(['w', 'x', 'y']);
        if !doubles {
            bases.push(stem.to_string());
        }
        if let [.., a, b] = letters[..]
            && a == b
        {
            bases.push(stem[..stem.len() - 1].to_string());
        }
    }
    bases
}

/// The words of `text` in lower case: its runs of letters and digits.
fn lower_words(text: &str) -> Vec<String> {
    (text.split(|c: char| !c.is_alphanumeric()))
        .filter(|word| !word.is_empty())
        .map(str::to_lowercase)
        .collect()
}

impl Sought {
    fn new(text: &str, any_case: bool) -> Sought {
        Sought {
            text: text.to_string(),
            any_case,
            words: lower_words(text),
            bases: match any_case {
                true => base_forms(&text.to_lowercase()),
                false => Vec::new(),
            },
        }
    }

    fn in_name(&self, path: &str) -> bool {
        path.contains(&self.text) || (self.any_case && path.to_lowercase().contains(&self.text))
    }

    /// Whether prose whose [`lower_words`] are `prose` has it.
    fn in_prose(&self, prose: &[String]) -> bool {
        !self.words.is_empty()
            && (prose.windows(self.words.len())).any(|at| {
                at.iter()
                    .zip(&self.words)
                    .all(|(w, begins)| w.starts_with(begins))
            })
    }

    /// Whether one of `words`, in lower case, is another form of it: `carries`,
    /// where it is `carry` or `carried`.
    fn in_another_form(&self, words: &[String]) -> bool {
        // All forms of a word begin alike, which spares the rest most of them.
        let begins = self.text.get(..2);
        !self.bases.is_empty()
            && (words.iter()).any(|word| {
                word.get(..2) == begins
                    && base_forms(word)
                        .iter()
                        .any(|base| self.bases.contains(base))
            })
    }
}

/// The words of a declaration's name in lower case: `insert`, `or` and
/// `change` of `Sql.insertOrChange`, after `sql`.
fn name_words(path: &str) -> Vec<String> {
    let mut spaced = String::with_capacity(path.len() + 8);
    let mut before = ' ';
    for c in path.chars() {
        if c.is_uppercase() && !before.is_uppercase() {
            spaced.push(' ');
        }
        spaced.push(c);
        before = c;
    }
    lower_words(&spaced)
}

/// Where a declaration has everything sought, the better place first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum FoundIn {
    Name,
    /// What its name lacks is in its doc's summary.
    Summary,
    /// Or in its doc, not all of it in the summary.
    Doc,
}

/// How a declaration has everything sought, the better first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct HowFound {
    /// Whether it has a word only in another form (`carries` for `carry`):
    /// those come after all that have each as written.
    another_form: bool,
    place: FoundIn,
}

fn found_in<'d>(
    sought: &[Sought],
    path: &str,
    doc: impl FnOnce() -> Option<&'d stitchwort_syntax::docs::Doc>,
) -> Option<HowFound> {
    let found = |another_form, place| {
        Some(HowFound {
            another_form,
            place,
        })
    };
    let left: Vec<&Sought> = sought.iter().filter(|s| !s.in_name(path)).collect();
    if left.is_empty() {
        return found(false, FoundIn::Name);
    }
    let doc = doc();
    let prose = doc.map(|doc| (lower_words(&doc.summary), lower_words(&doc.text)));
    if let Some((summary, text)) = &prose {
        let all_in = |prose: &[String]| left.iter().all(|s| s.in_prose(prose));
        if all_in(summary) {
            return found(false, FoundIn::Summary);
        }
        if all_in(text) {
            return found(false, FoundIn::Doc);
        }
    }
    if left.iter().any(|s| s.bases.is_empty()) {
        return None;
    }
    let name = name_words(path);
    let left: Vec<&Sought> = (left.into_iter())
        .filter(|s| !s.in_another_form(&name))
        .collect();
    if left.is_empty() {
        return found(true, FoundIn::Name);
    }
    let (summary, text) = prose?;
    let all_in =
        |prose: &[String]| (left.iter()).all(|s| s.in_prose(prose) || s.in_another_form(prose));
    if all_in(&summary) {
        found(true, FoundIn::Summary)
    } else if all_in(&text) {
        found(true, FoundIn::Doc)
    } else {
        None
    }
}

/// The sentence of a doc's `text` that has most of what `path` lacks of
/// `sought`, the first of those that have as much.
fn matching_sentence(sought: &[Sought], path: &str, text: &str) -> Option<String> {
    let left: Vec<&Sought> = sought.iter().filter(|s| !s.in_name(path)).collect();
    let mut best: Option<(usize, String)> = None;
    for sentence in stitchwort_syntax::docs::sentences(text) {
        let words = lower_words(&sentence);
        let has = (left.iter())
            .filter(|s| s.in_prose(&words) || s.in_another_form(&words))
            .count();
        if has > best.as_ref().map_or(0, |(most, _)| *most) {
            best = Some((has, sentence));
        }
    }
    best.map(|(_, sentence)| sentence)
}

/// A name that would be a named hole if nothing else means it: one
/// lowercase segment.
fn is_hole_name(text: &str) -> bool {
    !text.contains('.') && text.chars().next().is_some_and(char::is_lowercase)
}

/// Splits at commas outside brackets and quotes.
fn split_top(text: &str) -> Vec<String> {
    let mut parts = vec![String::new()];
    let mut depth = 0i32;
    let mut quoted = false;
    for c in text.chars() {
        match c {
            '"' => quoted = !quoted,
            '(' | '[' | '{' if !quoted => depth += 1,
            ')' | ']' | '}' if !quoted => depth -= 1,
            ',' if !quoted && depth == 0 => {
                parts.push(String::new());
                continue;
            }
            _ => {}
        }
        parts.last_mut().expect("one").push(c);
    }
    parts
}

/// The JSON contract, version 1 (draft 3 §4.1).
#[derive(Serialize, Debug)]
pub struct Report {
    pub version: u32,
    pub query: QueryJson,
    /// `filtered`, `relaxed`, `unfiltered` or `openAbilities`; absent
    /// without a pattern.
    #[serde(rename = "searchTier", skip_serializing_if = "Option::is_none")]
    pub search_tier: Option<&'static str>,
    pub results: Vec<Result1>,
    /// How many matched, before `--limit`.
    pub total: usize,
    pub budget: Budget,
    pub warnings: Vec<String>,
    /// Those of `warnings` the text output leaves out, because the reader
    /// can do nothing about them (comparisons with the library's own
    /// declarations that ran out of steps). The JSON has them all.
    #[serde(skip)]
    pub unprinted: Vec<String>,
}

#[derive(Serialize, Debug)]
pub struct QueryJson {
    pub text: String,
    /// The pattern as elaborated (read back), when there is one.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub elaborated: Option<String>,
    /// When the pattern has overloaded operators whose operands' type
    /// nothing says (`_ ++ _`), every reading that elaborated and was
    /// searched (SW-927), `elaborated` first; absent when there is one.
    /// Written with calls as calls (`List.append ?1 ?2 = ?3`), since `++`
    /// and dot calls would print different readings alike.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub resolutions: Vec<String>,
    pub names: Vec<String>,
    pub mentions: Vec<String>,
    pub holes: Vec<String>,
    pub rewrite: bool,
    pub kinds: Vec<&'static str>,
}

/// One result.
#[derive(Serialize, Debug)]
pub struct Result1 {
    /// The full name.
    pub name: String,
    /// For a conjunct of the theorem `name` (SW-993): which (`left`,
    /// `right.left`); `type` is the conjunct's, taken with `And.left (name
    /// …)` and the like.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conjunct: Option<String>,
    /// The name of the record field it is, when the last step of
    /// `conjunct` is a field of a record of proofs (D3782).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub field: Option<String>,
    /// `theorem`, `definition` or `constructor`.
    pub kind: &'static str,
    #[serde(rename = "type")]
    pub ty: String,
    pub file: String,
    pub line: usize,
    /// The first sentence of its doc (docs/proposals/documentation.md §4), or
    /// `null` without one.
    pub summary: Option<String>,
    /// For a query of words or `"text"` alone, when neither the name nor the
    /// summary has it all: the sentence of the doc that has most of the rest.
    #[serde(rename = "docSentence", skip_serializing_if = "Option::is_none")]
    pub doc_sentence: Option<String>,
    /// The import line that brings the name into scope as `name` without
    /// `Std.`, or `null` when none is needed (a declaration of the file
    /// searched).
    pub import: Option<String>,
    /// `instance`, `generalisation` or `commonInstance`; absent without a
    /// pattern.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub relation: Option<&'static str>,
    /// `whole`, `reordered`, `conclusion`, `left`, `right`, `premise` or
    /// `subterm`; absent without a pattern.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub place: Option<&'static str>,
    /// With `--rewrite`: `eq` or `iff` (D2065).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub equation: Option<&'static str>,
    /// For a pattern searched twice (an interface dictionary resolved, and
    /// as a hole): which found it.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub via: Vec<&'static str>,
    /// A generated equation (`f.eqK`, `f.eqK.orN`; function-equations §3.4),
    /// not a written theorem; absent for the others.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub generated: bool,
    /// A theorem with an open goal (`?`) in its proof: usable, not finished;
    /// absent for the others.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub open: bool,
    pub absorbed: usize,
    pub instantiated: usize,
    pub premises: usize,
    pub size: usize,
    /// How many abilities the pattern's open rows (`{_}`, `{A | _}`) took
    /// beyond those written, `Partial` counting as one; absent when none.
    #[serde(rename = "abilitiesTaken", skip_serializing_if = "is_zero")]
    pub abilities_taken: usize,
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

/// Whether a pattern writes a row anywhere (`{Fail} Nat`), or is nested past
/// the stack (which is then searched as written).
fn has_row(e: &Expr) -> bool {
    fn go(e: &Expr, stack: StackLimit) -> bool {
        if stack.exceeded() {
            return true;
        }
        match e {
            Expr::Effect(..) => true,
            Expr::App(a, b)
            | Expr::Arrow(a, b)
            | Expr::Tuple(a, b, _)
            | Expr::Binary(_, a, b, _)
            | Expr::Ann(a, b, _) => go(a, stack) || go(b, stack),
            Expr::Pi { dom, cod, .. } => go(dom, stack) || go(cod, stack),
            _ => false,
        }
    }
    go(e, StackLimit::from_here(DEFAULT_STACK / 2))
}

/// A function pattern with `{_}` on the result of each arrow chain, its
/// callbacks' included (`(?a → ?b) → List ?a → List ?b` becomes `(?a → {_}
/// ?b) → List ?a → {_} List ?b`); `None` for a pattern that isn't a
/// function type.
fn open_results(e: &Expr) -> Option<Expr> {
    // Past the stack the rest of the pattern is left as written.
    fn result(e: &Expr, stack: StackLimit) -> Expr {
        if stack.exceeded() {
            return e.clone();
        }
        match e {
            Expr::Arrow(a, b) => {
                Expr::Arrow(Box::new(inside(a, stack)), Box::new(result(b, stack)))
            }
            Expr::Pi {
                name,
                implicit,
                auto,
                dom,
                cod,
                span,
            } => Expr::Pi {
                name: name.clone(),
                implicit: *implicit,
                auto: *auto,
                dom: Box::new(inside(dom, stack)),
                cod: Box::new(result(cod, stack)),
                span: *span,
            },
            other => {
                let span = other.span();
                Expr::Effect(
                    stitchwort_syntax::ast::Row {
                        abilities: vec![Expr::Hole(span)],
                        tail: None,
                        span,
                    },
                    Box::new(other.clone()),
                )
            }
        }
    }
    fn inside(e: &Expr, stack: StackLimit) -> Expr {
        match e {
            Expr::Arrow(..) | Expr::Pi { .. } => result(e, stack),
            other => other.clone(),
        }
    }
    let stack = StackLimit::from_here(DEFAULT_STACK / 2);
    matches!(e, Expr::Arrow(..) | Expr::Pi { .. }).then(|| result(e, stack))
}

#[derive(Serialize, Debug, Default)]
pub struct Budget {
    /// The declarations searched.
    pub candidates: usize,
    /// Comparisons made (a candidate the filter let through, per pattern
    /// and pass).
    pub compared: usize,
    /// Comparisons that ran out of their step budget: possible missed
    /// matches.
    #[serde(rename = "outOfBudget")]
    pub out_of_budget: usize,
    /// More matched than `--limit` shows.
    pub truncated: bool,
    /// Every candidate was compared: false after [`Options::time`].
    pub exhausted: bool,
    /// Comparisons that failed with an internal error, each taken as no
    /// match. Should be 0.
    #[serde(rename = "internalErrors")]
    pub internal_errors: usize,
}

/// What a search sees besides the library: the names a pattern may use,
/// and each result's import line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Scope {
    /// A project with these namespaces (none: the library alone). A pattern
    /// sees each namespace's names, as `import N (..)` brings them; a
    /// result's import line names its namespace.
    Project(Vec<String>),
    /// One file: a pattern sees names as the file does, and the file's own
    /// declarations need no import.
    File,
    /// A file of a project (`search --at`): names are seen as the file sees
    /// them; the declarations of its namespace `own` need no import, and
    /// another of the project's `namespaces` is imported by name.
    ProjectFile {
        namespaces: Vec<String>,
        own: String,
    },
}

impl Session {
    /// Searches the library and what this session loaded for `text`
    /// (a query, see [`parse`]). An error for a query or pattern that
    /// doesn't parse or elaborate.
    pub fn search(
        &mut self,
        text: &str,
        options: &Options,
        scope: &Scope,
    ) -> Result<Report, Diagnostic> {
        stitchwort_core::budget::within(self, |session| session.search_inner(text, options, scope))
    }

    fn search_inner(
        &mut self,
        text: &str,
        options: &Options,
        scope: &Scope,
    ) -> Result<Report, Diagnostic> {
        let query = parse(text).map_err(|m| Diagnostic::error("E-SEARCH-QUERY", m))?;
        // The core's equations, put off until now (`equations.rs`): search
        // lists them like any theorem.
        self.elab.generate_deferred_equations()?;
        // The project's names first: the library's line then leaves out
        // what they already name, so a pattern means what the same text
        // means in the project's code (SW-4951).
        if let Scope::Project(namespaces) = scope
            && !namespaces.is_empty()
        {
            let imports: String = (namespaces.iter())
                .map(|ns| format!("import {ns} (..)\n"))
                .collect();
            self.add_imports("<search imports>", &imports);
        }
        if let Some(d) = self.import_library_namespaces().into_iter().next() {
            return Err(d);
        }
        // What the names on their own name.
        let mut mentions_defs = BTreeSet::new();
        let mut mentions_data = BTreeSet::new();
        let mut mentions_ctors = BTreeSet::new();
        for name in &query.mentions {
            let expr = self.parse_expression("<search>", name)?;
            // The name as written, not the generic reading a pattern gets:
            // a mention asks for what its type names, not for the interface
            // an instance of it would name.
            if let Some(p) = self.elab.search_pattern(&expr, &[])?.into_iter().next() {
                mentions_defs.extend(p.constants.iter().copied());
                mentions_data.extend(p.data.iter().copied());
                mentions_ctors.extend(p.ctors.iter().copied());
            }
        }
        // A lowercase name on its own that means something is a name the
        // type mentions; one that doesn't would be a hole on its own.
        let mut query = query;
        if let Some(p) = query.pattern.clone()
            && is_name(&p)
            && query.holes.is_empty()
            && let Ok(expr) = self.parse_expression("<search>", &p)
            && let Ok(found) = self.elab.search_pattern(&expr, &[])
        {
            // The name as written, not the generic reading.
            if let Some(found) = found.into_iter().next() {
                mentions_defs.extend(found.constants.iter().copied());
                mentions_data.extend(found.data.iter().copied());
                mentions_ctors.extend(found.ctors.iter().copied());
            }
            query.mentions.push(p);
            query.pattern = None;
        }
        let g = &self.elab.ev();
        let all = options.all;
        let helpers = partial_helpers(g);
        let (within, within_warning) = resolve_within(g, &options.within);
        let texts_only = query.pattern.is_none() && query.mentions.is_empty();
        let candidates = self.elab.search_candidates(&|item, path| {
            options.kinds.allows(item.kind(g))
                && (all
                    || !(hidden(path)
                        || helpers.contains(path)
                        || matches!(item, Item::Def(id) if self.elab.is_local_helper(id))))
                && (texts_only || query.names.iter().all(|n| path.contains(n.as_str())))
                && in_namespaces(path, &within)
        });
        let keep = |c: &Candidate| {
            mentions_defs.is_subset(&c.index.ty)
                && mentions_data.is_subset(&c.index.data)
                && mentions_ctors.is_subset(&c.index.ctors)
        };
        let iff = (0..g.env.datas().len())
            .map(DataId)
            .find(|d| &**g.data(*d).path() == "Std.Iff");
        let opts = Opts {
            mode: if options.rewrite {
                Mode::Rewrite
            } else {
                Mode::Subset
            },
            anywhere: !query.conclusion_only,
            iff,
            filter: true,
            deadline: options.time.map(|time| Instant::now() + time),
        };
        let mut warnings: Vec<String> = within_warning.into_iter().collect();
        // Each reading of the pattern's overloaded operators that
        // elaborates is searched, and the results merged (SW-927).
        let mut holes = Vec::new();
        let mut readings: Vec<(String, String, Found)> = Vec::new();
        let mut words: Option<Vec<String>> = None;
        // Why a sentence can't be read as a pattern.
        let mut not_a_pattern = None;
        if let Some(text) = &query.pattern {
            let mut first_error = None;
            let expr = match self.parse_pattern("<pattern>", text) {
                Ok(expr) => Some(expr),
                Err(error) => {
                    first_error = Some(error);
                    None
                }
            };
            let read = expr.as_ref().map(|expr| resolutions(expr, text));
            for reading in read.into_iter().flatten() {
                match self.search_patterns(&reading, &query.holes) {
                    // Words that mean nothing in scope (`insert change`) read
                    // as a hole applied to holes, which is everything.
                    Ok((_, named))
                        if plain_words(text).is_some_and(|words| {
                            (words.iter()).all(|w| named.iter().any(|h| h.to_lowercase() == *w))
                        }) =>
                    {
                        break;
                    }
                    Ok((patterns, named)) => {
                        let g = &self.elab.ev();
                        let shown = patterns[0].show(g);
                        let calls = patterns[0].show_calls(g);
                        // The same pattern up to how its holes are
                        // numbered (`List.length (_ ++ _) = _` as written,
                        // its `++` settled by `List.length`, and the
                        // reading with the first hole a list) is searched
                        // once.
                        // Compared as calls: `List.append` and
                        // `Text.append` both print as `++`.
                        let key = holes_renumbered(&calls);
                        if readings.iter().any(|(_, c, _)| holes_renumbered(c) == key) {
                            continue;
                        }
                        for h in &named {
                            if !holes.contains(h) {
                                holes.push(h.clone());
                            }
                        }
                        let found = self.search_reading(
                            &reading,
                            patterns,
                            &named,
                            &candidates,
                            &opts,
                            &keep,
                            &mut warnings,
                        )?;
                        readings.push((shown, calls, found));
                    }
                    Err(d) => {
                        first_error.get_or_insert(d);
                    }
                }
            }
            if readings.is_empty() && query.names.is_empty() && query.mentions.is_empty() {
                words = plain_words(text).filter(|_| query.holes.is_empty());
                if let Some(error) = &first_error {
                    words = words.or_else(|| sentence(text));
                    not_a_pattern = words.is_some().then(|| error.message.clone());
                }
            }
            if readings.is_empty() && words.is_none() {
                let error = first_error.expect("the pattern as written was tried");
                // Also a hole that only elaborating found to be one (a
                // lowercase name that means nothing here).
                if let Some(expr) = &expr
                    && error.kind == stitchwort_syntax::Kind::CannotInfer
                    && let Some(at) = error.primary_span()
                    && let Some(dot) = (dots_on_unknowns(expr, text).iter()).find(|dot| {
                        // The error is at the call, its arguments included.
                        dot.span.start == at.start && dot.span.end <= at.end
                    })
                {
                    return Err(dot.refusal(self.elab.options.limits.stack));
                }
                return Err(error);
            }
        }
        let g = &self.elab.ev();
        let elaborated = readings.first().map(|(s, _, _)| s.clone());
        let resolutions: Vec<String> = if readings.len() > 1 {
            readings.iter().map(|(_, c, _)| c.clone()).collect()
        } else {
            Vec::new()
        };
        let pattern = !readings.is_empty();
        let mut docs = DocCache::default();
        let mut sought: Vec<Sought> = match &words {
            Some(words) => words.iter().map(|w| Sought::new(w, true)).collect(),
            None if texts_only => (query.names.iter())
                .map(|text| Sought::new(text, false))
                .collect(),
            None => Vec::new(),
        };
        let stack = self.elab.options.limits.stack;
        let mut found = if !sought.is_empty() {
            let mut stats = Stats::default();
            let mut hits = list(g, &candidates, &keep, &mut stats);
            if texts_only {
                // A name that is the text itself first (D2154).
                exact_name_first(g, &mut hits, &query.names);
            }
            let mut ranked = |sought: &[Sought], hit: &Hit| {
                let path = hit.item.path(g);
                let place = found_in(sought, &path, || {
                    docs.item_doc(&self.sources, g, hit.item, stack)
                })?;
                // Of names that hold every word the one with least else in
                // it first: `insertOrChange`, then the theorems about it.
                let name = path.rsplit('.').next().unwrap_or(&path);
                let length = match place {
                    HowFound {
                        place: FoundIn::Name,
                        ..
                    } if words.is_some() => name.len(),
                    _ => 0,
                };
                Some((place, length))
            };
            let mut ranks: Vec<_> = hits.iter().map(|hit| ranked(&sought, hit)).collect();
            // `to` and `a` say little: where nothing has every word as written,
            // they are left out.
            let little = |s: &Sought| LITTLE_WORDS.contains(&s.text.as_str());
            if words.is_some()
                && !(ranks.iter().flatten()).any(|(found, _)| !found.another_form)
                && sought.iter().any(little)
                && !sought.iter().all(little)
            {
                let (left_out, rest): (Vec<_>, Vec<_>) = sought.into_iter().partition(little);
                sought = rest;
                ranks = hits.iter().map(|hit| ranked(&sought, hit)).collect();
                let left_out: Vec<String> =
                    left_out.iter().map(|s| format!("`{}`", s.text)).collect();
                warnings.push(format!(
                    "nothing has every word, so {} left out",
                    match &left_out[..] {
                        [one] => format!("{one} was"),
                        several => format!("{} were", several.join(", ")),
                    }
                ));
            }
            let mut fitting: Vec<((HowFound, usize), Hit)> = (ranks.into_iter().zip(hits))
                .filter_map(|(rank, hit)| Some((rank?, hit)))
                .collect();
            fitting.sort_by_key(|(rank, _)| *rank);
            if let Some(words) = &words {
                warnings.push(format!(
                    "`{}` was searched for as words, in names and their docs; a pattern has a \
                     type's or a definition's name in it",
                    words.join(" ")
                ));
                if let Some(why) = &not_a_pattern {
                    warnings.push(format!("as a pattern it is refused: {why}"));
                }
            }
            Found {
                hits: fitting.into_iter().map(|(_, hit)| hit).collect(),
                tier: SearchTier::Unfiltered,
                stats,
            }
        } else if pattern {
            merge(g, readings.into_iter().map(|(_, _, f)| f).collect())
        } else {
            let mut stats = Stats::default();
            let hits = list(g, &candidates, &keep, &mut stats);
            Found {
                hits,
                tier: SearchTier::Unfiltered,
                stats,
            }
        };
        // Candidate order follows load order; by name, the lists don't
        // depend on what else was loaded (SW-4961).
        (found.stats.out_of_budget_items).sort_by_cached_key(|i| i.path(g).to_string());
        (found.stats.internal_error_items)
            .sort_by_cached_key(|(i, m)| (i.path(g).to_string(), m.clone()));
        let tier = pattern.then_some(found.tier);
        // A dotted name on its own is searched as one a type mentions: if
        // none does, the reader may have meant a name to look for.
        if options.typed
            && found.hits.is_empty()
            && let [name] = &query.mentions[..]
            && query.names.is_empty()
            && !pattern
            && name.contains('.')
        {
            warnings.push(format!(
                "`{name}` was searched as a pattern, for declarations whose type mentions it; \
                 to search for it in names, quote it: `search '\"{name}\"'`"
            ));
        }
        if found.stats.stopped
            && let Some(time) = options.time
        {
            warnings.push(format!(
                "the search stopped after {time:?}, before it had compared every declaration, so \
                 there may be more matches: to narrow it, add a name that the type must mention \
                 (`, List.length`) or a namespace (`--in Std.List`); `--time` lets it go on for \
                 longer"
            ));
        }
        let every = if found.stats.stopped {
            "the search went on to every declaration"
        } else {
            "every declaration was compared"
        };
        match tier {
            Some(SearchTier::Relaxed) => warnings.push(format!(
                "nothing that names everything the pattern names matched, so {every} (the relaxed \
                 pass): read these as weaker"
            )),
            Some(SearchTier::Unfiltered) => warnings.push(format!(
                "the pattern names no definition or type to narrow the search by, so {every}"
            )),
            _ => {}
        }
        let mut unprinted = Vec::new();
        if let Some(ran_out) = out_of_budget_warning(&self.elab.ev(), &found.stats) {
            if ran_out.library_only {
                unprinted.push(ran_out.text.clone());
            }
            warnings.push(ran_out.text);
        }
        if found.stats.internal_errors > 0 {
            warnings.push(format!(
                "{} comparison{} failed with an internal error (please report it)",
                found.stats.internal_errors,
                if found.stats.internal_errors == 1 {
                    ""
                } else {
                    "s"
                }
            ));
        }
        let results = (found.hits.iter())
            .take(options.limit)
            .map(|hit| {
                let mut result = self.result(hit, pattern, options.rewrite, scope, &mut docs);
                let g = &self.elab.ev();
                let path = hit.item.path(g);
                if let Some(doc) = docs.item_doc(&self.sources, g, hit.item, stack)
                    && found_in(&sought, &path, || Some(doc))
                        .is_some_and(|found| found.place == FoundIn::Doc)
                {
                    result.doc_sentence = matching_sentence(&sought, &path, &doc.text);
                }
                result
            })
            .collect();
        Ok(Report {
            version: 1,
            query: QueryJson {
                text: text.to_string(),
                elaborated,
                resolutions,
                names: words.unwrap_or_else(|| query.names.clone()),
                mentions: query.mentions.clone(),
                holes,
                rewrite: options.rewrite,
                kinds: options.kinds.names(),
            },
            search_tier: tier.map(SearchTier::name),
            total: found.hits.len(),
            results,
            budget: Budget {
                candidates: found.stats.candidates,
                compared: found.stats.compared,
                out_of_budget: found.stats.out_of_budget,
                truncated: found.hits.len() > options.limit,
                exhausted: !found.stats.stopped,
                internal_errors: found.stats.internal_errors,
            },
            warnings,
            unprinted,
        })
    }

    /// Imports every namespace of the library (`import Std (List, Map,
    /// …)`), so that a query can say `List.length` or `Map.insert`. `Prop`
    /// and `Type` (`Std.Prop.irrel`) are left out: they lex as sorts, so
    /// they can't be imported, and one name that doesn't parse would refuse
    /// the whole line. The errors of an import that fails: then none
    /// of the library's names is in scope, so a search refuses (SW-4683:
    /// `Std.Prop` once read as the sort and silently dropped them all).
    pub fn import_library_namespaces(&mut self) -> Vec<Diagnostic> {
        let g = &self.elab.ev();
        let tops = (0..g.env.defs().len())
            .map(|i| g.def(stitchwort_core::DefId(i)).path().to_string())
            .chain((0..g.env.datas().len()).map(|d| g.data(DataId(d)).path().to_string()));
        let mut namespaces: Vec<String> = tops
            .filter_map(|path| {
                let rest = path.strip_prefix("Std.")?;
                let top = rest.split('.').next()?;
                (top.chars().next()?.is_uppercase()
                    && !top.contains('%')
                    && !matches!(top, "Prop" | "Type"))
                .then(|| top.to_string())
            })
            .collect();
        namespaces.sort();
        namespaces.dedup();
        // A name the file or the project's imports already give a meaning
        // (a project's own `Pair`) keeps it: an `import Std (Pair)` would
        // outrank an `import Probe (..)`, and the pattern would name what
        // the project's code doesn't. `Std.Pair` still names the library's.
        namespaces.retain(|top| {
            let here = self.elab.brought_here(top);
            here.is_empty() || here.iter().all(|k| *k == format!("Std.{top}"))
        });
        if namespaces.is_empty() {
            return Vec::new();
        }
        let imports = format!("import Std ({})\n", namespaces.join(", "));
        // A file that imports a namespace itself gets a warning that it is
        // imported twice: harmless here. A module with its own namespace of
        // a library namespace's name (`def List.f`) keeps its own: the clash
        // skips just that import, and the rest are in scope.
        let mut diagnostics = self.add_imports("<search imports>", &imports);
        diagnostics.retain(|d| {
            d.severity == stitchwort_syntax::Severity::Error && d.code != "E-IMPORT-CLASH"
        });
        diagnostics
    }

    /// Searches one reading of a pattern, `patterns` its elaboration. A
    /// function pattern written without rows (`() → Int`) is pure, as the
    /// type is; when its filtered pass finds nothing, it is searched again
    /// filtered with `{_}` on each arrow's result, before the relaxed pass
    /// (D3765, docs/proposals/search-open-abilities.md).
    #[allow(clippy::too_many_arguments)]
    fn search_reading(
        &mut self,
        reading: &str,
        patterns: Vec<Pattern>,
        named: &[String],
        candidates: &[Candidate],
        opts: &Opts,
        keep: &dyn Fn(&Candidate) -> bool,
        warnings: &mut Vec<String>,
    ) -> Result<Found, Diagnostic> {
        let expr = self.parse_pattern("<pattern>", reading)?;
        let patterns = self.with_iff_split(patterns);
        let open = match open_results(&expr) {
            Some(open) if !has_row(&expr) && !patterns.iter().any(Pattern::opens_rows) => open,
            _ => return Ok(self.search_written(&patterns, candidates, opts, keep, warnings)),
        };
        let first = self
            .elab
            .search_passes(&patterns, candidates, opts, keep, false, Rows::Pure);
        if first.tier == SearchTier::Filtered && !first.hits.is_empty() {
            return Ok(self.with_substituted(&patterns, candidates, opts, keep, warnings, first));
        }
        if !(first.hits.is_empty() && first.tier == SearchTier::Filtered) {
            return Ok(first);
        }
        // Elaborating another pattern clears the first's unknowns: each
        // is elaborated again before it is searched.
        if let Ok(opened) = self.elab.search_pattern(&open, named) {
            let found =
                self.elab
                    .search_passes(&opened, candidates, opts, keep, false, Rows::Opened);
            if !found.hits.is_empty() {
                let g = &self.elab.ev();
                warnings.push(format!(
                    "nothing pure matched, so the results' abilities were left open, as `{}` \
                     does",
                    opened[0].show(g)
                ));
                return Ok(Found {
                    tier: SearchTier::OpenAbilities,
                    ..found
                });
            }
        }
        let (patterns, _) = self.search_patterns(reading, named)?;
        let patterns = self.with_iff_split(patterns);
        Ok(self.search_written(&patterns, candidates, opts, keep, warnings))
    }

    /// `patterns`, and each with its `↔` premises read as two implications
    /// ([`stitchwort_elab::Elaborator::iff_premises_split`]), searched
    /// alongside them.
    fn with_iff_split(&self, mut patterns: Vec<Pattern>) -> Vec<Pattern> {
        let split: Vec<Pattern> = (patterns.iter())
            .filter_map(|p| self.elab.iff_premises_split(p))
            .collect();
        patterns.extend(split);
        patterns
    }

    /// `first`, the filtered pass's hits, with after them the hits of each
    /// equation premise on a hole dropped and the hole replaced
    /// ([`stitchwort_elab::Elaborator::substituted_alternatives`], SW-7198)
    /// that `first` doesn't have.
    fn with_substituted(
        &self,
        patterns: &[Pattern],
        candidates: &[Candidate],
        opts: &Opts,
        keep: &dyn Fn(&Candidate) -> bool,
        warnings: &mut Vec<String>,
        mut first: Found,
    ) -> Found {
        let alternatives: Vec<Pattern> = (patterns.iter())
            .flat_map(|p| self.elab.substituted_alternatives(p))
            .collect();
        if alternatives.is_empty() {
            return first;
        }
        let found =
            (self.elab).search_passes(&alternatives, candidates, opts, keep, false, Rows::Written);
        let new: Vec<_> = (found.hits.into_iter())
            .filter(|h| !first.hits.iter().any(|f| f.item == h.item))
            .collect();
        if !new.is_empty() {
            warnings.push(SUBSTITUTED_WARNING.to_string());
            first.hits.extend(new);
        }
        first.stats = found.stats.after(first.stats);
        first
    }

    /// The filtered pass; if it finds nothing, the same statement written
    /// other ways ([`stitchwort_elab::Elaborator::search_alternatives`]: a
    /// conjunction's sides, an equation the other way round), filtered,
    /// before the relaxed pass, whose matches are weaker (SW-2186).
    fn search_written(
        &self,
        patterns: &[Pattern],
        candidates: &[Candidate],
        opts: &Opts,
        keep: &dyn Fn(&Candidate) -> bool,
        warnings: &mut Vec<String>,
    ) -> Found {
        let first =
            (self.elab).search_passes(patterns, candidates, opts, keep, false, Rows::Written);
        if first.tier == SearchTier::Filtered && !first.hits.is_empty() {
            return self.with_substituted(patterns, candidates, opts, keep, warnings, first);
        }
        if !(first.hits.is_empty() && first.tier == SearchTier::Filtered) {
            return first;
        }
        let mut stats = first.stats;
        let alternatives: Vec<Pattern> = (patterns.iter())
            .flat_map(|p| self.elab.search_alternatives(p))
            .collect();
        if !alternatives.is_empty() {
            let found = (self.elab).search_passes(
                &alternatives,
                candidates,
                opts,
                keep,
                false,
                Rows::Written,
            );
            if !found.hits.is_empty() {
                warnings.push(
                    "nothing matched the pattern as written, so the same statement was \
                     searched written other ways: each side of a conjunction on its own (a \
                     lemma for each side proves it), an equation the other way round \
                     (`Eq.flipped` turns it), `b = False` as `¬(b = True)` and that as \
                     `b = False`, and an equation premise on a hole dropped with the hole \
                     replaced by the other side (rewriting with the premise does it)"
                        .to_string(),
                );
                return Found {
                    stats: found.stats.after(stats),
                    ..found
                };
            }
            stats = found.stats.after(stats);
        }
        // The relaxed pass compares every candidate, so the other ways of
        // writing it are compared there too.
        let all: Vec<Pattern> = patterns.iter().cloned().chain(alternatives).collect();
        let relaxed = self.elab.search_relaxed(&all, candidates, opts, keep);
        Found {
            stats: relaxed.stats.after(stats),
            ..relaxed
        }
    }

    /// Elaborates a pattern, a lowercase name that means nothing in scope
    /// becoming a named hole (as `?x`): the patterns (the instance double
    /// search's halves) and every named hole.
    fn search_patterns(
        &mut self,
        text: &str,
        holes: &[String],
    ) -> Result<(Vec<Pattern>, Vec<String>), Diagnostic> {
        let mut holes = holes.to_vec();
        loop {
            let expr = self.parse_pattern("<pattern>", text)?;
            match self.elab.search_pattern(&expr, &holes) {
                Ok(patterns) => return Ok((patterns, holes)),
                Err(d) if d.kind == stitchwort_syntax::Kind::UnknownName => {
                    let unknown = (d.labels.first())
                        .and_then(|l| text.get(l.span.range()))
                        .filter(|name| is_hole_name(name) && is_name(name))
                        .map(str::to_string);
                    match unknown {
                        Some(name) if !holes.contains(&name) && holes.len() < 64 => {
                            holes.push(name)
                        }
                        _ => return Err(d),
                    }
                }
                Err(d) => return Err(d),
            }
        }
    }

    pub(crate) fn result(
        &self,
        hit: &Hit,
        pattern: bool,
        rewrite: bool,
        scope: &Scope,
        docs: &mut DocCache,
    ) -> Result1 {
        let g = &self.elab.ev();
        let item = hit.item;
        let (file, line) = crate::render::location(&self.sources, item.span(g));
        let summary = (docs.item_doc(&self.sources, g, item, self.elab.options.limits.stack))
            .map(|doc| doc.summary.clone());
        let path = item.path(g);
        Result1 {
            kind: item.kind(g).name(),
            ty: stitchwort_core::pretty::term(g, &[], &item.ty(g)),
            file,
            line,
            summary,
            doc_sentence: None,
            import: import_line(g, item, scope),
            relation: pattern.then(|| hit.relation.name()),
            place: pattern.then(|| hit.place.name()),
            equation: (pattern && rewrite).then_some(if hit.iff { "iff" } else { "eq" }),
            via: hit.via.iter().map(|v| Via::name(*v)).collect(),
            generated: item.generated_equation(g),
            open: hit.open,
            absorbed: hit.absorbed,
            instantiated: hit.instantiated,
            premises: hit.premises,
            size: hit.size,
            abilities_taken: hit.abilities,
            name: path,
            conjunct: item.part().map(|p| p.name(g)),
            field: item.part().and_then(|p| p.field_name(g)),
        }
    }
}

/// The docs of the files results are in, each read once from the text the
/// session checked.
#[derive(Default)]
pub(crate) struct DocCache(HashMap<FileId, BTreeMap<u32, stitchwort_syntax::docs::Doc>>);

impl DocCache {
    /// The doc of `item`. A constructor has none: its span is its type's, so
    /// the doc there is the type's.
    fn item_doc(
        &mut self,
        sources: &SourceMap,
        g: &Ev,
        item: Item,
        stack: usize,
    ) -> Option<&stitchwort_syntax::docs::Doc> {
        match item {
            Item::Ctor(..) => None,
            _ => self.doc(sources, item.span(g), &item.path(g), stack),
        }
    }

    /// The doc of the declaration whose name starts at `span`.
    fn doc(
        &mut self,
        sources: &SourceMap,
        span: Span,
        path: &str,
        stack: usize,
    ) -> Option<&stitchwort_syntax::docs::Doc> {
        let text = &sources.get(span.file).text;
        let docs = self
            .0
            .entry(span.file)
            .or_insert_with(|| stitchwort_syntax::docs::docs(span.file, text, stack));
        // A definition's span is its header, from its keyword: the doc is
        // keyed by its name, which is inside. A generated definition's span
        // is its type's, whose name isn't the definition's: no doc.
        let (&at, doc) = docs.range(span.start..span.end).next()?;
        let written = text[at as usize..]
            .split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '\'' | '.')))
            .next()?;
        let last = |name: &str| name.rsplit('.').next().unwrap_or_default().to_string();
        (last(written) == last(path)).then_some(doc)
    }
}

/// The results of searching several readings of one pattern (SW-927), as
/// one: a declaration found by more than one appears once, at its best
/// rank. If some reading found something without the relaxed pass, the
/// readings that needed it are left out, as weaker.
fn merge(g: &Ev, mut runs: Vec<Found>) -> Found {
    if runs.len() == 1 {
        return runs.pop().expect("one");
    }
    let strong = runs
        .iter()
        .any(|f| f.tier != SearchTier::Relaxed && !f.hits.is_empty());
    let mut stats = Stats::default();
    let mut tier = None;
    let mut hits: Vec<Hit> = Vec::new();
    for run in runs {
        stats.candidates = stats.candidates.max(run.stats.candidates);
        stats.compared += run.stats.compared;
        stats.unifications += run.stats.unifications;
        stats.stopped |= run.stats.stopped;
        stats.out_of_budget += run.stats.out_of_budget;
        (stats.out_of_budget_items).extend(run.stats.out_of_budget_items.iter().copied());
        stats.upgraded += run.stats.upgraded;
        stats.internal_errors += run.stats.internal_errors;
        (stats.internal_error_items).extend(run.stats.internal_error_items.iter().cloned());
        if strong && run.tier == SearchTier::Relaxed {
            continue;
        }
        // Filtered if any reading was; else what they were.
        if tier.is_none() || run.tier == SearchTier::Filtered {
            tier = Some(run.tier);
        }
        for hit in run.hits {
            match hits.iter_mut().find(|h| h.item == hit.item) {
                Some(have) => {
                    let mut via: Vec<Via> = have.via.iter().chain(&hit.via).copied().collect();
                    via.sort();
                    via.dedup();
                    if hit.key(g) < have.key(g) {
                        *have = hit;
                    }
                    have.via = via;
                }
                None => hits.push(hit),
            }
        }
    }
    stitchwort_elab::search::rank(g, &mut hits);
    Found {
        hits,
        tier: tier.unwrap_or(SearchTier::Relaxed),
        stats,
    }
}

/// Without a pattern: every candidate `keep` keeps, smallest type first.
fn list(
    g: &Ev,
    candidates: &[Candidate],
    keep: &dyn Fn(&Candidate) -> bool,
    stats: &mut Stats,
) -> Vec<Hit> {
    let mut hits: Vec<Hit> = (candidates.iter())
        .filter(|c| keep(c))
        .map(|c| Hit {
            item: c.item,
            place: stitchwort_elab::search::Place::Conclusion,
            relation: stitchwort_elab::search::Relation::Instance,
            absorbs: false,
            aside: c.item.made_with_a_type(g),
            iff: false,
            absorbed: 0,
            instantiated: 0,
            size: c.size,
            premises: c.premises,
            open: c.open,
            via: Vec::new(),
            abilities: 0,
        })
        .collect();
    stats.candidates = candidates.len();
    stitchwort_elab::search::rank(g, &mut hits);
    hits
}

/// Moves the hits whose name is one of the `"text"` parts to the front,
/// keeping the order within each half (D2154, documentation.md §5.2): the
/// last component of the name equals the text (`List.filterMap` for
/// `"filterMap"`), or the name ends with the text at a dot (`"List.filterMap"`).
fn exact_name_first(g: &Ev, hits: &mut [Hit], names: &[String]) {
    let exact = |hit: &Hit| {
        let path = hit.item.path(g);
        names.iter().any(|n| {
            path == *n
                || path
                    .strip_suffix(n.as_str())
                    .is_some_and(|rest| rest.ends_with('.'))
        })
    };
    hits.sort_by_cached_key(|hit| !exact(hit));
}

/// A declaration hidden unless `--all`: a generated helper (`%` in its
/// name, or a session's own `<…>`), or an `…Example` theorem of the
/// library.
pub(crate) fn hidden(path: &str) -> bool {
    path.contains('%')
        || path.contains('<')
        || (path.starts_with("Std.")
            && path
                .rsplit('.')
                .next()
                .is_some_and(|l| l.ends_with("Example")))
}

/// The full names of what the elaborator makes for `partial` definitions
/// (`f.description`, `f.recur`, `f.body`, `f.Request` with its constructors,
/// `f.Response`): the machinery that ties the knot, not something to apply
/// in a proof, so results leave it out unless `--all`. A helper is a
/// declaration whose name extends a definition's by one of those names and
/// whose span (the definition's name) lies inside that definition's.
pub(crate) fn partial_helpers(g: &Ev) -> BTreeSet<String> {
    const SUFFIXES: [&str; 5] = ["description", "recur", "body", "Request", "Response"];
    let owners: HashMap<&str, Span> = (g.env.defs().iter())
        .map(|def| (&**def.path(), def.span()))
        .collect();
    let made = |span: Span, path: &str| {
        let Some((owner, last)) = path.rsplit_once('.') else {
            return false;
        };
        SUFFIXES.contains(&last)
            && owners
                .get(owner)
                .is_some_and(|o| o.file == span.file && o.start <= span.start && span.end <= o.end)
    };
    let mut out = BTreeSet::new();
    for def in g.env.defs() {
        if made(def.span(), def.path()) {
            out.insert(def.path().to_string());
        }
    }
    for data in g.env.datas() {
        if made(data.span(), data.path()) {
            out.insert(data.path().to_string());
            for c in data.ctors() {
                out.insert(format!("{}.{}", data.path(), c.name));
            }
        }
    }
    out
}

/// The warning for comparisons that ran out of their budget, naming the
/// declarations (SW-942): they are almost always the same few whose own
/// statement computes far (std's `Float.Theory` lemmas about
/// `magUnits 9218868437227405311` run out of depth against any `Nat`
/// sum), so a reader can tell whether one of them could be what they want.
pub(crate) fn out_of_budget_warning(
    g: &Ev,
    stats: &stitchwort_elab::search::Stats,
) -> Option<RanOut> {
    if stats.out_of_budget == 0 {
        return None;
    }
    let mut names: Vec<String> = Vec::new();
    for item in &stats.out_of_budget_items {
        let path = item.path(g).to_string();
        if !names.contains(&path) {
            names.push(path);
        }
    }
    let shown: Vec<&str> = names.iter().take(3).map(String::as_str).collect();
    let more = match names.len().saturating_sub(3) {
        0 => String::new(),
        n => format!(" and {n} more"),
    };
    let n = stats.out_of_budget;
    Some(RanOut {
        text: format!(
            "{n} comparison{} ran out of steps (with {}{more}): those may match and weren't listed",
            if n == 1 { "" } else { "s" },
            shown.join(", ")
        ),
        library_only: names.iter().all(|name| name.starts_with("Std.")),
    })
}

/// [`out_of_budget_warning`]'s warning.
pub(crate) struct RanOut {
    pub text: String,
    /// Every declaration it names is the library's. The steps a comparison
    /// gets are fixed and the statements aren't the reader's to change, so
    /// there is nothing to do about it: the text output leaves it out, where
    /// one that names a declaration of the reader's own is printed.
    pub library_only: bool,
}

/// The import that brings `item` into scope: `import Std (List)` for
/// `Std.List.lengthAppend`, `import Lib (Range)` for a project's
/// `Lib.Range.size` in a project with namespace `Lib`; `None` for a
/// declaration of the file searched.
pub(crate) fn import_line(g: &Ev, item: Item, scope: &Scope) -> Option<String> {
    let path = item.path(g);
    let (namespace, rest) = match path.strip_prefix("Std.") {
        Some(rest) => ("Std", rest),
        None => {
            let (namespaces, own) = match scope {
                Scope::Project(namespaces) => (namespaces, None),
                Scope::ProjectFile { namespaces, own } => (namespaces, Some(own)),
                Scope::File => return None,
            };
            let ns = (namespaces.iter().chain(own))
                .filter(|ns| path.starts_with(&format!("{ns}.")))
                .max_by_key(|ns| ns.len())?;
            if Some(ns) == own {
                return None;
            }
            (ns.as_str(), &path[ns.len() + 1..])
        }
    };
    let first = rest.split('.').next()?;
    Some(format!("import {namespace} ({first})"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parts_split_at_top_level_commas() {
        let q = parse(r#""length", List.length (_ ++ _) = _, Nat"#).unwrap();
        assert_eq!(q.names, ["length"]);
        assert_eq!(q.mentions, ["Nat"]);
        assert_eq!(q.pattern.as_deref(), Some("List.length (_ ++ _) = _"));
        let q = parse("f (a, b) = c").unwrap();
        assert_eq!(q.pattern.as_deref(), Some("f (a, b) = c"));
    }

    #[test]
    fn named_holes_lose_their_question_mark() {
        let q = parse("Ord.compare ?x ?x = _").unwrap();
        assert_eq!(q.pattern.as_deref(), Some("Ord.compare x x = _"));
        assert_eq!(q.holes, ["x"]);
        let q = parse("⊢ Not (Less = Greater)").unwrap();
        assert!(q.conclusion_only);
        assert_eq!(q.pattern.as_deref(), Some("Not (Less = Greater)"));
    }

    #[test]
    fn a_lone_lowercase_name_is_a_pattern_and_two_patterns_are_refused() {
        assert_eq!(parse("xs").unwrap().pattern.as_deref(), Some("xs"));
        assert!(parse("List _, Nat → Nat").is_err());
        assert!(parse("").is_err());
    }

    #[test]
    fn a_word_is_found_in_its_other_forms_and_not_in_others() {
        let same = |a: &str, b: &str| {
            let is = |a: &str, b: &str| Sought::new(a, true).in_another_form(&[b.to_string()]);
            assert_eq!(is(a, b), is(b, a), "{a}, {b}");
            is(a, b)
        };
        for (a, b) in [
            ("carry", "carries"),
            ("carried", "carries"),
            ("carrying", "carries"),
            ("sorted", "sorting"),
            ("sorts", "sorting"),
            ("merge", "merging"),
            ("merged", "merges"),
            ("map", "mapping"),
            ("mapped", "maps"),
            ("matches", "matching"),
            ("cases", "case"),
            ("passes", "passing"),
            ("adding", "add"),
            ("using", "used"),
            ("opened", "opens"),
            ("reads", "reading"),
        ] {
            assert!(same(a, b), "{a}, {b}");
        }
        for (a, b) in [
            ("note", "not"),
            ("noted", "not"),
            ("string", "strong"),
            ("need", "ne"),
            ("less", "les"),
            ("status", "statu"),
            ("on", "one"),
            ("list", "listen"),
            ("car", "carries"),
        ] {
            assert!(!same(a, b), "{a}, {b}");
        }
        assert_eq!(
            name_words("Std.Nat.addCarriesOver"),
            ["std", "nat", "add", "carries", "over"]
        );
        // Quoted text is looked for as written.
        assert!(!Sought::new("carry", false).in_another_form(&["carries".to_string()]));
    }

    #[test]
    fn a_sentence_is_words_and_an_expression_with_a_slip_is_not() {
        for text in [
            "json number with decimals",
            "add days to a Date",
            "how do I add days?",
            "round to 2 decimals",
        ] {
            assert!(sentence(text).is_some(), "{text}");
            assert!(check_query(text, DEFAULT_STACK, &mut SourceMap::default()).is_ok());
        }
        for text in [
            "List Natt",
            "Option a b",
            "if x then y",
            "match xs with",
            "xs.map with f",
            "take two (List Nat",
            "xs ++ with ys",
        ] {
            assert_eq!(sentence(text), None, "{text}");
        }
        for text in ["if x then y", "take two (List Nat", "xs ++ with ys"] {
            assert!(
                check_query(text, DEFAULT_STACK, &mut SourceMap::default()).is_err(),
                "{text}"
            );
        }
    }

    /// What [`check_query`] says of `text`: the error's kind and its note.
    fn refused(text: &str) -> Option<(stitchwort_syntax::Kind, String)> {
        check_query(text, DEFAULT_STACK, &mut SourceMap::default())
            .err()
            .map(|d| (d.kind, d.notes.join("\n")))
    }

    #[test]
    fn a_dot_call_on_a_hole_with_no_type_is_refused_with_the_functions_it_might_mean() {
        let (kind, note) = refused("(?xs.filter ?p)").unwrap();
        assert_eq!(kind, stitchwort_syntax::Kind::CannotInfer);
        assert!(note.contains("`List.filter ?xs`"), "{note}");
        assert!(note.contains("`(?xs: List _).filter`"), "{note}");
        let (_, note) = refused("_.filter ?p = _").unwrap();
        assert!(note.contains("`List.filter _`"), "{note}");
        let (_, note) = refused("?x.noSuchMethod = 1").unwrap();
        assert!(note.contains("no method `noSuchMethod`"), "{note}");
        // Each place it is written is before a dot.
        assert!(refused("?xs.filter ?p = ?xs.tail").is_some());
    }

    #[test]
    fn a_query_that_may_mean_something_waits_for_the_library() {
        for query in [
            "List.filter ?xs ?p",
            "((?xs: List _).filter ?p)",
            // Its other place may give its type.
            "List.length ?xs = 1 → ?xs.filter ?p = _",
            // The project's `xs`, for all this knows.
            "xs.filter p = _",
            "List.noSuchName _",
            "\"filter\", List",
            "[for x in _ => f x]",
        ] {
            assert_eq!(refused(query), None, "{query}");
        }
        assert!(refused("List.filter (_ +").is_some());
        assert!(refused("List _, Nat → Nat").is_some());
    }

    #[test]
    fn library_examples_and_helpers_are_hidden() {
        assert!(hidden("Std.Nat.xorExample"));
        assert!(hidden("Std.Ord.%compare"));
        assert!(!hidden("Std.List.lengthAppend"));
        assert!(!hidden("Main.myExample"));
    }
}
