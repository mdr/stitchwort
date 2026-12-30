//! Splitting a variable that the code after it uses: "Split `x` into its
//! cases" on a variable of an arm whose right-hand side mentions it, and
//! "Split on `x`" on a parameter of a definition whose body isn't a `?`.
//!
//! Each new arm keeps the code there was, so the program means the same. An
//! arm's variable is gone once its pattern is split, so its uses become the
//! pattern written as an expression (`f o` is `f (Some value)`). Where that
//! doesn't check, as with `[].length`, whose element type is lost, the arm
//! stays and its right-hand side becomes a `match` on the variable, which
//! keeps the name. That is also what a parameter's split writes. An edit is
//! made only once the edited file is found to check as well as before.

use std::collections::BTreeSet;
use std::ops::Range;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use lsp_types::TextEdit;
use stitchwort_driver::at::FileCheck;
use stitchwort_driver::fixes::declaration_lines;
use stitchwort_driver::live::ScopeName;
use stitchwort_syntax::{Severity, SourceMap, Tok, Token, lex_recovering};

use super::arms::{self, Bound, Split, arm_extent, bound, indent_of, is_word, push_spread};
use super::source::Source;
use super::{Options, SearchTarget, position_at};

/// The most lines a split may add: the code is copied into each arm, and
/// more of it than fits a screen is no help.
const MOST_ADDED_LINES: usize = 40;

/// Why a variable isn't split.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Refused {
    /// The checker never gets to the code after the variable.
    Unreached,
    /// Its type has no constructors to split into, or has indices.
    NoCases,
    /// Earlier arms have all of its cases.
    NoCasesLeft,
    /// An error of this code that the file hadn't.
    NewError(&'static str),
    /// This many lines more.
    TooLong(usize),
    /// A text in the code goes over a line break, which indenting the code
    /// would change.
    TextOverLines,
    /// The code doesn't have the form that a split needs.
    Unclear,
    Stopped,
}

impl Refused {
    /// What the user who picked the split of `name` is told.
    pub fn message(self, name: &str) -> String {
        match self {
            Refused::Unreached => {
                format!("Can't split `{name}`: the check of the file doesn't get to it")
            }
            Refused::NoCases => format!(
                "Can't split `{name}`: its type isn't a data type with constructors, or it has indices"
            ),
            Refused::NoCasesLeft => {
                format!("Can't split `{name}`: the arms before it have all of its cases")
            }
            Refused::NewError(code) => {
                format!("Splitting `{name}` here gives a new error: {code}")
            }
            Refused::TooLong(added) => format!(
                "Splitting `{name}` here would add {added} lines, and a split adds at most {MOST_ADDED_LINES}"
            ),
            Refused::TextOverLines => format!(
                "Can't split `{name}`: the code after it has a text over several lines, which indenting would change"
            ),
            Refused::Unclear => format!("Can't split `{name}` in this code"),
            Refused::Stopped => format!("Splitting `{name}` was stopped"),
        }
    }
}

/// Whether a variable whose type is printed as `ty` is known to have no use
/// for a split: a function, a proposition, a type variable's value, an indexed
/// type, or a number or character that is one constructor around its code.
/// `names` are those the file can write, for the constructors of the type. A
/// type not known there may have cases.
pub(super) fn surely_unsplit(ty: &str, names: &[ScopeName]) -> bool {
    const ONE_NUMBER: [&str; 5] = ["Char", "Float", "SafeInt", "SafeNat", "Byte"];
    let ty = ty.trim();
    let words = top_words(ty);
    let Some(&head) = words.first() else {
        return false;
    };
    if words.len() == 1 && ty.starts_with('(') && ty.ends_with(')') {
        let inner = &ty[1..ty.len() - 1];
        let pair = top_words(inner).iter().any(|w| w.ends_with(','));
        return !pair && surely_unsplit(inner, names);
    }
    // An operator (`→`, `=`, `∧`) or an ability row.
    let starts = |w: &&str| w.starts_with(|c: char| is_word(c) || "([".contains(c));
    if !words.iter().all(starts) {
        return true;
    }
    let last = |name: &str| name.rsplit('.').next().unwrap_or(name).to_string();
    let short = last(head);
    let in_scope = || names.iter().filter(|n| n.import.is_none());
    // The library's, not a type of the program's own with that name.
    let one_number = ONE_NUMBER.contains(&head.strip_prefix("Std.").unwrap_or(head))
        && !in_scope().any(|n| n.name == head && (n.own || n.key != n.name));
    if short.starts_with(char::is_lowercase) || matches!(head, "Type" | "Prop") || one_number {
        return true;
    }
    let is_prop = |n: &ScopeName| {
        n.name == head
            && matches!(n.kind, "data" | "record")
            && (n.ty.as_deref()).is_some_and(|t| top_words(t).last() == Some(&"Prop"))
    };
    // A constructor of a type without indices makes `T a b`, of variables
    // that are its parameters, each once.
    let has_index = |n: &ScopeName| {
        let Some(made) = n.ty.as_deref().filter(|_| n.kind == "ctor") else {
            return false;
        };
        let made = top_words(made);
        let from = (made.iter()).rposition(|w| matches!(*w, "→" | "->" | "=>"));
        let result = &made[from.map_or(0, |i| i + 1)..];
        let Some((of, arguments)) = result.split_first() else {
            return false;
        };
        let written = || arguments.iter().filter(|a| !a.starts_with('['));
        let distinct: BTreeSet<&&str> = written().collect();
        last(of) == short
            && (distinct.len() != written().count()
                || written().any(|a| !a.starts_with(char::is_lowercase)))
    };
    in_scope().any(|n| is_prop(n) || has_index(n))
}

/// The words of `text` outside brackets, each with the brackets that belong
/// to it.
fn top_words(text: &str) -> Vec<&str> {
    let mut depth = 0i32;
    text.split(|c: char| {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
        depth == 0 && c == ' '
    })
    .filter(|w| !w.is_empty())
    .collect()
}

/// The code after the `:=` of a definition, for a split on the parameter
/// `name` of its header.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, PartialEq, Eq)]
pub(super) struct Body {
    pub name: String,
    /// The bytes from just after the `:=` to the end of the body.
    code: Range<usize>,
    /// Where its first token is, as a line and a column.
    start: (u32, u32),
}

/// A program with a variable split, to be checked before it is offered.
struct Attempt {
    text: String,
    /// The line of each new arm, in the patterns' order.
    arms: Vec<usize>,
}

fn tokens_of(text: &str) -> Vec<Token> {
    lex_recovering(SourceMap::new().add("input.sw", text), text).tokens
}

fn starts_of(text: &str) -> Vec<usize> {
    stitchwort_driver::fixes::line_starts(text)
}

fn is_name(token: &Token, name: &str) -> bool {
    matches!(&token.tok, Tok::Lower(n) if n == name)
}

/// Whether the word at `at` is a field or a member, after a `.` (not the
/// `..` of a spread).
fn is_label(text: &str, at: usize) -> bool {
    text[..at].ends_with('.') && !text[..at].ends_with("..")
}

/// The body of the definition whose header has a parameter named at `line`
/// and `character`, unless it is a `match` on that parameter already.
pub(super) fn parameter_body(text: &str, line: u32, character: u32) -> Option<Body> {
    let name = arms::binder_name(text, line, character)?;
    let lines: Vec<&str> = text.lines().collect();
    let starts = starts_of(text);
    let (from, to) = declaration_lines(&lines, line as usize);
    let range = *starts.get(from)?..starts.get(to).copied().unwrap_or(text.len());
    let cursor = super::offset_at(text, lsp_types::Position::new(line, character));
    let tokens: Vec<Token> = (tokens_of(text).into_iter())
        .filter(|t| range.contains(&(t.span.start as usize)) && t.span.start < t.span.end)
        .collect();
    let mut depth = 0i32;
    let mut assign = None;
    for (i, token) in tokens.iter().enumerate() {
        match token.tok {
            Tok::LParen | Tok::LBracket | Tok::LBrace => depth += 1,
            Tok::RParen | Tok::RBracket | Tok::RBrace => depth -= 1,
            // An equation's arms have no body to keep whole.
            Tok::Pipe if depth == 0 => return None,
            Tok::ColonEq if depth == 0 => {
                assign = Some(i);
                break;
            }
            _ => {}
        }
    }
    let assign = assign?;
    let after = tokens[assign].span.end as usize;
    let body = &tokens[assign + 1..];
    if cursor >= after || matches_on(body, &name) {
        return None;
    }
    let first = body.first()?.span.start as usize;
    Some(Body {
        name,
        code: after..body.last()?.span.end as usize,
        start: {
            let p = position_at(text, first);
            (p.line, p.character)
        },
    })
}

/// Whether `code` is a `match` with the variable `name` as a scrutinee: its
/// cases are there already.
fn matches_on(code: &[Token], name: &str) -> bool {
    if !matches!(code.first().map(|t| &t.tok), Some(Tok::KwMatch)) {
        return false;
    }
    let ends = |t: Option<&Token>| matches!(t.map(|t| &t.tok), Some(Tok::Comma | Tok::KwWith));
    let mut depth = 0i32;
    for (i, token) in code.iter().enumerate().skip(1) {
        match token.tok {
            Tok::LParen | Tok::LBracket | Tok::LBrace => depth += 1,
            Tok::RParen | Tok::RBracket | Tok::RBrace => depth -= 1,
            Tok::KwWith if depth == 0 => return false,
            _ => {}
        }
        let starts = matches!(code[i - 1].tok, Tok::KwMatch | Tok::Comma | Tok::Colon);
        if depth == 0 && starts && is_name(token, name) && ends(code.get(i + 1)) {
            return true;
        }
    }
    false
}

/// The bytes of the right-hand side of `split`'s arm, from just after its
/// `=>`; `None` if it is a `match` on the variable already.
fn arm_code(text: &str, split: &Split, tokens: &[Token]) -> Option<Range<usize>> {
    let lines: Vec<&str> = text.lines().collect();
    let starts = starts_of(text);
    let first = split.line as usize;
    let (last, _) = arm_extent(&lines, first);
    let code = starts[first] + lines[first].find("=>")? + 2..starts[last] + lines[last].len();
    let after: Vec<Token> = (tokens.iter())
        .filter(|t| code.contains(&(t.span.start as usize)))
        .cloned()
        .collect();
    (!matches_on(&after, &split.name)).then_some(code)
}

/// Whether the arm of `split` has something for the split to do.
pub(super) fn is_open(text: &str, split: &Split) -> bool {
    !split.used || arm_code(text, split, &tokens_of(text)).is_some()
}

/// The edits that split the variable of an arm that its guard or its
/// right-hand side uses.
pub(super) fn split_arm(
    server: &Options,
    source: &dyn Source,
    target: &SearchTarget,
    split: &Split,
    cancel: &Arc<AtomicBool>,
) -> Result<Vec<TextEdit>, Refused> {
    let text = target.text.as_str();
    let first = split.line as usize;
    let tokens = tokens_of(text);
    let code = arm_code(text, split, &tokens).ok_or(Refused::Unclear)?;
    let before = super::check_file(server, source, target, None, Some(split.body), cancel)
        .ok_or(Refused::Unreached)?;
    let patterns = patterns_of(&before, &split.name)?;
    let trial = Trial {
        server,
        source,
        target,
        before: &before,
        line: first,
        cancel,
    };
    let copies = |patterns: &[String]| {
        copied_arms(text, split, patterns, &before, &tokens).ok_or(Refused::Unclear)
    };
    let nested = |patterns: &[String]| with_match(text, &code, &split.name, patterns, &tokens);
    trial.run(&patterns, &copies).or_else(|why| {
        trial.run(&patterns, &nested).map_err(|then| match then {
            Refused::TextOverLines if why != Refused::Unclear => why,
            then => then,
        })
    })
}

/// The edits that make the body of a definition a `match` on its parameter.
pub(super) fn split_body(
    server: &Options,
    source: &dyn Source,
    target: &SearchTarget,
    body: &Body,
    cancel: &Arc<AtomicBool>,
) -> Result<Vec<TextEdit>, Refused> {
    let text = target.text.as_str();
    let before = super::check_file(server, source, target, None, Some(body.start), cancel)
        .ok_or(Refused::Unreached)?;
    let patterns = patterns_of(&before, &body.name)?;
    let tokens = tokens_of(text);
    let trial = Trial {
        server,
        source,
        target,
        before: &before,
        line: position_at(text, body.code.start).line as usize,
        cancel,
    };
    trial.run(&patterns, &|patterns| {
        with_match(text, &body.code, &body.name, patterns, &tokens)
    })
}

fn patterns_of(check: &FileCheck, name: &str) -> Result<Vec<String>, Refused> {
    let context = check.context.as_ref().ok_or(Refused::Unreached)?;
    let local = (context.locals.iter().rev()).find(|l| l.name == name);
    (local.ok_or(Refused::Unreached)?.splits.clone()).ok_or(Refused::NoCases)
}

struct Trial<'a> {
    server: &'a Options,
    source: &'a dyn Source,
    target: &'a SearchTarget,
    /// The file as it is.
    before: &'a FileCheck,
    /// A line of the declaration edited.
    line: usize,
    cancel: &'a Arc<AtomicBool>,
}

impl Trial<'_> {
    /// The edits for what `make` writes of `patterns`, less the arms the
    /// checker says are never reached (an earlier arm has their case), if
    /// the file with them checks no worse than it did.
    fn run(
        &self,
        patterns: &[String],
        make: &dyn Fn(&[String]) -> Result<Attempt, Refused>,
    ) -> Result<Vec<TextEdit>, Refused> {
        let text = self.target.text.as_str();
        let mut patterns = patterns.to_vec();
        loop {
            let attempt = make(&patterns)?;
            let lines = |t: &str| t.lines().count();
            let added = lines(&attempt.text).saturating_sub(lines(text));
            if added > MOST_ADDED_LINES {
                return Err(Refused::TooLong(added));
            }
            if self.cancel.load(Ordering::Relaxed) {
                return Err(Refused::Stopped);
            }
            let after = super::check_file(
                self.server,
                self.source,
                self.target,
                Some(&attempt.text),
                None,
                self.cancel,
            )
            .ok_or(Refused::Unreached)?;
            if self.cancel.load(Ordering::Relaxed) {
                return Err(Refused::Stopped);
            }
            if let Some(code) = self.new_error(&after, added) {
                return Err(Refused::NewError(code));
            }
            let idle = |line: usize| {
                (after.found.iter())
                    .filter(|f| matches!(f.code, "W-UNREACHABLE" | "W-REDUNDANT"))
                    .any(|f| f.line.map(|l| l as usize) == Some(line))
            };
            let kept: Vec<String> = (patterns.iter().zip(&attempt.arms))
                .filter(|(_, line)| !idle(**line))
                .map(|(pattern, _)| pattern.clone())
                .collect();
            if kept.len() == patterns.len() {
                return arms::edits_between(text, &attempt.text, self.line).ok_or(Refused::Unclear);
            }
            if kept.is_empty() {
                return Err(Refused::NoCasesLeft);
            }
            patterns = kept;
        }
    }

    /// The code of an error that `after`, with `added` lines more in the
    /// declaration, has and the file hadn't: one of a kind new to the
    /// declaration, or one more elsewhere. One the declaration had may be
    /// there more often: the code it is in was copied.
    fn new_error(&self, after: &FileCheck, added: usize) -> Option<&'static str> {
        let lines: Vec<&str> = self.target.text.lines().collect();
        let (from, to) = declaration_lines(&lines, self.line);
        let codes = |check: &FileCheck, to: usize, inside: bool| -> Vec<&'static str> {
            (check.found.iter())
                .filter(|f| f.severity == Severity::Error)
                .filter(|f| f.line.is_some_and(|l| (from..to).contains(&(l as usize))) == inside)
                .map(|f| f.code)
                .collect()
        };
        let had: BTreeSet<&str> = codes(self.before, to, true).into_iter().collect();
        let elsewhere = codes(self.before, to, false);
        let elsewhere_now = codes(after, to + added, false);
        let count = |all: &[&str], code: &str| all.iter().filter(|c| **c == code).count();
        (codes(after, to + added, true).into_iter())
            .find(|c| !had.contains(c))
            .or_else(|| {
                (elsewhere_now.iter().copied())
                    .find(|c| count(&elsewhere_now, c) > count(&elsewhere, c))
            })
    }
}

/// The names written in the declaration of `line`, but for `except` and what
/// follows a `.`: a field's name is free for a variable.
fn taken_names(text: &str, tokens: &[Token], line: usize, except: &str) -> Vec<String> {
    let lines: Vec<&str> = text.lines().collect();
    let starts = starts_of(text);
    let (from, to) = declaration_lines(&lines, line);
    let range = starts[from]..starts.get(to).copied().unwrap_or(text.len());
    (tokens.iter())
        .filter(|t| range.contains(&(t.span.start as usize)))
        .filter(|t| !is_label(text, t.span.start as usize))
        .filter_map(|t| match &t.tok {
            Tok::Lower(name) if name != except => Some(name.clone()),
            _ => None,
        })
        .collect()
}

/// `text` with the arm of `split` once for each of `patterns`, the variable
/// written as the pattern where it is bound and where it is used. `None` if
/// some use isn't one the checker told of.
fn copied_arms(
    text: &str,
    split: &Split,
    patterns: &[String],
    before: &FileCheck,
    tokens: &[Token],
) -> Option<Attempt> {
    let lines: Vec<&str> = text.lines().collect();
    let starts = starts_of(text);
    let first = split.line as usize;
    let (last, _) = arm_extent(&lines, first);
    let line = lines[first];
    let byte = |column: u32| {
        let at = line.char_indices().nth(column as usize);
        starts[first] + at.map_or(line.len(), |(i, _)| i)
    };
    let binder = byte(split.columns.0)..byte(split.columns.1);
    let arm = starts[first]..starts[last] + lines[last].len();
    let mut uses: Vec<(usize, bool)> = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let at = token.span.start as usize;
        if !arm.contains(&at)
            || at == binder.start
            || !is_name(token, &split.name)
            || is_label(text, at)
        {
            continue;
        }
        match before.locals.iter().find(|l| l.at.start == at) {
            Some(local) if local.binder == binder => uses.push((i, local.pun)),
            Some(_) => {}
            // The name of an argument, or of a variable that hides this one.
            None if matches!(
                tokens.get(i + 1).map(|t| &t.tok),
                Some(Tok::ColonEq | Tok::FatArrow)
            ) => {}
            None => return None,
        }
    }
    let taken = taken_names(text, tokens, first, &split.name);
    let mut out = text[..arm.start].to_string();
    let mut new_arms = Vec::new();
    for (n, pattern) in patterns.iter().enumerate() {
        let written = bound(pattern, &mut taken.clone());
        if n > 0 {
            out.push('\n');
        }
        new_arms.push(first + n * (last - first + 1));
        out.push_str(&text[arm.start..binder.start]);
        let pattern = written.pattern_after(&line[..binder.start - starts[first]]);
        push_spread(&mut out, &pattern, &text[binder.end..]);
        let mut copied = binder.end;
        for &(i, pun) in &uses {
            let (range, expression) = use_as(text, tokens, i, pun, &split.name, &written);
            out.push_str(&text[copied..range.start]);
            push_spread(&mut out, &expression, &text[range.end..]);
            copied = range.end;
        }
        out.push_str(&text[copied..arm.end]);
    }
    out.push_str(&text[arm.end..]);
    Some(Attempt {
        text: out,
        arms: new_arms,
    })
}

/// What the use of the variable `name` at token `i` becomes, and the bytes it
/// replaces: the pattern as an expression, bracketed where it has to be, or
/// for a field of a record or a pair, the variable of that field.
fn use_as(
    text: &str,
    tokens: &[Token],
    i: usize,
    pun: bool,
    name: &str,
    written: &Bound,
) -> (Range<usize>, String) {
    let at = tokens[i].span.start as usize..tokens[i].span.end as usize;
    if pun {
        return (at, format!("{name} = {}", written.text));
    }
    let rest = &text[at.end..];
    if let Some(label) = rest.strip_prefix('.') {
        let end = label.find(|c: char| !is_word(c)).unwrap_or(label.len());
        if let Some((_, variable)) = written.parts.iter().find(|(l, _)| *l == label[..end]) {
            return (at.start..at.end + 1 + end, variable.clone());
        }
    }
    let member = rest.starts_with('.') && !rest.starts_with("..");
    let whole = written.text.starts_with(['[', '(', '{'])
        || !member && (!written.text.contains(' ') || stands_alone(text, tokens, i));
    let expression = if whole {
        written.text.clone()
    } else {
        format!("({})", written.text)
    };
    (at, expression)
}

/// Whether an application can take the place of token `i` without brackets:
/// between operators, or as a whole element, argument in brackets, or branch.
fn stands_alone(text: &str, tokens: &[Token], i: usize) -> bool {
    let operator = |tok: &Tok| {
        matches!(
            tok,
            Tok::Equals
                | Tok::EqEq
                | Tok::NotEq
                | Tok::Lt
                | Tok::Le
                | Tok::Gt
                | Tok::Ge
                | Tok::Plus
                | Tok::PlusPlus
                | Tok::Minus
                | Tok::Star
                | Tok::Slash
                | Tok::Percent
                | Tok::AndAnd
                | Tok::OrOr
                | Tok::PipeGt
        )
    };
    let start = tokens[i].span.start as usize;
    let opened = i.checked_sub(1).is_some_and(|p| {
        let before = &tokens[p];
        matches!(
            before.tok,
            Tok::FatArrow
                | Tok::ColonEq
                | Tok::LParen
                | Tok::LBracket
                | Tok::Comma
                | Tok::KwIf
                | Tok::KwThen
                | Tok::KwElse
                | Tok::KwMatch
                | Tok::InterpOpen
        ) || operator(&before.tok) && (before.span.end as usize) < start
    });
    let closed = tokens.get(i + 1).is_none_or(|after| {
        let between = &text[tokens[i].span.end as usize..after.span.start as usize];
        let line_start = text[..start].rfind('\n').map_or(0, |n| n + 1);
        let ended = between
            .rfind('\n')
            .is_some_and(|n| between.len() - n - 1 <= indent_of(&text[line_start..]));
        ended
            || operator(&after.tok)
            || matches!(
                after.tok,
                Tok::RParen
                    | Tok::RBracket
                    | Tok::RBrace
                    | Tok::Comma
                    | Tok::KwThen
                    | Tok::KwElse
                    | Tok::KwWith
                    | Tok::InterpClose
            )
    });
    opened && closed
}

/// `text` with the code at `code` (from just after a `:=` or a `=>`) made a
/// `match` on `name`, with the code in an arm for each of `patterns`.
fn with_match(
    text: &str,
    code: &Range<usize>,
    name: &str,
    patterns: &[String],
    tokens: &[Token],
) -> Result<Attempt, Refused> {
    let breaks = |t: &Token| {
        code.contains(&(t.span.start as usize))
            && matches!(
                t.tok,
                Tok::Str(_) | Tok::StrStart(_) | Tok::StrMid(_) | Tok::StrEnd(_)
            )
            && text[t.span.range()].contains('\n')
    };
    if tokens.iter().any(breaks) {
        return Err(Refused::TextOverLines);
    }
    let line_start = text[..code.start].rfind('\n').map_or(0, |n| n + 1);
    let base = indent_of(&text[line_start..code.start]);
    let line = text[..code.start].matches('\n').count();
    let (first, others) = text[code.clone()]
        .split_once('\n')
        .map_or((&text[code.clone()], None), |(f, o)| (f, Some(o)));
    let note = first.trim();
    let mut head = format!(" match {name} with");
    let mut body: Vec<(usize, &str)> = Vec::new();
    let mut from = 0;
    if note.is_empty() || note.starts_with("--") {
        if !note.is_empty() {
            head.push(' ');
            head.push_str(note);
        }
        from = (others.unwrap_or_default().lines())
            .filter(|l| !l.trim().is_empty())
            .map(indent_of)
            .min()
            .ok_or(Refused::Unclear)?;
    } else {
        body.push((0, note));
    }
    let same_line = !body.is_empty();
    for l in others.unwrap_or_default().lines() {
        // A line after one that started beside the arrow is indented from
        // the declaration, so it stays further in than that first line.
        body.push((indent_of(l).saturating_sub(from), l.trim()));
    }
    let taken = taken_names(text, tokens, line, "");
    let mut out = format!("{}{head}", &text[..code.start]);
    let mut count = line;
    let mut arms = Vec::new();
    for pattern in patterns {
        let written = bound(pattern, &mut taken.clone());
        out.push_str(&format!("\n{}| {} =>", " ".repeat(base + 2), written.text));
        count += 1;
        arms.push(count);
        if let ([(_, only)], true) = (&body[..], body.len() == 1) {
            out.push(' ');
            out.push_str(only);
            continue;
        }
        for (i, (indent, l)) in body.iter().enumerate() {
            out.push('\n');
            count += 1;
            if !l.is_empty() {
                let indent = if same_line && i > 0 {
                    indent + 4
                } else {
                    base + 4 + indent
                };
                out.push_str(&" ".repeat(indent));
                out.push_str(l);
            }
        }
    }
    out.push_str(&text[code.end..]);
    Ok(Attempt { text: out, arms })
}
