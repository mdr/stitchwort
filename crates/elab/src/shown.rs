//! Showing values in messages, cut to a readable size: a failing test's
//! sides (D601) and a counterexample's (`counterexample/`).

use crate::check::quote_internal;
use stitchwort_core::collections::HashMap;
use stitchwort_core::pretty::NameScope;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{apply, eval, force};
use stitchwort_core::{DataId, Ev, Term, Value};
use stitchwort_syntax::{FileId, Tok, lex};

/// The parts of a value that a failed comparison shows as a text in place
/// of their structure, by where they are in the value's term: a value of a
/// type with a `Show` written by hand as that shows it, and a value of an
/// abstract type without one as `…` ([`crate::Elaborator::shown_parts`]).
/// The term they are parts of must outlive it.
#[derive(Default)]
pub struct ShownParts(HashMap<*const Term, String>);

impl ShownParts {
    /// The text for `term`, if it is one of the parts.
    pub fn get(&self, term: &Term) -> Option<String> {
        self.0.get(&(term.strip_loc() as *const Term)).cloned()
    }

    /// With `other`'s parts too.
    pub fn and(mut self, other: ShownParts) -> ShownParts {
        self.0.extend(other.0);
        self
    }
}

/// How a failed comparison shows the values of a data type.
enum Showing {
    /// As the printer writes its structure, or by the printer's own rule.
    Structure,
    /// By the type's own `Show`: its `toSource`.
    Show(Value),
    /// As `…`: an abstract type with no `Show` that can be called here.
    Hidden,
}

/// Types the printer has its own rule for, which a `Show` doesn't replace:
/// numbers, texts and characters are written as literals, and `Bytes` as the
/// text they hold.
const PRINTED: [&str; 12] = [
    "Std.Nat",
    "Std.Int",
    "Std.Bool",
    "Std.Char",
    "Std.Text",
    "Std.Ordering",
    "Std.Byte",
    "Std.Bytes",
    "Std.Rat",
    "Std.SafeNat",
    "Std.SafeInt",
    "Std.Float",
];

impl crate::Elaborator {
    /// How values of `d` are shown: by the instance `T.instShow` when the
    /// module wrote one that takes no arguments (a derived one is
    /// `T.%instShow`, and shows the structure anyway; one with arguments,
    /// such as `Map`'s, can't be called without the value's type).
    fn showing(&self, g: &Ev, d: DataId) -> Showing {
        let path = g.data(d).path();
        if PRINTED.contains(&&**path) {
            return Showing::Structure;
        }
        let hidden = || {
            if self.is_abstract(d) {
                Showing::Hidden
            } else {
                Showing::Structure
            }
        };
        let Some(instance) = g.env.def_named(&format!("{path}.instShow")) else {
            return hidden();
        };
        if matches!(instance.ty().strip_loc(), Term::Pi(..)) {
            return hidden();
        }
        let to_source = instance.computing_body().and_then(|body| {
            // `Show` is `{ toText, toSource }`.
            match force(g, eval(g, &[], body).ok()?).ok()? {
                Value::Ctor(_, 0, fields) if fields.len() == 2 => Some(fields[1].clone()),
                _ => None,
            }
        });
        to_source.map_or_else(hidden, Showing::Show)
    }

    /// The parts of the value `term` (read back from a run) that are shown
    /// by their own `Show` or hidden. Called inside an operation, since it
    /// runs each `Show`.
    pub fn shown_parts(&self, g: &Ev, term: &Term) -> ShownParts {
        let mut parts = ShownParts::default();
        let mut showing: HashMap<DataId, Showing> = HashMap::default();
        let mut todo = vec![term];
        while let Some(term) = todo.pop() {
            let term = term.strip_loc();
            let Term::Ctor(d, _, args) = term else {
                continue;
            };
            let how = showing.entry(*d).or_insert_with(|| self.showing(g, *d));
            let text = match how {
                Showing::Structure => None,
                Showing::Hidden => Some("…".to_string()),
                Showing::Show(to_source) => {
                    let shown = eval(g, &[], term)
                        .and_then(|value| apply(g, to_source.clone(), value))
                        .and_then(|text| quote_internal(g, 0, &text))
                        .ok()
                        .and_then(|text| text_chars(g, &text));
                    match shown {
                        Some(chars) => Some(chars.into_iter().collect()),
                        None if self.is_abstract(*d) => Some("…".to_string()),
                        None => None,
                    }
                }
            };
            match text {
                Some(text) => {
                    parts.0.insert(term as *const Term, text);
                }
                None => todo.extend(args.iter().map(|arg| &**arg)),
            }
        }
        parts
    }
}

/// The most characters of a value shown.
pub const SHOWN: usize = 200;

/// The most characters of an input of a counterexample shown: it is what the
/// reader has to understand, and nothing else says what it is.
pub const SHOWN_INPUT: usize = 500;

/// The most characters of a failing test's side shown (a whole screenful of a
/// text, or a few hundred numbers), where `SHOWN` is for the short mentions in
/// other messages.
pub const SHOWN_SIDE: usize = 8000;

/// The most nodes quoted to show one side of a failing test: a text of a
/// screenful is a few thousand characters, each several nodes.
pub const SHOWN_SIDE_NODES: u64 = 40_000;

/// The most differing lines of two texts listed.
pub const SHOWN_LINES: usize = 6;

/// The most characters of one line shown in that list.
pub const SHOWN_LINE: usize = 120;

/// The most characters of an item shown where two lists first differ.
pub const SHOWN_ITEM: usize = 40;

/// How many characters of a text are shown on each side of where two texts
/// first differ.
pub const EXCERPT_CHARS: usize = 20;

/// How many bytes are shown on each side of where two `Bytes` that aren't
/// text first differ.
pub const EXCERPT_BYTES: usize = 8;

/// How many elements of a list are shown on each side of where two lists
/// first differ.
pub const EXCERPT_ELEMENTS: usize = 3;

/// The most nodes of a value's term that are quoted to show it.
pub const SHOWN_NODES: u64 = 8000;

/// `text`, cut off with `…` if it is longer than [`SHOWN`] characters (at
/// the last `, ` before, so a list of numbers isn't cut in one).
pub fn cut(text: &str) -> String {
    cut_to(text, SHOWN)
}

/// [`cut`] at `limit` characters.
pub fn cut_to(text: &str, limit: usize) -> String {
    if text.chars().count() <= limit || stitchwort_core::pretty::full_terms() {
        return text.to_string();
    }
    let mut cut: String = text.chars().take(limit).collect();
    // Back to the end of a whole element, if there is one.
    if let Some(at) = cut.rfind(", ") {
        cut.truncate(at + 1);
        cut.push(' ');
    }
    cut.push('…');
    cut
}

/// The most digits of a number that an error shows in full.
const LONGEST_NUMBER: usize = 60;

/// How many digits at each end of a longer one are shown.
const NUMBER_ENDS: usize = 20;

/// How many digits on each side of where two numbers first differ are shown,
/// where their ends and lengths are the same.
const NUMBER_APART: usize = 5;

/// The numbers in the `texts` of one message with more than [`LONGEST_NUMBER`]
/// digits, shortened to their ends and how many digits they have:
/// `36385714125121577340…59025932596281344 (632 digits)`. Two that are different
/// are never shown alike: those that would be are shown with the digits around
/// where they first differ too.
pub fn numbers_apart(texts: &mut [&mut String]) {
    if stitchwort_core::pretty::full_terms() {
        return;
    }
    let mut numbers: Vec<String> = Vec::new();
    for text in texts.iter() {
        for at in long_numbers(text) {
            if !numbers.iter().any(|n| *n == text[at.clone()]) {
                numbers.push(text[at].to_string());
            }
        }
    }
    if numbers.is_empty() {
        return;
    }
    let shown = numbers_shown(&numbers);
    for text in texts.iter_mut() {
        for at in long_numbers(text).into_iter().rev() {
            let number = numbers.iter().position(|n| *n == text[at.clone()]);
            text.replace_range(at, &shown[number.expect("one of them")]);
        }
    }
}

/// [`numbers_apart`] of all that an error says. A goal's own text stays as it
/// is: the editor and the index give it too.
pub(crate) fn error_numbers_apart(d: &mut stitchwort_syntax::Diagnostic) {
    let goal = d.goal_data().map(|goal| goal.shown().to_string());
    let d = &mut **d;
    let mut texts = vec![&mut d.message];
    texts.extend(d.labels.iter_mut().map(|label| &mut label.message));
    texts.extend(&mut d.notes);
    if let Some(goal) = goal {
        texts.retain(|text| !text.contains(&goal));
    }
    numbers_apart(&mut texts);
}

/// How the different `numbers`, written in digits, are shown shortened.
fn numbers_shown(numbers: &[String]) -> Vec<String> {
    let ends: Vec<String> = numbers.iter().map(|n| number_shown(n, None)).collect();
    let apart: Vec<String> = (numbers.iter().enumerate())
        .map(|(i, number)| {
            let alike = (0..numbers.len()).find(|&j| j != i && ends[j] == ends[i]);
            match alike {
                None => ends[i].clone(),
                Some(j) => {
                    let differs = number.bytes().zip(numbers[j].bytes());
                    number_shown(number, differs.into_iter().position(|(a, b)| a != b))
                }
            }
        })
        .collect();
    (apart.iter().enumerate())
        .map(|(i, shown)| {
            let alone = !(0..apart.len()).any(|j| j != i && apart[j] == *shown);
            if alone { shown } else { &numbers[i] }.clone()
        })
        .collect()
}

/// The ends of `number`, the digits around `at` if that is given, and how many
/// it has.
fn number_shown(number: &str, at: Option<usize>) -> String {
    let length = number.len();
    let ends = NUMBER_ENDS.min(length);
    let around = at.map(|at| at.saturating_sub(NUMBER_APART)..(at + NUMBER_APART + 1).min(length));
    let mut out = String::new();
    let mut shown = 0;
    let parts = [Some(0..ends), around, Some(length - ends..length)];
    for part in parts.into_iter().flatten() {
        if part.start > shown {
            out.push('…');
        }
        if part.end > shown {
            out.push_str(&number[part.start.max(shown)..part.end]);
            shown = part.end;
        }
    }
    format!("{out} ({length} digits)")
}

/// Where the numbers of more than [`LONGEST_NUMBER`] digits are in `text`: not
/// in a quoted text, nor one that is part of a name or a decimal, nor one that
/// is cut off, which may have more digits than it says.
fn long_numbers(text: &str) -> Vec<std::ops::Range<usize>> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let (mut at, mut quoted) = (0, false);
    while at < bytes.len() {
        if !bytes[at].is_ascii_digit() {
            match bytes[at] {
                b'\\' if quoted => at += 1,
                b'"' => quoted = !quoted,
                _ => {}
            }
            at += 1;
            continue;
        }
        let start = at;
        while at < bytes.len() && bytes[at].is_ascii_digit() {
            at += 1;
        }
        let part_of = |c: Option<&u8>| {
            c.is_some_and(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'\''))
        };
        let before = start.checked_sub(1).and_then(|i| bytes.get(i));
        let decimal = before == Some(&b'.')
            || bytes.get(at) == Some(&b'.') && bytes.get(at + 1).is_some_and(u8::is_ascii_digit);
        if at - start > LONGEST_NUMBER
            && !quoted
            && !decimal
            && !part_of(before)
            && !part_of(bytes.get(at))
            && !text[at..].starts_with('…')
        {
            found.push(start..at);
        }
    }
    found
}

/// Whether `text`, a value or a term as printed, can be written in a program and
/// means that value there. Not where the printer left something out (`…`), or
/// wrote what is no syntax of a program: an unknown (`?`), a name that is hidden
/// (`n✝`), the compiler's (`%x`) or none at all (`(body of f)`), more than a
/// line. Asked of the text, not of the term, as a term has parts that the
/// printer doesn't show and that are inferred when it is read again; and of
/// what is outside the literals, which are the program's own: `"why?"`.
pub(crate) fn is_writable(text: &str) -> bool {
    let Ok(tokens) = lex(FileId::SCRATCH, text) else {
        return false;
    };
    let mut code = String::new();
    let mut from = 0;
    for token in &tokens {
        if matches!(token.tok, Tok::Str(_) | Tok::Char(_)) {
            let literal = token.span.range();
            code.push_str(&text[from..literal.start]);
            from = literal.end;
        }
    }
    code.push_str(&text[from..]);
    // `%` before a name: one the compiler made (`n % 2` is fine).
    let made = |after: &str| after.starts_with(|c: char| c.is_alphanumeric() || c == '_');
    !code.contains(['?', '…', '✝', '\n'])
        && !["(body of ", "(step of ", "(the type here"]
            .iter()
            .any(|s| code.contains(s))
        && !code.split('%').skip(1).any(made)
}

/// Whether `text` is one whole number, or `cut` one, of which only the first
/// digits are there.
pub(crate) fn is_number(text: &str, cut: bool) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    let digits = match cut {
        true => digits.strip_suffix('…').unwrap_or(""),
        false => digits,
    };
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// The most texts of a list that a note shows one to a line
/// ([`texts_lines`]); the rest are counted.
pub const TEXTS_SHOWN: usize = 12;

/// The most characters of one such text that are shown: room for a message
/// that quotes the SQL statement it is about.
const TEXT_SHOWN: usize = 1000;

/// No further text is shown once those shown have this many characters.
const TEXTS_CHARS: usize = 4000;

/// A list of `count` texts, of which `shown` are the first as they print,
/// for a note: a count, then the texts one to a line, each up to
/// [`TEXT_SHOWN`] characters, until they come to [`TEXTS_CHARS`] in all,
/// and how many more there are. A check that lists what is wrong in words
/// (`table.faults schema = []`) fails with its list as the only account of
/// why, so the list is shown whole where it is of modest size. `None` for
/// an empty list, and for one that fits in `line` characters as a list is
/// written.
pub fn texts_lines(count: usize, shown: &[String], line: usize) -> Option<String> {
    let full = stitchwort_core::pretty::full_terms();
    // `["a", "b"]`: two characters more for each text, brackets or `, `.
    let on_one_line: usize = shown.iter().map(|t| t.chars().count() + 2).sum();
    if count == 0 || (count == shown.len() && on_one_line <= line) {
        return None;
    }
    let mut out = format!(
        "a list of {count} text{}:",
        if count == 1 { "" } else { "s" }
    );
    let (mut lines, mut used) = (0, 0);
    for text in shown {
        if used >= TEXTS_CHARS && !full {
            break;
        }
        let text = cut_to(text, TEXT_SHOWN);
        used += text.chars().count();
        lines += 1;
        out.push_str("\n  ");
        out.push_str(&text);
    }
    if count > lines {
        out.push_str(&format!("\n  … and {} more", count - lines));
    }
    Some(out)
}

/// [`texts_lines`] for a value read back: `term`, if it is a list whose
/// first [`TEXTS_SHOWN`] elements are texts written out.
pub fn texts_listed(g: &Ev, term: &Term, line: usize) -> Option<String> {
    let is_list = |d: DataId| g.env.registry().is_data(Builtin::List, d);
    let full = stitchwort_core::pretty::full_terms();
    let (mut shown, mut count) = (Vec::new(), 0usize);
    let mut rest = term.strip_loc();
    loop {
        match rest {
            Term::Ctor(d, 0, _) if is_list(*d) => break,
            Term::Ctor(d, 1, args) if is_list(*d) && args.len() == 2 => {
                if full || count < TEXTS_SHOWN {
                    if !is_text(g, &args[0]) {
                        return None;
                    }
                    shown.push(stitchwort_core::pretty::term(g, &[], &args[0]));
                }
                count += 1;
                rest = args[1].strip_loc();
            }
            _ => return None,
        }
    }
    texts_lines(count, &shown, line)
}

/// Whether `term` is a text written out: every character known.
pub fn is_text(g: &Ev, term: &Term) -> bool {
    text_chars(g, term).is_some()
}

/// The characters of a text.
fn text_chars(g: &Ev, term: &Term) -> Option<Vec<char>> {
    let is = |b: Builtin, d| g.env.registry().is_data(b, d);
    let Term::Ctor(d, 0, args) = term.strip_loc() else {
        return None;
    };
    if !(is(Builtin::Text, *d) && args.len() == 1) {
        return None;
    }
    let mut out = Vec::new();
    let mut rest = args[0].strip_loc();
    loop {
        match rest {
            Term::Chars(chars) => {
                out.extend(chars.as_slice().iter().copied());
                return Some(out);
            }
            Term::Ctor(d, 0, _) if is(Builtin::List, *d) => return Some(out),
            Term::Ctor(d, 1, args) if is(Builtin::List, *d) => {
                match args[0].strip_loc() {
                    Term::Ctor(c, 0, fields) if is(Builtin::Char, *c) && fields.len() == 2 => {
                        match fields[0].strip_loc() {
                            Term::Nat(k) => {
                                out.push(char::from_u32(u32::try_from(k.as_ref().clone()).ok()?)?)
                            }
                            _ => return None,
                        }
                    }
                    _ => return None,
                }
                rest = args[1].strip_loc();
            }
            _ => return None,
        }
    }
}

/// A text of more than one line, shown as its lines: a count, then each line
/// after a `| ` margin, with control characters escaped. Lines stop once
/// they pass `limit` characters in all, with a count of the rest. `None` for
/// a value that isn't a text of more than one line.
pub fn text_lines(g: &Ev, term: &Term, limit: usize) -> Option<String> {
    let text: String = text_chars(g, term)?.into_iter().collect();
    if !text.contains('\n') {
        return None;
    }
    let lines: Vec<&str> = text.split('\n').collect();
    let mut out = format!("text of {} lines", lines.len());
    let mut used = 0;
    for (shown, line) in lines.iter().enumerate() {
        if used > limit {
            out.push_str(&format!("\n… and {} more lines", lines.len() - shown));
            break;
        }
        let line = escape_controls(line);
        used += line.chars().count() + 1;
        out.push_str("\n| ");
        out.push_str(&line);
    }
    Some(out)
}

/// `line` with its control characters (tab, escape, …) written as escapes.
fn escape_controls(line: &str) -> String {
    line.chars()
        .map(|c| {
            if c.is_control() {
                c.escape_default().to_string()
            } else {
                c.to_string()
            }
        })
        .collect()
}

/// A line diff of two texts of more than one line: which lines differ, up to
/// [`SHOWN_LINES`] of them, each cut to [`SHOWN_LINE`] characters.
fn line_diff(g: &Ev, left: &Term, right: &Term) -> Option<String> {
    let a: String = text_chars(g, left)?.into_iter().collect();
    let b: String = text_chars(g, right)?.into_iter().collect();
    if !a.contains('\n') && !b.contains('\n') {
        return None;
    }
    let a: Vec<&str> = a.split('\n').collect();
    let b: Vec<&str> = b.split('\n').collect();
    let lines = a.len().max(b.len());
    let differing: Vec<usize> = (0..lines).filter(|&i| a.get(i) != b.get(i)).collect();
    let line = |lines: &[&str], i: usize| -> String {
        match lines.get(i) {
            Some(l) => format!("{:?}", cut_to(l, SHOWN_LINE)),
            None => "(no line)".to_string(),
        }
    };
    let mut out = format!(
        "{} of {lines} lines differ (left has {}, right has {}):",
        differing.len(),
        a.len(),
        b.len()
    );
    for &i in differing.iter().take(SHOWN_LINES) {
        out.push_str(&format!(
            "\n  line {}\n    left:  {}\n    right: {}",
            i + 1,
            line(&a, i),
            line(&b, i)
        ));
    }
    if differing.len() > SHOWN_LINES {
        out.push_str(&format!("\n  … and {} more", differing.len() - SHOWN_LINES));
    }
    Some(out)
}

/// Where two values first differ, in words: the path to the first
/// difference (`[0].d[2]`: element 0, its field `d`, element 2 of that) and
/// the two parts found there, each cut to [`SHOWN_ITEM`] characters. Lists
/// and texts are walked by index, records by field name, tuples by position
/// and other constructors by name and then field; a constructor mismatch
/// names the two constructors. A `Map`, `Set`, number or other built-in value is
/// compared whole; two maps or sets that differ only past the entries shown
/// say which entry it is. `None` when the values are equal, or are a single
/// number, character or the like (the whole values already say it). Two
/// texts of several lines are followed by which lines differ.
pub fn first_difference(g: &Ev, left: &Term, right: &Term) -> Option<String> {
    first_difference_in(g, None, left, right)
}

/// [`first_difference`] for a failed comparison's sides, whose `parts` are
/// shown as texts: such a part is compared as its text, and never opened.
/// Two that are shown alike and differ are said to differ in a part that
/// isn't shown, with the field it is in.
pub fn first_difference_shown(
    g: &Ev,
    parts: &ShownParts,
    left: &Term,
    right: &Term,
) -> Option<String> {
    let scope = Scope {
        names: None,
        parts: Some(parts),
    };
    difference(g, scope, left, right)
}

/// [`first_difference`], with names as `scope` writes them: a constructor
/// is qualified where its short name is ambiguous, as in a goal.
pub fn first_difference_in(
    g: &Ev,
    scope: Option<&dyn NameScope>,
    left: &Term,
    right: &Term,
) -> Option<String> {
    let scope = Scope {
        names: scope,
        parts: None,
    };
    difference(g, scope, left, right)
}

fn difference(g: &Ev, scope: Scope, left: &Term, right: &Term) -> Option<String> {
    let first = walk(g, scope, left, right, &mut String::new(), 0).and_then(|found| found.render());
    match (first, line_diff(g, left, right)) {
        (Some(first), Some(lines)) => Some(format!("{first}\n{lines}")),
        (first, lines) => first.or(lines),
    }
}

/// The most levels of nesting walked; deeper than that is compared whole.
const WALK_DEPTH: usize = 200;

/// A point where two values differ.
struct Found {
    path: String,
    left: String,
    right: String,
    /// What is said after the two parts.
    note: Option<String>,
    /// A message that is the whole of what's said, in place of the parts.
    whole: Option<String>,
    /// Where it is in a text of several lines: its line and column.
    place: Option<(usize, usize)>,
    /// A few elements or characters of each side around it, for a value too
    /// long to see it in at a glance.
    excerpt: Option<(String, String)>,
}

impl Found {
    fn parts(path: &str, left: String, right: String) -> Found {
        Found {
            path: path.to_string(),
            left,
            right,
            note: None,
            whole: None,
            place: None,
            excerpt: None,
        }
    }

    fn ended(path: String, whole: String) -> Found {
        Found {
            whole: Some(whole),
            ..Found::parts(&path, String::new(), String::new())
        }
    }

    fn render(self) -> Option<String> {
        // Where the two sides differ as a whole, there is no place to name.
        let mut at = match self.path.is_empty() {
            true => String::new(),
            false => format!(" at {}", self.path),
        };
        if let Some((line, column)) = self.place {
            at.push_str(&format!(" (line {line}, column {column})"));
        }
        let mut out = if let Some(whole) = self.whole {
            format!("first difference{at}: {whole}")
        } else {
            // A bare number, character or the like at the top: the sides
            // above say it all.
            if self.path.is_empty() && self.note.is_none() {
                return None;
            }
            let mut out = format!("first difference{at}: {} vs {}", self.left, self.right);
            if let Some(note) = self.note {
                out.push_str(&format!(" ({note})"));
            }
            out
        };
        if let Some((left, right)) = self.excerpt {
            out.push_str(&format!("\n  left:  {left}\n  right: {right}"));
        }
        Some(out)
    }
}

/// The characters of a text around index `at`, quoted, with `…` where
/// the text goes on.
fn text_excerpt(chars: &[char], at: usize) -> String {
    let start = at.saturating_sub(EXCERPT_CHARS);
    let end = (at + EXCERPT_CHARS).min(chars.len());
    let middle: String = chars[start.min(end)..end].iter().collect();
    format!(
        "{}{middle:?}{}",
        if start > 0 { "…" } else { "" },
        if end < chars.len() { "…" } else { "" }
    )
}

/// The elements of a list around index `at`, as a list, with `…` where the
/// list goes on.
fn list_excerpt(g: &Ev, scope: Scope, elements: &[&Term], at: usize) -> String {
    let start = at.saturating_sub(EXCERPT_ELEMENTS);
    let end = (at + EXCERPT_ELEMENTS + 1).min(elements.len());
    let mut shown: Vec<String> = elements[start.min(end)..end]
        .iter()
        .map(|element| short(&print(g, scope, element)))
        .collect();
    if start > 0 {
        shown.insert(0, "…".to_string());
    }
    if end < elements.len() {
        shown.push("…".to_string());
    }
    format!("[{}]", shown.join(", "))
}

/// Whether a text or list of `length` is long enough that where it differs
/// is shown with an excerpt.
fn excerpted(length: usize, window: usize) -> bool {
    length > 2 * window + 1
}

fn short(s: &str) -> String {
    if s.chars().count() > SHOWN_ITEM {
        let mut cut: String = s.chars().take(SHOWN_ITEM).collect();
        cut.push('…');
        cut
    } else {
        s.to_string()
    }
}

/// The two parts where two values differ, each [`short`]: two long numbers
/// that begin alike by their ends too ([`numbers_apart`]).
fn short_apart(a: &str, b: &str) -> (String, String) {
    let (short_a, short_b) = (short(a), short(b));
    if short_a != short_b || a == b || !is_number(a, false) || !is_number(b, false) {
        return (short_a, short_b);
    }
    // The same sign, since they begin alike.
    let sign = if a.starts_with('-') { "-" } else { "" };
    let digits = [a, b].map(|n| n.trim_start_matches('-').to_string());
    let shown = numbers_shown(&digits);
    (format!("{sign}{}", shown[0]), format!("{sign}{}", shown[1]))
}

fn count(noun: &str, n: usize) -> String {
    format!("{n} {noun}{}", if n == 1 { "" } else { "s" })
}

/// The elements of a list (not a text), as terms, if it is a plain chain of
/// `Cons`.
fn list_terms<'a>(g: &Ev, term: &'a Term) -> Option<Vec<&'a Term>> {
    let is = |b: Builtin, d| g.env.registry().is_data(b, d);
    let mut out = Vec::new();
    let mut rest = term.strip_loc();
    loop {
        match rest {
            Term::Ctor(d, 0, _) if is(Builtin::List, *d) => return Some(out),
            Term::Ctor(d, 1, args) if is(Builtin::List, *d) && args.len() == 2 => {
                out.push(args[0].strip_loc());
                rest = args[1].strip_loc();
            }
            _ => return None,
        }
    }
}

/// The parts of a tuple, `(a, b, c)` being `MkPair a (MkPair b c)`.
fn tuple_terms<'a>(g: &Ev, term: &'a Term) -> Option<Vec<&'a Term>> {
    let is = |b: Builtin, d| g.env.registry().is_data(b, d);
    let mut out = Vec::new();
    let mut rest = term.strip_loc();
    while let Term::Ctor(d, 0, args) = rest
        && is(Builtin::Pair, *d)
        && args.len() == 2
    {
        out.push(args[0].strip_loc());
        rest = args[1].strip_loc();
    }
    if out.is_empty() {
        return None;
    }
    out.push(rest);
    Some(out)
}

/// Whether a value of data type `d` is compared whole: a number, character,
/// text, float, map, or a set, which is shown by its items and not by the map
/// that holds them.
pub(crate) fn is_whole(g: &Ev, d: stitchwort_core::DataId) -> bool {
    use Builtin::*;
    [Nat, Int, SafeNat, SafeInt, Text, Char, Map, Float]
        .iter()
        .any(|b| {
            g.env
                .registry()
                .loaded_data(*b)
                .is_some_and(|loaded| loaded == d)
        })
        || &**g.data(d).path() == "Std.Set"
}

/// How values are written where two differ.
#[derive(Clone, Copy)]
struct Scope<'a> {
    /// How names are written: as a scope writes them (a constructor
    /// qualified where its short name is ambiguous there), or the plain
    /// short names without one.
    names: Option<&'a dyn NameScope>,
    /// The parts shown as texts in place of their structure.
    parts: Option<&'a ShownParts>,
}

fn print(g: &Ev, scope: Scope, term: &Term) -> String {
    match (scope.names, scope.parts) {
        (Some(names), _) => stitchwort_core::pretty::term_in(g, names, &[], term),
        (None, Some(parts)) => {
            stitchwort_core::pretty::term_shown(g, &[], term, &|part| parts.get(part))
        }
        (None, None) => stitchwort_core::pretty::term(g, &[], term),
    }
}

/// The constructor `c` of `d` as `scope` writes it, for a path.
fn ctor_label(scope: Scope, d: stitchwort_core::DataId, c: usize, short_name: &str) -> String {
    (scope.names)
        .and_then(|scope| scope.ctor_name(d, c))
        .unwrap_or_else(|| short_name.to_string())
}

fn walk(
    g: &Ev,
    scope: Scope,
    left: &Term,
    right: &Term,
    path: &mut String,
    depth: usize,
) -> Option<Found> {
    let (left, right) = (left.strip_loc(), right.strip_loc());
    let leaf = |path: &String| -> Option<Found> {
        let (a, b) = (print(g, scope, left), print(g, scope, right));
        (a != b).then(|| {
            let (a, b) = short_apart(&a, &b);
            Found::parts(path, a, b)
        })
    };
    if depth > WALK_DEPTH {
        return leaf(path);
    }
    // A part shown as a text is compared as that text, and not opened.
    if let Some(parts) = scope.parts
        && (parts.get(left).is_some() || parts.get(right).is_some())
    {
        if let Some(found) = leaf(path) {
            return Some(found);
        }
        // Shown alike: where they differ is named, and not shown.
        let open = Scope {
            parts: None,
            ..scope
        };
        let mark = path.len();
        let inside = walk(g, open, left, right, path, depth + 1)?;
        // Only the field is named: further in would say where in a value
        // that isn't shown the difference is.
        let field = (inside.path.get(mark..))
            .and_then(|within| within.strip_prefix('.'))
            .and_then(|within| within.split(['.', '[']).next())
            .filter(|field| !field.is_empty());
        let whole = match field {
            Some(field) => {
                format!("the two are shown alike, and differ in a part that isn't shown (.{field})")
            }
            None => "the two are shown alike, and differ in a part that isn't shown".to_string(),
        };
        return Some(Found::ended(path.clone(), whole));
    }
    // A `Rat` is printed as a value, so it is compared as one: walking its
    // fields would name a record the reader never sees.
    if stitchwort_core::pretty::is_closed_rat(g, left)
        && stitchwort_core::pretty::is_closed_rat(g, right)
    {
        return leaf(path);
    }
    // Lists, then texts.
    if let (Some(a), Some(b)) = (list_terms(g, left), list_terms(g, right)) {
        let mark = path.len();
        let n = a.len().min(b.len());
        let long = excerpted(a.len().max(b.len()), EXCERPT_ELEMENTS);
        let excerpt = |at: usize| {
            (
                list_excerpt(g, scope, &a, at),
                list_excerpt(g, scope, &b, at),
            )
        };
        for i in 0..n {
            path.push_str(&format!("[{i}]"));
            let found = walk(g, scope, a[i], b[i], path, depth + 1);
            path.truncate(mark);
            if let Some(mut found) = found {
                if long && found.excerpt.is_none() {
                    found.excerpt = Some(excerpt(i));
                }
                return Some(found);
            }
        }
        let (ended, extra, side) = match a.len().cmp(&b.len()) {
            std::cmp::Ordering::Less => ("left ends", b[n], "right"),
            std::cmp::Ordering::Greater => ("right ends", a[n], "left"),
            std::cmp::Ordering::Equal => return None,
        };
        let mut found = Found::ended(
            format!("{path}[{n}]"),
            format!(
                "{ended}, {side} goes on with {} (left has {}, right has {})",
                short(&print(g, scope, extra)),
                count("element", a.len()),
                count("element", b.len()),
            ),
        );
        if long {
            found.excerpt = Some(excerpt(n));
        }
        return Some(found);
    }
    // Bytes: as the texts they are the UTF-8 of when both read as one, and
    // otherwise byte by byte.
    if let (Some(a), Some(b)) = (
        stitchwort_core::pretty::bytes_literal(g, left),
        stitchwort_core::pretty::bytes_literal(g, right),
    ) {
        use stitchwort_core::pretty::{bytes_as_text, hex_bytes};
        if let (Some(a), Some(b)) = (bytes_as_text(&a), bytes_as_text(&b)) {
            return text_difference(path, &a, &b);
        }
        let n = a.len().min(b.len());
        let at = (0..n).find(|&i| a[i] != b[i]).unwrap_or(n);
        let hex = |byte: u8| format!("{byte:02x}");
        let mut found = if at < n {
            Found::parts(&format!("{path}[{at}]"), hex(a[at]), hex(b[at]))
        } else {
            let (ended, extra, side) = match a.len().cmp(&b.len()) {
                std::cmp::Ordering::Less => ("left ends", b[n], "right"),
                std::cmp::Ordering::Greater => ("right ends", a[n], "left"),
                std::cmp::Ordering::Equal => return None,
            };
            Found::ended(
                format!("{path}[{n}]"),
                format!(
                    "{ended}, {side} goes on with {} (left has {}, right has {})",
                    hex(extra),
                    count("byte", a.len()),
                    count("byte", b.len()),
                ),
            )
        };
        if excerpted(a.len().max(b.len()), EXCERPT_BYTES) {
            let excerpt = |bytes: &[u8]| {
                let start = at.saturating_sub(EXCERPT_BYTES);
                let end = (at + EXCERPT_BYTES + 1).min(bytes.len());
                format!(
                    "{}{}{}",
                    if start > 0 { "… " } else { "" },
                    hex_bytes(&bytes[start.min(end)..end]),
                    if end < bytes.len() { " …" } else { "" }
                )
            };
            found.excerpt = Some((excerpt(&a), excerpt(&b)));
        }
        return Some(found);
    }
    if let (Some(a), Some(b)) = (text_chars(g, left), text_chars(g, right)) {
        // A place in a text of one letter says nothing, and the letter alone
        // reads as a `Char`.
        if a.len() <= 1 && b.len() <= 1 {
            return leaf(path);
        }
        return text_difference(path, &a, &b);
    }
    walk_data(g, scope, left, right, path, depth)
}

/// Where two texts first differ, as [`walk`] reports it.
fn text_difference(path: &str, a: &[char], b: &[char]) -> Option<Found> {
    {
        let c = |ch: char| format!("{ch:?}");
        let n = a.len().min(b.len());
        let at = (0..n).find(|&i| a[i] != b[i]).unwrap_or(n);
        let mut found = if at < n {
            Found::parts(&format!("{path}[{at}]"), c(a[at]), c(b[at]))
        } else {
            let (ended, extra, side) = match a.len().cmp(&b.len()) {
                std::cmp::Ordering::Less => ("left ends", b[n], "right"),
                std::cmp::Ordering::Greater => ("right ends", a[n], "left"),
                std::cmp::Ordering::Equal => return None,
            };
            Found::ended(
                format!("{path}[{n}]"),
                format!(
                    "{ended}, {side} goes on with {} (left has {}, right has {})",
                    c(extra),
                    count("character", a.len()),
                    count("character", b.len()),
                ),
            )
        };
        if a.contains(&'\n') || b.contains(&'\n') {
            // Texts of several lines: the line and column, as the line diff
            // after shows the lines around it.
            let before = &a[..at];
            let line = before.iter().filter(|&&ch| ch == '\n').count() + 1;
            let line_start = before
                .iter()
                .rposition(|&ch| ch == '\n')
                .map_or(0, |p| p + 1);
            found.place = Some((line, at - line_start + 1));
        } else if excerpted(a.len().max(b.len()), EXCERPT_CHARS) {
            found.excerpt = Some((text_excerpt(a, at), text_excerpt(b, at)));
        }
        Some(found)
    }
}

/// Where two maps or sets differ whose shown parts look the same, since only
/// their first few entries are shown: an item, or a key, that only one of
/// them has, or else the first key they have two values for. `None` where
/// what is shown of them tells them apart, and for any other values.
fn entries_difference(
    g: &Ev,
    scope: Scope,
    left: &Term,
    right: &Term,
    path: &mut String,
    depth: usize,
) -> Option<Found> {
    use stitchwort_core::pretty::collection_entries;
    let (a, b) = (print(g, scope, left), print(g, scope, right));
    let alike = match path.is_empty() {
        // The sides, which are shown in full or nearly.
        true => cut(&a) == cut(&b),
        false => short(&a) == short(&b),
    };
    if !alike {
        return None;
    }
    let (is_set, a) = collection_entries(g, left)?;
    let (_, b) = collection_entries(g, right)?;
    // By key as printed, in the order first met; a later entry replaces one
    // with the same key.
    let keyed = |entries: Vec<(&Term, &Term)>| {
        let mut places = stitchwort_core::collections::HashMap::default();
        let mut keyed = Vec::new();
        for (key, value) in entries {
            let key = print(g, scope, key);
            let place = *places.entry(key.clone()).or_insert(keyed.len());
            match keyed.get_mut(place) {
                Some(entry) => *entry = (key, value.clone()),
                None => keyed.push((key, value.clone())),
            }
        }
        (keyed, places)
    };
    let ((a, in_a), (b, in_b)) = (keyed(a), keyed(b));
    let only = |(side, other): (&str, &str),
                entries: &[(String, Term)],
                others: &stitchwort_core::collections::HashMap<String, usize>| {
        let mut keys = (entries.iter()).filter(|(key, _)| !others.contains_key(key));
        let (key, _) = keys.next()?;
        let what = if is_set { "entry" } else { "key" };
        let more = match keys.count() {
            0 => String::new(),
            more => format!(" and {more} more"),
        };
        let key = short(key);
        Some(format!(
            "the {side} has the {what} {key}{more}, the {other} doesn't"
        ))
    };
    let only: Vec<String> = [
        only(("left", "right"), &a, &in_b),
        only(("right", "left"), &b, &in_a),
    ]
    .into_iter()
    .flatten()
    .collect();
    if !only.is_empty() {
        return Some(Found::ended(path.clone(), only.join("; ")));
    }
    let mark = path.len();
    a.iter().find_map(|(key, value)| {
        let (_, other) = &b[*in_b.get(key)?];
        path.push_str(&format!("[key {}]", short(key)));
        let found = walk(g, scope, value, other, path, depth + 1);
        path.truncate(mark);
        found
    })
}

/// [`walk`] for two values that are neither lists, texts nor bytes: by
/// constructor and field.
fn walk_data(
    g: &Ev,
    scope: Scope,
    left: &Term,
    right: &Term,
    path: &mut String,
    depth: usize,
) -> Option<Found> {
    let leaf = |path: &String| -> Option<Found> {
        let (a, b) = (print(g, scope, left), print(g, scope, right));
        (a != b).then(|| {
            let (a, b) = short_apart(&a, &b);
            Found::parts(path, a, b)
        })
    };
    let (Term::Ctor(d, c, a), Term::Ctor(d2, c2, b)) = (left, right) else {
        return leaf(path);
    };
    if d != d2 {
        return leaf(path);
    }
    if is_whole(g, *d) {
        return entries_difference(g, scope, left, right, path, depth).or_else(|| leaf(path));
    }
    let data = g.data(*d);
    if c != c2 {
        // Two bare constructors as the whole values (`False` and `True`):
        // the sides above say it all.
        if path.is_empty() && a.is_empty() && b.is_empty() {
            return None;
        }
        return Some(Found {
            note: Some(format!(
                "different constructors: {} and {}",
                ctor_label(scope, *d, *c, &data.ctors().get(*c)?.name),
                ctor_label(scope, *d, *c2, &data.ctors().get(*c2)?.name)
            )),
            ..Found::parts(
                path,
                short(&print(g, scope, left)),
                short(&print(g, scope, right)),
            )
        });
    }
    let mark = path.len();
    // Tuples are walked by position, all the way along.
    if let (Some(a), Some(b)) = (tuple_terms(g, left), tuple_terms(g, right))
        && a.len() == b.len()
    {
        for i in 0..a.len() {
            path.push_str(&format!(".{i}"));
            let found = walk(g, scope, a[i], b[i], path, depth + 1);
            path.truncate(mark);
            if found.is_some() {
                return found;
            }
        }
        return None;
    }
    let ctor = data.ctors().get(*c)?;
    if a.len() != b.len() || a.len() != ctor.fields.len() {
        return leaf(path);
    }
    let label = ctor_label(scope, *d, *c, &ctor.name);
    for i in 0..a.len() {
        if ctor.field_erased.get(i) == Some(&true) {
            continue;
        }
        let field = &ctor.fields[i].0;
        if data.record() {
            path.push_str(&format!(".{field}"));
        } else if field.is_empty() || field.starts_with('_') {
            path.push_str(&format!(".{label}.{i}"));
        } else {
            path.push_str(&format!(".{label}.{field}"));
        }
        let found = walk(g, scope, &a[i], &b[i], path, depth + 1);
        path.truncate(mark);
        if found.is_some() {
            return found;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn apart(a: &str, b: &str) -> (String, String) {
        let (mut a, mut b) = (a.to_string(), b.to_string());
        numbers_apart(&mut [&mut a, &mut b]);
        (a, b)
    }

    /// What a literal holds says nothing of whether the text can be written
    /// (SW-9350).
    #[test]
    fn a_literal_of_any_text_can_be_written() {
        for text in [
            r#"f "why?" n"#,
            "f '?' n",
            "f '…'",
            r#"["and…", "n✝", "50%off", "(body of f)", "a\"?"]"#,
            "n % 2 + 1",
        ] {
            assert!(is_writable(text), "{text}");
        }
        for text in [
            "f ?",
            r#"f "why" ?m"#,
            "[1, 2, …]",
            r#"f "cut he…"#,
            "n✝ + 1",
            "%x + 1",
            r#"(body of f) "a""#,
            "(step of f) x",
            "a\nb",
        ] {
            assert!(!is_writable(text), "{text}");
        }
    }

    /// Long numbers are shown by their ends, and by where they differ if that
    /// is between them (SW-9185).
    #[test]
    fn two_long_numbers_are_never_shown_alike() {
        let zeros = "0".repeat(100);
        let (a, b) = apart(&format!("x = 1{zeros}1"), &format!("`1{zeros}2`"));
        let head = &format!("1{zeros}")[..20];
        let tail = "0".repeat(19);
        assert_eq!(a, format!("x = {head}…{tail}1 (102 digits)"));
        assert_eq!(b, format!("`{head}…{tail}2 (102 digits)`"));

        let half = "0".repeat(50);
        let (a, b) = apart(&format!("1{half}3{half}"), &format!("1{half}4{half}"));
        assert!(a.contains("…00000300000…"), "{a}");
        assert!(b.contains("…00000400000…"), "{b}");

        // One digit past the first end, and three that are alike in pairs.
        for at in [19, 20, 21, 50, 79, 80, 81] {
            let with =
                |d: char| -> String { (0..101).map(|i| if i == at { d } else { '7' }).collect() };
            let mut all = [with('1'), with('2'), with('3')];
            let [a, b, c] = &mut all;
            numbers_apart(&mut [a, b, c]);
            assert!(a != b && b != c && a != c, "{at}: {a} {b} {c}");
        }
    }

    /// A short number, one in a text or a name, and one that is cut off stay.
    #[test]
    fn other_digits_are_left() {
        let long = "7".repeat(61);
        for text in [
            "7".repeat(60),
            format!("\"{long}\""),
            format!("x{long}"),
            format!("0.{long}"),
            format!("{long}.5"),
            format!("{long}…"),
        ] {
            assert_eq!(apart(&text, "").0, text);
        }
        assert!(apart(&format!("{long}."), "").0.ends_with("(61 digits)."));
    }
}
