//! The lexer and parser must never panic or hang: whatever text they're given,
//! they either parse it or report a diagnostic. Nor may the parser record a
//! node that crosses another, which the tree would leave out. This feeds them
//! thousands of inputs of eight kinds: mutated example programs, random token
//! soup, `"""` block texts, `"…${…}…"` interpolations (nested), non-ASCII
//! Unicode (with byte-order marks, `\r\n` and control characters), and very
//! long lines (deep nesting is `deep.rs`'s).
//!
//! Each case runs on its own thread, so a hang fails with the case rather than
//! stalling the run, and checks, besides "no panic":
//! - `lex` and `lex_with_trivia` agree (same tokens and spans, or both fail
//!   with the same code), and every token's span is in the source, on
//!   character boundaries, and after the one before;
//! - every diagnostic label's span is in the source;
//! - the lossless tree reads back as the source, and each node's tokens are
//!   within its parent's.
//!
//! Environment (numbers are decimal or `0x...`):
//! - `FUZZ_CASES`: the count (default 20,000, a few seconds in release).
//! - `FUZZ_SEED`: the seed; `random` takes one from the clock. It is printed
//!   at the start of the run and with every failure.
//! - `FUZZ_TIMEOUT_SECS`: the limit for one case (default 20).
//! - `FUZZ_CASE=<index>`: runs only the case with that 0-based index,
//!   generating the cases before it so that its input is the same as in a full
//!   run, and prints that input on standard output.
//! - `FUZZ_DUMP=<path>`: writes each case's input to that file (overwriting
//!   it) before the case runs, so a run killed for memory or time leaves the
//!   case it was on behind.
//! - `FUZZ_FILE=<path>`: runs `a_named_input_holds_the_invariants` on that
//!   file, to minimise a failing input by hand.
//! - `FUZZ_KNOWN_BUGS=1`: fail on the two lexer bugs the run otherwise
//!   counts and reports at its end (a span inside a character, and an
//!   unlexed declaration overlapping a token), which would hide what a
//!   change fixed or broke.

use std::io::Write;
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::time::Duration;

use stitchwort_syntax::tree::{Element, Node, SyntaxFile};
use stitchwort_syntax::{
    DEFAULT_STACK, Diagnostic, SourceMap, lex, lex_with_trivia, parse_module_and_tree,
};

/// Each case is one lex-and-parse. 20,000 keeps the release run to a few
/// seconds; set `FUZZ_CASES` for a longer run.
const CASES: u64 = 20_000;
const SEED: u64 = 0x9e37_79b9_7f4a_7c15;
const TIMEOUT_SECS: u64 = 20;
/// A mutated example can grow a lot when ranges are duplicated; the parser
/// doesn't need more than this to be exercised.
const MAX_LEN: usize = 64 * 1024;
/// The stack of a case's thread: the parser's own budget and room for the
/// checks.
const CASE_STACK: usize = DEFAULT_STACK + 8 * 1024 * 1024;

/// The punctuation, keywords and whitespace an edit may insert.
const TOKENS: &[&str] = &[
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    "${",
    "\"",
    "\"\"\"",
    "\"\"\"\n",
    "$",
    "'",
    "\\",
    "\\\n",
    "|",
    "|>",
    "=>",
    "->",
    ":=",
    ":",
    ",",
    "..",
    "--",
    "-",
    " -",
    "- ",
    " -1",
    ".abs",
    "let",
    "match",
    "def",
    "type",
    "theorem",
    "test",
    "namespace",
    "calc",
    "rewrite",
    "arithmetic",
    "cases",
    "algebra",
    "opaque",
    "unfolding",
    "interface",
    "instance",
    "import",
    "if",
    "then",
    "else",
    "\r\n",
    "\u{feff}",
    "é",
    "\n",
    " ",
    "\t",
    "                                ",
];

/// Atoms that fail to lex wherever they stand: a stray quote, backslash or
/// `$`, a character literal of two characters, an unterminated text, a
/// byte-order mark, and characters that aren't part of a name.
const LEX_ERRORS: &[&str] = &[
    "\"",
    "\"\"\"",
    "\"\"\"\n",
    "$",
    "${",
    "'",
    "\\",
    "\\\n",
    "\u{feff}",
    "\t",
    "é",
    "ℕ",
    "''",
    "'ab'",
    "\"unterminated",
    "\"\"\"unterminated",
];

const IDENTS: &[&str] = &["x", "y", "foo", "Nat", "List", "map", "_", "x'", "ℕ"];
const NUMBERS: &[&str] = &["0", "1", "42", "999999999999999999999999"];
const LITERALS: &[&str] = &[
    "\"\"",
    "\"hello\"",
    "\"a${x}b\"",
    "\"unterminated",
    "'a'",
    "'\\n'",
    "''",
    "'ab'",
    "\"\"\"\n  a\n  \"\"\"",
    "\"\"\"unterminated",
];

/// Non-ASCII text: letters of several scripts, astral characters, combining
/// marks, format and control characters, bidi overrides, noncharacters.
const UNICODE: &[&str] = &[
    "é",
    "e\u{301}",
    "ℕ",
    "→",
    "λ",
    "∀",
    "日本語",
    "Ω",
    "😀",
    "👨\u{200d}👩\u{200d}👧",
    "\u{1d54f}",
    "\u{10ffff}",
    "\u{ffff}",
    "\u{fffd}",
    "\u{200b}",
    "\u{202e}",
    "\u{2028}",
    "\u{2029}",
    "\u{85}",
    "\u{a0}",
    "\u{3000}",
    "\u{feff}",
    "\u{0}",
    "\u{7f}",
    "\u{1b}",
    "\r",
    "\r\n",
];

/// xorshift64*: tiny, deterministic, good enough for generating test cases.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }

    /// A possibly empty range within `len`, with both ends chosen uniformly.
    fn range(&mut self, len: usize) -> Range<usize> {
        if len == 0 {
            return 0..0;
        }
        let a = self.below(len + 1);
        let b = self.below(len + 1);
        a.min(b)..a.max(b)
    }
}

fn read_corpus() -> Vec<String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut texts = Vec::new();
    for group in ["accept", "reject"] {
        let dir = root.join(group);
        let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap_or_else(|e| panic!("can't read {}: {e}", dir.display()))
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "sw"))
            .collect();
        // `read_dir` order is unspecified; sort so the fixed seed always
        // produces the same cases.
        files.sort();
        for file in files {
            texts.push(
                std::fs::read_to_string(&file)
                    .unwrap_or_else(|e| panic!("can't read {}: {e}", file.display())),
            );
        }
    }
    assert!(
        !texts.is_empty(),
        "no example programs found under {}",
        root.display()
    );
    texts
}

fn swap_ranges(chars: &mut Vec<char>, rng: &mut Rng) {
    let n = chars.len();
    if n < 2 {
        return;
    }
    let mut bounds = [0; 4];
    for bound in &mut bounds {
        *bound = rng.below(n + 1);
    }
    bounds.sort_unstable();
    let [a, b, c, d] = bounds;
    if a == b && c == d {
        return;
    }
    let first: Vec<char> = chars[a..b].to_vec();
    let second: Vec<char> = chars[c..d].to_vec();
    let mut swapped = Vec::with_capacity(n);
    swapped.extend_from_slice(&chars[..a]);
    swapped.extend_from_slice(&second);
    swapped.extend_from_slice(&chars[b..c]);
    swapped.extend_from_slice(&first);
    swapped.extend_from_slice(&chars[d..]);
    *chars = swapped;
}

/// A token to insert. A tab is a lexical error wherever it lands, so a case
/// only gets tabs if `tabs`; otherwise the case would never reach the parser.
fn token(rng: &mut Rng, tabs: bool) -> &'static str {
    let token = rng.pick(TOKENS);
    if token == "\t" && !tabs { " " } else { token }
}

fn mutate(rng: &mut Rng, base: &str, tabs: bool) -> String {
    // Working on chars keeps every intermediate string valid UTF-8, even when
    // an edit lands in the middle of a multi-byte character.
    let mut chars: Vec<char> = base.chars().collect();
    for _ in 0..=rng.below(4) {
        match rng.below(6) {
            0 => {
                chars.drain(rng.range(chars.len()));
            }
            1 => {
                let copy: Vec<char> = chars[rng.range(chars.len())].to_vec();
                let at = rng.below(chars.len() + 1);
                chars.splice(at..at, copy);
            }
            2 => swap_ranges(&mut chars, rng),
            3 => {
                let at = rng.below(chars.len() + 1);
                chars.splice(at..at, token(rng, tabs).chars());
            }
            4 => {
                let at = rng.below(chars.len() + 1);
                chars.splice(at..at, rng.pick(UNICODE).chars());
            }
            _ => {
                let keep = rng.below(chars.len() + 1);
                chars.truncate(keep);
            }
        }
        if chars.len() > MAX_LEN {
            chars.truncate(MAX_LEN);
        }
    }
    chars.into_iter().collect()
}

fn soup(rng: &mut Rng, tabs: bool) -> String {
    // Three cases in four leave out the atoms that are lexical errors alone,
    // since one of them anywhere keeps the whole input from the parser.
    let clean = rng.below(4) != 0;
    let mut text = String::new();
    for _ in 0..=rng.below(200) {
        let atom = match rng.below(4) {
            0 => token(rng, tabs),
            1 => rng.pick(IDENTS),
            2 => rng.pick(NUMBERS),
            _ => rng.pick(LITERALS),
        };
        let atom = if clean && LEX_ERRORS.contains(&atom) {
            "x"
        } else {
            atom
        };
        text.push_str(atom);
        match rng.below(6) {
            0 | 1 => {}
            2 => text.push(' '),
            3 => text.push_str("  "),
            4 => text.push('\n'),
            _ => text.push(if tabs { '\t' } else { ' ' }),
        }
        if text.len() > MAX_LEN {
            break;
        }
    }
    text
}

/// What may stand inside a `"""` text, one piece at a time: plain text,
/// escapes, interpolations holding strings and braces, and near misses of
/// each.
const BLOCK_PIECES: &[&str] = &[
    "text",
    "word word",
    " ",
    "  ",
    "\\",
    "\\n",
    "\\\"",
    "\\${",
    "${x}",
    "${ x + 1 }",
    "${ \"a\" }",
    "${ \"\"\"\n x\n\"\"\" }",
    "${ {a := 1}.a }",
    "$",
    "$$",
    "}",
    "\"",
    "\"\"",
    "--",
    "é",
    "日本",
    "😀",
    "\r",
];

/// The pieces of a `"""` text that lex.
const CLEAN_BLOCK_PIECES: &[&str] = &[
    "text",
    "word word",
    " ",
    "  ",
    "\\n",
    "${x}",
    "${ x + 1 }",
    "${ \"a\" }",
    "${ {a := 1}.a }",
    "é",
    "日本",
    "😀",
];

/// More pieces of a `"""` text, which lead to the lossless tree's known
/// failure ([`is_known_round_trip_failure`]):
/// - a `}` inside a literal inside a `${…}`: the lexer's two scanners for
///   where such a hole ends disagree (F7 of docs/reviews/code-review-syntax.md);
/// - a hole that isn't closed.
const KNOWN_BUG_PIECES: &[&str] = &[
    "${ \"}\" }",
    "${ '}' }",
    "${ \"a${ \"}\" }b\" }",
    "${",
    "${ x",
];

/// A `"""` text: an opening line, lines of pieces at assorted indentations
/// (mixed tabs and spaces, blank lines), and usually a closing delimiter
/// that may share a line with text or be missing.
fn block_text(rng: &mut Rng) -> String {
    let mut pieces = BLOCK_PIECES.to_vec();
    pieces.extend(KNOWN_BUG_PIECES);
    // Three texts in four use only pieces that lex, with a closing delimiter
    // and nothing after the opening one.
    let clean = rng.below(4) != 0;
    if clean {
        pieces = CLEAN_BLOCK_PIECES.to_vec();
    }
    let mut text = String::from("\"\"\"");
    if !clean && rng.below(4) == 0 {
        text.push_str(rng.pick(&[" ", "x", "${y}", "\t"]));
    }
    text.push('\n');
    for _ in 0..rng.below(8) {
        match rng.below(6) {
            0 => {}
            1 => text.push(if clean { ' ' } else { '\t' }),
            n => text.push_str(&" ".repeat(n - 2)),
        }
        for _ in 0..rng.below(5) {
            text.push_str(rng.pick(&pieces));
        }
        text.push_str(if rng.below(10) == 0 { "\r\n" } else { "\n" });
    }
    match if clean { 9 } else { rng.below(10) } {
        0 => {}
        1 => text.push_str(" text\"\"\""),
        2 => text.push_str(" \"\"\"\"\""),
        _ => {
            text.push_str(&" ".repeat(rng.below(4)));
            text.push_str("\"\"\"");
        }
    }
    text
}

/// A `"…"` text with `${…}` holes, nested up to `depth` strings deep, with
/// holes left open and quotes left unclosed now and then.
fn interpolated(rng: &mut Rng, depth: usize) -> String {
    let mut text = String::from("\"");
    for _ in 0..rng.below(5) {
        match rng.below(7) {
            0 => text.push_str("abc"),
            1 => text.push_str(rng.pick(&["\\n", "\\\"", "\\\\", "\\${", "\\u{41}", "\\"])),
            2 => text.push_str(rng.pick(UNICODE)),
            3 => text.push('$'),
            _ => {
                text.push_str("${");
                text.push_str(&match rng.below(7) {
                    0 => "x".to_string(),
                    1 => "1 + 2".to_string(),
                    2 => "f (g x) y".to_string(),
                    3 => "\"}\"".to_string(),
                    4 if depth > 0 => interpolated(rng, depth - 1),
                    5 => "{".to_string(),
                    _ => String::new(),
                });
                if rng.below(12) != 0 {
                    text.push('}');
                }
            }
        }
    }
    if rng.below(12) != 0 {
        text.push('"');
    }
    text
}

/// Lines made of non-ASCII text in the places a program has it (names,
/// strings, characters, comments, around operators), with a byte-order mark,
/// `\r\n` line ends or stray control characters on some.
fn unicode_program(rng: &mut Rng) -> String {
    let mut text = String::new();
    // Two programs in three keep non-ASCII to strings, characters and
    // comments, where it lexes, and have no byte-order mark.
    let clean = rng.below(3) != 0;
    if !clean && rng.below(2) == 0 {
        text.push('\u{feff}');
    }
    let line_end = if rng.below(4) == 0 { "\r\n" } else { "\n" };
    for _ in 0..=rng.below(6) {
        let u = rng.pick(UNICODE);
        let v = rng.pick(UNICODE);
        let line = match if clean {
            [1, 2, 3, 6, 7][rng.below(5)]
        } else {
            rng.below(9)
        } {
            0 => format!("def {u} := 1"),
            1 => format!("def x := \"{u}{v}\""),
            2 => format!("def x := '{u}'"),
            3 => format!("-- {u}{v}"),
            4 => format!("def x := 1 {u} 2"),
            5 => format!("def {u}{v}(a: {v}) : {u} := a"),
            6 => format!("def x := \"\"\"\n  {u}\n  {v}\n  \"\"\""),
            7 => format!("def x := \"a${{{u}}}{v}\""),
            _ => format!("{u}{v}"),
        };
        text.push_str(&line);
        text.push_str(line_end);
    }
    text
}

/// One line of up to ~60 KiB: a long chain, application, list, literal,
/// identifier or comment, or a repeated token.
fn long_line(rng: &mut Rng) -> String {
    let repeats = 100 + rng.below(8_000);
    let (head, unit, sep, tail) = match rng.below(9) {
        0 => ("def x := 0", " + 1", "", ""),
        1 => ("def x := f", " x", "", ""),
        2 => ("def x := [", "1", ", ", "]"),
        3 => ("def x := \"", "abc", "", "\""),
        4 => ("def ", "x", "", " := 1"),
        5 => ("-- ", "word", " ", ""),
        6 => ("def x := ", "1", " ++ ", ""),
        7 => ("def x := \"", "${x}", "", "\""),
        _ => ("", TOKENS[rng.below(TOKENS.len())], "", ""),
    };
    let mut text = String::from(head);
    for i in 0..repeats {
        if i > 0 {
            text.push_str(sep);
        }
        text.push_str(unit);
        if text.len() > MAX_LEN {
            break;
        }
    }
    text.push_str(tail);
    text
}

/// A declaration around `body`, so that it is parsed where an expression
/// goes.
fn in_def(body: &str) -> String {
    format!("def x := {body}\n")
}

/// The case's input, and the kind of generator that made it.
fn generate(rng: &mut Rng, corpus: &[String]) -> (&'static str, String) {
    // One case in eight may contain tabs, which the lexer refuses wherever
    // they are.
    let tabs = rng.below(8) == 0;
    let (kind, text) = match rng.below(16) {
        0..=5 => {
            let base = rng.below(corpus.len());
            ("mutated example", mutate(rng, &corpus[base], tabs))
        }
        6..=8 => ("token soup", soup(rng, tabs)),
        9 | 10 => ("block text", in_def(&block_text(rng))),
        11 | 12 => ("interpolation", in_def(&interpolated(rng, 3))),
        13 => ("unicode", unicode_program(rng)),
        14 => ("long line", long_line(rng)),
        _ => {
            // A generated string inside an example, then edited.
            let base = rng.below(corpus.len());
            let mut text = corpus[base].clone();
            let at = rng.range(text.len()).start;
            let at = (0..=at).rev().find(|&i| text.is_char_boundary(i)).unwrap();
            let piece = if rng.below(2) == 0 {
                block_text(rng)
            } else {
                interpolated(rng, 2)
            };
            text.insert_str(at, &piece);
            ("mutated example with text", mutate(rng, &text, tabs))
        }
    };
    (kind, text)
}

/// An environment number, decimal or `0x...`; unset or empty is `None`, and an
/// unparsable one fails the run rather than silently using the default.
fn env_number(name: &str) -> Option<u64> {
    let value = std::env::var(name).ok().filter(|v| !v.is_empty())?;
    let parsed = match value.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => value.parse(),
    };
    Some(parsed.unwrap_or_else(|_| panic!("{name}={value:?} is not a number")))
}

/// `FUZZ_SEED`: a number, or `random` for one taken from the clock.
fn seed() -> u64 {
    if std::env::var("FUZZ_SEED").is_ok_and(|v| v == "random") {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(1, |d| d.as_nanos() as u64);
        // A zero state would stay zero.
        return nanos | 1;
    }
    env_number("FUZZ_SEED").unwrap_or(SEED)
}

/// `FUZZ_DUMP`: a path to write each parsed case's input to, before parsing.
fn dump_path() -> Option<PathBuf> {
    let path = std::env::var_os("FUZZ_DUMP").filter(|path| !path.is_empty())?;
    Some(PathBuf::from(path))
}

/// How many spans started or ended inside a character, which is a known bug
/// (`"" """ℕ`: the parse error's label takes one byte of the `ℕ`); the run
/// reports the count unless `FUZZ_KNOWN_BUGS=1`, which fails on the first.
static INSIDE_CHARACTER: AtomicUsize = AtomicUsize::new(0);

/// A span is a range of `text`, on character boundaries.
fn check_span(text: &str, start: u32, end: u32, what: &str) -> Result<(), String> {
    let (start, end) = (start as usize, end as usize);
    if start > end || end > text.len() {
        return Err(format!(
            "{what} spans {start}..{end} in a text of {} bytes",
            text.len()
        ));
    }
    if !text.is_char_boundary(start) || !text.is_char_boundary(end) {
        if known_bugs() {
            return Err(format!("{what} spans {start}..{end}, inside a character"));
        }
        INSIDE_CHARACTER.fetch_add(1, Ordering::Relaxed);
    }
    Ok(())
}

/// How many cases had a declaration that didn't lex overlapping a token, a
/// known bug (see [`is_known_round_trip_failure`]).
static UNLEXED_OVERLAPS: AtomicUsize = AtomicUsize::new(0);

/// A declaration that fails to lex has its text taken as the range from its
/// start to the next line at column 0. In a `"""` text that fails to lex, a
/// line of the text at column 0 (`x := """` / `${` / `"""`, each on its own
/// line) is taken for the next declaration, and the range ends inside the
/// text. `check_round_trip` says "the declaration that didn't lex at byte N
/// overlaps a token or a comment". Reported at the end of the run, and
/// failing under `FUZZ_KNOWN_BUGS=1`.
fn is_known_round_trip_failure(problem: &str) -> bool {
    problem.contains("the declaration that didn't lex") && problem.contains("overlaps")
}

/// The lexical errors the cases got, by message, to show what keeps an input
/// from reaching the parser.
static LEX_FAILURES: std::sync::Mutex<std::collections::BTreeMap<String, usize>> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

/// `FUZZ_KNOWN_BUGS=1`: fail on what fails today.
fn known_bugs() -> bool {
    std::env::var("FUZZ_KNOWN_BUGS").is_ok_and(|v| v == "1")
}

fn check_diagnostic(text: &str, diagnostic: &Diagnostic) -> Result<(), String> {
    for label in &diagnostic.labels {
        let what = format!("a label of {}", diagnostic.code);
        check_span(text, label.span.start, label.span.end, &what)?;
    }
    Ok(())
}

/// The lexer's two entry points agree, and the tokens are in order within
/// the text.
fn check_lexing(text: &str, file: stitchwort_syntax::FileId) -> Result<bool, String> {
    let plain = lex(file, text);
    let rich = lex_with_trivia(file, text);
    match (plain, rich) {
        (Ok(tokens), Ok(lexed)) => {
            if tokens.len() != lexed.tokens.len() {
                return Err(format!(
                    "lex found {} tokens, lex_with_trivia {}",
                    tokens.len(),
                    lexed.tokens.len()
                ));
            }
            if lexed.trivia.len() != lexed.tokens.len() {
                return Err(format!(
                    "{} trivia entries for {} tokens",
                    lexed.trivia.len(),
                    lexed.tokens.len()
                ));
            }
            let mut end = 0;
            for (i, (a, b)) in tokens.iter().zip(&lexed.tokens).enumerate() {
                if a.tok != b.tok || a.span != b.span {
                    return Err(format!("lex and lex_with_trivia differ at token {i}"));
                }
                let what = format!("token {i}");
                check_span(text, a.span.start, a.span.end, &what)?;
                if (a.span.start as usize) < end {
                    return Err(format!("token {i} starts before the one before ends"));
                }
                end = a.span.end as usize;
            }
            for bar in &lexed.bars {
                check_span(text, bar.start, bar.end, "a doc comment")?;
            }
            Ok(true)
        }
        (Err(a), Err(b)) => {
            check_diagnostic(text, &a)?;
            check_diagnostic(text, &b)?;
            if a.code != b.code {
                return Err(format!(
                    "lex fails with {}, lex_with_trivia with {}",
                    a.code, b.code
                ));
            }
            if let Ok(mut why) = LEX_FAILURES.lock() {
                *why.entry(a.message.chars().take(60).collect()).or_default() += 1;
            }
            Ok(false)
        }
        (Ok(_), Err(e)) => Err(format!("lex succeeds, lex_with_trivia fails: {}", e.code)),
        (Err(e), Ok(_)) => Err(format!("lex fails ({}), lex_with_trivia succeeds", e.code)),
    }
}

/// Every node's tokens are within its parent's, and its children follow one
/// another. Iterative: the tree may be deep.
fn check_nesting(tree: &SyntaxFile) -> Result<(), String> {
    let mut stack: Vec<Node<'_>> = tree.decls().collect();
    while let Some(node) = stack.pop() {
        let parent = node.token_range();
        let mut at = parent.start;
        for child in node.children() {
            match child {
                Element::Node(child) => {
                    let range = child.token_range();
                    if range.start < at || range.end > parent.end {
                        return Err(format!(
                            "a {:?} node's tokens {range:?} are not within its parent's {parent:?}",
                            child.kind()
                        ));
                    }
                    at = range.end;
                    stack.push(child);
                }
                Element::Leaf(leaf) => {
                    if leaf.index() < at || leaf.index() >= parent.end {
                        return Err(format!(
                            "token {} is out of order in a {:?} node of {parent:?}",
                            leaf.index(),
                            node.kind()
                        ));
                    }
                    at = leaf.index() + 1;
                }
            }
        }
    }
    Ok(())
}

/// What a case found out: whether it lexed and whether it parsed without
/// errors.
struct Outcome {
    lexed: bool,
    accepted: bool,
}

/// Lexes and parses `text` as the driver does, and checks the invariants in
/// the file's comment. `Err` is a violated invariant.
fn run_case(text: &str) -> Result<Outcome, String> {
    let mut sources = SourceMap::new();
    let file = sources.add("<fuzz>", text);
    let lexed = check_lexing(text, file)?;
    // What the driver calls: it lexes and parses, and returns a module,
    // diagnostics, and the lossless tree the module was lowered from.
    let (_, errors, tree) = parse_module_and_tree(file, text, DEFAULT_STACK);
    for error in &errors {
        check_diagnostic(text, error)?;
    }
    let misnested = tree.stats().misnested;
    if misnested > 0 {
        return Err(format!("the marks of {misnested} declarations didn't nest"));
    }
    if let Err(problem) = tree.check_round_trip(text) {
        if is_known_round_trip_failure(&problem) && !known_bugs() {
            UNLEXED_OVERLAPS.fetch_add(1, Ordering::Relaxed);
        } else {
            return Err(format!("the lossless tree: {problem}"));
        }
    }
    check_nesting(&tree)?;
    Ok(Outcome {
        lexed,
        accepted: errors.is_empty(),
    })
}

/// [`run_case`] on a thread of its own with a time limit. A case over the
/// limit leaves its thread running: the process ends with the test.
fn run_limited(text: &str, limit: Duration) -> Result<Outcome, String> {
    let (send, receive) = mpsc::channel();
    let owned = text.to_string();
    std::thread::Builder::new()
        .name("fuzz case".into())
        .stack_size(CASE_STACK)
        .spawn(move || {
            let result = catch_unwind(AssertUnwindSafe(|| run_case(&owned)));
            let _ = send.send(result);
        })
        .expect("can spawn a case's thread");
    match receive.recv_timeout(limit) {
        Ok(Ok(result)) => result,
        Ok(Err(_)) => Err("the lexer or parser panicked".to_string()),
        Err(_) => Err(format!("no result within {limit:?}")),
    }
}

/// `FUZZ_FILE=<path>`: checks that one file with the same invariants, to
/// minimise a failing input by hand. Does nothing without it.
#[test]
fn a_named_input_holds_the_invariants() {
    let Some(path) = std::env::var_os("FUZZ_FILE").filter(|p| !p.is_empty()) else {
        return;
    };
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("can't read {}: {e}", Path::new(&path).display()));
    let limit = Duration::from_secs(env_number("FUZZ_TIMEOUT_SECS").unwrap_or(TIMEOUT_SECS));
    if let Err(problem) = run_limited(&text, limit) {
        panic!("{problem}, for input:\n  {}", text.escape_debug());
    }
}

#[test]
fn the_lexer_and_parser_never_panic() {
    let cases = env_number("FUZZ_CASES").unwrap_or(CASES);
    let seed = seed();
    let only = env_number("FUZZ_CASE");
    let limit = Duration::from_secs(env_number("FUZZ_TIMEOUT_SECS").unwrap_or(TIMEOUT_SECS));
    match only {
        Some(only) => eprintln!("fuzz syntax: case {only} (0-based), seed {seed:#x}"),
        None => eprintln!("fuzz syntax: {cases} cases, seed {seed:#x}"),
    }
    let dump = dump_path();
    let corpus = read_corpus();
    let mut rng = Rng(seed);
    let (mut lexed, mut accepted, mut run) = (0, 0, 0);
    let mut kinds: std::collections::BTreeMap<&str, (u32, u32)> = Default::default();
    // Reaching case n from the seed means generating every case before it;
    // only the selected one is run.
    let last = only.map_or(cases, |only| only.saturating_add(1));
    for case in 0..last {
        let state = rng.0;
        let (kind, text) = generate(&mut rng, &corpus);
        if only.is_some_and(|only| case != only) {
            continue;
        }
        if let Some(path) = &dump {
            std::fs::write(path, &text).unwrap_or_else(|e| {
                panic!(
                    "can't write FUZZ_DUMP={} for case {case}: {e}",
                    path.display()
                )
            });
        }
        if only.is_some() {
            print!("{text}");
            std::io::stdout()
                .flush()
                .unwrap_or_else(|e| panic!("can't print case {case}: {e}"));
        }
        match run_limited(&text, limit) {
            Ok(outcome) => {
                run += 1;
                lexed += u64::from(outcome.lexed);
                accepted += u64::from(outcome.accepted);
                let entry = kinds.entry(kind).or_default();
                entry.0 += 1;
                entry.1 += u32::from(outcome.lexed);
            }
            Err(problem) => panic!(
                "case {case} ({kind}; seed {seed:#x}, rng state {state:#x}): {problem}, \
                 for input:\n  {}\nReproduce: FUZZ_SEED={seed:#x} FUZZ_CASE={case}",
                text.escape_debug()
            ),
        }
    }
    if only.is_none() {
        let by_kind: Vec<String> = kinds
            .iter()
            .map(|(kind, (n, ok))| format!("{kind}: {ok}/{n}"))
            .collect();
        eprintln!(
            "fuzz syntax: {lexed} of {run} lexed, {accepted} parsed without errors; \
             lexed per kind: {}",
            by_kind.join(", ")
        );
        let inside = INSIDE_CHARACTER.load(Ordering::Relaxed);
        if let Ok(why) = LEX_FAILURES.lock() {
            let mut top: Vec<_> = why.iter().collect();
            top.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
            for (message, n) in top.into_iter().take(8) {
                eprintln!("fuzz syntax: lex failure x{n}: {message}");
            }
        }
        let overlaps = UNLEXED_OVERLAPS.load(Ordering::Relaxed);
        if overlaps > 0 {
            eprintln!(
                "fuzz syntax: known bug: {overlaps} cases with an unlexed declaration \
                 overlapping a token"
            );
        }
        if inside > 0 {
            eprintln!("fuzz syntax: known bug: {inside} spans started or ended inside a character");
        }
        // Sanity check that the generators aren't only producing nonsense:
        // most inputs should reach the parser.
        assert!(accepted > 0, "no random input parsed");
        assert!(
            cases < 1_000 || lexed * 2 > run,
            "under half the inputs lex ({lexed} of {run}), so the parser sees too little"
        );
    }
}
