//! The syntax fuzzer's input generators, shared by the formatter's fuzz test
//! (SW-7047): mutated example programs, token soup, `"""` texts, `"…${…}…"`
//! interpolations, non-ASCII programs and long lines, from a seeded stream.
//! A test binary includes this file with `#[path = "…/fuzz_gen.rs"] mod
//! fuzz_gen;` (as `repo_files.rs` is shared); it is test code only.
#![allow(dead_code)]

use std::ops::Range;
use std::path::{Path, PathBuf};

/// A mutated example can grow a lot when ranges are duplicated; the parser
/// doesn't need more than this to be exercised.
pub const MAX_LEN: usize = 64 * 1024;
/// The punctuation, keywords and whitespace an edit may insert.
pub const TOKENS: &[&str] = &[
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
pub const LEX_ERRORS: &[&str] = &[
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

/// `ℕ` is here on purpose: names are ASCII, so it is a lexical error (with
/// a hint to write `Nat`), as the entries of `LEX_ERRORS` are; `soup` swaps
/// it for `x` in the three cases in four that are meant to lex.
pub const IDENTS: &[&str] = &["x", "y", "foo", "Nat", "List", "map", "_", "x'", "ℕ"];
pub const NUMBERS: &[&str] = &["0", "1", "42", "999999999999999999999999"];
pub const LITERALS: &[&str] = &[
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
pub const UNICODE: &[&str] = &[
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
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }

    /// A possibly empty range within `len`, with both ends chosen uniformly.
    pub fn range(&mut self, len: usize) -> Range<usize> {
        if len == 0 {
            return 0..0;
        }
        let a = self.below(len + 1);
        let b = self.below(len + 1);
        a.min(b)..a.max(b)
    }
}

/// The example programs, in a fixed order. `only` keeps the files whose path
/// contains it.
pub fn read_corpus(only: Option<&str>) -> Vec<String> {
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
            if only.is_some_and(|only| !file.to_string_lossy().contains(only)) {
                continue;
            }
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
pub fn swap_ranges(chars: &mut Vec<char>, rng: &mut Rng) {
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
pub fn token(rng: &mut Rng, tabs: bool) -> &'static str {
    let token = rng.pick(TOKENS);
    if token == "\t" && !tabs { " " } else { token }
}

/// `edits` is how many mutations to apply.
pub fn mutate(rng: &mut Rng, base: &str, edits: usize, tabs: bool) -> String {
    // Working on chars keeps every intermediate string valid UTF-8, even when
    // an edit lands in the middle of a multi-byte character.
    let mut chars: Vec<char> = base.chars().collect();
    for _ in 0..edits {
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

pub fn soup(rng: &mut Rng, tabs: bool) -> String {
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
pub const BLOCK_PIECES: &[&str] = &[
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
pub const CLEAN_BLOCK_PIECES: &[&str] = &[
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

/// More pieces of a `"""` text that don't lex (SW-1875, SW-7046), which
/// test the recovery from a failed declaration:
/// - a `}` inside a literal inside a `${…}`: the lexer's two scanners for
///   where such a hole ends disagree (F7 of docs/reviews/code-review-syntax.md);
/// - a hole that isn't closed.
pub const KNOWN_BUG_PIECES: &[&str] = &[
    "${ \"}\" }",
    "${ '}' }",
    "${ \"a${ \"}\" }b\" }",
    "${",
    "${ x",
];

/// A `"""` text: an opening line, lines of pieces at assorted indentations
/// (mixed tabs and spaces, blank lines), and usually a closing delimiter
/// that may share a line with text or be missing.
pub fn block_text(rng: &mut Rng) -> String {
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
pub fn interpolated(rng: &mut Rng, depth: usize) -> String {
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
pub fn unicode_program(rng: &mut Rng) -> String {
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
pub fn long_line(rng: &mut Rng) -> String {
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
pub fn in_def(body: &str) -> String {
    format!("def x := {body}\n")
}

/// How `generate` retries a mutated example, for a test that needs most
/// cases to be programs that parse (the formatter's).
pub struct Retry<'a> {
    /// How many times a mutated example is regenerated, with fewer edits each
    /// time, until `accept` holds; the last try is kept if none does.
    pub attempts: usize,
    pub accept: &'a dyn Fn(&str) -> bool,
    /// Applied to every case's text, with the attempt number (0 for the
    /// kinds that aren't retried), so a test can add to it (comments).
    pub post: &'a dyn Fn(&mut Rng, &str, usize) -> String,
}

/// The case's input, and the kind of generator that made it. Without `retry`
/// a mutated example has one to four edits and is kept as it is; with it, a
/// mutation that doesn't parse is redone from the same stream with fewer
/// edits, so a case is still a function of the seed and its index alone.
pub fn generate(rng: &mut Rng, corpus: &[String], retry: Option<&Retry>) -> (&'static str, String) {
    // One case in eight may contain tabs, which the lexer refuses wherever
    // they are.
    let tabs = rng.below(8) == 0;
    let mutated = |rng: &mut Rng, base: &str| match retry {
        None => {
            let edits = 1 + rng.below(4);
            mutate(rng, base, edits, tabs)
        }
        Some(retry) => {
            let mut text = String::new();
            for attempt in 0..retry.attempts {
                let edits = 1 + rng.below(4 - attempt / 2);
                text = mutate(rng, base, edits, tabs);
                text = (retry.post)(rng, &text, attempt);
                if (retry.accept)(&text) {
                    break;
                }
            }
            text
        }
    };
    let (kind, text) = match rng.below(16) {
        0..=5 => {
            let base = rng.below(corpus.len());
            ("mutated example", mutated(rng, &corpus[base]))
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
            ("mutated example with text", mutated(rng, &text))
        }
    };
    let mutates = kind.starts_with("mutated");
    match retry {
        Some(retry) if !mutates => {
            let text = (retry.post)(rng, &text, 0);
            (kind, text)
        }
        _ => (kind, text),
    }
}
