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

use std::io::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::sync::mpsc;
use std::time::Duration;

#[path = "../support/fuzz_gen.rs"]
mod fuzz_gen;

use fuzz_gen::{Rng, generate, read_corpus};
use stitchwort_syntax::tree::{Element, Node, SyntaxFile};
use stitchwort_syntax::{
    DEFAULT_STACK, Diagnostic, SourceMap, lex, lex_with_trivia, parse_module_and_tree,
};

/// Each case is one lex-and-parse. 20,000 keeps the release run to a few
/// seconds; set `FUZZ_CASES` for a longer run.
const CASES: u64 = 20_000;
const SEED: u64 = 0x9e37_79b9_7f4a_7c15;
const TIMEOUT_SECS: u64 = 20;
/// The stack of a case's thread: the parser's own budget and room for the
/// checks.
const CASE_STACK: usize = DEFAULT_STACK + 8 * 1024 * 1024;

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
        return Err(format!("{what} spans {start}..{end}, inside a character"));
    }
    Ok(())
}

/// The lexical errors the cases got, by message, to show what keeps an input
/// from reaching the parser.
static LEX_FAILURES: std::sync::Mutex<std::collections::BTreeMap<String, usize>> =
    std::sync::Mutex::new(std::collections::BTreeMap::new());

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
        return Err(format!("the lossless tree: {problem}"));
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
    let corpus = read_corpus(None);
    let mut rng = Rng(seed);
    let (mut lexed, mut accepted, mut run) = (0, 0, 0);
    let mut kinds: std::collections::BTreeMap<&str, (u32, u32)> = Default::default();
    // Reaching case n from the seed means generating every case before it;
    // only the selected one is run.
    let last = only.map_or(cases, |only| only.saturating_add(1));
    for case in 0..last {
        let state = rng.0;
        let (kind, text) = generate(&mut rng, &corpus, None);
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
        if let Ok(why) = LEX_FAILURES.lock() {
            let mut top: Vec<_> = why.iter().collect();
            top.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
            for (message, n) in top.into_iter().take(8) {
                eprintln!("fuzz syntax: lex failure x{n}: {message}");
            }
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
