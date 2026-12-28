//! Shared by the session tests.

use std::path::Path;
use std::sync::Arc;

use serde_json::{Value, json};
use stitchwort_driver::check_cache::share_library_entries;
use stitchwort_driver::driver::{
    LibraryReader, TestCacheTurn, fill_library_cache, test_std_cache_dir,
};
use stitchwort_lsp::{Inline, Memory, MemoryProject, Options};

/// The stack of these tests' sessions and of the threads they run on: the
/// command line's, which the server has too. An entry of the check cache is
/// keyed by it, so with another these tests would need a check of the whole
/// library of their own.
pub const STACK: usize = 64 * 1024 * 1024;

/// A project source whose checks replay the standard library from the test
/// std cache (docs/testing.md, "The test std cache") instead of checking it
/// from source in every test. The library's entries are links to those that
/// the command line's server tests share (`lsp-check-cache`), which `task
/// test:warm` and nextest's setup step fill; the first test to run fills it
/// where neither has, and the others wait for that.
pub fn cached_memory(stack: usize) -> Arc<Memory> {
    static FILLED: std::sync::Once = std::sync::Once::new();
    let dir = test_std_cache_dir(stack).join("lsp");
    FILLED.call_once(|| {
        let turn = TestCacheTurn::take(&dir);
        if turn.is_filling() {
            let shared = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lsp-check-cache");
            fill_library_cache(&shared, stack, LibraryReader::Editor).unwrap();
            share_library_entries(&shared, &dir).unwrap();
            let text = "namespace Demo\n\ndef one: Nat := 1\n";
            let memory = Arc::new(Memory::with_cache(dir.clone()));
            memory.add(MemoryProject {
                root: "/memory/proj".into(),
                sources: vec!["src".into()],
                files: Arc::new([("src/Demo.sw".to_string(), text.to_string())].into()),
            });
            // What a first open makes beside those entries, on a thread with
            // the stack that the session is for.
            (std::thread::Builder::new().stack_size(stack))
                .spawn(move || fill(text, memory, stack))
                .unwrap()
                .join()
                .unwrap();
            turn.finish();
        }
    });
    Arc::new(Memory::with_cache(dir))
}

/// The playground's library bundle, made as [`stitchwort_lsp::library_bundle`]
/// makes it but from the entries of [`cached_memory`], where that checks the
/// whole library: the same entries under the same keys, those that aren't
/// rewritten 7 bytes longer each. It is made once per build: the bytes are kept in the test std cache's
/// folder, whose marker holds the build's fingerprint, so a change to the
/// compiler makes the next run make the bundle again, and so check that it
/// loads.
pub fn cached_bundle(options: &Options, stack: usize) -> Vec<u8> {
    let _ = cached_memory(stack);
    let entries = test_std_cache_dir(stack).join("lsp");
    let dir = test_std_cache_dir(stack).join("lsp-bundle");
    let file = dir.join("std.cache");
    let turn = TestCacheTurn::take(&dir);
    if !turn.is_filling()
        && let Ok(bytes) = std::fs::read(&file)
    {
        return bytes;
    }
    let (bytes, summary) = stitchwort_lsp::library_bundle_from(options, Some(&entries)).unwrap();
    eprintln!("made the library bundle: {summary}");
    if turn.is_filling() {
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(&file, &bytes).unwrap();
        turn.finish();
    }
    bytes
}

fn fill(text: &str, memory: Arc<Memory>, stack: usize) {
    let mut server = Inline::new(Options::new(stack), memory).unwrap();
    for message in [
        json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"capabilities": {}}}),
        json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}),
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            "uri": "file:///memory/proj/src/Demo.sw", "languageId": "stitchwort", "version": 1, "text": text,
        }}}),
    ] {
        server.receive(&message.to_string());
    }
    while server.tick().1 {}
}

/// A program whose or-patterns bind `size` (two alternatives, then three)
/// and a proof whose `same` has a different type in each alternative
/// (SW-4250, D3694).
pub const OR_BINDING: &str = "namespace Demo

type Shape = | Circle (radius: Nat) | Square (side: Nat) | Dot (r: Nat)

def size: Shape → Nat
  | Circle size | Square size => size + 1
  | Dot _ => 0

def three: Shape → Nat
  | Circle n | Square n | Dot n => n + 1

def level (text: Text): Nat := if text == \"&&\" || text == \"∧\" then 5 else 4

theorem andLevel ∀ (text: Text)
    (spelt: text = \"&&\" ∨ text = \"∧\")
    : level text = 5 :=
  match spelt with
    | Inl same | Inr same => rewrite same
";

/// An or-pattern name a `let` in the arm's body shadows (SW-4296).
pub const OR_SHADOW: &str = "namespace Demo

type Shape = | Circle (radius: Nat) | Square (side: Nat)

def shadowed: Shape → Nat
  | Circle size | Square size =>
    let size := True
    if size then 1 else 0
";

/// A proof whose alternatives are written over several lines (SW-4296).
pub const OR_LINES: &str = "namespace Demo

def level (text: Text): Nat := if text == \"&&\" || text == \"∧\" then 5 else 4

theorem andLevel ∀ (text: Text)
    (spelt: text = \"&&\" ∨ text = \"∧\")
    : level text = 5 :=
  match spelt with
    | Inl
        same | Inr
        same => rewrite same
";

/// The position `delta` characters into the `nth` `needle` of `text`.
pub fn position_in(text: &str, needle: &str, nth: usize, delta: usize) -> Value {
    let start = text.match_indices(needle).nth(nth).expect("in the text").0 + delta;
    let before = &text[..start];
    let line = before.matches('\n').count();
    let character = before.rsplit('\n').next().unwrap_or("").chars().count();
    json!({"line": line, "character": character})
}

pub fn locations(found: &Value) -> Vec<(u64, u64)> {
    let list: Vec<&Value> = match found {
        Value::Array(items) => items.iter().collect(),
        Value::Null => Vec::new(),
        one => vec![one],
    };
    let mut out: Vec<(u64, u64)> = list
        .iter()
        .map(|l| {
            let start = &l["range"]["start"];
            (
                start["line"].as_u64().unwrap(),
                start["character"].as_u64().unwrap(),
            )
        })
        .collect();
    out.sort();
    out
}

/// Where `needle`'s `nth` occurrence starts, as (line, character).
pub fn start_of(text: &str, needle: &str, nth: usize) -> (u64, u64) {
    let p = position_in(text, needle, nth, 0);
    (
        p["line"].as_u64().unwrap(),
        p["character"].as_u64().unwrap(),
    )
}

/// The binder `name` inside the `nth` `alternative` text, as (line, character).
pub fn binder_in(alternative: &str, name: &str) -> (u64, u64) {
    let (line, character) = start_of(OR_BINDING, alternative, 0);
    (line, character + alternative.find(name).unwrap() as u64)
}

/// The three kinds of name: two alternatives in a program, three, and the
/// proof's, each with its use in the body.
/// A use's snippet, its name, and the name's bindings in order.
pub type OrName = (&'static str, &'static str, Vec<(u64, u64)>);

pub fn or_names() -> Vec<OrName> {
    vec![
        (
            "size + 1",
            "size",
            vec![
                binder_in("Circle size", "size"),
                binder_in("Square size", "size"),
            ],
        ),
        (
            "n + 1",
            "n",
            vec![
                binder_in("Circle n |", "n"),
                binder_in("Square n |", "n"),
                binder_in("Dot n =>", "n"),
            ],
        ),
        (
            "rewrite same",
            "same",
            vec![binder_in("Inl same", "same"), binder_in("Inr same", "same")],
        ),
    ]
}

/// Where the use `use_of` (a snippet starting at or before the name) has `name`.
pub fn use_at(use_of: &str, name: &str) -> (u64, u64) {
    let (line, character) = start_of(OR_BINDING, use_of, 0);
    (line, character + use_of.find(name).unwrap() as u64)
}
