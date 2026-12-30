//! The calls a comprehension's hover shows are source a person can paste
//! in its place: each comprehension of the accepted examples, replaced by
//! its expansion, gives every definition the hash it had (as the lowering
//! builds the same term).

use std::collections::BTreeMap;

use stitchwort_driver::at;
use stitchwort_driver::comprehension_hover::expansions;
use stitchwort_driver::declhash::DeclHash;
use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_driver::live::{LiveProject, Place, Progress};
use stitchwort_syntax::Severity;

const STACK: usize = 16 * 1024 * 1024;
const CONFIG: &str = "{}";

fn hashes(source: &str) -> BTreeMap<String, DeclHash> {
    let mut session = Session::navigable_for_stack(STACK);
    session.use_test_std_cache();
    let source = format!("namespace Demo\n\n{source}");
    let files = BTreeMap::from([("src/Demo.sw".to_string(), source.clone())]);
    let mut live = LiveProject::new(session, "hover", Some(CONFIG.to_string()), files);
    while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
    let errors: Vec<_> = (live.answers().values())
        .flat_map(|file| file.diagnostics.iter())
        .filter(|d| d.severity == Severity::Error)
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(errors.is_empty(), "{errors:?}\n{source}");
    (live.declaration_hashes().into_iter())
        .map(|d| (d.name.clone(), d))
        .collect()
}

fn pasted(text: &str) -> String {
    let mut out = text.to_string();
    for (range, calls) in expansions(text).into_iter().rev() {
        out.replace_range(range, &calls);
    }
    out
}

fn same_hashes(text: &str) {
    let expanded = pasted(text);
    assert_ne!(expanded, text);
    let (before, after) = (hashes(text), hashes(&expanded));
    let moved: Vec<&String> = before
        .iter()
        .filter(|(name, d)| after.get(*name).is_none_or(|a| a.hash != d.hash))
        .map(|(name, _)| name)
        .collect();
    assert!(moved.is_empty(), "{moved:?} moved in\n{expanded}");
}

#[test]
fn a_some_generator_before_a_guard_and_a_let_expand_to_the_same_term() {
    with_stack(STACK, || {
        same_hashes(
            "import Std (List, Nat, Option, Pair)\n\n\
             def a (items: List (Option Nat)): List (Pair Nat Nat) :=\n  \
             [for some (Some x) in items, if x > 1, y in 0 ..< x => (x, y)]\n\n\
             def b (n: Nat): List Nat :=\n  \
             [for a in 1 ..= n, let c := a + 1, if c <= n, let d := c + a => d]\n",
        );
    })
}

#[test]
fn the_accepted_examples_expand_to_the_same_terms() {
    with_stack(STACK, || {
        for name in [
            "comprehension",
            "comprehension-some-total",
            "comprehension-abilities",
            "comprehension-spread",
        ] {
            let path = format!(
                "{}/../../examples/accept/{name}.sw",
                env!("CARGO_MANIFEST_DIR")
            );
            let text = std::fs::read_to_string(&path).expect("example");
            let text = text
                .lines()
                .filter(|l| !l.starts_with("-- expect"))
                .collect::<Vec<_>>()
                .join("\n");
            same_hashes(&text);
        }
    })
}

/// A source that isn't a list is shown read through its `toList`, a name or
/// any other expression (SW-5654), of the program's own container types too;
/// one whose type only stands for a list is shown as written (SW-9132).
#[test]
fn a_container_is_read_through_its_to_list() {
    const TEXT: &str = "namespace Demo

import Std (List, Map, Nat, NonEmptyList, Text, ToList)

type Rota = { names: NonEmptyList Nat }

def a (xs: NonEmptyList Nat) (ys: List Nat): List Nat := [for x in xs, y in ys => x + y]

def b (rota: Rota) (ages: Map Text Nat): List Nat := [for x in rota.names, (_, n) in ages => x + n]

def c (xs: NonEmptyList Nat): List Nat := [for n in xs.reverse => n]

type Shelf = { books: List Nat }

instance Shelf.instToList: ToList Shelf Nat := { toList = .books }

type Row = List Nat

def d (shelf: Shelf) (row: Row): List Nat := [for x in shelf, y in row => x + y]

def e (make: Nat -> Shelf): List Nat := [for x in (make 1) => x]
";
    with_stack(STACK, || {
        let mut session = Session::editor_for_stack(STACK);
        session.use_test_std_cache();
        let files = BTreeMap::from([("src/Demo.sw".to_string(), TEXT.to_string())]);
        let mut live = LiveProject::new(session, "hover", Some(CONFIG.to_string()), files);
        while let Progress::Checked { .. } = live.step().expect("not cancelled") {}
        let answers = live.answers();
        let place = Place::Program("src/Demo.sw".to_string());
        let file = &answers[&place];
        assert!(file.diagnostics.is_empty(), "{:?}", file.diagnostics);
        let shown: Vec<String> = (TEXT.match_indices("[for"))
            .map(|(offset, _)| {
                let (line, column) = at::position_at(TEXT, offset + 2);
                at::hover_at(file, &place, Some(TEXT), line, column, None)
                    .expect("a hover")
                    .markdown
            })
            .collect();
        for (hover, calls) in shown.iter().zip([
            ["Std.List.flatMap (xs.toList) (x", "Std.List.map (ys) (y"],
            [
                "Std.List.flatMap ((rota.names).toList) (x",
                "Std.List.map (ages.toList) (",
            ],
            ["Std.List.map ((xs.reverse).toList) (n", ""],
            [
                "Std.List.flatMap (shelf.toList) (x",
                "Std.List.map (row) (y",
            ],
            ["Std.List.map (((make 1)).toList) (x", ""],
        ]) {
            assert!(calls.iter().all(|call| hover.contains(call)), "{hover}");
        }
    })
}
