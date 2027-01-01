//! Checking a project: namespaces in canonical order, each with its
//! dependencies in scope (docs/proposals/multi-file.md §4, §12). Sources are
//! in memory.

use crate::diagnostics::error_codes as codes;
use std::collections::{BTreeMap, BTreeSet};

use stitchwort_core::hash::{ContentHash, data_hash, def_hash};
use stitchwort_core::{DataId, DefId};
use stitchwort_driver::driver::{Cache, Outcome, Session};
use stitchwort_driver::project::{
    Entry, Files, Loaded, MemoryFiles, Target, parse_config, project_sources,
};
use stitchwort_syntax::{Diagnostic, Severity};

use crate::temp_folder::TempFolder;

fn owned(files: &[(&str, &str)]) -> Vec<(String, String)> {
    files
        .iter()
        .map(|(path, text)| (path.to_string(), text.to_string()))
        .collect()
}

fn load_target(
    files: &[(&str, &str)],
    target: &Target,
) -> (Session, Result<Loaded, Vec<Diagnostic>>) {
    let mut session = Session::new();
    let result = session.load_project_sources("proj", owned(files), target);
    (session, result)
}

fn load(files: &[(&str, &str)]) -> Session {
    let (session, result) = load_target(files, &Target::Everything);
    if let Err(errors) = result {
        panic!("{errors:#?}");
    }
    session
}

fn errors(files: &[(&str, &str)]) -> Vec<Diagnostic> {
    let (_, result) = load_target(files, &Target::Everything);
    result
        .err()
        .expect("should be refused")
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

fn passes(session: &Session) {
    let results = session.run_tests(&Cache::disabled());
    assert!(!results.is_empty());
    for result in &results {
        assert_eq!(result.outcome, Outcome::Passed, "{}", result.name);
    }
}

fn def_hash_of(session: &Session, path: &str) -> ContentHash {
    let g = &session.elab.ev();
    let id = g
        .env
        .defs()
        .iter()
        .position(|d| &**d.path() == path)
        .unwrap_or_else(|| panic!("no definition `{path}`"));
    def_hash(g, DefId(id)).unwrap().expect("checked")
}

fn data_hash_of(session: &Session, path: &str) -> ContentHash {
    let g = &session.elab.ev();
    let id = (0..g.env.datas().len())
        .map(DataId)
        .find(|d| &**g.data(*d).path() == path)
        .unwrap_or_else(|| panic!("no type `{path}`"));
    data_hash(g, id).unwrap().expect("checked")
}

const LIB: &str = "namespace Lib

type Range = { lo: Nat, hi: Nat }

def Range.size (r: Range): Nat := r.hi + r.lo

def Range.parse (n: Nat): Range := { lo = 0, hi = n }

test \"size\" := Range.size (Range.parse 3) == 3
";

#[test]
fn two_namespaces() {
    let day = "namespace Day

import Lib (Range)

def width (r: Range): Nat := r.size

def parsed: Range := Range.parse 4

def qualified (r: Lib.Range): Nat := Lib.Range.size r

test \"width\" := width parsed == 4
test \"qualified\" := qualified parsed == 4
";
    // Whatever order the files are given in.
    let (session, loaded) = load_target(&[("day.sw", day), ("lib.sw", LIB)], &Target::Everything);
    let loaded = loaded.unwrap_or_else(|e| panic!("{e:#?}"));
    assert_eq!(loaded.checked, ["Lib", "Day"]);
    passes(&session);
    let tests: Vec<(&str, &str)> = session
        .elab
        .tests()
        .iter()
        .map(|t| (t.namespace.as_str(), t.name.as_str()))
        .collect();
    assert_eq!(
        tests,
        [("Lib", "size"), ("Day", "width"), ("Day", "qualified")]
    );
}

#[test]
fn qualified_use_without_import() {
    let day = "namespace Day\n\ntest \"f\" := Lib.f 1 == 2\n";
    let lib = "namespace Lib\n\ndef f (n: Nat): Nat := n + 1\n";
    passes(&load(&[("day.sw", day), ("lib.sw", lib)]));
}

/// A name's first part is a project qualifier when the project's namespace
/// list says so (a namespace, or the start of one), the same for finding
/// dependencies and for checking (SW-6319): `Geo` is no namespace itself,
/// only the start of `Geo.Shapes`, and `Day.Sub`, with a nonempty root,
/// still reaches it.
#[test]
fn a_qualifier_that_only_starts_a_namespace_resolves() {
    let shapes = "namespace Geo.Shapes\n\ndef f (n: Nat): Nat := n + 1\n";
    let day = "namespace Day\n\ntest \"f\" := Geo.Shapes.f 1 == 2\n";
    let sub = "namespace Day.Sub\n\ntest \"f\" := Geo.Shapes.f 1 == 2\n";
    passes(&load(&[
        ("day.sw", day),
        ("sub.sw", sub),
        ("shapes.sw", shapes),
    ]));
}

#[test]
fn dot_notation_through_a_synonym_and_a_record_field() {
    let mid = "namespace Mid

type R = Lib.Range

type Holder = { r: Lib.Range }

def mk (n: Nat): R := Lib.Range.parse n

def holder (n: Nat): Holder := { r = Lib.Range.parse n }
";
    let day = "namespace Day

import Mid (mk, holder)

test \"synonym\" := (mk 2).size == 2
test \"field\" := (holder 3).r.size == 3
";
    passes(&load(&[("day.sw", day), ("lib.sw", LIB), ("mid.sw", mid)]));
}

#[test]
fn foreign_namespace() {
    let day = |body: &str| format!("namespace Day\n\nimport Lib (Range)\n\n{body}\n");
    // A type declared in another namespace's type.
    let found = errors(&[
        ("lib.sw", LIB),
        ("day.sw", &day("type Range.Extra = { n: Nat }")),
    ]);
    assert_eq!(codes(&found), ["E-FOREIGN-NAMESPACE"]);
    assert!(
        found[0].message.contains("belongs to namespace Lib"),
        "{found:#?}"
    );
    // A qualifier that is a namespace of the project.
    let aoc = "namespace Aoc\n\ndef x: Nat := 1\n";
    let found = errors(&[
        ("aoc.sw", aoc),
        ("day.sw", "namespace Day\n\ndef Aoc.f (n: Nat): Nat := n\n"),
    ]);
    assert_eq!(codes(&found), ["E-FOREIGN-NAMESPACE"]);
    assert!(found[0].message.contains("is a namespace of the project"));
    // Its own namespace's name.
    let found = errors(&[("day.sw", "namespace Day\n\ndef Day.f (n: Nat): Nat := n\n")]);
    assert_eq!(codes(&found), ["E-FOREIGN-NAMESPACE"]);
}

/// A function for a type named as its namespace is: `Board.double` means the
/// namespace even where the type is imported, and the note's way round it, a
/// second name for the type, checks (SW-9343).
#[test]
fn a_function_for_a_type_named_as_its_namespace() {
    let board = "namespace Board\n\ntype Board = { size: Nat }\n";
    let show = |import: &str, def: &str, ty: &str| {
        let show = format!(
            "namespace Board.Show\n\n{import}\n\ndef {def} (board: {ty}): Nat := \
             board.size * 2\n\ntest \"double\" := ({{ size = 2 }}: {ty}).double == 4\n"
        );
        [("board.sw", board.to_string()), ("show.sw", show)]
    };
    for (import, def) in [
        ("import Board (Board)", "Board.double"),
        ("", "Board.double"),
        ("", "Board.Board.double"),
    ] {
        let files = show(import, def, "Board.Board");
        let files: Vec<(&str, &str)> = files.iter().map(|(f, s)| (*f, s.as_str())).collect();
        let found = errors(&files);
        let foreign = found.iter().find(|d| d.code == "E-FOREIGN-NAMESPACE");
        let notes = &foreign.expect("refused").notes;
        assert!(
            notes[0].contains("`import Board (Board as BoardType)`, and write `BoardType.double`"),
            "{def}: {notes:#?}"
        );
    }
    let import = "import Board (Board as BoardType)";
    let files = show(import, "BoardType.double", "BoardType");
    let files: Vec<(&str, &str)> = files.iter().map(|(f, s)| (*f, s.as_str())).collect();
    passes(&load(&files));
}

/// A function added to an imported type makes a namespace of the type's name
/// here, `Board.Extra.Board`. The project's `Board` is found after it as before
/// it, in a type, a body and a test (SW-9349).
#[test]
fn a_function_added_to_a_type_hides_no_namespace_of_its_name() {
    let board = "namespace Board\n\ntype Board = { side: Nat }\n\n\
                 def Board.area (b: Board): Nat := b.side * b.side\n\n\
                 def least: Nat := 1\n";
    let extra = |end: &str| {
        format!(
            "namespace Board.Extra\n\nimport Board (Board as Grid)\n\n\
             def before (b: Board.Board): Nat := b.side\n\n\
             def Grid.triple (b: Board.Board): Nat := b.side * 3\n\n\
             def after (b: Board.Board): Nat := Board.Board.area b + Board.least\n\n\
             test \"typed\" := ((b: Board.Board) => b.side) {{ side = 3 }} == 3\n\n\
             test \"area\" := Board.Board.area {{ side = 3 }} == 9\n\n\
             test \"own\" := Board.triple {{ side = 3 }} == 9\n\n\
             test \"written\" := Board.Board.triple {{ side = 3 }} == Grid.triple {{ side = 3 }}\n{end}"
        )
    };
    passes(&load(&[("board.sw", board), ("extra.sw", &extra(""))]));
    // What isn't there is said by names that are.
    let wrong = extra("\ntest \"wrong\" := Board.double { side = 3 } == 6\n");
    let found = errors(&[("board.sw", board), ("extra.sw", &wrong)]);
    assert_eq!(codes(&found), ["E-UNKNOWN-NAME"], "{found:#?}");
    let note = (found[0].notes.iter()).find(|n| n.contains("this file imports"));
    assert_eq!(
        note.expect("the other name"),
        "this file imports `Board.Board` as `Grid`: write the name it has here"
    );
}

#[test]
fn a_failed_declaration_stops_only_what_uses_it() {
    let lib = "namespace Lib\n\ndef f: Nat := True\n\ndef k: Nat := 1\n";
    let day = "namespace Day\n\nimport Lib (f, k)\n\ndef g: Nat := f\n\ntheorem gIs: g = 1 := byComputing\n\ntheorem fIs: f + 1 = 2 := byComputing\n\ndef fine: Nat := k\n\ndef wrong: Nat := False\n";
    let other = "namespace Other\n\ndef h: Nat := 1\n\ntest \"h\" := h == 1\n";
    let files = [("lib.sw", lib), ("day.sw", day), ("other.sw", other)];
    let found = errors(&files);
    // `Day` is checked: its own error is found. `g` only refers to `f`, so
    // is checked against `f`'s statement, which stands in for it (D3527);
    // the two theorems that must compute `f` wait, said once, on the
    // import (D3524).
    assert_eq!(
        codes(&found),
        ["E-TYPE-MISMATCH", "E-USES-FAILED", "E-TYPE-MISMATCH"],
        "{found:#?}"
    );
    let uses = &found[1];
    assert_eq!(
        uses.message,
        "`f` has an error, so 2 declarations here can't be checked until it's fixed"
    );
    assert_eq!(uses.notes, ["waiting for it: `gIs`, `fIs`"]);
    let day_file = uses.primary_span().unwrap().file;
    assert_eq!(found[2].primary_span().unwrap().file, day_file);
    // The independent namespace can be checked alone.
    let (session, result) = load_target(&files, &Target::Namespaces(vec!["Other".into()]));
    result.unwrap_or_else(|e| panic!("{e:#?}"));
    passes(&session);
    // Its own error is reported too.
    let broken = "namespace Other\n\ndef h: Nat := False\n";
    let found = errors(&[("lib.sw", lib), ("day.sw", day), ("other.sw", broken)]);
    assert_eq!(found.len(), 4, "{found:#?}");
}

/// SW-2943: the load says which declarations have an error and which wait
/// for one, by full name, with what each needs.
#[test]
fn the_errors_of_a_load_name_what_has_one_and_what_waits() {
    let lib = "namespace Lib\n\ndef f: Nat := True\n\ndef k: Nat := 1\n\ntheorem wrong: k = 2 := byComputing\n";
    let day = "namespace Day\n\nimport Lib (f, k)\n\ndef g: Nat := f\n\ntheorem tg: g = 1 := byComputing\n\ntest \"own\" := k == True\n\ntest \"uses g\" := g == 1\n\ntest \"fine\" := k == 1\n";
    let (session, result) = load_target(&[("lib.sw", lib), ("day.sw", day)], &Target::Everything);
    assert!(result.is_err());
    let errors = session.errors();
    let has: Vec<&str> = errors.has.iter().map(|e| e.declaration.as_str()).collect();
    assert_eq!(has, ["Lib.f", "Lib.wrong", "Day.test \"own\""]);
    assert_eq!(errors.has[0].place(), "proj/lib.sw:3:15");
    let waiting: Vec<(&str, bool, bool, String)> = (errors.waiting.iter())
        .map(|w| (w.name.as_str(), w.theorem, w.test, w.needs.describe()))
        .collect();
    // `g` and the test that calls it only refer to `f`, so are checked
    // against its statement, which stands in for it (D3527): they rely on
    // it rather than wait. `tg` must compute `f`, so waits.
    assert_eq!(
        waiting,
        [("Day.tg", true, false, "`f` (proj/lib.sw:3:15)".to_string())]
    );
    // The test with an error of its own fails without being checked; the
    // one that calls `g` is a test that relies on `f`.
    let own = (session.elab.broken_tests().iter())
        .map(|t| (t.name.as_str(), t.own))
        .collect::<Vec<_>>();
    assert_eq!(own, [("own", true)]);
    let uses_g = (session.elab.tests().iter()).find(|t| t.name == "uses g");
    assert!(uses_g.is_some_and(|t| session.elab.relies_on_goal(t.def)));
}

/// SW-8995: what a dot call was only guessed to mean is never said to be
/// needed. Without types `tree.size` may be `Box.size`, so `Tree.size` is
/// checked together with it, and `crate.length` may be `Crate.length`, so
/// that `Crate` is too.
#[test]
fn a_guessed_link_to_an_error_is_not_said_to_be_needed() {
    let sizes = "namespace Sizes\n\n\
        type Box =\n  | MkBox (n: Nat)\n\n\
        type Tree =\n  | Leaf\n  | Node (left: Tree) (right: Tree)\n\n\
        def Box.size: Box → Nat\n  | MkBox n => [Leaf].map (tree => tree.size) |> (n => \"no\")\n\n\
        def Tree.size: Tree → Nat\n  | Leaf => 0\n  \
        | Node l r => [l, r].map (tree => tree.size) |> .length\n\n\
        def leaf: Nat := Leaf.size\n";
    let crates = "namespace Crates\n\nimport Std (List)\n\n\
        type Crate =\n  | Empty\n  \
        | Holds (inner: List (List Nat)) (small: List.All (crate => crate.length ≤ 10) inner)\n\n\
        def Crate.length: Crate → Nat\n  | Empty => 0\n  | Holds _ _ => \"no\"\n";
    let base = "namespace Base\n\ntype Bad =\n  | Mk (n: Natt)\n";
    let lengths = "namespace Lengths\n\nimport Base (Bad)\n\n\
        type Box =\n  | MkBox (n: Nat)\n\n\
        type Tree =\n  | Leaf\n  | Node (left: Tree) (right: Tree)\n\n\
        def Box.length: Box → Nat\n  | MkBox n =>\n    def ok (b: Bad): Nat := 1\n    \
        [[n]].map (tree => tree.length) |> .length\n\n\
        def Tree.length: Tree → Nat\n  | Leaf => 0\n  \
        | Node l r => [[1]].map (tree => tree.length) |> .length\n";
    let files = [
        ("sizes.sw", sizes),
        ("crates.sw", crates),
        ("base.sw", base),
        ("lengths.sw", lengths),
    ];
    let (session, result) = load_target(&files, &Target::Everything);
    assert!(result.is_err());
    let errors = session.errors();
    let has: BTreeSet<&str> = errors.has.iter().map(|e| e.declaration.as_str()).collect();
    assert_eq!(
        has,
        BTreeSet::from(["Base.Bad", "Crates.Crate.length", "Sizes.Box.size"])
    );
    let waiting: BTreeMap<&str, String> = (errors.waiting.iter())
        .map(|w| (w.name.as_str(), w.in_words()))
        .collect();
    let together = "checked together with `Box.size` (proj/sizes.sw:11:16)";
    // `Crate` was finished before `Crate.length` was checked.
    assert_eq!(
        waiting,
        BTreeMap::from([
            (
                "Lengths.Box.length",
                "needs `Bad` (proj/base.sw:4:12)".to_string()
            ),
            (
                "Lengths.Tree.length",
                "is checked together with `Box.length`, which needs `Bad` (proj/base.sw:4:12)"
                    .to_string()
            ),
            ("Sizes.Tree.size", format!("is {together}")),
            (
                "Sizes.leaf",
                format!("needs `Tree.size`, which is {together}")
            ),
        ])
    );
}

/// What waits for what in `text`, a namespace, beside `namespace Base` with
/// `bad`, and the declarations with an error of their own.
fn waiting_beside_a_bad_one(text: &str) -> (Vec<String>, Vec<(String, String)>) {
    let base = "namespace Base\n\ndef bad: Nat := \"no\"\n";
    let files = [("base.sw", base), ("sizes.sw", text)];
    let (session, result) = load_target(&files, &Target::Everything);
    assert!(result.is_err());
    let errors = session.errors();
    let waiting = (errors.waiting.iter())
        .map(|w| (w.name.clone(), w.in_words()))
        .collect();
    let has = errors.has.into_iter().map(|e| e.declaration).collect();
    (has, waiting)
}

const SIZED: &str = "type Box =\n  | MkBox (n: Nat)\n\n\
    type Tree =\n  | Leaf\n  | Node (left: Tree) (right: Tree)\n\n";

const TREE_SIZE: &str = "def Tree.size: Tree → Nat\n  | Leaf => 0\n  \
    | Node l r => [l, r].map (tree => tree.size) |> .length\n\n";

/// SW-9011: a theorem about a definition of its own namespace that couldn't
/// be checked waits, though only a dot call uses it: it isn't said to be
/// false.
#[test]
fn a_theorem_about_what_was_not_checked_waits() {
    let text = format!(
        "namespace Sizes\n\n{SIZED}\
         def Box.size: Box → Nat\n  | MkBox n => [Leaf].map (tree => tree.size) |> (n => \"no\")\n\n\
         {TREE_SIZE}\
         theorem leaf: Leaf.size = 0 := byComputing\n\n\
         theorem own: 1 = 2 := byComputing\n"
    );
    let (has, waiting) = waiting_beside_a_bad_one(&text);
    assert_eq!(has, ["Base.bad", "Sizes.Box.size", "Sizes.own"]);
    let together = "checked together with `Box.size` (proj/sizes.sw:11:16)";
    assert_eq!(
        waiting,
        [
            ("Sizes.Tree.size".to_string(), format!("is {together}")),
            (
                "Sizes.leaf".to_string(),
                format!("needs `Tree.size`, which is {together}")
            ),
        ]
    );
}

/// SW-9010: the same where what is wrong is an error that stands in for its
/// statement, or an open goal: only what uses it is said to need it.
#[test]
fn only_what_uses_it_is_said_to_need_a_stand_in_or_a_goal() {
    let sizes = |proof: &str| {
        format!(
            "namespace Sizes\n\nimport Base (bad)\n\n{SIZED}\
             def goal: Nat := ?\n\n\
             def Box.size: Box → Nat\n  | MkBox n =>\n    let ok: {proof} := byComputing\n    \
             [Leaf].map (tree => tree.size) |> .length\n\n\
             {TREE_SIZE}\
             def two: Nat := Leaf.size\n\n\
             theorem leaf: Leaf.size = 0 := byComputing\n"
        )
    };
    let (has, waiting) = waiting_beside_a_bad_one(&sizes("bad = 0"));
    assert_eq!(has, ["Base.bad"]);
    let needs = "needs `bad` (proj/base.sw:3:17)";
    let together = format!("checked together with `Box.size`, which {needs}");
    let user = format!("needs `Tree.size`, which is {together}");
    let expected = [
        ("Sizes.Box.size", needs.to_string()),
        ("Sizes.Tree.size", format!("is {together}")),
        ("Sizes.leaf", user.clone()),
        ("Sizes.two", user),
    ]
    .map(|(name, why)| (name.to_string(), why));
    assert_eq!(waiting, expected);

    let text = sizes("goal = 0");
    let base = "namespace Base\n\ndef bad: Nat := 1\n";
    let files = [("base.sw", base), ("sizes.sw", text.as_str())];
    let (session, _) = load_target(&files, &Target::Everything);
    let blocked = session.reliance(&[]).blocked;
    let why = |name: &str| {
        let d = blocked.iter().find(|d| d.name == name);
        d.map(|d| d.why.in_words("it"))
    };
    let together = "is checked together with `Box.size`, which needs it";
    assert_eq!(why("Sizes.Box.size").as_deref(), Some("needs it"));
    assert_eq!(why("Sizes.Tree.size").as_deref(), Some(together));
}

/// SW-9012: the declaration that a dot call uses has the error itself, so it
/// isn't said to depend on one with an error: `size` on `Tree.size`.
#[test]
fn a_failed_definition_is_not_said_to_depend_on_itself() {
    // One with a default has no stand-in, so what uses it waits for it.
    let lib = "namespace Lib\n\ntype Kind =\n  | Red\n\n\
        def Kind.size (k: Kind) (extra: Nat := 1): Nat := \"no\"\n";
    let day = "namespace Day\n\nimport Lib (..)\n\ndef one: Nat := Red.size\n";
    let (_, result) = load_target(&[("lib.sw", lib), ("day.sw", day)], &Target::Everything);
    let errors = result.err().unwrap();
    let labels: Vec<&str> = (errors.iter())
        .filter(|d| d.code == "E-USES-FAILED")
        .flat_map(|d| &d.labels)
        .map(|l| l.message.as_str())
        .collect();
    assert_eq!(labels, ["`Kind.size` has an error", "the error is here"]);
}

/// SW-8865: `here` has no error: its proof would compute through `small`,
/// which has. What uses it from another namespace waits for `small` too, and
/// is told of with the rest of what does.
#[test]
fn what_waits_for_a_blocked_declaration_names_the_error() {
    let a = "namespace A\n\ndef small (n: Nat): Bool := nosuch n\n\n\
        def pick (n: Nat) [auto h: small n = True]: Nat := n\n\n\
        def here: Nat := pick 3\n";
    let b = "namespace B\n\nimport A (small, here)\nimport Std (byDecision)\n\n\
        theorem three: small 3 = True := byDecision\n\n\
        theorem hereToo: here = 3 := byComputing\n";
    let (session, result) = load_target(&[("a.sw", a), ("b.sw", b)], &Target::Everything);
    let errors = result.err().unwrap();
    let messages: Vec<&str> = (errors.iter())
        .filter(|d| d.code == "E-USES-FAILED")
        .map(|d| d.message.as_str())
        .collect();
    let small = "`small` has an error, so 2 declarations here can't be checked until it's fixed";
    assert_eq!(messages, [small]);
    let errors = session.errors();
    let waiting = errors.waiting.iter().find(|w| w.name == "B.hereToo");
    assert_eq!(
        waiting.unwrap().in_words(),
        "needs `small` (proj/a.sw:3:29)"
    );
}

/// SW-2971: a theorem or test that doesn't parse is still one: `audit`
/// fails the theorem and `test` fails the test, rather than neither
/// reporting it.
#[test]
fn a_theorem_and_a_test_that_fail_to_parse_keep_their_kind() {
    let day = "namespace Day\n\ndef k: Nat := 1\n\ntheorem bad: k = := byComputing\n\ntest \"bad test\" := k == (1\n\ntest \"fine\" := k == 1\n";
    let (session, result) = load_target(&[("day.sw", day)], &Target::Everything);
    assert!(result.is_err());
    let theorems = (session.elab.failed_decls().iter())
        .filter(|f| f.theorem)
        .map(|f| f.full_name())
        .collect::<Vec<_>>();
    assert_eq!(theorems, ["Day.bad"]);
    let tests = (session.elab.broken_tests().iter())
        .map(|t| (t.name.as_str(), t.own))
        .collect::<Vec<_>>();
    assert_eq!(tests, [("bad test", true)]);
    let results = session.with_broken_tests(Vec::new(), |_| true);
    assert_eq!(results.len(), 1);
    assert!(matches!(results[0].outcome, Outcome::Failed));
}

/// SW-2970: an instance with an error is found by type, not named, so
/// what needs it waits for it like any declaration with an error (§4.2):
/// one error at the instance, and in another namespace one
/// `E-USES-FAILED`, not "no instance" at each use. What another instance
/// serves is checked as usual.
#[test]
fn what_needs_a_failed_instance_waits_for_it() {
    let colors = "namespace Colors\n\ntype Color =\n  | Red\n  | Green\n\ninstance colorOrd: Ord Color := True\n";
    let uses = "def before (a: Color) (b: Color): Bool := a < b\n\ndef lists (a: List Color) (b: List Color): Bool := a < b\n\ndef same (a: Color) (b: Color): Bool := a == b\n\ntest \"same\" := same Red Red\n";
    let day = format!("namespace Day\n\nimport Colors (Color, Red, Green)\n\n{uses}");
    let (session, result) = load_target(
        &[("colors.sw", colors), ("day.sw", &day)],
        &Target::Everything,
    );
    let found: Vec<Diagnostic> = (result.err().expect("has errors").into_iter())
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert_eq!(
        codes(&found),
        ["E-TYPE-MISMATCH", "E-USES-FAILED"],
        "{found:#?}"
    );
    assert_eq!(
        found[1].message,
        "`colorOrd` has an error, so 2 declarations here can't be checked until it's fixed"
    );
    let errors = session.errors();
    let has: Vec<&str> = errors.has.iter().map(|e| e.declaration.as_str()).collect();
    assert_eq!(has, ["Colors.colorOrd"]);
    let waiting: Vec<&str> = errors.waiting.iter().map(|w| w.name.as_str()).collect();
    assert_eq!(waiting, ["Day.before", "Day.lists"]);
    passes(&session);
    // In its own namespace, the same: only the instance's error.
    let one = format!("{}\n{uses}", colors.trim_end());
    let (session, result) = load_target(&[("colors.sw", &one)], &Target::Everything);
    let found: Vec<Diagnostic> = (result.err().expect("has errors").into_iter())
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert_eq!(codes(&found), ["E-TYPE-MISMATCH"], "{found:#?}");
    let errors = session.errors();
    let waiting: Vec<&str> = errors.waiting.iter().map(|w| w.name.as_str()).collect();
    assert_eq!(waiting, ["Colors.before", "Colors.lists"]);
}

#[test]
fn identical_types_in_two_namespaces_hash_differently() {
    let ty = |ns: &str| format!("namespace {ns}\n\ntype T: Type =\n  | MkT (n: Nat)\n");
    let session = load(&[("a.sw", &ty("A")), ("b.sw", &ty("B"))]);
    assert_ne!(data_hash_of(&session, "A.T"), data_hash_of(&session, "B.T"));
}

const BASE: &str = "namespace Base

type Token: Prop =
  | MkToken

def needsToken: [auto t: Token] -> Nat := 1
";

#[test]
fn auto_uses_a_dependency_not_an_unrelated_namespace() {
    let a = "namespace A\n\nimport Base (Token)\n\ninstance decA: Decidable Token := Std.Decidable.yes MkToken\n";
    let another = "namespace Another\n\nimport Base (Token)\n\ninstance decU: Decidable Token := Std.Decidable.yes MkToken\n";
    let day = "namespace Day

import Base (needsToken)
import A (decA)

def client: Nat := needsToken

test \"client\" := client == 1
";
    let session = load(&[
        ("base.sw", BASE),
        ("a.sw", a),
        ("another.sw", another),
        ("day.sw", day),
    ]);
    passes(&session);
    // Without `A`'s procedure, `Another`'s isn't looked at, and the error
    // says so.
    let a_without = "namespace A\n\ndef other: Nat := 1\n";
    let day_without = day.replace("import A (decA)", "import A (other)");
    let found = errors(&[
        ("base.sw", BASE),
        ("a.sw", a_without),
        ("another.sw", another),
        ("day.sw", &day_without),
    ]);
    assert_eq!(codes(&found), ["E-AUTO-NONE"]);
    assert!(
        found[0]
            .notes
            .iter()
            .any(|n| n == "`decU` is in `Another`, which `Day` doesn't use"),
        "{:#?}",
        found[0].notes
    );
}

#[test]
fn auto_choice_doesnt_depend_on_file_order() {
    let procedure = |ns: &str, name: &str| {
        format!(
            "namespace {ns}\n\nimport Base (Token)\n\ninstance {name}: Decidable Token := Std.Decidable.yes MkToken\n"
        )
    };
    let (a, b) = (procedure("A", "decA"), procedure("B", "decB"));
    let day = "namespace Day

import Base (needsToken)
import A (decA)
import B (decB)

def client: Nat := needsToken
";
    let hash = |files: &[(&str, &str)]| def_hash_of(&load(files), "Day.client");
    let reference = hash(&[
        ("base.sw", BASE),
        ("a.sw", &a),
        ("b.sw", &b),
        ("day.sw", day),
    ]);
    assert_eq!(
        hash(&[
            ("day.sw", day),
            ("b.sw", &b),
            ("a.sw", &a),
            ("base.sw", BASE)
        ]),
        reference
    );
    assert_eq!(
        hash(&[("1.sw", BASE), ("2.sw", &b), ("3.sw", &a), ("4.sw", day)]),
        reference
    );
    // `B`'s procedure is the one chosen: it's last in canonical order. So
    // the same use, where `A` has none, has the same hash.
    let a_without = "namespace A\n\ndef other: Nat := 1\n";
    let day_without = "namespace Day

import Base (needsToken)
import A (other)
import B (decB)

def client: Nat := needsToken
";
    assert_eq!(
        hash(&[
            ("base.sw", BASE),
            ("a.sw", a_without),
            ("b.sw", &b),
            ("day.sw", day_without)
        ]),
        reference
    );
}

#[test]
fn abilities_from_two_namespaces_hash_the_same_in_any_order() {
    let x = "namespace X\n\nability Log where\n  say : Nat -> {Log} ()\n";
    let y = "namespace Y\n\nability Ask where\n  ask : () -> {Ask} Nat\n";
    let day = "namespace Day

import X (Log)
import Y (Ask)

def both(): {Ask, Log} Nat :=
  say 1
  ask()
";
    let hash = |files: &[(&str, &str)]| def_hash_of(&load(files), "Day.both");
    let reference = hash(&[("x.sw", x), ("y.sw", y), ("day.sw", day)]);
    assert_eq!(
        hash(&[("day.sw", day), ("y.sw", y), ("x.sw", x)]),
        reference
    );
    assert_eq!(hash(&[("1.sw", y), ("2.sw", x), ("3.sw", day)]), reference);
    // Written the other way round in the row, the same type.
    let flipped = day.replace("{Ask, Log}", "{Log, Ask}");
    assert_eq!(
        hash(&[("x.sw", x), ("y.sw", y), ("day.sw", &flipped)]),
        reference
    );
}

#[test]
fn tests_in_two_namespaces_with_the_same_name() {
    let file = |ns: &str| {
        format!(
            "namespace {ns}\n\n\
             test \"example\" :=\n  def double (n: Nat): Nat := n + n\n  match double 1 with\n    | Zero => False\n    | Succ k => True\n"
        )
    };
    let session = load(&[("a.sw", &file("A")), ("b.sw", &file("B"))]);
    let tests: Vec<(&str, &str)> = session
        .elab
        .tests()
        .iter()
        .map(|t| (t.namespace.as_str(), t.name.as_str()))
        .collect();
    assert_eq!(tests, [("A", "example"), ("B", "example")]);
    passes(&session);
    // In a file, a repeated test name in one session is still refused.
    let mut session = Session::new();
    session.load("a.sw", "test \"example\" := True\n").unwrap();
    assert!(session.load("b.sw", "test \"example\" := True\n").is_err());
}

#[test]
fn a_project_file_alone_means_the_same_in_file_mode() {
    let solo = "namespace Solo

type Shape: Type =
  | Square (side: Nat)
  | Rect (width: Nat) (height: Nat)

def Shape.area: Shape -> Nat
  | Square s => s * s
  | Rect w h => w * h

test \"area\" := (Rect 2 3).area == 6 && Square 2 == Square 2
";
    let hashes = |session: &Session| -> BTreeMap<String, ContentHash> {
        let g = &session.elab.ev();
        let mut out = BTreeMap::new();
        for (i, d) in g.env.defs().iter().enumerate() {
            if d.path().starts_with("Solo.") {
                out.insert(
                    d.path().to_string(),
                    def_hash(g, DefId(i)).unwrap().unwrap(),
                );
            }
        }
        for (i, d) in g.env.datas().iter().enumerate() {
            if d.path().starts_with("Solo.") {
                out.insert(
                    d.path().to_string(),
                    data_hash(g, DataId(i)).unwrap().unwrap(),
                );
            }
        }
        out
    };
    let mut file_mode = Session::new();
    file_mode.load("solo.sw", solo).unwrap();
    let project = load(&[("solo.sw", solo), ("lib.sw", LIB)]);
    let (a, b) = (hashes(&file_mode), hashes(&project));
    assert!(a.len() > 5, "{a:?}");
    assert_eq!(a, b);
}

#[test]
fn a_siblings_declaration_changes_the_meaning() {
    let a = "namespace N\n\ndef f (b: Bool): Bool := not b\n";
    let b = "namespace N\n\ndef not (b: Bool): Bool := b\n";
    let project = load(&[("a.sw", a), ("b.sw", b)]);
    let alone = load(&[("a.sw", a)]);
    assert_ne!(def_hash_of(&project, "N.f"), def_hash_of(&alone, "N.f"));
}

#[test]
fn eval_after_a_project_load_needs_full_names() {
    let lib = "namespace Day\n\ndef x: Nat := 1\n";
    let mut session = load(&[("day.sw", lib)]);
    let full = session.parse_expression("<eval>", "Day.x").unwrap();
    session.elab.infer_expr(&full).unwrap();
    let short = session.parse_expression("<eval>", "x").unwrap();
    assert_eq!(
        session.elab.infer_expr(&short).unwrap_err().code,
        "E-UNKNOWN-NAME"
    );
}

fn config(text: &str) -> Result<Vec<String>, Diagnostic> {
    let mut sources = stitchwort_syntax::SourceMap::new();
    let id = sources.add("proj/stitchwort.yaml", text);
    parse_config(id, "proj/stitchwort.yaml", text).map(|c| c.sources)
}

#[test]
fn config_defaults_and_folders() {
    assert_eq!(config("").unwrap(), ["src"]);
    assert_eq!(config("# nothing here\n\n").unwrap(), ["src"]);
    assert_eq!(config("sources: null\n").unwrap(), ["src"]);
    assert_eq!(config("sources: [lib, src]\n").unwrap(), ["lib", "src"]);
    assert_eq!(
        config("sources:\n  - ./lib/\n  - .\n  - lib\n").unwrap(),
        ["lib", ""]
    );
}

/// `no` isn't read as `false`: it's a folder's name.
#[test]
fn config_booleans_and_numbers_are_text() {
    assert_eq!(config("sources: [no]\n").unwrap(), ["no"]);
    let d = config("sources: [2025]\n").unwrap_err();
    assert_eq!(d.code, "E-PROJECT-CONFIG");
    assert!(d.message.contains("must be quoted"), "{}", d.message);
    assert_eq!(d.labels.len(), 1);
}

/// `check: open-goals:` is `warn`, or `error` (or `fail`); the project says
/// nothing when it's left out (the default is a warning, D3817).
#[test]
fn config_open_goals_is_warn_or_fail() {
    use stitchwort_driver::project::OpenGoals;
    let open_goals = |text: &str| {
        let mut sources = stitchwort_syntax::SourceMap::new();
        let id = sources.add("proj/stitchwort.yaml", text);
        parse_config(id, "proj/stitchwort.yaml", text).map(|c| c.open_goals)
    };
    let open_goals_ok = |text: &str| open_goals(text).unwrap();
    assert_eq!(open_goals_ok(""), None);
    assert_eq!(
        open_goals_ok("check:\n  open-goals: error\n"),
        Some(OpenGoals::Fail)
    );
    assert_eq!(
        open_goals_ok("check:\n  open-goals: fail\n"),
        Some(OpenGoals::Fail)
    );
    assert_eq!(
        open_goals_ok("check:\n  open-goals: warn\n"),
        Some(OpenGoals::Warn)
    );
    let d = open_goals("check:\n  open-goals: maybe\n").unwrap_err();
    assert!(
        d.message.ends_with("`maybe`, which isn't a setting"),
        "{}",
        d.message
    );
    assert_eq!(
        d.notes,
        ["the settings are `warn` (the default) and `error` (or `fail`)"]
    );
}

#[test]
fn config_errors_say_what_is_wrong() {
    let d = config("sources: [a]\nsources: [b]\n").unwrap_err();
    assert!(
        d.message.ends_with("`sources` is written twice"),
        "{}",
        d.message
    );
    let d = config("source: [a]\n").unwrap_err();
    assert!(d.message.ends_with("unknown key `source`"), "{}", d.message);
    assert_eq!(
        d.notes,
        ["the known keys are `sources`, `audit`, `check` and `lint`"]
    );
    let d = config("audit:\n  allowed-axiom: [Quot.sound]\n").unwrap_err();
    assert!(
        d.message.ends_with("unknown key `allowed-axiom`"),
        "{}",
        d.message
    );
    assert_eq!(
        d.notes,
        ["the known key under `audit:` is `allowed-axioms`"]
    );
    let d = config("sources: 5\n").unwrap_err();
    assert!(d.message.ends_with("expected a list"), "{}", d.message);
    let d = config("sources: []\n").unwrap_err();
    assert!(d.message.ends_with("`sources` lists no folders"));
    for outside in ["sources: [..]\n", "sources: [a/../..]\n", "sources: [/x]\n"] {
        let d = config(outside).unwrap_err();
        assert!(
            d.message.contains("outside the project folder"),
            "{}",
            d.message
        );
    }
}

fn memory(files: &[(&str, &str)], reversed: bool) -> MemoryFiles {
    MemoryFiles {
        files: files
            .iter()
            .map(|(p, t)| (p.to_string(), t.to_string()))
            .collect(),
        reversed,
    }
}

#[test]
fn reading_a_project_finds_every_sw_file_once() {
    let files = memory(
        &[
            ("stitchwort.yaml", "sources: [., src]\n"),
            ("a.sw", "namespace A\n"),
            ("src/b.sw", "namespace B\n"),
            ("src/deep/c.sw", "namespace C\n"),
            (".hidden/d.sw", "namespace D\n"),
            ("notes.txt", "not a source"),
        ],
        false,
    );
    let mut sources = stitchwort_syntax::SourceMap::new();
    let found = project_sources(&files, "proj", &mut sources).unwrap();
    let paths: Vec<&str> = found.iter().map(|(p, _)| p.as_str()).collect();
    assert_eq!(paths, ["a.sw", "src/b.sw", "src/deep/c.sw"]);
}

#[test]
fn reading_a_project_reports_missing_and_nested_folders() {
    let mut sources = stitchwort_syntax::SourceMap::new();
    let files = memory(&[("stitchwort.yaml", "sources: [lib]\n")], false);
    let d = project_sources(&files, "proj", &mut sources).unwrap_err();
    assert!(
        d[0].message
            .contains("the source folder `lib` doesn't exist")
    );
    let files = memory(
        &[
            ("stitchwort.yaml", ""),
            ("src/a.sw", "namespace A\n"),
            ("src/inner/stitchwort.yaml", ""),
            ("src/inner/b.sw", "namespace B\n"),
        ],
        false,
    );
    let d = project_sources(&files, "proj", &mut sources).unwrap_err();
    assert!(
        d[0].message
            .contains("`src/inner/` is a project inside the project proj/"),
        "{}",
        d[0].message
    );
}

/// A source entry that is a file is not a folder that doesn't exist.
#[test]
fn reading_a_project_reports_a_source_file_as_a_file() {
    let mut sources = stitchwort_syntax::SourceMap::new();
    let files = memory(
        &[
            ("stitchwort.yaml", "sources: [main.sw]\n"),
            ("main.sw", "namespace Main\n"),
        ],
        false,
    );
    let d = project_sources(&files, "proj", &mut sources).unwrap_err();
    assert_eq!(d.len(), 1, "{d:#?}");
    assert!(
        d[0].message
            .ends_with("`main.sw` is a file; `sources` lists folders"),
        "{}",
        d[0].message
    );
    assert!(!d[0].message.contains("doesn't exist"), "{}", d[0].message);
}

/// `MemoryFiles` whose `entries` fails for one folder, as an unreadable
/// folder does.
struct Unreadable {
    inner: MemoryFiles,
    unreadable: &'static str,
}

impl Files for Unreadable {
    fn entries(&self, dir: &str) -> std::io::Result<Vec<Entry>> {
        if dir == self.unreadable {
            return Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                "permission denied",
            ));
        }
        self.inner.entries(dir)
    }

    fn read(&self, path: &str) -> std::io::Result<String> {
        self.inner.read(path)
    }
}

/// A subfolder that exists but can't be listed is an error, not silence.
#[test]
fn reading_a_project_reports_an_unreadable_subfolder() {
    let mut sources = stitchwort_syntax::SourceMap::new();
    let files = Unreadable {
        inner: memory(
            &[
                ("stitchwort.yaml", "sources: [.]\n"),
                ("src/ok.sw", "namespace Ok\n"),
                ("src/locked/a.sw", "namespace A\n"),
            ],
            false,
        ),
        unreadable: "src/locked",
    };
    let d = project_sources(&files, "proj", &mut sources).unwrap_err();
    assert_eq!(d.len(), 1, "{d:#?}");
    assert_eq!(d[0].code, "E-IO");
    assert!(
        d[0].message
            .contains("can't read the folder `proj/src/locked`: permission denied"),
        "{}",
        d[0].message
    );
}

/// The order a directory is listed in never reaches hashes or test order.
#[test]
fn directory_order_doesnt_matter() {
    let project = [
        ("stitchwort.yaml", ""),
        ("src/a.sw", "namespace A\n\ntest \"a\" := True\n"),
        ("src/b.sw", "namespace B\n\ntest \"b\" := A.f == 1\n"),
        ("src/c.sw", "namespace A\n\ndef f: Nat := 1\n"),
    ];
    let run = |reversed: bool| {
        let mut session = Session::new();
        let loaded = session
            .load_project(&memory(&project, reversed), "proj", &Target::Everything)
            .unwrap_or_else(|e| panic!("{e:#?}"));
        let tests: Vec<String> = session
            .elab
            .tests()
            .iter()
            .map(|t| t.name.clone())
            .collect();
        (loaded.checked, tests, def_hash_of(&session, "A.f"))
    };
    assert_eq!(run(false), run(true));
}

/// Renaming and moving files, with the same text, changes nothing: every
/// test result is a cache hit (docs/proposals/multi-file.md §8).
#[test]
fn moving_files_keeps_every_cache_hit() {
    let a = "namespace A\n\ndef f: Nat := 1\n\ntest \"f\" := f == 1\n";
    let b = "namespace B\n\ntest \"g\" := A.f + 1 == 2\n";
    let first = memory(
        &[("stitchwort.yaml", ""), ("src/a.sw", a), ("src/b.sw", b)],
        false,
    );
    let mut session = Session::new();
    session
        .load_project(&first, "proj", &Target::Everything)
        .unwrap();
    let cache = Cache::memory([]);
    let results = session.run_tests(&cache);
    assert!(results.iter().all(|r| !r.cached));
    let moved = memory(
        &[
            ("stitchwort.yaml", ""),
            ("src/alpha.sw", a),
            ("src/deeper/b-file.sw", b),
        ],
        false,
    );
    let mut again = Session::new();
    again
        .load_project(&moved, "proj", &Target::Everything)
        .unwrap();
    let results = again.run_tests(&Cache::memory(cache.added()));
    assert_eq!(results.len(), 2);
    assert!(results.iter().all(|r| r.cached));
}

#[test]
fn an_unknown_target_is_named() {
    let (_, result) = load_target(&[("lib.sw", LIB)], &Target::Namespaces(vec!["Lbi".into()]));
    let found = result.err().unwrap();
    assert_eq!(found[0].code, "E-NAMESPACE-UNKNOWN");
    assert_eq!(found[0].notes, ["did you mean `Lib`?"]);
}

/// An import's path is found without the file's other imports, so the order
/// of two import lines never changes what they mean, and the pre-pass sees
/// the same project namespace that checking does.
#[test]
fn import_order_doesnt_matter() {
    let a = "namespace A\n\ntype Cat = | MkA\n\ndef Cat.f: Nat := 7\n";
    let cat = "namespace Cat\n\ndef f: Nat := 1\n";
    for bay in [
        "namespace Bay\n\nimport A (Cat)\nimport Cat (f)\n\ndef g: Nat := f\n\ntest \"which\" := g == 1\n",
        "namespace Bay\n\nimport Cat (f)\nimport A (Cat)\n\ndef g: Nat := f\n\ntest \"which\" := g == 1\n",
    ] {
        let files = [("a.sw", a), ("cat.sw", cat), ("bay.sw", bay)];
        let session = load(&files);
        passes(&session);
        let mut analysing = Session::new();
        let analysis = stitchwort_driver::project::analyse(&mut analysing, "proj", owned(&files));
        let targets: Vec<&str> = analysis
            .namespace("Bay")
            .expect("Bay")
            .edges
            .iter()
            .map(|e| e.target.as_str())
            .collect();
        assert_eq!(targets, ["A", "Cat"]);
    }
}

#[test]
fn auto_uses_a_namespace_only_wildcard_imported() {
    let zed = "namespace Zed

type Token: Prop =
  | MkToken

def needsToken: [auto t: Token] -> Nat := 1

instance decZ: Decidable Token := Std.Decidable.yes MkToken
";
    let alpha = "namespace Alpha

import Zed (..)

def client: Nat := needsToken

test \"client\" := client == 1
";
    passes(&load(&[("zed.sw", zed), ("alpha.sw", alpha)]));
    let (session, loaded) = load_target(
        &[("zed.sw", zed), ("alpha.sw", alpha)],
        &Target::Namespaces(vec!["Alpha".to_string()]),
    );
    let loaded = loaded.unwrap_or_else(|e| panic!("{e:#?}"));
    assert_eq!(loaded.checked, ["Zed", "Alpha"]);
    passes(&session);
}

const LIB_WITH_IMPORT: &str = "namespace Lib

import Base (helper)

type Range = { lo: Nat, hi: Nat }

def Range.size (r: Range): Nat := r.hi + r.lo

def libThing: Nat := helper
";
const BASE_HELPER: &str = "namespace Base\n\ndef helper: Nat := 1\n";

#[test]
fn a_wildcard_doesnt_bring_the_namespaces_imports() {
    let day = |body: &str| format!("namespace Day\n\nimport Lib (..)\n\n{body}\n");
    let files = |body: &str| {
        [
            ("base.sw", BASE_HELPER.to_string()),
            ("lib.sw", LIB_WITH_IMPORT.to_string()),
            ("day.sw", day(body)),
        ]
    };
    let run = |body: &str| {
        let owned = files(body);
        let refs: Vec<(&str, &str)> = owned.iter().map(|(p, t)| (*p, t.as_str())).collect();
        errors(&refs)
    };
    // `helper` is `Lib`'s own import, not `Lib`'s.
    assert_eq!(codes(&run("def a: Nat := helper")), ["E-UNKNOWN-NAME"]);
    // `Range.size` is inside `Range`.
    assert_eq!(
        codes(&run("def b (r: Range): Nat := size r")),
        ["E-UNKNOWN-NAME"]
    );
    // `Range` and `libThing` are.
    let owned =
        files("def c (r: Range): Nat := Range.size r + libThing\n\ntest \"c\" := libThing == 1");
    let refs: Vec<(&str, &str)> = owned.iter().map(|(p, t)| (*p, t.as_str())).collect();
    passes(&load(&refs));
}

#[test]
fn a_wildcard_isnt_shared_with_sibling_files() {
    let found = errors(&[
        ("lib.sw", "namespace Lib\n\ndef f: Nat := 1\n"),
        (
            "day1.sw",
            "namespace Day\n\nimport Lib (..)\n\ndef a: Nat := f\n",
        ),
        ("day2.sw", "namespace Day\n\ndef b: Nat := f\n"),
    ]);
    assert_eq!(codes(&found), ["E-UNKNOWN-NAME"]);
    assert!(found[0].message.contains("`f`"));
}

#[test]
fn a_wildcard_brings_every_file_of_the_namespace() {
    let session = load(&[
        ("lib1.sw", "namespace Lib\n\ndef one: Nat := 1\n"),
        ("lib2.sw", "namespace Lib\n\ndef two: Nat := 2\n"),
        (
            "day.sw",
            "namespace Day\n\nimport Lib (..)\n\ntest \"both\" := one + two == 3\n",
        ),
    ]);
    passes(&session);
}

#[test]
fn adding_through_a_wildcard_is_an_extension() {
    let session = load(&[
        ("lib.sw", LIB),
        (
            "day.sw",
            "namespace Day\n\nimport Lib (..)\n\ndef Range.extra (r: Range): Nat := r.size + 1\n\ntest \"extra\" := (Range.parse 3).extra == 4\n",
        ),
    ]);
    passes(&session);
    def_hash_of(&session, "Day.Range.extra");
}

/// Whether `x.f` finds a function another namespace adds to `x`'s type
/// depends on the file's own imports, not on which namespaces the command
/// loaded (docs/proposals/extending-types.md §4).
#[test]
fn extensions_dont_depend_on_what_is_loaded() {
    let grid = "namespace P\n\ntype Grid = { width: Nat }\n";
    let spec = "namespace P.Spec\n\nimport P (Grid)\n\ndef Grid.probe (grid: Grid): Nat := grid.width + 1\n";
    let proofs = "namespace P.Proofs\n\nimport P (Grid)\nimport P.Spec (..)\n\ntest \"probe\" := ({ width = 1 }: Grid).probe == 2\n";
    // `Q` sorts after `P.Spec`, so `check` loads P.Spec first.
    let q = "namespace Q\n\nimport P (Grid)\n\ndef use (grid: Grid): Nat := grid.probe\n";
    let files = [
        ("grid.sw", grid),
        ("spec.sw", spec),
        ("proofs.sw", proofs),
        ("q.sw", q),
    ];
    for target in [Target::Everything, Target::Namespaces(vec!["Q".into()])] {
        let (_, result) = load_target(&files, &target);
        let found: Vec<Diagnostic> = result
            .err()
            .expect("Q doesn't see P.Spec's `Grid.probe`")
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert_eq!(codes(&found), ["E-UNKNOWN-FIELD"]);
    }
    let (session, result) = load_target(&files, &Target::Namespaces(vec!["P.Proofs".into()]));
    result.expect("P.Proofs imports P.Spec");
    passes(&session);
}

const GRID: &str = "namespace P\n\ntype Grid = { width: Nat }\n";
const SPEC: &str = "namespace P.Spec\n\nimport P (Grid)\n\ndef Grid.probe (grid: Grid): Nat := grid.width + 1\n\ndef Grid.twice (grid: Grid): Nat := grid.width * 2\n\ndef sample: Grid := { width = 3 }\n";

/// `import P.Spec (Grid.probe)` makes that one extension visible, to dot
/// calls and qualified calls, and under `as`.
#[test]
fn a_named_extension_import_makes_that_extension_visible() {
    let user = "namespace Q\n\nimport P (Grid)\nimport P.Spec (Grid.probe, Grid.twice as double, sample)\n\ntest \"dot\" := sample.probe == 4\ntest \"qualified\" := Grid.probe sample == 4\ntest \"alias, dot\" := sample.double == 6\ntest \"alias, qualified\" := Grid.double sample == 6\ntest \"section\" := [sample].map .probe == [4]\n";
    let session = load(&[("grid.sw", GRID), ("spec.sw", SPEC), ("q.sw", user)]);
    passes(&session);
}

/// Naming one extension brings nothing else from the namespace: not its
/// other extensions, and not under the alias's old name.
#[test]
fn a_named_extension_import_brings_nothing_else() {
    let user = |import: &str, body: &str| {
        format!(
            "namespace Q\n\nimport P (Grid)\n{import}\nimport P.Spec (sample)\n\ndef x: Nat := {body}\n"
        )
    };
    let found = errors(&[
        ("grid.sw", GRID),
        ("spec.sw", SPEC),
        ("q.sw", &user("import P.Spec (Grid.probe)", "sample.twice")),
    ]);
    assert_eq!(codes(&found), ["E-UNKNOWN-FIELD"]);
    let found = errors(&[
        ("grid.sw", GRID),
        ("spec.sw", SPEC),
        (
            "q.sw",
            &user("import P.Spec (Grid.twice as double)", "sample.twice"),
        ),
    ]);
    assert_eq!(codes(&found), ["E-UNKNOWN-FIELD"]);
    // Not through another file of the namespace, either.
    let found = errors(&[
        ("grid.sw", GRID),
        ("spec.sw", SPEC),
        ("q.sw", &user("import P.Spec (Grid.probe)", "sample.probe")),
        (
            "r.sw",
            "namespace Q\n\nimport P (Grid)\nimport P.Spec (sample)\n\ndef y: Nat := sample.probe\n",
        ),
    ]);
    assert_eq!(codes(&found), ["E-UNKNOWN-FIELD"]);
}

#[test]
fn a_named_extension_import_must_name_an_extension() {
    let user = |item: &str| format!("namespace Q\n\nimport P.Spec ({item})\n\ndef x: Nat := 1\n");
    let run = |item: &str| errors(&[("grid.sw", GRID), ("spec.sw", SPEC), ("q.sw", &user(item))]);
    // `Grid` is a type, but `P.Spec` adds no `nothing` to it.
    let found = run("Grid.nothing");
    assert_eq!(codes(&found), ["E-IMPORT-UNKNOWN"]);
    assert!(
        found[0].message.contains("adds no `Grid.nothing`"),
        "{found:#?}"
    );
    // There is no type `Zork`.
    let found = run("Zork.probe");
    assert_eq!(codes(&found), ["E-IMPORT-UNKNOWN"]);
    assert!(found[0].message.contains("no type `Zork`"), "{found:#?}");
    // `sample` is a function of `P.Spec`, not an extension.
    let found = run("Grid.sample");
    assert_eq!(codes(&found), ["E-IMPORT-UNKNOWN"]);
}

#[test]
fn wildcard_refusals_in_a_project() {
    let day = |import: &str| format!("namespace Day\n\n{import}\n\ndef x: Nat := 1\n");
    // Part of a namespace.
    let found = errors(&[("lib.sw", LIB), ("day.sw", &day("import Lib.Range (..)"))]);
    assert_eq!(codes(&found), ["E-IMPORT-WILDCARD"]);
    assert!(found[0].message.contains("is part of namespace Lib"));
    // Only the start of namespace names.
    let found = errors(&[
        ("d5.sw", "namespace Aoc.Year2025.Day05\n\ndef y: Nat := 1\n"),
        ("day.sw", &day("import Aoc (..)")),
    ]);
    assert!(
        ["E-IMPORT-WILDCARD", "E-IMPORT-UNKNOWN"].contains(&found[0].code),
        "{found:#?}"
    );
    // Its own namespace.
    let found = errors(&[("day.sw", &day("import Day (..)"))]);
    assert_eq!(codes(&found), ["E-IMPORT-WILDCARD"]);
    assert!(found[0].message.contains("is this file's own namespace"));
}

#[test]
fn wildcard_project_file_order_doesnt_change_hashes() {
    let project = [
        ("stitchwort.yaml", ""),
        ("src/a.sw", "namespace A\n\ndef f: Nat := 1\n"),
        (
            "src/b.sw",
            "namespace B\n\nimport A (..)\n\ndef g: Nat := f + 1\n\ntest \"g\" := g == 2\n",
        ),
        ("src/c.sw", "namespace A\n\ndef h: Nat := 5\n"),
    ];
    let run = |reversed: bool| {
        let mut session = Session::new();
        let loaded = session
            .load_project(&memory(&project, reversed), "proj", &Target::Everything)
            .unwrap_or_else(|e| panic!("{e:#?}"));
        (
            loaded.checked,
            def_hash_of(&session, "A.f"),
            def_hash_of(&session, "B.g"),
        )
    };
    assert_eq!(run(false), run(true));
}

/// The pre-pass's table of a namespace's direct names is the set of
/// single-component keys of the checked scope, for every accepted project
/// (generated `%` names aside).
#[test]
fn the_names_table_matches_the_scope() {
    let root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/projects/accept");
    let mut dirs: Vec<_> = std::fs::read_dir(&root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    for dir in dirs {
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let mut session = Session::with_test_library();
        let files = stitchwort_driver::project::DiskFiles { root: dir };
        let loaded = session
            .load_project(&files, &name, &Target::Everything)
            .unwrap_or_else(|e| panic!("{name}: {e:#?}"));
        for namespace in &loaded.checked {
            let table = session
                .elab
                .project_names(namespace)
                .unwrap_or_else(|| panic!("{name}: no names for {namespace}"));
            assert_eq!(
                table,
                &session.elab.direct_keys(namespace),
                "{name}: {namespace}"
            );
        }
    }
}

/// Own > named import > `(..)` import > default, across namespaces (the
/// `wildcard-precedence` example project, in memory).
#[test]
fn wildcard_precedence_across_namespaces() {
    macro_rules! source {
        ($name:literal) => {
            include_str!(concat!(
                "../../../../examples/projects/accept/wildcard-precedence/src/",
                $name
            ))
        };
    }
    let session = load(&[
        ("lib.sw", source!("lib.sw")),
        ("lib-more.sw", source!("lib-more.sw")),
        ("other.sw", source!("other.sw")),
        ("twin.sw", source!("twin.sw")),
        ("day.sw", source!("day.sw")),
    ]);
    passes(&session);
}

/// Checks `files` as a project, then walks the checked types and bodies of
/// every namespace and asserts that each reaches only itself, the namespaces
/// of its closure in the pre-pass, or the library: what name resolution found
/// agrees with what the pre-pass planned (docs/proposals/multi-file.md §4.6).
fn assert_reaches_only_planned(label: &str, files: Vec<(String, String)>) {
    assert_reaches_only_planned_in(label, files, None)
}

fn assert_reaches_only_planned_in(
    label: &str,
    files: Vec<(String, String)>,
    disk: Option<std::path::PathBuf>,
) {
    use stitchwort_core::Term;
    use stitchwort_driver::project::{analyse, closure};
    let analysis = analyse(&mut Session::new(), "proj", files.clone());
    let mut session = Session::with_test_library();
    if let Some(root) = disk {
        session.include_from(std::rc::Rc::new(stitchwort_driver::project::DiskFiles {
            root,
        }));
    }
    let loaded = session
        .load_project_sources("proj", files, &Target::Everything)
        .unwrap_or_else(|e| panic!("{label}: {e:#?}"));
    let g = &session.elab.ev();
    let ranges: Vec<(String, std::ops::Range<usize>)> = loaded
        .checked
        .iter()
        .map(|n| (n.clone(), session.elab.namespace_def_range(n)))
        .collect();
    // Definitions in `Std` are the library's, wherever they loaded.
    let def_namespace = |id: DefId| {
        if g.def(id).path().starts_with("Std.") {
            return Some(None);
        }
        ranges
            .iter()
            .find(|(_, r)| r.contains(&id.0))
            .map(|(n, _)| Some(n.as_str()))
    };
    let data_namespace = |d: DataId| {
        let path = &**g.data(d).path();
        loaded
            .checked
            .iter()
            .filter(|n| path.starts_with(&format!("{n}.")))
            .max_by_key(|n| n.len())
            .map(String::as_str)
    };
    for (namespace, range) in &ranges {
        let mut terms: Vec<&Term> = Vec::new();
        for def in &g.env.defs()[range.clone()] {
            terms.push(def.ty());
            terms.extend(def.body().map(|b| &**b));
        }
        for d in (0..g.env.datas().len()).map(DataId) {
            if data_namespace(d) == Some(namespace.as_str()) {
                let data = g.data(d);
                terms.extend(data.params().iter().map(|(_, t)| t));
                terms.extend(
                    data.ctors()
                        .iter()
                        .flat_map(|c| c.fields.iter().map(|(_, t)| t)),
                );
            }
        }
        let allowed = closure(&analysis, std::slice::from_ref(namespace));
        for term in terms {
            for (t, _) in term.subterms() {
                let reached = match t {
                    Term::Def(id) => def_namespace(*id)
                        .unwrap_or_else(|| panic!("{label}: {namespace} reaches stray def {id:?}")),
                    Term::Data(d, _) | Term::Ctor(d, ..) => data_namespace(*d),
                    _ => continue,
                };
                if let Some(reached) = reached {
                    assert!(
                        allowed.iter().any(|a| a == reached),
                        "{label}: {namespace} reaches {reached}, which the pre-pass didn't plan (closure: {allowed:?})"
                    );
                }
            }
        }
    }
}

#[test]
fn checked_terms_only_reach_planned_namespaces() {
    let root =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/projects/accept");
    let mut dirs: Vec<_> = std::fs::read_dir(&root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    for dir in dirs {
        let name = dir.file_name().unwrap().to_string_lossy().to_string();
        let files = stitchwort_driver::project::DiskFiles { root: dir };
        let mut sources = stitchwort_syntax::SourceMap::new();
        let found = project_sources(&files, &name, &mut sources)
            .unwrap_or_else(|e| panic!("{name}: {e:#?}"));
        assert_reaches_only_planned_in(&name, found, Some(files.root.clone()));
    }
    assert_reaches_only_planned("shadowing", owned(&SHADOWING));
    // In memory: wildcards of several namespaces over several files.
    assert_reaches_only_planned(
        "in memory",
        owned(&[
            ("lib1.sw", "namespace Lib\n\ndef one: Nat := 1\n"),
            ("lib2.sw", "namespace Lib\n\ndef two: Nat := 2\n"),
            (
                "day.sw",
                "namespace Day\n\nimport Lib (..)\n\ntest \"both\" := one + two == 3\n",
            ),
        ]),
    );
}

/// `Lib`'s type `Range` comes in through `(..)`, so `Range.make` in `Zday` is
/// `Lib.Range.make` (7), not the project namespace `Range`'s (99), which
/// sorts, and is checked, first.
const SHADOWING: [(&str, &str); 3] = [
    (
        "lib.sw",
        "namespace Lib\n\ntype Range =\n  | R (n: Nat)\n\ndef Range.make: Nat := 7\n",
    ),
    ("range.sw", "namespace Range\n\ndef make: Nat := 99\n"),
    (
        "zday.sw",
        "namespace Zday\n\nimport Lib (..)\n\ntest \"t\" := Range.make == 7\n",
    ),
];

#[test]
fn a_wildcard_name_shadows_a_project_namespace() {
    passes(&load(&SHADOWING));
}

/// Two types with the same name make their constructors ambiguous, not
/// unknown, whether they come in by name or with `(..)`.
#[test]
fn constructors_of_two_same_named_types_are_ambiguous() {
    let lib = "namespace Lib\n\ntype Range =\n  | R\n";
    let twin = "namespace Twin\n\ntype Range =\n  | R\n";
    for imports in [
        "import Lib (Range)\nimport Twin (Range)",
        "import Lib (..)\nimport Twin (..)",
    ] {
        let day = format!("namespace Day\n\n{imports}\n\ntest \"u\" := R == R\n");
        let found = errors(&[("lib.sw", lib), ("twin.sw", twin), ("day.sw", &day)]);
        assert_eq!(codes(&found), ["E-AMBIGUOUS"], "{imports}");
        assert!(
            found[0].message.contains("`Lib.Range.R`")
                && found[0].message.contains("`Twin.Range.R`"),
            "{found:#?}"
        );
        assert!(
            found[0].notes.iter().all(|n| !n.contains("library has")),
            "{found:#?}"
        );
    }
}

/// A project on disk read one file at a time: `DiskFiles` without its
/// parallel `read_all`.
struct OneByOne(stitchwort_driver::project::DiskFiles);

impl Files for OneByOne {
    fn entries(&self, dir: &str) -> std::io::Result<Vec<Entry>> {
        self.0.entries(dir)
    }

    fn read(&self, path: &str) -> std::io::Result<String> {
        self.0.read(path)
    }
}

/// A generated project of nested folders, more files than a handful, with
/// `unreadable` made unreadable.
fn generated_project(name: &str, unreadable: &[&str]) -> TempFolder {
    use std::os::unix::fs::PermissionsExt;
    let dir = TempFolder::new(&format!("stitchwort-readall-{name}"));
    std::fs::write(dir.join("stitchwort.yaml"), "sources: [src]\n").unwrap();
    for a in 0..5 {
        for b in 0..4 {
            let folder = dir.join(format!("src/d{a}/e{b}"));
            std::fs::create_dir_all(&folder).unwrap();
            for c in 0..5 {
                let text = format!(
                    "namespace N{a}{b}{c}\n-- {}\n",
                    "x".repeat(a * 100 + b * 10 + c)
                );
                std::fs::write(folder.join(format!("f{c}.sw")), text).unwrap();
            }
        }
    }
    std::fs::write(dir.join("src/top.sw"), "namespace Top\n").unwrap();
    std::fs::write(dir.join("src/d1/notes.txt"), "not a source\n").unwrap();
    for path in unreadable {
        std::fs::set_permissions(dir.join(path), std::fs::Permissions::from_mode(0o000)).unwrap();
    }
    dir
}

type ReadProject = Result<Vec<(String, String)>, Vec<String>>;

fn read_both(dir: &std::path::Path) -> [ReadProject; 2] {
    let read = |files: &dyn Files| {
        let mut sources = stitchwort_syntax::SourceMap::new();
        project_sources(files, "proj", &mut sources).map_err(|ds| {
            ds.iter()
                .map(|d| format!("{}: {}", d.code, d.message))
                .collect()
        })
    };
    let disk = || stitchwort_driver::project::DiskFiles {
        root: dir.to_path_buf(),
    };
    [read(&disk()), read(&OneByOne(disk()))]
}

/// SW-4828: reading a project's files together gives the same list, order
/// and texts as reading them one by one.
#[test]
fn reading_a_project_in_parallel_matches_one_by_one() {
    let dir = generated_project("same", &[]);
    let [parallel, one_by_one] = read_both(&dir);
    let parallel = parallel.unwrap();
    assert_eq!(parallel.len(), 101);
    assert_eq!(parallel, one_by_one.unwrap());
    assert!(parallel.windows(2).all(|w| w[0].0 < w[1].0));
}

/// SW-4828: unreadable files give the same errors, in the same order.
#[test]
fn reading_a_project_in_parallel_reports_the_same_unreadable_files() {
    let dir = generated_project("locked", &["src/d3/e1/f2.sw", "src/d0/e2/f4.sw"]);
    let [parallel, one_by_one] = read_both(&dir);
    let (parallel, one_by_one) = (parallel.unwrap_err(), one_by_one.unwrap_err());
    assert_eq!(parallel.len(), 2, "{parallel:#?}");
    assert!(parallel[0].contains("src/d0/e2/f4.sw"), "{parallel:#?}");
    assert_eq!(parallel, one_by_one);
}

/// `Parse.one` in `P.Own`, where `def Parse.one` makes `P.Own.Parse` the
/// module's own namespace, stops resolving when a project namespace
/// `P.Own.Parse.Deep` starts below it. The error says so, instead of
/// suggesting `import Std (Parse)`, which would not help (SW-6320).
#[test]
fn a_namespace_below_an_own_namespace_is_named_as_what_hides_the_library_one() {
    let errors = errors(&[
        (
            "src/Own.sw",
            "namespace P.Own\n\ndef Parse.one: Nat := 1\n\ndef two: Nat := Parse.one + 1\n",
        ),
        (
            "src/Own/Parse/Deep.sw",
            "namespace P.Own.Parse.Deep\n\ndef g: Nat := 1\n",
        ),
    ]);
    assert_eq!(
        errors.iter().map(|d| d.code).collect::<Vec<_>>(),
        ["E-UNKNOWN-NAME"]
    );
    let notes = errors[0].notes.join("\n");
    assert!(
        notes.contains("`P.Own.Parse` is now a namespace of this project")
            && notes.contains("`Std.Parse…`")
            && !notes.contains("import Std (Parse)"),
        "{notes}"
    );
}

/// A project and its main type often share a name. In a file that imports the
/// type, a full name in the project's namespaces is read as something of the
/// type's, and the error says that both are there (SW-8771).
#[test]
fn a_full_name_behind_a_type_of_the_same_name_says_what_to_import() {
    let errors = errors(&[
        (
            "src/Data.sw",
            "namespace Shop.Data\n\ntype Shop = { size: Nat }\n",
        ),
        (
            "src/Api.sw",
            "namespace Shop.Api\n\ndef Paths.orders: Nat := 1\n",
        ),
        (
            "src/Use.sw",
            "namespace Shop.Use\nimport Shop.Data (Shop)\n\n\
             def size (shop: Shop): Nat := shop.size + Shop.Api.Paths.orders\n",
        ),
    ]);
    assert_eq!(
        errors.iter().map(|d| d.code).collect::<Vec<_>>(),
        ["E-UNKNOWN-FIELD"]
    );
    assert_eq!(
        errors[0].notes,
        [
            "`Shop.Api` is a namespace of this project, but `Shop` is the type `Shop.Data.Shop` \
          in this file, which comes first: add `import Shop.Api (Paths)` and write \
          `Paths.orders`"
        ]
    );
}

/// SW-8790: in a file with a type named like the project, `Shop.…` is read as
/// that type's, so no message says to write a name of the project in full; and
/// what each says instead checks.
#[test]
fn a_name_in_full_is_advised_only_where_it_is_read_as_one() {
    let store = (
        "src/Store.sw",
        "namespace Shop.Store\n\ntype Shop = { size: Nat }\n",
    );
    let first = (
        "src/First.sw",
        "namespace Shop.First\n\ndef ask: Nat := 1\n",
    );
    let other = (
        "src/Other.sw",
        "namespace Shop.Other\n\ndef ask: Nat := 2\n",
    );
    let using = |imports: &str, body: &str| {
        format!("namespace Shop.Use\nimport Shop.Store (Shop)\n{imports}\n{body}\n")
    };
    let refused = |imports: &str, body: &str| {
        let text = using(imports, body);
        let errors = errors(&[store, first, other, ("src/Use.sw", &text)]);
        assert_eq!(errors.len(), 1, "{errors:?}");
        let labels = errors[0].labels.iter().map(|l| l.message.clone());
        labels.chain(errors[0].notes.clone()).collect::<Vec<_>>()
    };
    let checks = |imports: &str, body: &str| {
        let text = using(imports, body);
        let (session, result) = load_target(
            &[store, first, other, ("src/Use.sw", &text)],
            &Target::Everything,
        );
        result.expect("checks");
        (session.warnings.iter())
            .flat_map(|d| d.notes.clone())
            .collect::<Vec<_>>()
    };

    assert_eq!(
        refused("", "def a: Nat := First.ask"),
        [
            "not in scope",
            "`First` is the namespace `Shop.First`: add `import Shop (First)`"
        ]
    );
    checks("import Shop (First)", "def a: Nat := First.ask");

    let renamed = "import Shop.First (ask as firstAsk)";
    assert_eq!(
        refused(
            "import Shop.First (ask)\nimport Shop.Other (ask)",
            "def a: Nat := ask"
        ),
        [
            "two imports bring this name".to_string(),
            format!("import one of them under another name, `{renamed}`, and write `firstAsk`")
        ]
    );
    checks(
        &format!("{renamed}\nimport Shop.Other (ask)"),
        "def a: Nat := firstAsk + ask",
    );

    // A declaration of the file's own has the name.
    let own = "def ask: Nat := 3\n\n";
    let note = refused("", &format!("{own}def a: Nat := Shop.First.ask")).remove(1);
    assert!(
        note.ends_with(&format!("add `{renamed}` and write `firstAsk`")),
        "{note}"
    );
    checks(renamed, &format!("{own}def a: Nat := firstAsk"));
    assert_eq!(
        checks("import Shop.First (..)", &format!("{own}def a: Nat := ask")),
        [format!(
            "add `{renamed}` and write `firstAsk` to mean the imported one, or rename this \
             declaration"
        )]
    );
}

/// SW-8804: the same for a method that two imported namespaces add to a type:
/// in a file with a type named like the project, neither can be written in full.
#[test]
fn a_method_two_imports_add_is_named_as_the_file_reads_it() {
    let store = (
        "src/Store.sw",
        "namespace Shop.Store\n\ntype Shop = { size: Nat }\n\ntype Grid = { size: Nat }\n",
    );
    let first = (
        "src/First.sw",
        "namespace Shop.First\n\nimport Shop.Store (Grid)\n\ndef Grid.grown (g: Grid): Nat := g.size + 1\n",
    );
    let other = (
        "src/Other.sw",
        "namespace Shop.Other\n\nimport Shop.Store (Grid)\n\ndef Grid.grown (g: Grid): Nat := g.size + 2\n",
    );
    let using = |imports: &str, body: &str| {
        format!(
            "namespace Shop.Use\nimport Shop.First (..)\nimport Shop.Other (..)\n{imports}\n\
             def a (g: Grid): Nat := {body}\n"
        )
    };
    let note = |imports: &str| {
        let text = using(imports, "g.grown");
        let errors = errors(&[store, first, other, ("src/Use.sw", &text)]);
        assert_eq!(errors.len(), 1, "{errors:?}");
        errors[0].notes.join("\n")
    };
    let checks = |imports: &str, body: &str| {
        let text = using(imports, body);
        let files = [store, first, other, ("src/Use.sw", &text)];
        load_target(&files, &Target::Everything).1.expect("checks");
    };

    let grid = "import Shop.Store (Grid)\n";
    assert_eq!(
        note(grid),
        "this file imports both; write the one you mean in full, e.g. `Shop.First.Grid.grown g …`"
    );
    checks(grid, "Shop.First.Grid.grown g");

    let shop = "import Shop.Store (Grid, Shop)\n";
    assert_eq!(
        note(shop),
        "this file imports both; write the one you mean with its namespace, e.g. add \
         `import Shop (First)` and write `First.Grid.grown g …`"
    );
    checks(
        &format!("{shop}import Shop (First)\n"),
        "First.Grid.grown g",
    );
}

/// SW-4632: a host that loads several files into one session sees only the
/// latest load's broken tests: a file whose test doesn't parse, then a clean
/// file, doesn't report the first file's test again.
#[test]
fn loading_a_file_forgets_the_broken_tests_of_an_earlier_one() {
    let mut session = Session::new();
    let first = "namespace One\n\ndef k: Nat := 1\n\ntest \"bad test\" := k == (1\n";
    assert!(session.load("one.sw", first).is_err());
    assert_eq!(session.elab.broken_tests().len(), 1);
    session
        .load("two.sw", "namespace Two\n\ntest \"fine\" := 1 == 1\n")
        .expect("the clean file checks");
    let results = session.with_broken_tests(session.run_tests(&Cache::disabled()), |_| true);
    let names: Vec<&str> = results.iter().map(|r| r.name.as_str()).collect();
    assert_eq!(names, ["fine"]);
    assert!(session.elab.failed_decls().is_empty());
}
