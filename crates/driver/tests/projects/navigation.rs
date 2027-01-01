//! The code navigation index (docs/proposals/code-navigation.md): which
//! declaration or binder each written name refers to. Sources are in memory;
//! the snapshots list each reference as `line:col text -> target`.

use stitchwort_driver::driver::Session;
use stitchwort_driver::nav::{index_json, index_of};
use stitchwort_elab::{NavIndex, NavTarget};
use stitchwort_syntax::Span;

const NAV: &str = "namespace Nav

import Lib (Range)

type Shape =
  | Circle (r: Nat)
  | Square (side: Nat)

def area (s: Shape): Nat :=
  match s with
    | Circle r => r * r * 3
    | Square side => side * side

def total (xs: List Nat): Nat :=
  def go (acc: Nat) (ys: List Nat): Nat :=
    match ys with
      | [] => acc
      | Cons y rest => go (acc + y) rest
  let start := 0
  go start xs

def doubled (xs: List Nat): List Nat := xs.map (n => n + n)

def piped (xs: List Nat): List Nat := xs |> .map (n => n + 1)

def width (r: Range): Nat := r.hi

def qualified (r: Lib.Range): Nat := Lib.Range.size r

def build: Range := { lo = 1, hi = 2 }
";

const LIB: &str = "namespace Lib

type Range = { lo: Nat, hi: Nat }

def Range.size (r: Range): Nat := r.hi + r.lo
";

fn project() -> Session {
    let mut session = Session::navigable();
    let files = vec![
        ("proj/src/Nav/Nav.sw".to_string(), NAV.to_string()),
        ("proj/src/Lib/Lib.sw".to_string(), LIB.to_string()),
    ];
    let target = stitchwort_driver::project::Target::Everything;
    session
        .load_project_sources("proj", files, &target)
        .expect("checks");
    session
}

/// `text` of `span`, `line:col` of its start (both from 1).
fn place(session: &Session, span: Span) -> (String, String) {
    let file = session.sources.get(span.file);
    let before = &file.text[..span.start as usize];
    let line = before.matches('\n').count() + 1;
    let col = before.rsplit('\n').next().unwrap().chars().count() + 1;
    (
        file.text[span.range()].to_string(),
        format!("{}:{line}:{col}", file.name.rsplit('/').next().unwrap()),
    )
}

fn lines(session: &Session, index: &NavIndex, only: &str) -> String {
    let mut out = String::new();
    for r in &index.refs {
        let (text, at) = place(session, r.span);
        if !at.starts_with(only) {
            continue;
        }
        let text = r.dot.as_ref().map_or(text, |d| d.clone());
        let target = match &r.target {
            NavTarget::Symbol(i) => {
                let s = &index.symbols[*i];
                let (_, at) = place(session, s.span);
                format!("{} [{}] {at}", s.name, s.kind)
            }
            NavTarget::Binder { name, span } => {
                let (_, at) = place(session, *span);
                format!("local {name} {at}")
            }
        };
        let ty = r.ty.as_deref().unwrap_or("");
        out.push_str(&format!("{at} {text} -> {target} : {ty}\n"));
    }
    out
}

#[test]
fn references_of_a_project() {
    let session = project();
    let index = index_of(&session);
    insta::assert_snapshot!("nav-project", lines(&session, &index, "Nav.sw"));
}

/// The specific entries the language server and the editor depend on.
#[test]
fn the_entries_of_each_kind() {
    let session = project();
    let index = index_of(&session);
    let all = lines(&session, &index, "Nav.sw");
    for expected in [
        // an import
        "Nav.sw:3:13 Range -> Lib.Range [record] Lib.sw:3:6",
        // a qualified name
        "Nav.sw:28:38 Lib.Range.size -> Lib.Range.size [def] Lib.sw:5:5",
        // dot notation on a List, chosen by the type of `xs`
        "Nav.sw:22:44 map -> Std.List.map [def]",
        // a pipe
        "Nav.sw:24:46 map -> Std.List.map [def]",
        // a constructor in a pattern
        "Nav.sw:11:7 Circle -> Nav.Shape.Circle [ctor] Nav.sw:6:5",
        "Nav.sw:18:9 Cons -> Std.List.Cons [ctor]",
        // a record field: projection and literal
        "Nav.sw:26:32 hi -> Lib.Range.hi [field] Lib.sw:3:25",
        "Nav.sw:30:23 lo -> Lib.Range.lo [field] Lib.sw:3:16",
        // a local def, and a let variable
        "Nav.sw:20:3 go -> local go Nav.sw:15:7",
        "Nav.sw:20:6 start -> local start Nav.sw:19:7 : Nat",
        // a pattern variable, and a lambda variable
        "Nav.sw:18:34 y -> local y Nav.sw:18:14 : Nat",
        "Nav.sw:22:58 n -> local n Nav.sw:22:49 : Nat",
    ] {
        assert!(all.contains(expected), "missing `{expected}` in\n{all}");
    }
}

/// A name imported under another name (`import M (x as y)`): the item's
/// old and new names, and each use of the new one, refer to the
/// declaration, so hover and go to definition show the real one
/// (docs/proposals/import-aliases.md §11).
#[test]
fn renamed_imports_refer_to_the_declaration() {
    const USE: &str = "namespace Use

import Lib (Range as Span)
import Lib.Range (size as width)

def whole (s: Span): Nat := width s

def made: Nat := Span.size { lo = 1, hi = 2 }
";
    let mut session = Session::navigable();
    let files = vec![
        ("proj/src/Use/Use.sw".to_string(), USE.to_string()),
        ("proj/src/Lib/Lib.sw".to_string(), LIB.to_string()),
    ];
    let target = stitchwort_driver::project::Target::Everything;
    session
        .load_project_sources("proj", files, &target)
        .expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "Use.sw");
    for expected in [
        "Use.sw:3:13 Range -> Lib.Range [record] Lib.sw:3:6",
        "Use.sw:3:22 Span -> Lib.Range [record] Lib.sw:3:6",
        "Use.sw:4:19 size -> Lib.Range.size [def] Lib.sw:5:5",
        "Use.sw:4:27 width -> Lib.Range.size [def] Lib.sw:5:5",
        "Use.sw:6:15 Span -> Lib.Range [record] Lib.sw:3:6",
        "Use.sw:6:29 width -> Lib.Range.size [def] Lib.sw:5:5",
        "Use.sw:8:18 Span.size -> Lib.Range.size [def] Lib.sw:5:5",
    ] {
        assert!(all.contains(expected), "missing `{expected}` in\n{all}");
    }
}

/// With recording off, nothing is kept.
#[test]
fn off_by_default() {
    let mut session = Session::new();
    let files = vec![("proj/src/Lib/Lib.sw".to_string(), LIB.to_string())];
    let target = stitchwort_driver::project::Target::Everything;
    session
        .load_project_sources("proj", files, &target)
        .expect("checks");
    let index = session.elab.navigation_index(&|_, _| true);
    assert!(index.refs.is_empty() && index.symbols.is_empty());
}

/// What was elaborated is still indexed when a later declaration fails.
#[test]
fn partial_when_checking_fails() {
    let mut session = Session::navigable();
    let source = "def ok (xs: List Nat): Nat := xs.length\n\ndef bad (xs: List Nat): Nat := xs.map (n => n)\n";
    assert!(session.load("one.sw", source).is_err());
    let json = index_json(&session, true, Some(false), "", &[]);
    assert!(json.starts_with(r#"{"version":4,"errors":true,"ok":false,"files":["#));
    assert!(json.contains(r#""name":"Std.List.length""#), "{json}");
    assert!(json.contains(r#""name":"Main.ok","kind":"def""#), "{json}");
}

/// Columns count UTF-16 code units, and lines and columns start at 0.
#[test]
fn columns_are_utf16() {
    let mut session = Session::navigable();
    let source = "def f (t: Text): Text := \"😀\" ++ t\n";
    session.load("one.sw", source).expect("checks");
    let json = index_json(&session, false, None, "", &[]);
    // `t` in the body: `def f (t: Text): Text := "😀" ++ t`; the emoji is
    // one character, two UTF-16 units, so the column is one more than the
    // number of characters before it.
    let chars_before = source[..source.rfind('t').unwrap()].chars().count();
    let expected = format!(
        r#""range":[0,{},0,{}],"binder":{{"name":"t","file":0,"range":[0,7,0,8]}}"#,
        chars_before + 1,
        chars_before + 2
    );
    assert!(json.contains(&expected), "{expected}\n{json}");
}

/// A library target is marked, with the path under `std/` to read it from.
#[test]
fn library_targets_are_marked() {
    let mut session = Session::navigable();
    session
        .load("one.sw", "def f (xs: List Nat): Nat := xs.length\n")
        .expect("checks");
    let json = index_json(&session, false, None, "", &[]);
    assert!(json.contains(r#"{"path":"crates/elab/src/std/core/Data.sw","std":"core/Data.sw"}"#));
    let text =
        stitchwort_driver::nav::std_source("core/Data.sw", session.elab.options.limits.stack)
            .expect("embedded");
    assert!(text.contains("List"));
    assert!(
        stitchwort_driver::nav::std_source("nope.sw", session.elab.options.limits.stack).is_none()
    );
}

/// Diagnostics come with the index: where, what, the other labels and notes.
#[test]
fn diagnostics_are_in_the_index() {
    let mut session = Session::navigable();
    let source = "def f: Nat := \"a\"\n";
    let errors = session.load("one.sw", source).expect_err("fails");
    let json = index_json(&session, true, None, "", &errors);
    assert!(
        json.contains(
            r#""diagnostics":[{"severity":"error","code":"E-TYPE-MISMATCH","message":"type mismatch","file":0,"range":[0,14,0,17],"labels":[{"file":0,"range":[0,14,0,17],"message":"expected `Nat`, but this has type `Text`"}],"notes":[],"fixes":[]}]"#
        ),
        "{json}"
    );
}

/// A name's own declaration refers to it; a single file's names are
/// qualified with `Main.` as a project's are with the namespace; a symbol's
/// range is its last name component; `container` is always there.
#[test]
fn declarations_refer_to_themselves() {
    let mut session = Session::navigable();
    let source = "type Bag = { n: Nat }\n\ndef Bag.size (b: Bag): Nat := b.n\n\ndef use (b: Bag): Nat := b.size\n";
    session.load("one.sw", source).expect("checks");
    let json = index_json(&session, false, None, "", &[]);
    assert!(
        json.contains(
            r#"{"name":"Main.Bag.size","kind":"def","file":0,"range":[2,8,2,12],"fullRange":[2,0,2,33],"container":null,"#
        ),
        "{json}"
    );
    // the declaration's own name, then the use by dot notation: one symbol
    assert!(
        json.contains(r#"{"file":0,"range":[2,8,2,12],"symbol":2,"#),
        "{json}"
    );
    assert!(
        json.contains(r#"{"file":0,"range":[4,27,4,31],"symbol":2,"#),
        "{json}"
    );
    assert!(!json.contains(r#""name":"Bag.size""#), "{json}");
    assert_eq!(
        json.matches(r#""name":"Main.Bag.size""#).count(),
        1,
        "{json}"
    );
}

/// A symbol has its `doc`, its `summary` and its `docMarker` when it has a
/// doc: from `--|` lines only (a plain `--` run is a note, SW-1044), for
/// declarations, constructors, fields and operations, in a program's file
/// and a library's (docs/proposals/documentation.md §5.6).
#[test]
fn symbols_have_docs() {
    let mut session = Session::navigable();
    let source = "\
--| A bag. Of things,
--| counted.
type Bag = { n: Nat, m: Nat }

type Shape =
  --| A circle: `r` is the radius.
  | Circle (r: Nat)
  -- A note, not a doc.
  | Square (side: Nat)

-- Another note, not a doc.
def noted (n: Nat): Nat := n

-- Keep this note.
--| Size of a `Bag`.
def Bag.size (b: Bag): Nat := b.n

def use (b: Bag): Nat := b.size + [1].length
";
    session.load("one.sw", source).expect("checks");
    let json = index_json(&session, false, None, "", &[]);
    // One symbol's JSON, without the rest of the (large) index.
    let symbol = |name: &str| {
        let at = json.find(&format!(r#""name":"{name}""#)).expect(name);
        let end = json[at..].find('}').unwrap();
        &json[at..at + end]
    };
    assert!(
        symbol("Main.Bag").contains(
            r#""doc":"A bag. Of things,\ncounted.","summary":"A bag.","docMarker":"--|""#
        ),
        "{}",
        symbol("Main.Bag")
    );
    let circle = symbol("Main.Shape.Circle");
    assert!(
        circle.contains(
            r#""doc":"A circle: `r` is the radius.","summary":"A circle: `r` is the radius.","docMarker":"--|""#
        ),
        "{circle}"
    );
    let size = symbol("Main.Bag.size");
    assert!(
        size.contains(r#""doc":"Size of a `Bag`.","summary":"Size of a `Bag`.","docMarker":"--|""#),
        "{size}"
    );
    // Fields sharing a line, and an undocumented constructor, have none.
    assert!(
        !symbol("Main.Bag.n").contains("doc"),
        "{}",
        symbol("Main.Bag.n")
    );
    let square = symbol("Main.Shape.Square");
    assert!(!square.contains("doc"), "{square}");
    let noted = symbol("Main.noted");
    assert!(!noted.contains("doc"), "{noted}");
    // A library symbol: the comment above `List.length` in the core.
    let length = symbol("Std.List.length");
    assert!(
        length.contains(r#""doc":"The number of elements: "#)
            && length.contains(r#""docMarker":"--|""#),
        "{length}"
    );
}

/// Names inside the library's files are references too, so that navigation
/// continues there.
#[test]
fn library_files_have_references() {
    let mut session = Session::navigable();
    session
        .load("one.sw", "def f (xs: List Nat): Nat := xs.length\n")
        .expect("checks");
    let index = index_of(&session);
    let std_files = session.elab.std_file_count();
    assert!(
        index.refs.iter().any(|r| r.span.file.index() < std_files),
        "no references in library files"
    );
}

/// The core's own names are references too (it is the first file of the
/// index, `core/Data.sw` among its files): a user of the playground or editor who jumps into it
/// can go on from there. This needs recording from the start of the session,
/// since the core is loaded when the session is made.
#[test]
fn the_core_has_references() {
    let mut session = Session::navigable();
    session
        .load("one.sw", "def f (xs: List Nat): Nat := xs.length\n")
        .expect("checks");
    let index = index_of(&session);
    let in_core = index
        .refs
        .iter()
        .filter(|r| r.span.file.index() == 0)
        .count();
    assert!(in_core > 100, "only {in_core} references in the core");
    // A name used in the core refers to its declaration there.
    let json = index_json(&session, false, None, "", &[]);
    assert!(json.contains(r#"{"path":"crates/elab/src/std/core/Data.sw","std":"core/Data.sw"}"#));
}

/// A library declaration that something refers to has a reference at its own
/// name too, so that hover, definition and references work there when the
/// library file is open.
#[test]
fn library_declarations_refer_to_themselves() {
    let mut session = Session::navigable();
    session
        .load("one.sw", "def f (xs: List Nat): Nat := xs.length\n")
        .expect("checks");
    let index = index_of(&session);
    let at = index
        .symbols
        .iter()
        .position(|s| s.name == "Std.List.length")
        .expect("the symbol");
    let span = index.symbols[at].span;
    assert!(
        index.refs.iter().any(|r| r.span.file == span.file
            && r.span.end == span.end
            && matches!(r.target, NavTarget::Symbol(s) if s == at)),
        "no reference at the declaration of List.length"
    );
}

/// Names inside the `${…}` of a `"""` text, and after it, are placed by their
/// own line and UTF-16 column, though the literal spans several lines.
#[test]
fn positions_inside_and_after_a_multi_line_text() {
    let mut session = Session::navigable();
    let source = "def f (t: Text): Text := \"\"\"\n  😀 ${t}\n  é ${t}\n  \"\"\" ++ t\n";
    session.load("one.sw", source).expect("checks");
    let json = index_json(&session, false, None, "", &[]);
    for range in ["[1,7,1,8]", "[2,6,2,7]", "[3,9,3,10]"] {
        let expected =
            format!(r#""range":{range},"binder":{{"name":"t","file":0,"range":[0,7,0,8]}}"#);
        assert!(json.contains(&expected), "{expected}\n{json}");
    }
}

/// A local's type noted inside an attempt that is then undone (a pipe into a
/// dot section tries the receiver first) is dropped with the attempt's
/// metavariables, not printed after later ones have reused their numbers
/// (that panicked: "applying a data type"). The retry notes it again.
#[test]
fn a_local_noted_in_an_undone_attempt() {
    let mut session = Session::navigable();
    let body = "  xs.filterMap (c => o.flatMap (b => g b c)) |> .head\n";
    let source = format!(
        "def g (b: Nat) (c: Nat): Option Nat := Option.Some (b + c)\n\n\
         def f (xs: List Nat) (o: Option Nat): Option Nat :=\n{body}"
    );
    session.load("one.sw", &source).expect("checks");
    let index = index_of(&session);
    let col = body.find("g b").unwrap() + 3;
    let b = index
        .refs
        .iter()
        .find(|r| place(&session, r.span) == ("b".to_string(), format!("one.sw:4:{col}")))
        .expect("a reference at `b`");
    assert_eq!(b.ty.as_deref(), Some("Nat"));
}

/// The index doesn't depend on a hash map's order (each session's maps are
/// seeded differently): the same source gives the same JSON every time, and
/// the library's `Ord.equal` is named and typed as the field a user writes,
/// not as its generated `%equal` member (SW-244).
#[test]
fn the_index_is_the_same_every_time() {
    let source = "def same: Nat -> Nat -> Bool\n  | a, b => a == b\n\n\
                  def less: Nat -> Nat -> Bool\n  | a, b => a < b\n\n\
                  def both: Nat -> Nat -> Bool\n  | a, b => a == b && a <= b\n";
    let build = || {
        let mut session = Session::navigable();
        session.load("one.sw", source).expect("checks");
        stitchwort_driver::nav::index_json(&session, false, None, "", &[])
    };
    let first = build();
    for _ in 0..10 {
        assert_eq!(build(), first);
    }
    assert!(first.contains("\"name\":\"Std.Ord.equal\""), "{first}");
    assert!(!first.contains("\"name\":\"Std.Ord.%"), "{first}");
}

/// A constructor's field named in a pattern, `C { f = … }`, refers to the
/// field's binder in the constructor's declaration, and shows the field's
/// type (docs/proposals/variant-fields.md §4.3).
#[test]
fn constructor_fields_in_patterns() {
    let source = "type Shape =\n  | Dot { id: Text }\n  | Circle { id: Text, count: Nat }\n\n\
                  def label: Shape -> Text\n  | Circle { count = 0, .. } => \"none\"\n  \
                  | Circle { id, .. } => id\n  | Dot { id } => id\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    for expected in [
        "one.sw:6:14 count -> Main.Shape.Circle.count [field] one.sw:3:24 : Nat",
        "one.sw:7:14 id -> Main.Shape.Circle.id [field] one.sw:3:14 : Text",
        "one.sw:8:11 id -> Main.Shape.Dot.id [field] one.sw:2:11 : Text",
        "one.sw:6:5 Circle -> Main.Shape.Circle [ctor] one.sw:3:5",
    ] {
        assert!(all.contains(expected), "missing `{expected}` in\n{all}");
    }
}

/// A shared field's accessor (docs/proposals/variant-fields.md §9.3), by dot
/// notation, as a section and written in full, refers to the field's binder
/// in the first constructor, and shows the accessor's type.
#[test]
fn shared_fields() {
    let source = "type Shape =\n  | Dot (id: Text)\n  | Circle (count: Nat) (id: Text)\n\n\
                  def name (s: Shape): Text := s.id\n\n\
                  def names (xs: List Shape): List Text := xs.map .id\n\n\
                  def full (s: Shape): Text := Shape.id s\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    for expected in [
        "one.sw:5:32 id -> Main.Shape.id [field] one.sw:2:10 : Shape → Text",
        "one.sw:7:50 id -> Main.Shape.id [field] one.sw:2:10 : Shape → Text",
        "one.sw:9:30 Shape.id -> Main.Shape.id [field] one.sw:2:10 : Shape → Text",
    ] {
        assert!(all.contains(expected), "missing `{expected}` in\n{all}");
    }
}

#[test]
fn update_lemmas() {
    let source = "type Shape =\n  | Dot (id: Text)\n  | Circle (count: Nat) (id: Text)\n\n\
                  theorem renamed (s: Shape): ({ s | id = \"a\" }).id = \"a\" :=\n  \
                    rewrite Shape.id.update.id then byComputing\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    let found = all
        .lines()
        .find(|l| l.contains("-> Main.Shape.id.update.id [theorem]"))
        .unwrap_or_else(|| panic!("no hover on the lemma in\n{all}"));
    assert!(
        found.contains(": ∀ (x: Shape) (id: Text) => ")
            && found.ends_with("{ x | id = id }.id = id"),
        "{found}"
    );
}

/// An implicitly bound variable of a signature (`o` in `Map k v [ord := o]`)
/// is a local variable of its body, so a projection on it navigates
/// (SW-1114): the first use is its binder, and a name that is a declaration
/// is not taken for one.
#[test]
fn implicitly_bound_variables_are_locals() {
    let mut session = Session::navigable();
    let source = "import Std (Map)\n\ndef eqOf (m: Map k v [ord := o]) (x y: k): Decidable (x = y) := o.eq.decide x y\n";
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let first = source.find("[ord := o]").unwrap() + "[ord := ".len();
    let body = source.find("o.eq").unwrap();
    let at = |offset: usize| {
        index.refs.iter().find(|r| {
            r.span.file.index() == session.elab.std_file_count() && r.span.start as usize == offset
        })
    };
    let used = at(body).expect("a reference at `o` in the body");
    assert!(
        matches!(&used.target, NavTarget::Binder { name, span } if name == "o" && span.start as usize == first),
        "the binder is the first use"
    );
    // The projection after it is a reference too.
    assert!(at(body + 2).is_some(), "no reference at `.eq`");
}

/// A lowercase name in a signature that is a declaration's is that
/// declaration, not an implicitly bound variable (SW-1114).
#[test]
fn a_declared_lowercase_name_in_a_signature_is_not_a_variable() {
    let mut session = Session::navigable();
    let source = "def word: Type := Nat\n\ndef g (w: word): Nat := 0\n";
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let at = source.rfind("word").unwrap();
    let found: Vec<_> = index
        .refs
        .iter()
        .filter(|r| {
            r.span.file.index() == session.elab.std_file_count() && r.span.start as usize == at
        })
        .collect();
    assert!(
        matches!(found.as_slice(), [r] if matches!(r.target, NavTarget::Symbol(_))),
        "{} references at `word`, not one to the declaration",
        found.len()
    );
}

/// The names a rename has to change with the variable, or to leave alone
/// (SW-9301): a row variable at the end of each row, a variable that `cases`
/// is given, and the library's `not`, which is no variable of the statement.
#[test]
fn rows_and_cases_use_their_variables() {
    let source = "import Std (Fail)\n\n\
                  def apply (f: Nat → {Fail | row} Nat) (n: Nat): {Fail | row} Nat := f n\n\n\
                  def alone (f: Nat → {row} Nat) (n: Nat): {row} Nat := f n\n\n\
                  type Colour = | Red | Green\n\n\
                  def bonus (c: Colour) (n: Nat): Nat := match c with | Red => n + 1 | Green => n + 2\n\n\
                  theorem bonusGrows ∀ (colour: Colour) (n: Nat): n < bonus colour n := cases colour then arithmetic\n\n\
                  theorem twice ∀ [b: Bool]: not (not b) = b := cases\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    let at = |offset: usize| -> Vec<_> {
        (index.refs.iter())
            .filter(|r| {
                r.span.file.index() == session.elab.std_file_count()
                    && r.span.start as usize == offset
            })
            .collect()
    };
    let is_variable = |offset: usize, binder: usize| {
        assert!(
            matches!(at(offset).as_slice(), [r] if r.ty.is_some()
                && matches!(&r.target, NavTarget::Binder { span, .. } if span.start as usize == binder)),
            "{offset} isn't the variable at {binder} in\n{all}"
        );
    };
    let rows: Vec<usize> = source.match_indices("row}").map(|(i, _)| i).collect();
    for pair in rows.chunks(2) {
        is_variable(pair[1], pair[0]);
    }
    let colours: Vec<usize> = source.match_indices("colour").map(|(i, _)| i).collect();
    assert_eq!(colours.len(), 3);
    is_variable(colours[2], colours[0]);
    let nots: Vec<usize> = source.match_indices("not ").map(|(i, _)| i).collect();
    assert_eq!(nots.len(), 2);
    for not in nots {
        assert!(
            matches!(at(not).as_slice(), [r] if matches!(&r.target,
                NavTarget::Symbol(i) if index.symbols[*i].name == "Std.Bool.not")),
            "`not` at {not} isn't the library's in\n{all}"
        );
    }
}

/// What an attempt was given is known where the attempt was given up, after a
/// dot too (SW-9336): `cases` tried the lemma on the whole goal, and closed it
/// by cases.
#[test]
fn a_name_after_a_dot_in_an_attempt_given_up_is_known() {
    let source = "import Std (Nat)\n\n\
                  type Shape = { side: Nat }\n\n\
                  theorem Shape.spare ∀ [k: Nat] (shape: Shape) (b: Bool) (h: k = 5): (b ∧ True) = b := cases b\n\n\
                  theorem tried ∀ (shape: Shape) (b: Bool): (b ∧ True) = b := cases then shape.spare b cases\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    assert_eq!(
        all.matches("-> Main.Shape.spare [theorem]").count(),
        2,
        "{all}"
    );
}

/// What `byWalking` is to unfold is a use of it (SW-9336).
#[test]
fn what_a_walk_unfolds_is_known() {
    let source = "import Std (Parse, Option, Nat, Bool)\n\
                  \n\
                  def look(): {Parse Nat} Option Nat := Parse.next (n => True)\n\
                  \n\
                  @[walk]\n\
                  theorem givesLook: Parse.Gives Parse.Invariant.any (() => look()) ((v: Option Nat) => True) :=\n\
                  \x20 Parse.readsWeaken (Parse.readsNext (n => True)) (read value proved => byComputing)\n\
                  \n\
                  def once(): {Parse Nat} Option Nat := look()\n\
                  \n\
                  def both(): {Parse Nat} Nat :=\n\
                  \x20 let first := once()\n\
                  \x20 0\n\
                  \n\
                  theorem gives: Parse.Gives Parse.Invariant.any (() => both()) (n => n = 0) := byWalking [unfold once]\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    assert_eq!(all.matches("-> Main.once [def]").count(), 3, "{all}");
}

/// A name that several cases of one arm bind is one variable, wherever they
/// are written (SW-9314): in a `match induct`, in a `match` and in a
/// definition's own arms. A rename changes them all, with the uses in the
/// body, and leaves the arm above alone.
#[test]
fn cases_that_share_an_arm_bind_one_variable() {
    let source = "import Std (List, Nat, Result)\n\n\
                  def countAbove (k: Nat): List Nat → Nat\n\
                  \x20 | [] => 0\n\
                  \x20 | [y, ..ys] => if Nat.leq k y then Succ (countAbove k ys) else countAbove k ys\n\n\
                  theorem few ∀ (k: Nat) (xs: List Nat): countAbove k xs ≤ xs.length := match induct (countAbove k xs) with\n\
                  \x20 | eq1 => arithmetic\n\
                  \x20 | eq2IfTrue shared ys h ih | eq2IfFalse shared ys h ih =>\n\
                  \x20   let same: shared = shared := byComputing\n\
                  \x20   arithmetic\n\n\
                  def matched (r: Result Nat Nat): Nat := match r with\n\
                  \x20 | Ok other | Err other => other + 1\n\n\
                  def clauses: List Nat → Nat\n\
                  \x20 | [third] | [_, third, .._] => third + 1\n\
                  \x20 | _ => 0\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    let binder = |offset: usize| {
        (index.refs.iter())
            .find(|r| {
                r.span.file.index() == session.elab.std_file_count()
                    && r.span.start as usize == offset
            })
            .and_then(|r| match &r.target {
                NavTarget::Binder { span, .. } if r.ty.as_deref() == Some("Nat") => {
                    Some(span.start as usize)
                }
                _ => None,
            })
    };
    // How many times each name is written for the variable of its first place.
    for (name, uses) in [("shared", 4), ("other", 3), ("third", 3)] {
        let written: Vec<usize> = source.match_indices(name).map(|(i, _)| i).collect();
        for &at in &written[..uses] {
            assert_eq!(binder(at), Some(written[0]), "`{name}` at {at} in\n{all}");
        }
        if let Some(&next) = written.get(uses) {
            assert_eq!(binder(next), Some(next), "`{name}` at {next} in\n{all}");
        }
    }
}

/// A field given to a function that takes one of any record type, `.id`, is
/// shown with its type, without which it reads back as nothing (SW-9302); one
/// after an argument that says which record type it is of is shown bare. The
/// type shown is accepted in its own place, and shown the same.
#[test]
fn a_field_of_any_record_type_is_shown_with_its_type() {
    let shown = |body: &str| {
        let source = format!(
            "import Std (FieldOf, List, Nat)\n\n\
             type Guest = {{ id: Nat, visits: Nat }}\n\n\
             def steps (of: FieldOf row a): Nat := of.steps.length\n\n\
             def among (rows: List row) (of: FieldOf row a): Nat := rows.length + of.steps.length\n\n\
             def stated (guests: List Guest) (h: {body}): Nat :=\n\
             \x20 let given := h\n\
             \x20 0\n"
        );
        let mut session = Session::navigable();
        if let Err(errors) = session.load("one.sw", &source) {
            panic!("{body}: {errors:#?}");
        }
        let at = source.find("given").expect("the local");
        let index = index_of(&session);
        let held = (index.refs.iter()).find(|r| {
            r.span.file.index() == session.elab.std_file_count() && r.span.start as usize == at
        });
        held.and_then(|r| r.ty.clone()).expect("a type on hover")
    };
    for (body, expected) in [
        (
            "steps (.id: FieldOf Guest Nat) = 1",
            "steps (.id: FieldOf Guest Nat) = 1",
        ),
        ("among guests .id = 1", "among guests (.id) = 1"),
    ] {
        assert_eq!(shown(body), expected, "showing {body}");
        assert_eq!(shown(expected), expected, "reading {expected} back");
    }
}

/// Names that `names::every_written_name_is_known` found unknown (SW-2631):
/// those that a constructor or a local definition binds by using them, such a
/// name given by `:=`, and a lemma that `cases` tried and didn't need.
#[test]
fn implicitly_bound_and_tried_names_are_known() {
    let source = "import Std (Array)\n\n\
                  type Row: Nat → Type = | Nil2: Row 0 | Cons2 (cells: Array Nat) (rest: Row wide): Row (Succ wide)\n\n\
                  def one: Row 1 := Cons2 [wide := 0] (Array.fromList [1]) Nil2\n\n\
                  type Dial (highest: Nat) = { at: Nat }\n\n\
                  def size (d: Dial high): Nat := high\n\n\
                  def four (d: Dial 4): Nat := size [high := 4] d\n\n\
                  def outer (d: Dial 2): Nat :=\n  def top (e: Dial most): Nat := most + most\n  top d\n\n\
                  theorem spare ∀ [k: Nat] (b: Bool) (h: k = 5): (b ∧ True) = b := cases\n\n\
                  theorem tried ∀ (b: Bool): (b ∧ True) = b := cases then spare b cases\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    let target = |offset: usize| {
        let mut here = index.refs.iter().filter(|r| {
            r.span.file.index() == session.elab.std_file_count() && r.span.start as usize == offset
        });
        match (here.next(), here.next()) {
            (Some(one), None) => &one.target,
            _ => panic!("not one reference at {offset} in\n{all}"),
        }
    };
    for name in ["wide", "high :", "most"] {
        let word = name.trim_end_matches(" :");
        let binder = source.find(&format!("{word})")).expect("bound in a header");
        for (offset, _) in source.match_indices(name) {
            assert!(
                matches!(target(offset), NavTarget::Binder { span, .. } if span.start as usize == binder),
                "{word} at {offset} isn't the one at {binder} in\n{all}"
            );
        }
    }
    let spare = source.rfind("spare").expect("tried");
    assert!(
        matches!(target(spare), NavTarget::Symbol(i) if index.symbols[*i].name == "Main.spare"),
        "{all}"
    );
}

/// More of them: a field that another's default uses, a constructor whose
/// method is called, and a definition before its equation's name.
#[test]
fn names_within_names_and_defaults_are_known() {
    let source = "import Std (Fin)\n\n\
                  type Twice = { x: Nat, twice: Nat := x + x }\n\n\
                  type Hue = | Red | Green\n\n\
                  def Hue.back (h: Hue): Nat := 1\n\n\
                  def one: Nat := Green.back\n\n\
                  def next: Hue → Hue\n  | Red => Green\n  | Green => Red\n\n\
                  def same (first: Hue): Prop := match next first with\n  \
                    | Red => Unit\n  | Green => Void\n\n\
                  theorem atGreen: same Green = Unit := same.eq.red Green byComputing\n\n\
                  test \"index\" := Hue.Green.index == 1 && Hue.count == 2\n\n\
                  type Slot: (size: Nat) → Fin size → Type = | MkSlot (n: Nat) [i: Fin n]: Slot n i\n\n\
                  def big: List Nat → Nat\n  | [] => 0\n  | [x, ..rest] => if 4 ≤ x then x else big rest\n\n\
                  theorem bigHit (x: Nat) (rest: List Nat) (h: 3 < x): big [x, ..rest] = x := big.eq2.ifTrue x rest h\n\n\
                  def nested (n: Nat): Nat :=\n  def go: Nat → Nat\n    | 0 => 0\n    | Succ m => go m\n  go n\n\n\
                  test \"time\" := nested.go.time 2 == 3\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    for (place, word, name) in [
        ("x + x", "x", "Main.Twice.x"),
        ("x }", "x", "Main.Twice.x"),
        ("Green.back", "Green", "Main.Hue.Green"),
        ("back\n", "back", "Main.Hue.back"),
        ("same.eq", "same", "Main.same"),
        ("big.eq2", "big", "Main.big"),
        ("nested.go.time", "nested", "Main.nested"),
        // Two that the compiler makes from one type, at the same place.
        ("index ==", "index", "Main.Hue.index"),
        ("Hue.count", "Hue.count", "Hue.count"),
        // An index's name, which a later one's type uses.
        ("size →", "size", "size"),
    ] {
        let start = source.find(place).expect("written");
        let found: Vec<&str> = (index.refs.iter())
            .filter(|r| r.span.file.index() == session.elab.std_file_count())
            .filter(|r| r.span.range() == (start..start + word.len()))
            .map(|r| match &r.target {
                NavTarget::Symbol(i) => index.symbols[*i].name.as_str(),
                NavTarget::Binder { name, .. } => name,
            })
            .collect();
        assert_eq!(found, [name], "`{word}` of `{place}` in\n{all}");
    }
}

/// Every name in a rewrite list refers to its own declaration, whatever its
/// position, direction or `in` target (SW-2586): a term the rewrite
/// generates (the closing `byComputing`) must not take a written name's place.
#[test]
fn every_name_in_a_rewrite_list() {
    let source = "import Std (Nat)\n\n\
                  type Item = { price: Nat }\n\n\
                  def totalOf: List Item -> Nat\n  \
                    | [] => 0\n  \
                    | [item, ..rest] => item.price + totalOf rest\n\n\
                  theorem totalAppend (others: List Item): (items: List Item) -> totalOf (items ++ others) = totalOf items + totalOf others\n  \
                    | [] => byComputing\n  \
                    | [item, ..rest] => rewrite totalAppend others rest, Nat.addAssoc\n\n\
                  theorem forward (a b c d: Nat): ((a + b) + c) + d = a + (b + (c + d)) :=\n  \
                    rewrite Nat.addAssoc a b c, Nat.addAssoc a (b + c) d, Nat.addAssoc b c d\n\n\
                  theorem mixed (a b c: Nat): (a + b) + c = a + (b + c) :=\n  \
                    rewrite Nat.addComm a b, Nat.addComm b a, Nat.addAssoc a b c\n\n\
                  theorem back (a b c d: Nat): a + (b + (c + d)) = ((a + b) + c) + d :=\n  \
                    rewrite <- Nat.addAssoc b c d, <- Nat.addAssoc a (b + c) d, <- Nat.addAssoc a b c\n\n\
                  theorem within (a b c: Nat) (h: (a + b) + c = 0): a + (b + c) = 0 :=\n  \
                    rewrite <- Nat.addAssoc a b c then h\n\n\
                  theorem at_h (a b c: Nat) (h: a + (b + c) = 0): (a + b) + c = 0 :=\n  \
                    rewrite <- Nat.addAssoc a b c at h then h\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    let mut checked = 0;
    for (name, qualified) in [
        ("Nat.addAssoc", "Std.Nat.addAssoc"),
        ("Nat.addComm", "Std.Nat.addComm"),
    ] {
        for (at, _) in source.match_indices(name) {
            let found: Vec<_> = index
                .refs
                .iter()
                .filter(|r| {
                    r.span.file.index() == session.elab.std_file_count()
                        && r.span.start as usize == at
                })
                .collect();
            assert!(
                matches!(found.as_slice(), [r] if matches!(&r.target,
                    NavTarget::Symbol(i) if index.symbols[*i].name == qualified)),
                "`{name}` at {at}: {} references in\n{all}",
                found.len()
            );
            checked += 1;
        }
    }
    assert_eq!(checked, 12);
}

/// The `f` in `match induct (f args)` refers to `f`, though the term the
/// match writes applies `f.induct` at that same span (SW-2596).
#[test]
fn the_function_in_match_induct() {
    let source = "import Std (Nat)\n\n\
                  def countAbove (k: Nat): List Nat → Nat\n  \
                    | [] => 0\n  \
                    | [x, ..xs] => if k ≤ x then Succ (countAbove k xs) else countAbove k xs\n\n\
                  theorem countAboveLe (k: Nat) (xs: List Nat): countAbove k xs ≤ xs.length :=\n  \
                    match induct (countAbove k xs) with\n    \
                      | eq1 => arithmetic\n    \
                      | eq2IfTrue y ys h ih => ih\n    \
                      | eq2IfFalse y ys h ih => arithmetic\n";
    let mut session = Session::navigable();
    session.load("one.sw", source).expect("checks");
    let index = index_of(&session);
    let all = lines(&session, &index, "one.sw");
    let at = source.find("induct (countAbove").expect("written") + "induct (".len();
    let found: Vec<_> = index
        .refs
        .iter()
        .filter(|r| {
            r.span.file.index() == session.elab.std_file_count() && r.span.start as usize == at
        })
        .collect();
    assert!(
        matches!(found.as_slice(), [r] if matches!(&r.target,
            NavTarget::Symbol(i) if index.symbols[*i].name == "Main.countAbove")),
        "`countAbove` at {at}: {} references in\n{all}",
        found.len()
    );
}
