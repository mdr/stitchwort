//! Namespaces and imports (docs/proposals/namespaces.md, stage 1): what the
//! examples can't show on their own (`examples/accept/namespaces.sw` and the
//! `reject/` examples show the rest).

use crate::diagnostics::error_codes;
use stitchwort_core::hash::data_hash;
use stitchwort_core::registry::Builtin;
use stitchwort_driver::driver::{Cache, Outcome, Session};

fn load(source: &str) -> Session {
    let mut session = Session::new();
    if let Err(errors) = session.load("test.sw", source) {
        panic!("{errors:#?}");
    }
    session
}

fn codes(source: &str) -> Vec<&'static str> {
    let mut session = Session::new();
    match session.load("test.sw", source) {
        Ok(_) => session.warnings.iter().map(|d| d.code).collect(),
        Err(errors) => error_codes(&errors),
    }
}

fn passes(session: &Session) {
    let results = session.run_tests(&Cache::disabled());
    assert!(!results.is_empty());
    for result in &results {
        assert_eq!(result.outcome, Outcome::Passed, "{}", result.name);
    }
}

/// A type's hash includes its full logical name (§7.4): a program's own
/// `List`, declared exactly like the library's, is a different type with a
/// different hash, and so are two same-shaped types in different
/// namespaces.
#[test]
fn types_are_hashed_with_their_full_names() {
    let session = load(
        "type List (a : Type) : Type =\n  | Nil\n  | Cons (head : a) (tail : List a)\n\n\
         type Geometry.Shape : Type =\n  | Square (side : Nat)\n\n\
         type UI.Shape : Type =\n  | Square (side : Nat)\n",
    );
    let g = &session.elab.ev();
    let _op = g
        .machine
        .budget
        .operation(stitchwort_core::Limits::default());
    let library = g.env.registry().data(Builtin::List).unwrap();
    let find = |path: &str| {
        (0..g.env.datas().len())
            .map(stitchwort_core::DataId)
            .find(|d| &**g.data(*d).path() == path)
            .unwrap_or_else(|| panic!("no `{path}`"))
    };
    assert_eq!(&**g.data(library).path(), "Std.List");
    let own = find("Main.List");
    assert_ne!(own, library);
    let hash = |d| data_hash(g, d).unwrap().unwrap();
    assert_ne!(hash(own), hash(library));
    assert_ne!(
        hash(find("Main.Geometry.Shape")),
        hash(find("Main.UI.Shape"))
    );
}

/// Two candidates at one level are only an error where the name is used.
#[test]
fn ambiguity_is_reported_only_where_used() {
    passes(&load(
        "import Std (List, Text)\n\
         import List (length)\n\
         import Text (length)\n\n\
         test \"full names\" := List.length [1] == Text.length \"a\"\n",
    ));
    assert_eq!(
        codes("import List (length)\nimport Text (length)\n\ndef n : Nat := length [1]\n"),
        ["E-AMBIGUOUS"]
    );
}

/// The same thing reached twice isn't ambiguous: an import of a default
/// name, or `not` both as the alias and imported from `Bool`.
#[test]
fn the_same_thing_twice_is_not_ambiguous() {
    passes(&load(
        "import Bool (not)\n\
         import Std (List)\n\n\
         test \"not\" := not False\n\
         test \"list\" := List.length (Cons 1 Nil) == 1\n",
    ));
}

/// Importing the same name twice is a warning.
#[test]
fn importing_twice_is_a_warning() {
    assert_eq!(
        codes("import List (length, length)\n\ndef n : Nat := length [1]\n"),
        ["L-IMPORT-TWICE"]
    );
}

/// A type brings its constructors with it, through an import as through
/// the default set. (`Comp`'s constructors are proof-only (D1145), so they
/// are used in a theorem.)
#[test]
fn constructors_come_with_an_imported_type() {
    load(
        "import Std (List)\n\
         import Std.Effect (Comp)\n\n\
         theorem two (one : Comp Std.Builtin.UnitType (o => Std.Builtin.UnitType) Nat) :\n    \
         List.length [Done 1, Call () (u => one)] = 2 := byComputing\n",
    );
}

/// An import may name a constructor (D3503): listed beside its type it adds
/// nothing, since the type brings its constructors; listed alone it imports
/// just that constructor, not its type or the type's other constructors.
#[test]
fn a_constructor_may_be_named_in_an_import_list() {
    load(
        "import Turns (Move, Clockwise)\n\
         import Turns (Counterclockwise)\n\n\
         type Turns.Move : Type =\n  | Forward\n  | Clockwise\n  | Counterclockwise\n\n\
         def turn : Move := Clockwise\n\n\
         test \"with its type\" := turn == Clockwise\n\
         test \"alone\" := Counterclockwise == Counterclockwise\n",
    );
    // Alone, the constructor is imported; its type and the type's other
    // constructors are not.
    assert_eq!(
        codes(
            "import Turns (Clockwise)\n\n\
             type Turns.Move : Type =\n  | Forward\n  | Clockwise\n\n\
             def turn : Move := Clockwise\n"
        ),
        ["E-UNKNOWN-NAME"]
    );
}

/// The extension check is on what the qualifier means, not its spelling:
/// an imported library type can't be added to either, nor can a library
/// namespace that isn't a type.
#[test]
fn library_namespaces_are_closed_however_they_are_reached() {
    for source in [
        "import Std.Effect (Comp)\n\ndef Comp.size : Nat := 0\n",
        "def Text.size : Nat := 0\n",
        "import Std (Effect)\n\ndef Effect.size : Nat := 0\n",
        "def Std.size : Nat := 0\n",
    ] {
        assert_eq!(codes(source), ["E-STD-NAMESPACE"], "{source}");
    }
}

/// So does a name that two of the library's namespaces share, whichever of
/// them is meant (SW-8673).
#[test]
fn an_ambiguous_library_namespace_is_closed_too() {
    let imports = "import Std.Sql.Query (..)\nimport Std.Sql.Ordered (..)\n\n";
    assert_eq!(
        codes(&format!("{imports}def Narrows.foo : Nat := 0\n")),
        ["E-STD-NAMESPACE"]
    );
    // A name of the program's own is meant before either.
    assert!(
        codes(&format!(
            "{imports}type Narrows = | Narrow\n\ndef Narrows.foo : Nat := 0\n"
        ))
        .is_empty()
    );
}

/// A type named `Std` would put what the compiler derives for it
/// (`Std.==`) in the library's namespace: refused as a declaration written
/// there is, at the type, and not as a failure of the derivation (SW-7748).
#[test]
fn a_type_named_std_is_refused_at_the_type() {
    for source in [
        "type Std = | S\n",
        "type Std = { size: Nat }\n",
        "namespace Mine\n\ntype Std = | S\n",
    ] {
        assert_eq!(codes(source), ["E-STD-NAMESPACE"], "{source}");
    }
}

/// Qualified names work in every position: expressions, types, patterns,
/// rows and handler clauses.
#[test]
fn qualified_names_work_everywhere() {
    passes(&load(
        "ability Console.Log where\n  \
         log : Text -> {Console.Log} ()\n\n\
         def collect (f : () -> {Console.Log} Nat) : Std.List Text :=\n  \
         handle f () with\n    \
         | return x => []\n    \
         | Console.Log.log t, k => Cons t (k ())\n\n\
         def twice () : {Console.Log} Nat :=\n  \
         Console.Log.log \"a\"\n  \
         Console.Log.log \"b\"\n  \
         2\n\n\
         def isEmpty : Std.List Nat -> Bool\n  \
         | Std.List.Nil => True\n  \
         | Std.List.Cons x xs => False\n\n\
         test \"rows and clauses\" := Std.List.length (collect twice) == 2\n\
         test \"patterns\" := isEmpty Std.List.Nil\n",
    ));
}

/// An operation is visible by its short name only where its ability is:
/// `Console.Log`'s `log` isn't, since `Console.Log` isn't at the root.
#[test]
fn operations_follow_their_ability() {
    let ability = "ability Console.Log where\n  log : Text -> {Console.Log} ()\n\n";
    assert_eq!(
        codes(&format!(
            "{ability}def f () : {{Console.Log}} () := log \"a\"\n"
        )),
        ["E-UNKNOWN-NAME"]
    );
    load(&format!(
        "import Console.Log (log)\n\n{ability}def f () : {{Console.Log}} () := log \"a\"\n"
    ));
}

/// A lowercase name in a type that's imported means the import, with a
/// warning, as for the module's own names (§4.11).
#[test]
fn an_imported_name_in_a_type_is_not_a_type_variable() {
    assert!(
        codes("import List (length)\n\ndef f (x : length) : Nat := 0\n")
            .iter()
            .any(|c| *c == "W-MODULE-NAME" || c.starts_with("E-"))
    );
}

fn path_hash(session: &Session, path: &str) -> stitchwort_core::hash::ContentHash {
    let g = &session.elab.ev();
    let id = g
        .env
        .defs()
        .iter()
        .position(|d| &**d.path() == path)
        .unwrap_or_else(|| panic!("no definition `{path}`"));
    stitchwort_core::hash::def_hash(g, stitchwort_core::DefId(id))
        .unwrap()
        .expect("checked")
}

fn data_path_hash(session: &Session, path: &str) -> stitchwort_core::hash::ContentHash {
    let g = &session.elab.ev();
    let id = (0..g.env.datas().len())
        .map(stitchwort_core::DataId)
        .find(|d| &**g.data(*d).path() == path)
        .unwrap_or_else(|| panic!("no type `{path}`"));
    data_hash(g, id).unwrap().unwrap()
}

/// A namespace line puts a file's types in the namespace, and their hashes
/// with it (docs/proposals/multi-file.md §4.3, §8.1).
#[test]
fn a_namespace_line_puts_types_in_it() {
    let ty = "type T: Type =\n  | MkT (n: Nat)\n";
    let none = load(ty);
    let demo = load(&format!("namespace Demo\n\n{ty}"));
    let other = load(&format!("namespace Other\n\n{ty}"));
    let none_hash = data_path_hash(&none, "Main.T");
    let demo_hash = data_path_hash(&demo, "Demo.T");
    let other_hash = data_path_hash(&other, "Other.T");
    assert_ne!(none_hash, demo_hash);
    assert_ne!(demo_hash, other_hash);
}

/// A definition that mentions no type of the file doesn't know whether the
/// file has a namespace line.
#[test]
fn definitions_hash_the_same_with_or_without_a_namespace_line() {
    let def = "def double (n: Nat): Nat := n + n\n";
    let none = load(def);
    let demo = load(&format!("namespace Demo\n\n{def}"));
    assert_eq!(
        path_hash(&none, "Main.double"),
        path_hash(&demo, "Demo.double")
    );
}

/// `main` is the namespace's own.
#[test]
fn a_namespaced_file_runs_its_main() {
    let mut session = load("namespace Demo\n\ndef main(): {IO} () := IO.print \"hello\"\n");
    assert_eq!(session.simulate(&[]).unwrap(), ["hello"]);
}

/// Tests' internal names carry the namespace, so two files' tests, and the
/// helpers lifted out of them, don't collide.
#[test]
fn two_namespaced_files_in_one_session_have_separate_tests() {
    let file = |ns: &str, name: &str| {
        format!(
            "namespace {ns}\n\n\
             test \"{name}\" := match 1 with\n  | 0 => False\n  | Succ k => True\n"
        )
    };
    let mut session = Session::new();
    session.load("a.sw", &file("A", "first")).unwrap();
    session.load("b.sw", &file("B", "second")).unwrap();
    passes(&session);
}

fn error_of(source: &str) -> Vec<stitchwort_syntax::Diagnostic> {
    let mut session = Session::new();
    session.load("test.sw", source).expect_err("refused")
}

#[test]
fn a_wildcard_import_brings_a_namespaces_names() {
    let session = load(
        "import List (..)\n\n\
         def go(xs: List Nat): Nat := sum (map (filter (reverse xs) (x => not (x == 0))) (x => x + 1))\n\n\
         def nil(): List Nat := Nil\n\n\
         test \"go\" := go (Cons 1 (Cons 2 Nil)) == 5\n",
    );
    passes(&session);
}

/// An own declaration beats a wildcard (no clash), a named import beats it,
/// and a wildcard that brings the default name again isn't ambiguous.
#[test]
fn wildcard_precedence_in_a_file() {
    passes(&load(
        "import List (..)\n\n\
         def reverse (xs: List Nat): List Nat := xs\n\n\
         test \"own\" := reverse [1, 2] == [1, 2]\n",
    ));
    passes(&load(
        "import List (..)\nimport Text (length)\n\n\
         test \"named\" := length \"abc\" == 3\n",
    ));
    passes(&load(
        "import Bool (..)\n\ntest \"same thing\" := not True == False\n",
    ));
}

#[test]
fn two_wildcards_are_ambiguous_only_where_used() {
    load(
        "import Std (List)\nimport List (..)\nimport Text (..)\n\ntest \"qualified\" := List.length [1] == 1\n",
    );
    let found =
        error_of("import List (..)\nimport Text (..)\n\ndef n(xs: List Nat): Nat := length xs\n");
    assert_eq!(found[0].code, "E-AMBIGUOUS");
    assert!(
        found[0]
            .notes
            .iter()
            .any(|n| n.contains("import it by name")),
        "{found:#?}"
    );
}

#[test]
fn importing_everything_twice_is_a_warning() {
    assert_eq!(
        codes("import List (..)\nimport List (..)\n\ndef x(): Nat := 1\n"),
        ["L-IMPORT-TWICE"]
    );
}

#[test]
fn a_wildcard_name_in_a_type_is_not_a_type_variable() {
    assert!(
        codes("import List (..)\n\ndef f (x : length) : Nat := 0\n")
            .iter()
            .any(|c| *c == "W-MODULE-NAME" || c.starts_with("E-"))
    );
}

#[test]
fn wildcard_refusals_in_a_file() {
    for source in [
        "import Std (..)\n",
        "import Shape (..)\n\ntype Shape: Type =\n  | Square (side: Nat)\n",
        "namespace Demo\n\nimport Demo (..)\n\ndef x(): Nat := 1\n",
    ] {
        assert_eq!(codes(source), ["E-IMPORT-WILDCARD"], "{source}");
    }
}

#[test]
fn a_failed_wildcard_doesnt_cascade() {
    assert_eq!(
        codes("import Nope (..)\n\ndef x(): Nat := foo\n"),
        ["E-IMPORT-UNKNOWN"]
    );
    assert_eq!(
        codes("import Std (..)\n\ndef x(): Nat := foo\n"),
        ["E-IMPORT-WILDCARD"]
    );
}

#[test]
fn wildcards_still_work_for_eval_after_a_single_file() {
    let mut session = Session::new();
    session
        .load(
            "test.sw",
            "import List (..)\n\ndef double(n: Nat): Nat := n + n\n",
        )
        .unwrap();
    let expr = session
        .parse_expression("<eval>", "map [1, 2] double")
        .unwrap();
    session.elab.infer_expr(&expr).unwrap();
}

/// D50: a library namespace that isn't a default name is a qualifier only
/// through an import or its full name.
#[test]
fn non_default_library_namespaces_need_an_import() {
    let proof = "theorem flip (a : Nat) (b : Nat) (p : a = b) : b = a := ";
    assert_eq!(codes(&format!("{proof}Eq.flipped p\n")), ["E-UNKNOWN-NAME"]);
    assert!(codes(&format!("{proof}Std.Eq.flipped p\n")).is_empty());
    assert!(codes(&format!("import Std (Eq)\n\n{proof}Eq.flipped p\n")).is_empty());
    // Dot notation finds the namespace from the type.
    assert!(codes(&format!("{proof}p.flipped\n")).is_empty());
    // The same holds for `Effect`, and an import path is read in full.
    assert_eq!(
        codes("import Effect (Comp)\n\ndef x : Nat := 0\n"),
        ["E-IMPORT-UNKNOWN"]
    );
    // (The imported name is used, so `L-UNUSED-IMPORT` stays quiet.)
    assert!(
        codes(
            "import Std.Effect (Comp)\n\n\
         def x (c : Comp Std.Builtin.UnitType (o => Std.Builtin.UnitType) Nat) : Nat := 0\n"
        )
        .is_empty()
    );
    // An imported namespace is the library's, so it can't be added to.
    assert_eq!(
        codes("import Std (Effect)\n\ndef Effect.size : Nat := 0\n"),
        ["E-STD-NAMESPACE"]
    );
}

/// Without the import, a program's own `Eq.foo` is its own namespace, not
/// the library's.
#[test]
fn a_programs_own_eq_namespace_is_its_own() {
    assert!(codes("def Eq.size : Nat := 0\n\ndef n : Nat := Eq.size\n").is_empty());
    assert_eq!(
        codes("import Std (Eq)\n\ndef Eq.size : Nat := 0\n"),
        ["E-STD-NAMESPACE"]
    );
}

// ------------------------------------------------- the slim prelude (SW-213)

/// A prelude type's namespace needs an import (D260): the error says which.
#[test]
fn a_prelude_types_functions_need_its_namespace_imported() {
    let found = error_of("def n: Nat := List.length [1, 2]\n");
    assert_eq!(found[0].code, "E-UNKNOWN-NAME");
    assert!(
        found[0]
            .notes
            .iter()
            .any(|n| n.contains("`List.length` needs `import Std (List)`")),
        "{found:#?}"
    );
    // Importing it is not a duplicate of the prelude, and isn't warned about.
    assert_eq!(
        codes("import Std (List)\n\ndef n: Nat := List.length [1, 2]\n"),
        Vec::<&str>::new()
    );
    // The full name always works.
    assert_eq!(
        codes("def n: Nat := Std.List.length [1, 2]\n"),
        Vec::<&str>::new()
    );
}

/// The type's own declaration comes with it: its constructors, fields,
/// operations and methods. Dot notation and pipes need no import (D261).
#[test]
fn a_prelude_types_own_declaration_and_dot_notation_need_no_import() {
    passes(&load(
        "type Person = { name: Text, age: Nat }\n\n\
         def xs: List Nat := List.Cons 1 List.Nil\n\n\
         def c: Ordering := Ord.compare 1 2\n\n\
         def main(): {IO} () := IO.print \"hi\"\n\n\
         test \"dot\" := [1, 2].length == 2\n\
         test \"pipe\" := ([1, 2] |> .map (x => x + 1) |> .sum) == 5\n\
         test \"field\" := ({ name = \"a\", age = 3 }: Person).age == 3\n\
         test \"constructor\" := xs == [1]\n",
    ));
}

/// `Map`, `Set`, `Vec` and `Fin` aren't in the prelude (D266): even the
/// type's name needs an import.
#[test]
fn library_types_outside_the_prelude_need_an_import() {
    let found = error_of("def f (m: Map Nat Nat): Nat := 0\n");
    assert!(
        found[0]
            .notes
            .iter()
            .any(|n| n.contains("add `import Std (Map)`")),
        "{found:#?}"
    );
    assert_eq!(
        codes("import Std (Map)\n\ndef f (m: Map Nat Nat): Nat := 0\n"),
        Vec::<&str>::new()
    );
}

/// SW-403: the `import` a hint suggests works when pasted, whether or not
/// the library namespace is already open.
#[test]
fn suggested_imports_work_when_pasted() {
    for (header, name) in [
        ("", "Done"),
        ("", "Call"),
        ("import Std (Effect)\n\n", "Done"),
        ("import Std (Effect)\n\n", "Call"),
    ] {
        let source = format!("{header}def x: Nat := {name}\n");
        let mut session = Session::new();
        let errors = session.load("test.sw", &source).expect_err("unknown name");
        let hint = errors
            .iter()
            .flat_map(|d| &d.notes)
            .find_map(|note| {
                let start = note.find("`import ")? + 1;
                Some(note[start..].split('`').next()?.to_string())
            })
            .expect("a suggested import");
        let fixed = format!("{hint}\n\ndef x: Nat := 0\n");
        let mut session = Session::new();
        if let Err(errors) = session.load("test.sw", &fixed) {
            panic!("`{hint}` does not work: {errors:#?}");
        }
    }
}

/// The note listing the library's names for an unknown bare name doesn't
/// depend on which library files happen to be loaded (SW-7289).
#[test]
fn the_library_note_doesnt_depend_on_what_is_loaded() {
    fn note(prefix: &str, call: &str) -> String {
        let source = format!("{prefix}def g: Nat := {call}\n");
        let mut session = Session::new();
        let errors = session.load("test.sw", &source).expect_err("unknown name");
        errors
            .iter()
            .flat_map(|d| &d.notes)
            .find(|note| note.contains("the library has"))
            .cloned()
            .unwrap_or_default()
    }
    fn eager_note(call: &str) -> String {
        let source = format!("def g: Nat := {call}\n");
        let mut session = Session::eager();
        let errors = session.load("test.sw", &source).expect_err("unknown name");
        errors
            .iter()
            .flat_map(|d| &d.notes)
            .find(|note| note.contains("the library has"))
            .cloned()
            .unwrap_or_default()
    }
    // Nothing loaded against everything loaded: `empty` lists the equations
    // `Std.Map.map.eq.empty` and the like only while the file that might
    // declare them is unloaded.
    for name in ["empty", "map", "toText"] {
        let call = format!("{name} 1 2");
        assert_eq!(note("", &call), eager_note(&call), "`{name}`");
    }
    // One namespace loaded first.
    let loads = "def warm: Nat := Std.Text.map \"a\" (c => c)\n\n";
    assert_eq!(
        note("", "map [1] (x => x)"),
        note(loads, "map [1] (x => x)")
    );
}
