//! The standard library split into a core and library files that load on
//! demand (docs/proposals/std-library.md, stage 1): the name index, the
//! loader, and the invariant that lazy loading changes nothing a program can
//! see (§4.0).

use crate::diagnostics::{error_codes as codes, first_error};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use stitchwort_core::hash::{data_hash, def_hash};
use stitchwort_core::registry::{Builtin, Home, Kind};
use stitchwort_core::{DataId, DefId};
use stitchwort_driver::driver::{
    Cache, Outcome, Session, all_tier, par_map_with, tier_sample_by, with_session, with_stack,
};
use stitchwort_driver::project::{DiskFiles, Target};
use stitchwort_driver::render::render;
use stitchwort_elab::{LibraryIndex, library_files, prelude};
use stitchwort_syntax::Diagnostic;

/// Examples run with this much stack, as from the command line.
const STACK: usize = 16 * 1024 * 1024;

fn messages(diagnostics: &[Diagnostic]) -> String {
    diagnostics
        .iter()
        .map(|d| format!("{}: {}\n", d.code, d.message))
        .collect()
}

// ---------------------------------------------------------------- the table

/// Every `.sw` file under `crates/elab/src/std`, by path under it.
fn files_on_disk() -> Vec<String> {
    fn walk(dir: &Path, root: &Path, out: &mut Vec<String>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                walk(&path, root, out);
            } else if path.extension().is_some_and(|e| e == "sw") {
                let rel = path.strip_prefix(root).unwrap();
                out.push(rel.to_string_lossy().replace('\\', "/"));
            }
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
    let mut out = Vec::new();
    walk(&root, &root, &mut out);
    out.sort();
    out
}

/// The core's files (`std/core/`), `prelude()`, are not library files.
fn is_core(path: &str) -> bool {
    path.starts_with("core/")
}

/// Which copy of the library this run uses (`STITCHWORT_STD_DIR`), said
/// once in the test output.
fn say_mode() {
    static SAID: std::sync::Once = std::sync::Once::new();
    SAID.call_once(|| eprintln!("std_library: {}", stitchwort_elab::std_text().mode()));
}

/// Every `.sw` file under `std/core/` is listed in `core/order.txt`, and each
/// file's text, read back by path, is what the layout this run uses says:
/// they join to `prelude()`.
#[test]
fn the_core_layout_lists_every_core_file() {
    say_mode();
    let on_disk: Vec<String> = files_on_disk().into_iter().filter(|p| is_core(p)).collect();
    let mut listed: Vec<String> = stitchwort_elab::core_layout()
        .iter()
        .map(|(p, _)| p.to_string())
        .collect();
    listed.sort();
    assert_eq!(listed, on_disk);
    let mut joined = String::new();
    for (path, len) in stitchwort_elab::core_layout() {
        let text = stitchwort_driver::nav::std_source(path, STACK).expect("a core file");
        assert_eq!(text.len(), *len, "{path}");
        joined.push_str(&text);
    }
    assert_eq!(joined, prelude());
}

/// The library files this run reads are every `.sw` file outside `core/` in
/// the checkout, in order, with their text. Compared only when this run
/// reads the checkout's directory (not an installed or overriding one).
#[test]
fn the_library_is_every_library_file_in_order() {
    say_mode();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../elab/src/std");
    let same = stitchwort_elab::std_text()
        .dir
        .as_ref()
        .is_some_and(|d| d.canonicalize().ok() == root.canonicalize().ok());
    if !same {
        eprintln!("not compared: std is read from elsewhere");
        return;
    }
    let listed: Vec<String> = library_files().iter().map(|(p, _)| p.to_string()).collect();
    assert_eq!(
        listed,
        files_on_disk()
            .into_iter()
            .filter(|p| !is_core(p))
            .collect::<Vec<_>>()
    );
    for (path, text) in library_files() {
        assert_eq!(&std::fs::read_to_string(root.join(path)).unwrap(), text);
    }
}

// ----------------------------------------------------------------- the index

fn standard_index() -> std::sync::Arc<LibraryIndex> {
    say_mode();
    LibraryIndex::standard(STACK).expect("the standard library's index")
}

/// Every name the branch equations' guard lemmas name is a standard
/// declaration, once the whole library is loaded (F22).
fn every_guard_lemma_resolves_after_the_library_loads(session: &Session) {
    for name in stitchwort_elab::guard_lemma_names() {
        assert!(
            session.elab.lookup_def(name).is_some(),
            "`{name}` doesn't resolve"
        );
    }
}

/// Every name the index holds, the core's included, starts `Std.`, which
/// no project declaration's path or key can (`E-STD-NAMESPACE`). So
/// `LibraryIndex::owner_of_path`, which drops a path's last parts until a
/// name matches, never takes a project declaration for the library's: the
/// check cache's library products and read-list fingerprints rely on it
/// (SW-6396).
#[test]
fn every_library_name_is_under_std() {
    let index = standard_index();
    let outside: Vec<&str> = (index.names())
        .map(|(k, _)| k)
        .filter(|k| !k.starts_with("Std."))
        .collect();
    assert!(outside.is_empty(), "{outside:?}");
}

#[test]
fn library_files_do_not_form_a_cycle() {
    let index = standard_index();
    let all: BTreeSet<usize> = (1..index.files.len()).collect();
    if let Err(cycle) = index.load_order(&all, &|f| f == 0) {
        panic!("{}", index.cycle_message(&cycle));
    }
}

/// What the library is when it is checked from its source: the parts below
/// need that check, for its warnings (an entry of the check cache has none of
/// a library file's) or for what loading binds, and read the session it
/// leaves without changing it. So they share the one check, which takes
/// minutes. Every part is tried, whatever the others found, and the ones that
/// failed are named; each one's own message is above that.
#[test]
fn the_library_warnings_names_and_builtins_are_as_stated() {
    type Part = (&'static str, fn(&Session));
    const PARTS: [Part; 9] = [
        (
            "every_guard_lemma_resolves_after_the_library_loads",
            every_guard_lemma_resolves_after_the_library_loads,
        ),
        (
            "the_library_has_no_broken_doc_links",
            the_library_has_no_broken_doc_links,
        ),
        (
            "the_library_warnings_stay_within_their_pins",
            crate::warning_pins::the_library_warnings_stay_within_their_pins,
        ),
        (
            "the_library_has_no_unreachable_arms",
            the_library_has_no_unreachable_arms,
        ),
        (
            "the_library_writes_its_statements_with_forall",
            the_library_writes_its_statements_with_forall,
        ),
        (
            "the_index_holds_exactly_the_names_an_eager_load_makes",
            the_index_holds_exactly_the_names_an_eager_load_makes,
        ),
        (
            "the_files_under_a_name_declare_every_theorem_under_it",
            the_files_under_a_name_declare_every_theorem_under_it,
        ),
        (
            "every_builtin_is_bound_once_every_file_has_loaded",
            every_builtin_is_bound_once_every_file_has_loaded,
        ),
        (
            "the_prelude_binds_every_builtin_to_a_final_declaration",
            crate::builtins::the_prelude_binds_every_builtin_to_a_final_declaration,
        ),
    ];
    with_stack(STACK, || {
        // Counted while the library loads.
        stitchwort_core::registry::take_shape_checks();
        let session = Session::eager_from_source_for_stack(STACK);
        let shapes = stitchwort_core::registry::take_shape_checks();
        let tried = |name, part: &dyn Fn()| {
            let part = std::panic::AssertUnwindSafe(part);
            std::panic::catch_unwind(part).is_err().then_some(name)
        };
        let failed: Vec<&str> = (PARTS.iter())
            .filter_map(|&(name, part)| tried(name, &|| part(&session)))
            .chain(tried("every_shape_is_checked_at_binding", &|| {
                crate::builtins::every_shape_is_checked_at_binding(&shapes)
            }))
            .collect();
        assert!(failed.is_empty(), "failed, as said above: {failed:#?}");
    });
}

/// The library's docs have no broken link: loading every library file (which
/// warns of a `W-DOC-LINK` in a file, which a library with none keeps clean)
/// and the core leaves none.
fn the_library_has_no_broken_doc_links(session: &Session) {
    let found: Vec<_> = (session.warnings.iter())
        .chain(session.elab.library_warnings())
        .filter(|w| w.code == "W-DOC-LINK")
        .map(|w| w.message.as_str())
        .collect();
    assert!(found.is_empty(), "{found:#?}");
}

/// `audit Std.Nat` loads the files that [`LibraryIndex::files_under`] gives, so
/// they must be those that every theorem under the name is in, for every name a
/// theorem of the library is under: `Std`, its namespaces, and its own.
fn the_files_under_a_name_declare_every_theorem_under_it(session: &Session) {
    let index = standard_index();
    let theorems = stitchwort_driver::audit::theorems(&session.elab.ev(), &|_| true);
    let mut files_under = BTreeMap::new();
    let mut left_out = Vec::new();
    for (id, path) in &theorems {
        let span = session.elab.ev().def(*id).span();
        let (file, _) = stitchwort_driver::render::location(&session.sources, span);
        let Some(file) = file.strip_prefix("std/") else {
            continue;
        };
        let Some(f) = (index.files.iter()).position(|other| other.path == file) else {
            continue; // the core's, always loaded
        };
        let ends = path.match_indices('.').map(|(at, _)| at);
        for end in ends.chain([path.len()]) {
            let name = &path[..end];
            let files = files_under
                .entry(name.to_string())
                .or_insert_with(|| index.files_under(name));
            if f != 0 && !files.contains(&f) {
                left_out.push(format!("{path} ({file}) is under {name}"));
            }
        }
    }
    assert!(files_under.len() > 5000, "{} names", files_under.len());
    assert!(left_out.is_empty(), "{left_out:#?}");
}

fn the_index_holds_exactly_the_names_an_eager_load_makes(session: &Session) {
    let index = standard_index();
    assert!(
        session.elab.pending_keys().is_empty(),
        "names still pending after every file loaded: {:?}",
        session.elab.pending_keys()
    );
    // Every name the index promises exists, and every name the library
    // declares (not the compiler's `%` names, nor a definition's local
    // helpers `f.go`) is promised. A candidate shared-field accessor is
    // declared only if its field is shared (docs/proposals/variant-fields.md
    // §12.1): `Exists.value` isn't (data out of a proof). Nor are a
    // function's times and unfolding lemmas (`f.time`, `f.failTime`,
    // `f.unfold`) promised: the compiler makes them on demand (a time is
    // derived at its first use; `f.unfold` comes with an opaque or
    // `decreasing` definition), so which exist depends on what loaded.
    // A written `f.time` or `f.unfold` still resolves as `f` followed by a
    // field, and loads `f`'s file.
    let keys: BTreeSet<String> = session.elab.scope_keys().into_iter().collect();
    let promised: BTreeSet<String> = index.names().map(|(k, _)| k.to_string()).collect();
    let candidates: BTreeSet<&str> = index.candidates().collect();
    assert!(candidates.contains("Std.Exists.value"), "{candidates:?}");
    let missing: Vec<&String> = promised
        .difference(&keys)
        .filter(|k| !candidates.contains(k.as_str()))
        .collect();
    assert!(missing.is_empty(), "promised but not declared: {missing:?}");
    let local = session.elab.local_definition_keys();
    assert!(
        local.contains(&"Std.Http.Test.overBytes.go".to_string()),
        "{local:?}"
    );
    let under_a_local = |k: &str| {
        local.iter().any(|helper| {
            k.strip_prefix(helper.as_str())
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        })
    };
    let unpromised: Vec<&String> = keys
        .difference(&promised)
        .filter(|k| {
            !k.rsplit('.').next().is_some_and(|last| {
                last.starts_with('%') || ["time", "failTime", "unfold"].contains(&last)
            }) && !under_a_local(k)
        })
        .collect();
    assert!(
        unpromised.is_empty(),
        "declared but not in the index: {unpromised:?}"
    );
}

/// The message of the broken-library error that indexing `files` gives, if
/// it does.
fn refused_message(files: &[(&str, &str)]) -> Option<String> {
    LibraryIndex::build(prelude(), files, STACK).err().map(|e| {
        assert_eq!(e.code, "E-STD-BROKEN");
        e.message
    })
}

#[test]
fn a_name_declared_twice_is_refused() {
    let build = |files: &[(&str, &str)]| {
        LibraryIndex::build(prelude(), files, STACK).err().map(|e| {
            assert_eq!(e.code, "E-DUPLICATE");
            e.message
        })
    };
    // Library against library.
    let error = build(&[
        ("A.sw", "def Nat.libTwice (n: Nat): Nat := n + n\n"),
        ("B.sw", "def Nat.libTwice (n: Nat): Nat := n + n + 0\n"),
    ])
    .expect("a duplicate is refused");
    assert!(error.contains("Std.Nat.libTwice"), "{error}");
    assert!(error.contains("A.sw") && error.contains("B.sw"), "{error}");
    // Library against the core.
    let error = build(&[("A.sw", "def Nat.add (a: Nat) (b: Nat): Nat := a\n")])
        .expect("a core name is refused");
    assert!(error.contains("Std.Nat.add"), "{error}");
    assert!(error.contains("core") && error.contains("A.sw"), "{error}");
    // A generated name (a constructor) against a definition.
    let error = build(&[
        ("A.sw", "type Lib = | Mk\n"),
        ("B.sw", "def Lib.Mk: Nat := 0\n"),
    ])
    .expect("a constructor's name is taken");
    assert!(error.contains("Std.Lib.Mk"), "{error}");
    // A generated name (a record's field) against a definition.
    let error = build(&[
        ("A.sw", "type Libr = { size: Nat }\n"),
        ("B.sw", "def Libr.size: Nat := 0\n"),
    ])
    .expect("a field's name is taken");
    assert!(error.contains("Std.Libr.size"), "{error}");
    // An ability's operation against a definition.
    let error = build(&[
        ("A.sw", "ability Libab where\n  go: Nat -> {Libab} Nat\n"),
        ("B.sw", "def Libab.go: Nat := 0\n"),
    ])
    .expect("an operation's name is taken");
    assert!(error.contains("Std.Libab.go"), "{error}");
    // Even in files no program loads, and the same file twice over.
    let error = build(&[(
        "A.sw",
        "def Nat.libOne: Nat := 1\ndef Nat.libOne: Nat := 2\n",
    )])
    .expect("a name twice in a file is refused");
    assert!(error.contains("Std.Nat.libOne"), "{error}");
    // Independent files are fine.
    assert!(
        build(&[
            ("A.sw", "def Nat.libTwice (n: Nat): Nat := n + n\n"),
            ("B.sw", "def Nat.libThrice (n: Nat): Nat := n + n + n\n"),
        ])
        .is_none()
    );
}

/// `rewrite` and `decreasing` look `F`'s congruence lemmas up by name when
/// they meet `F`, so a lemma in another file would be found only in a run
/// that happened to load that file (SW-1354).
#[test]
fn a_congruence_lemma_away_from_its_function_is_refused() {
    let build = |files: &[(&str, &str)]| refused_message(files);
    let map = "def Libo.map (x: Nat) (f: Nat → Nat): Nat := f x\n";
    let cong = |suffix: &str| {
        format!(
            "theorem Libo.map{suffix} (x: Nat) (f1: Nat → Nat) (f2: Nat → Nat) \
             (ef: (y: Nat) → f1 y = f2 y): Libo.map x f1 = Libo.map x f2 := ef x\n"
        )
    };
    for suffix in ["Cong", "CongMem", "CongRange", "CongRangeFrom"] {
        let lemma = cong(suffix);
        let error = build(&[("A.sw", map), ("B.sw", &lemma)]).expect("refused");
        assert!(
            error.contains(&format!("`Std.Libo.map{suffix}` is declared in `B.sw`"))
                && error.contains("in `A.sw`"),
            "{error}"
        );
    }
    // Beside it, it is fine; so is one beside a core function.
    let beside = format!("{map}{}", cong("Cong"));
    assert_eq!(build(&[("A.sw", &beside)]), None);
    let error = build(&[(
        "A.sw",
        "theorem Nat.addCong (a: Nat) (b: Nat): Nat.add a b = Nat.add a b := byComputing\n",
    )])
    .expect("a core function's lemma is refused outside the core");
    assert!(error.contains("`Std.Nat.addCong`"), "{error}");
}

/// A library instance of `I` for `T` must be in `T`'s file or `I`'s, the
/// files that are loaded wherever it can be asked for; instance search is
/// run-global, so one elsewhere would be found only in a run that loaded
/// its file (SW-1362).
#[test]
fn an_instance_away_from_its_type_and_interface_is_refused() {
    let build = |files: &[(&str, &str)]| refused_message(files);
    let ty = "type Libo (a: Type) = | MkLibo (x: a)\n";
    let interface = "interface Tame (a: Type) = {\n  tame: a → Nat\n}\n";
    let plain = "instance Libo.instTame: Tame (Libo a) := { tame = _ => 0 }\n";
    let applied = "instance Libo.instTame [auto t: Tame a]: Tame (Libo a) := { tame = _ => 0 }\n";
    for instance in [plain, applied] {
        let error = build(&[("A.sw", ty), ("B.sw", interface), ("C.sw", instance)])
            .expect("an instance in a third file is refused");
        assert!(
            error.contains("`Libo.instTame` of `Std.Tame`")
                && error.contains("declared in `C.sw`")
                && error.contains("`A.sw`")
                && error.contains("`B.sw`"),
            "{error}"
        );
    }
    // Beside the type, beside the interface, or both in one file.
    assert_eq!(
        build(&[("A.sw", &format!("{ty}{plain}")), ("B.sw", interface)]),
        None
    );
    assert_eq!(
        build(&[("A.sw", ty), ("B.sw", &format!("{interface}{plain}"))]),
        None
    );
    assert_eq!(build(&[("A.sw", &format!("{ty}{interface}{plain}"))]), None);
    // A core type with a library interface: beside the interface. Away
    // from it, the instance is refused.
    let nat = "instance Nat.instTame: Tame Nat := { tame = _ => 0 }\n";
    assert_eq!(build(&[("B.sw", &format!("{interface}{nat}"))]), None);
    let error = build(&[("B.sw", interface), ("C.sw", nat)]).expect("refused");
    assert!(error.contains("`Nat.instTame`"), "{error}");
}

/// The rule looks at every type an interface is applied to, not only the
/// last: `ToList (Libo a) a` ends in a variable (SW-6152).
#[test]
fn an_instance_of_a_two_parameter_interface_is_placed_by_its_types() {
    let build = |files: &[(&str, &str)]| refused_message(files);
    let ty = "type Libo (a: Type) = | MkLibo (x: a)\n";
    let interface = "interface Tame2 (c: Type) (item: Type) = {\n  tame: c → item\n}\n";
    let instance = "instance Libo.instTame2: Tame2 (Libo a) a := { tame = l => l.x }\n";
    let error = build(&[("A.sw", ty), ("B.sw", interface), ("C.sw", instance)])
        .expect("an instance in a third file is refused");
    assert!(
        error.contains("`Libo.instTame2` of `Std.Tame2`") && error.contains("declared in `C.sw`"),
        "{error}"
    );
    assert_eq!(
        build(&[("A.sw", &format!("{ty}{instance}")), ("B.sw", interface)]),
        None
    );
    assert_eq!(
        build(&[("A.sw", ty), ("B.sw", &format!("{interface}{instance}"))]),
        None
    );
}

/// A program that spreads an `Option` elaborates the same whatever else
/// loaded: `Option`'s `ToList` instance is in the core, not in a file
/// that only a use of an `Option` function loads (SW-6152).
#[test]
fn spreading_an_option_needs_no_other_library_file() {
    let program = "def f (o: Option Nat): List Nat := [..o]\ntest \"f\" := f (Some 3) == [3]\n";
    assert_eq!(std_loaded_by(program), Vec::<String>::new());
}

// ------------------------------------------------------------------ loading

const A: &str = "def Nat.libTwice (n: Nat): Nat := n + n\n\
                 test \"libTwice\" := Nat.libTwice 2 == 4\n";
const B: &str = "def Nat.libFour (n: Nat): Nat := Nat.libTwice (Nat.libTwice n)\n";
const C: &str = "def Nat.libEight (n: Nat): Nat := Nat.libTwice (Nat.libFour n)\n";
/// Needs nothing, and is reached by dot notation.
const D: &str = "def List.libDouble (xs: List Nat): Nat := List.length xs + List.length xs\n";
const FILES: &[(&str, &str)] = &[("A.sw", A), ("B.sw", B), ("C.sw", C), ("D.sw", D)];

fn lazy() -> Session {
    Session::with_library_files(FILES, false, false).unwrap()
}

fn loaded_by(program: &str) -> Vec<String> {
    let mut session = lazy();
    session
        .load("t.sw", program)
        .unwrap_or_else(|e| panic!("{}", messages(&e)));
    session.elab.loaded_library_files()
}

#[test]
fn an_empty_program_loads_no_library_file() {
    assert_eq!(loaded_by("def x : Nat := 1\n"), Vec::<String>::new());
    let mut session = Session::new();
    session.load("t.sw", "def x : Nat := 1\n").unwrap();
    assert!(session.elab.loaded_library_files().is_empty());
}

#[test]
fn a_file_loads_after_the_files_it_needs() {
    assert_eq!(
        loaded_by("import Std (Nat)\ndef x : Nat := Nat.libFour 1\n"),
        ["A.sw", "B.sw"]
    );
    assert_eq!(
        loaded_by("import Std (Nat)\ndef x : Nat := Nat.libTwice 1\n"),
        ["A.sw"]
    );
}

#[test]
fn the_order_never_depends_on_how_the_program_mentions_things() {
    let one = "import Std (Nat)\ndef x : Nat := Nat.libEight 1\ndef y : Nat := Nat.libTwice 1\n";
    let other = "import Std (Nat)\ndef y : Nat := Nat.libTwice 1\ndef x : Nat := Nat.libEight 1\n";
    assert_eq!(loaded_by(one), ["A.sw", "B.sw", "C.sw"]);
    assert_eq!(loaded_by(other), ["A.sw", "B.sw", "C.sw"]);
    // Independent files: by path.
    let both = "import Std (List, Nat)\ndef x : Nat := Nat.libTwice 1\ndef y (xs: List Nat) : Nat := List.libDouble xs\n";
    assert_eq!(loaded_by(both), ["A.sw", "D.sw"]);
}

#[test]
fn every_way_of_naming_a_library_declaration_loads_its_file() {
    // Qualified, with the namespace imported, and with `Std.`.
    assert_eq!(
        loaded_by("import Std (Nat)\ndef x : Nat := Nat.libTwice 1\n"),
        ["A.sw"]
    );
    assert_eq!(loaded_by("def x : Nat := Std.Nat.libTwice 1\n"), ["A.sw"]);
    // By an import, qualified or by name.
    assert_eq!(
        loaded_by("import Nat (libTwice)\ndef x : Nat := libTwice 1\n"),
        ["A.sw"]
    );
    assert_eq!(
        loaded_by("import Std.Nat (libTwice)\ndef x : Nat := libTwice 1\n"),
        ["A.sw"]
    );
    // By a `(..)` import.
    assert_eq!(
        loaded_by("import Nat (..)\ndef x : Nat := libTwice 1\n"),
        ["A.sw"]
    );
    // By dot notation, whose target depends on the receiver's type.
    assert_eq!(
        loaded_by("def x (xs: List Nat) : Nat := xs.libDouble\n"),
        ["D.sw"]
    );
    // By a method section.
    assert_eq!(
        loaded_by("def x : List Nat -> Nat := .libDouble\n"),
        ["D.sw"]
    );
}

#[test]
fn diagnostics_and_suggestions_never_load_anything() {
    let mut session = lazy();
    // An unknown short name: the library's declarations of it are suggested.
    let errors = session
        .load("t.sw", "def x : Nat := libTwice 1\n")
        .unwrap_err();
    assert_eq!(codes(&errors), ["E-UNKNOWN-NAME"]);
    let text = first_error(&errors).expect("an error").notes.join(" ");
    assert!(text.contains("Nat.libTwice"), "{text}");
    // A misspelt import item: a near miss.
    let errors = session
        .load("u.sw", "import Nat (libTwic)\ndef y : Nat := 1\n")
        .unwrap_err();
    assert_eq!(codes(&errors), ["E-IMPORT-UNKNOWN"]);
    assert!(
        first_error(&errors)
            .expect("an error")
            .notes
            .join(" ")
            .contains("libTwice")
    );
    // A misspelt qualified name.
    let errors = session
        .load("v.sw", "def z : Nat := Nat.libTwic 1\n")
        .unwrap_err();
    assert!(!errors.is_empty());
    assert!(session.elab.loaded_library_files().is_empty());
}

#[test]
fn ambiguity_doesnt_depend_on_what_is_loaded() {
    // `libTwice` from two imports is ambiguous, whether or not either file
    // has loaded.
    let two = [
        ("A.sw", "def Nat.libTwice (n: Nat): Nat := n + n\n"),
        ("B.sw", "def List.libTwice (n: List Nat): Nat := 0\n"),
    ];
    let program = "import Nat (libTwice)\nimport List (libTwice)\ndef x : Nat := libTwice 1\n";
    let mut lazy = Session::with_library_files(&two, false, false).unwrap();
    let mut eager = Session::with_library_files(&two, true, false).unwrap();
    let a = lazy.load("t.sw", program).unwrap_err();
    let b = eager.load("t.sw", program).unwrap_err();
    assert_eq!(codes(&a), codes(&b));
    assert!(codes(&a).contains(&"E-AMBIGUOUS"), "{}", messages(&a));
    assert_eq!(messages(&a), messages(&b));
}

/// Functions bound by an arm, a `let` and a lambda, named as an operation of
/// another library file and called: one of each that performs and one that
/// doesn't. Whether that file has loaded changes no hash (SW-8527).
#[test]
fn a_bound_name_shared_with_an_operation_has_one_hash() {
    let files = [
        (
            "A.sw",
            "ability LibFlip where\n  libFlip: () → {LibFlip} Nat\n",
        ),
        (
            "B.sw",
            "\
ability LibAsk where
  libAsk: () → {LibAsk} Nat

type LibAsks = | MkLibAsks (run: () → {LibAsk} Nat)

type LibFun = | MkLibFun (run: Nat → Nat)

def libAdd (a b: Nat): Nat := a + b

def Nat.libUses: Nat := 1

def armPerforms (b: LibAsks): {LibAsk} Nat :=
  libAdd 1 (match b with | MkLibAsks libFlip => libFlip())

def armPure (b: LibFun): {LibAsk} Nat :=
  libAdd (libAsk()) (match b with | MkLibFun libFlip => libFlip 1)

def letPerforms (b: LibAsks): {LibAsk} Nat :=
  let x :=
    let libFlip := match b with | MkLibAsks run => run
    libFlip()
  libAdd x 1

def letPure (b: LibFun): {LibAsk} Nat :=
  let x :=
    let libFlip := match b with | MkLibFun run => run
    libFlip 1
  libAdd x (libAsk())

def lambdaPerforms (run: () → {LibAsk} Nat): {LibAsk} Nat :=
  libAdd 1 (run |> libFlip => libFlip())

def lambdaPure (run: Nat → Nat): {LibAsk} Nat :=
  libAdd (libAsk()) (run |> libFlip => libFlip 1)
",
        ),
        // The operation goes by the same name in the other files.
        ("C.sw", "def libFlips: {LibFlip} Nat := 1 + libFlip()\n"),
    ];
    let program = "import Std (Nat)\ndef x: Nat := Nat.libUses\n";
    let load = |eager: bool| {
        let mut session = Session::with_library_files(&files, eager, false).unwrap();
        session
            .load("t.sw", program)
            .unwrap_or_else(|e| panic!("{}", messages(&e)));
        session
    };
    let (lazy, eager) = (load(false), load(true));
    assert_eq!(lazy.elab.loaded_library_files(), ["B.sw"]);
    let (lazy, eager) = (hashes(&lazy), hashes(&eager));
    for name in [
        "armPerforms",
        "armPure",
        "letPerforms",
        "letPure",
        "lambdaPerforms",
        "lambdaPure",
    ] {
        let key = format!("Std.{name}");
        assert!(lazy.contains_key(&key), "{name}: {:?}", lazy.keys());
        assert_eq!(lazy.get(&key), eager.get(&key), "{name}");
    }
}

#[test]
fn library_tests_run_only_under_the_library_target() {
    // A program that loads a file with a test doesn't run it.
    let mut session = lazy();
    session
        .load(
            "t.sw",
            "import Std (Nat)\ndef x : Nat := Nat.libTwice 1\ntest \"mine\" := x == 2\n",
        )
        .unwrap();
    let results = session.run_tests(&Cache::disabled());
    let names: Vec<&str> = results.iter().map(|r| r.name.as_str()).collect();
    assert_eq!(names, ["mine"]);
    assert!(session.run_library_tests(&Cache::disabled()).is_empty());
    // The library target checks them, and runs only them: the core's tests
    // (`id` from Helpers, then `compose` and `uncurry` from Function), then
    // the library file's.
    let session = Session::with_library_files(FILES, true, true).unwrap();
    let results = session.run_library_tests(&Cache::disabled());
    let names: Vec<&str> = results.iter().map(|r| r.name.as_str()).collect();
    assert_eq!(names, ["id", "compose", "uncurry", "libTwice"]);
    assert!(results.iter().all(|r| r.outcome == Outcome::Passed));
    assert!(session.run_tests(&Cache::disabled()).is_empty());
}

#[test]
fn the_standard_library_passes_its_own_tests() {
    let session = Session::with_library_tests();
    let results = session.run_library_tests(&Cache::disabled());
    for r in &results {
        assert_eq!(r.outcome, Outcome::Passed, "library test `{}`", r.name);
    }
    // And nothing it declares is the program's.
    assert!(session.run_tests(&Cache::disabled()).is_empty());
}

// ----------------------------------------------------------------- the cycles

#[test]
fn a_cycle_between_files_is_an_error_naming_both() {
    let files = [
        ("A.sw", "def Nat.cycA (n: Nat): Nat := Nat.cycB n\n"),
        ("B.sw", "def Nat.cycB (n: Nat): Nat := Nat.cycA n\n"),
    ];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    let errors = session
        .load("t.sw", "import Std (Nat)\ndef x : Nat := Nat.cycA 1\n")
        .unwrap_err();
    assert_eq!(codes(&errors), ["E-NAMESPACE-CYCLE"]);
    let text = messages(&errors);
    assert!(
        text.contains("std/A.sw") && text.contains("std/B.sw"),
        "{text}"
    );
    assert!(text.contains("need each other"), "{text}");
    // Loading every file reports it too, rather than hanging.
    let Err(report) = Session::with_library_files(&files, true, false) else {
        panic!("a cycle should not load");
    };
    assert!(
        report.contains("std/A.sw") && report.contains("std/B.sw"),
        "{report}"
    );
}

#[test]
fn a_cycle_through_dot_notation_is_an_error_naming_both() {
    // `A.sw` reaches `B.sw` only through `.dotB`, whose target depends on
    // the receiver's type; `B.sw` names `A.sw` outright.
    let files = [
        ("A.sw", "def List.dotA (xs: List Nat): Nat := xs.dotB\n"),
        (
            "B.sw",
            "def List.dotB (xs: List Nat): Nat := List.dotA xs\n",
        ),
    ];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    let errors = session
        .load("t.sw", "import Std (List)\ndef x : Nat := List.dotA Nil\n")
        .unwrap_err();
    assert!(codes(&errors).iter().all(|c| *c == "E-NAMESPACE-CYCLE"));
    let text = messages(&errors);
    assert!(
        text.contains("std/A.sw") && text.contains("std/B.sw"),
        "{text}"
    );
}

/// The circle is closed by a dot call on a value whose type only checking
/// tells, so the index has no such edge, and the call is where it is found
/// (SW-8887). All the files are named, in order, and the function called.
#[test]
fn a_cycle_that_only_checking_a_dot_call_finds_names_every_file() {
    let files = [
        (
            "A.sw",
            "def List.dotA (xs: List Nat): Nat :=\n  match Some xs with\n\
             \x20   | Some ys => ys.dotC\n    | None => 0\n",
        ),
        (
            "B.sw",
            "def List.dotB (xs: List Nat): Nat := List.dotA xs\n",
        ),
        (
            "C.sw",
            "def List.dotC (xs: List Nat): Nat := List.dotB xs\n",
        ),
    ];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    let errors = session
        .load("t.sw", "import Std (List)\ndef x : Nat := List.dotA Nil\n")
        .unwrap_err();
    assert_eq!(codes(&errors), ["E-STD-BROKEN", "E-NAMESPACE-CYCLE"]);
    assert_eq!(
        errors[1].message,
        "the library file `std/A.sw` needs `std/C.sw`, which needs `std/B.sw`, \
         which needs `std/A.sw`"
    );
    assert_eq!(errors[1].labels[0].message, "`List.dotC` is in `std/C.sw`");
}

#[test]
fn a_dot_call_does_not_load_a_same_named_function_that_needs_the_caller() {
    // SW-254: `xs.spanX` in `A.sw` is `List.spanX`, but the index can't tell
    // the receiver's type, so `Nat.spanX` in `B.sw` (which needs `A.sw`) is a
    // target too, and would make a cycle. `A.sw` can't use it, so no edge.
    let files = [
        (
            "A.sw",
            "def List.spanX (xs: List Nat) (n: Nat): List Nat := xs\n\
             def List.spanA (xs: List Nat): Nat := List.length (xs.spanX 1)\n",
        ),
        (
            "B.sw",
            "def Nat.spanX (a: Nat) (b: Nat): Nat := List.length (List.spanX Nil b)\n",
        ),
    ];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    session
        .load("t.sw", "import Std (List)\ndef x : Nat := List.spanA Nil\n")
        .unwrap();
}

#[test]
fn a_library_file_may_use_dot_notation_on_a_loaded_file() {
    // SW-189: `.dotB` notes every file with a function of that name, and
    // `B.sw` is loaded before `A.sw` is checked; that's no error.
    let files = [
        ("A.sw", "def List.dotA (xs: List Nat): Nat := xs.dotB\n"),
        (
            "B.sw",
            "def List.dotB (xs: List Nat): Nat := List.length xs\n",
        ),
    ];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    session
        .load("t.sw", "import Std (List)\ndef x : Nat := List.dotA Nil\n")
        .unwrap();
}

#[test]
fn a_library_file_may_bind_the_result_of_its_own_function() {
    // SW-7693: `let h <- Nat.halfX n` reads an `Option` directly, with no
    // `Monad` instance, so `A.sw` doesn't need `Monad`'s file. The index
    // said so, but checking the file itself couldn't see the type of its
    // own function's result and asked for the file, which wasn't loaded.
    let files = [
        (
            "A.sw",
            "def Nat.halfX (n: Nat): Option Nat := if n == 0 then None else Some (n / 2)\n\
             def Nat.quarterX (n: Nat): Option Nat :=\n  let h <- Nat.halfX n\n  Nat.halfX h\n",
        ),
        ("Monad.sw", "type Monad = | Marker\n"),
        (
            "Option.sw",
            "def Option.flatMap (option: Option a) (f: a → Option b): Option b := match option with\n  \
             | None => None\n  | Some value => f value\n",
        ),
    ];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    session
        .load(
            "t.sw",
            "import Std (Nat)\ndef x : Option Nat := Nat.quarterX 8\n",
        )
        .unwrap();
}

#[test]
fn a_library_file_may_bind_a_method_of_its_own_type() {
    // SW-7976: `let n <- gauge.half` with `gauge` of `A.sw`'s own type reads
    // an `Option` directly, so `A.sw` doesn't need `Monad`'s file. The index
    // said so, reading the receiver's type from its own entry for `Gauge`;
    // checking the file itself didn't take a type it hadn't checked yet for
    // a data type, lost the receiver's type and asked for the file, which
    // wasn't loaded. So did a function of the file that returns the type.
    let files = [
        (
            "A.sw",
            "type Gauge = { level: Nat }\n\
             def Gauge.half (gauge: Gauge): Option Nat :=\n  \
             if gauge.level == 0 then None else Some (gauge.level / 2)\n\
             def Gauge.make (level: Nat): Gauge := { level = level }\n\
             def Gauge.quarter (gauge: Gauge): Option Nat :=\n  \
             let half <- gauge.half\n  Gauge.half { level = half }\n\
             def Gauge.eighth (level: Nat): Option Nat :=\n  \
             let half <- (Gauge.make level).half\n  Gauge.half { level = half }\n",
        ),
        ("Monad.sw", "type Monad = | Marker\n"),
        (
            "Option.sw",
            "def Option.flatMap (option: Option a) (f: a → Option b): Option b := match option with\n  \
             | None => None\n  | Some value => f value\n",
        ),
    ];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    session
        .load(
            "t.sw",
            "import Std (Gauge, Nat)\ndef x : Option Nat := (Gauge.make 8).quarter\n",
        )
        .unwrap();
    assert!(
        !session
            .elab
            .loaded_library_files()
            .iter()
            .any(|f| f.ends_with("Monad.sw")),
        "{:?}",
        session.elab.loaded_library_files()
    );
}

/// Library files for dot notation by namespace (SW-234): `Clock` is a type
/// declared in one file, with functions in it and in another.
const DOT_FILES: &[(&str, &str)] = &[
    (
        "Clock.sw",
        "type Clock = { hand: Nat }\n\
         def Clock.size (c: Clock): Nat := c.hand\n",
    ),
    // A function in `Clock`'s namespace, away from `Clock`'s file.
    (
        "ClockMore.sw",
        "def Clock.tick (c: Clock): Clock := { hand = c.hand + 1 }\n",
    ),
    // `.size` and `.tick` on `List`, whose type is in the core.
    (
        "ListMore.sw",
        "def List.size (xs: List Nat): Nat := List.length xs\n",
    ),
    // A file whose functions return a `Clock`: it needs `Clock.sw`.
    (
        "Start.sw",
        "def Nat.clock (n: Nat): Clock := { hand = n }\n",
    ),
    // A file that calls `.tick` on a `Clock` it gets from `Start.sw`, so it
    // needs `ClockMore.sw` though it never names `Clock`.
    (
        "Uses.sw",
        "def Nat.later (n: Nat): Nat := (Nat.clock n).tick.hand\n",
    ),
];

fn loaded_by_dot(program: &str) -> Vec<String> {
    let mut session = Session::with_library_files(DOT_FILES, false, false).unwrap();
    session
        .load("t.sw", program)
        .unwrap_or_else(|e| panic!("{}", messages(&e)));
    session.elab.loaded_library_files()
}

#[test]
fn dot_notation_loads_a_file_only_when_the_receivers_type_can_be_loaded() {
    // `xs.size` can't mean `Clock.size`: nothing makes a `Clock`.
    assert_eq!(
        loaded_by_dot("def x (xs: List Nat) : Nat := xs.size\n"),
        ["ListMore.sw"]
    );
    // With `Clock` named, `.tick` might mean `Clock.tick`, whose written
    // result is a `Clock`, so the `.size` after it is `Clock.size` alone.
    assert_eq!(
        loaded_by_dot("import Std (Clock)\ndef x (c: Clock) : Nat := c.tick.size\n"),
        ["Clock.sw", "ClockMore.sw"]
    );
    // A `Clock` from a function in another file: `Clock.sw` loads with it.
    assert_eq!(
        loaded_by_dot("import Std (Nat)\ndef x : Nat := (Nat.clock 1).tick.hand\n"),
        ["Clock.sw", "ClockMore.sw", "Start.sw"]
    );
    // A library file's own dot calls, the same way: `Uses.sw` needs
    // `ClockMore.sw` because it needs `Start.sw`, which needs `Clock.sw`.
    assert_eq!(
        loaded_by_dot("import Std (Nat)\ndef x : Nat := Nat.later 1\n"),
        ["Clock.sw", "ClockMore.sw", "Start.sw", "Uses.sw"]
    );
    // Eager and lazy agree on all of these (§4.0).
    let mut eager = Session::with_library_files(DOT_FILES, true, false).unwrap();
    eager
        .load("t.sw", "import Std (Nat)\ndef x : Nat := Nat.later 1\n")
        .unwrap();
}

/// The library files a program loads, with the standard library.
fn std_loaded_by(program: &str) -> Vec<String> {
    // The toolkit's proofs recurse deeper than a test thread's default stack
    // allows, so the thread and the session's limits come from `STACK`.
    with_session(STACK, Session::for_stack, |session| {
        session
            .load("t.sw", program)
            .unwrap_or_else(|e| panic!("{}", messages(&e)));
        session.elab.loaded_library_files()
    })
}

/// SW-7194: `List/Zip.sw` writes dot calls on list literals, `a ++ b`,
/// list-pattern tails and library call results, whose receivers the loader's
/// pre-pass reads as `List`s (or `Vec`s); read as unknown they would link
/// every namespace's `all`, `count`, `take` and `drop`, `Text`'s among them.
/// A `Float` program has no use for `Text/Text.sw` or `List/Membership.sw`.
#[test]
fn importing_float_loads_neither_text_nor_membership() {
    let loaded = std_loaded_by(
        "import Std (Float)\ndef x : Float := Float.ofNat 3 * 0.5 + Float.ofInt (-2)\n",
    );
    for file in ["Text/Text.sw", "List/Membership.sw"] {
        assert!(!loaded.iter().any(|f| f == file), "{file} in {loaded:?}");
    }
}

#[test]
fn small_programs_load_only_the_library_files_they_can_use() {
    // SW-234: `Mod.add`, `Mod.size`, `Mod.value` and the rest are reached
    // by dot notation only on a `Mod`, so programs that make none don't
    // load `Mod/Mod.sw` (nor `Map`, `Set` or `Vec`).
    // `Result` is a core type, so the toolkit's dot calls (`.map`, `.flatMap`,
    // ...) may mean its functions too, but `Result/Result.sw` doesn't load
    // with it: since SW-998 it needs `List/Zip.sw` (`List.All2`, in
    // `Result.traverseAll2`), which needs the toolkit, and the toolkit can't
    // need a file that needs it (a cycle). The toolkit has no call on a
    // `Result`, so nothing is lost.
    // The toolkit's lemmas are in the other `List` lemma files and the
    // `Option` helpers' in `Option/Lemmas.sw`, so neither loads, nor what only
    // they use
    // (`Decidable/Decidable.sw`, `Logic/Logic.sw`). `∃` and the `Iff` and
    // `Exists` lemmas are in the core, and `List.memContains` uses the
    // decision's own `sound` and `complete` rather than `DecEq.sound` (a dot
    // call `.sound` or `.trans` loads every file with one in a core
    // namespace). `Nat/Arith.sw` is for
    // the bounds facts that `List.chunksOf` and the congruence lemmas use.
    let toolkit = [
        "Bool/Bool.sw",
        "Nat/Arith.sw",
        "Option/Option.sw",
        "Ord/Ord.sw",
        "List/Toolkit.sw",
    ];
    assert_eq!(
        std_loaded_by("import Std (List)\ntest \"r\" := List.range 0 3 == [0, 1, 2]\n"),
        toolkit
    );
    assert_eq!(
        std_loaded_by("def t (xs: List Nat): Nat := xs.foldLeft 0 (a b => a + b)\n"),
        toolkit
    );
    // The sort's lemmas are in `List/SortLemmas.sw`, so neither they nor
    // `algebra` (`Std.Ring` and the `Int` files under it) load. The congruence
    // lemmas of `List.sumBy` and `List.count` are in the toolkit, so the
    // toolkit's other lemmas don't load either.
    let sort = [
        "Bool/Bool.sw",
        "Nat/Arith.sw",
        "Option/Option.sw",
        "Ord/Ord.sw",
        "List/Toolkit.sw",
        "List/Sort.sw",
    ];
    assert_eq!(
        std_loaded_by("def s (xs: List Nat): List Nat := xs.sort\n"),
        sort
    );
    // `d.size` and `n.toInt` on types of the program's own and `Nat`.
    let own = "type Dial = { position: Nat }\n\
               def Dial.size (d: Dial): Nat := d.position\n\
               def x (d: Dial): Int := d.size.toInt\n";
    let loaded = std_loaded_by(own);
    assert!(!loaded.iter().any(|f| f.starts_with("Mod/")), "{loaded:?}");
    // SW-250: the list grid helpers don't load `Vec`, and plain list
    // programs don't load them.
    let grid =
        std_loaded_by("def g (rows: List (List Nat)): List (List Nat) := rows.transposeFill 0\n");
    assert!(grid.contains(&"List/Grid.sw".to_string()), "{grid:?}");
    assert!(!grid.iter().any(|f| f.starts_with("Vec/")), "{grid:?}");
    // A program using `Mod` loads it, of course.
    let modular = "import Std (Mod)\ndef x : Mod 10 := Mod.ofNat 3 + Mod.ofNat 9\n";
    assert!(std_loaded_by(modular).contains(&"Mod/Mod.sw".to_string()));
    // `Bag`'s `count`, `size` and `add` are reached by dot notation only on a
    // `Bag`, so a program counting with a map and a list doesn't load it;
    // `xs.toBag` does.
    let bag = "Bag/Bag.sw".to_string();
    let counting = std_loaded_by(
        "import Std (Map)\ndef m (xs: List Nat): Nat := (Map.empty.insert 1 2).size + xs.count (x => x == 1)\n",
    );
    assert!(!counting.contains(&bag), "{counting:?}");
    assert!(std_loaded_by("def b: Nat := [1, 1].toBag.size\n").contains(&bag));
}

#[test]
fn bimap_loads_only_where_used() {
    // `BiMap`'s `get`, `size` and `insertNew` are reached by dot notation only
    // on a `BiMap`, so a program of maps and bags doesn't load it.
    let bimap = "BiMap/BiMap.sw".to_string();
    let plain = std_loaded_by(
        "import Std (Map)\ndef m (xs: List Nat): Nat := (Map.empty.insert 1 2).size + xs.length\ndef b: Nat := [1, 1].toBag.size\n",
    );
    assert!(!plain.contains(&bimap), "{plain:?}");
    assert!(
        std_loaded_by("import Std (BiMap)\ndef m: Nat := (BiMap.empty: BiMap Nat Nat).size\n")
            .contains(&bimap)
    );
}

#[test]
fn rat_loads_only_where_used() {
    // `Int.toRat` and `Nat.toRat` are declared in `Rat/Rat.sw`, so `Int`
    // arithmetic and conversions must not load it.
    let rat = "Rat/Rat.sw".to_string();
    let plain = std_loaded_by(
        "import Std (Nat)\ndef n (x: Int): Int := x * 2 + 1\ndef t (x: Int): Text := x.toText\ndef g: Nat := Nat.gcd 4 6\n",
    );
    assert!(!plain.contains(&rat), "{plain:?}");
    assert!(
        std_loaded_by("import Std (Rat)\ndef h: Rat := Rat.fraction 1 2 + Rat.one\n")
            .contains(&rat)
    );
}

#[test]
fn graph_search_and_partition_point_load_only_where_used() {
    let graph = "Graph/Search.sw".to_string();
    let partition = "Nat/PartitionPoint.sw".to_string();
    let undirected = "Graph/Undirected.sw".to_string();
    // A program of maps and numbers loads neither.
    let plain = std_loaded_by(
        "import Std (Map)\ndef m: Map Nat Nat := Map.empty.insert 1 2\ndef n (k: Nat): Nat := k / 2\n",
    );
    assert!(!plain.contains(&graph), "{plain:?}");
    assert!(!plain.contains(&partition), "{plain:?}");
    // A search loads the graph file, and not the binary search.
    let search = std_loaded_by(
        "import Std (Graph, Map)\ndef d (g: Graph Nat): Map Nat Nat := g.breadthFirst [0]\n",
    );
    assert!(search.contains(&graph), "{search:?}");
    assert!(!search.contains(&partition), "{search:?}");
    assert!(!search.contains(&undirected), "{search:?}");
    // An undirected graph loads its own file, and a program of maps doesn't.
    let links = std_loaded_by(
        "import Std (UndirectedGraph)\ndef d (g: UndirectedGraph Nat): Nat := g.degree 0\n",
    );
    assert!(links.contains(&undirected), "{links:?}");
    assert!(!plain.contains(&undirected), "{plain:?}");
    // The binary search loads its own file, and not the graph one.
    let halving =
        std_loaded_by("import Std (Nat)\ndef p: Nat := Nat.partitionPoint 0 10 (n => n < 4)\n");
    assert!(halving.contains(&partition), "{halving:?}");
    assert!(!halving.contains(&graph), "{halving:?}");
}

#[test]
fn a_dot_call_on_a_variable_of_a_written_data_type_loads_only_that_types_function() {
    let text = ["Text/Basics.sw".to_string(), "Text/Text.sw".to_string()];
    // `xs.length` with `(xs: List Nat)` is the core's `List.length`, not
    // `Text.length`: nothing loads.
    assert!(std_loaded_by("def n (xs: List Nat): Nat := xs.length\n").is_empty());
    assert!(
        std_loaded_by("def n: (xs: List Nat) → xs.length = xs.length := xs => byComputing\n")
            .is_empty()
    );
    assert!(
        std_loaded_by("def n (xs: List Nat): Nat :=\n  let ys: List Nat := xs\n  ys.length\n")
            .is_empty()
    );
    // A list-only program: the toolkit, whose `List.padRight` calls
    // `xs.length`, without `Text`.
    let padded = std_loaded_by("def p (xs: List Nat): List Nat := xs.padRight 5 0\n");
    assert!(
        padded.contains(&"List/Toolkit.sw".to_string()),
        "{padded:?}"
    );
    assert!(!padded.iter().any(|f| text.contains(f)), "{padded:?}");
    // `t.length` with `(t: Text)` loads the file declaring `Text.length`.
    let written = std_loaded_by("def n (t: Text): Nat := t.length\n");
    assert!(written.contains(&text[0]), "{written:?}");
    // Where the receiver's type isn't written, every `length` it could
    // mean loads.
    let unwritten = std_loaded_by("def n (ts: List Text): List Nat := ts.map (t => t.length)\n");
    assert!(unwritten.contains(&text[0]), "{unwritten:?}");
    // Nor where the written type is a definition, which dot calls unfold.
    let nickname = std_loaded_by("def Line: Type := Text\ndef n (l: Line): Nat := l.length\n");
    assert!(nickname.contains(&text[0]), "{nickname:?}");
}

#[test]
fn int_only_programs_dont_load_the_list_toolkit() {
    // SW-322: the `List.sumBy` lemmas about `Int` are in `Int/Sums.sw`, so
    // `Int/Int.sw` doesn't pull in `List/Toolkit.sw`.
    let loaded = std_loaded_by(
        "import Std (Int)\ntheorem t (a: Int) (b: Int): a * b = b * a := Int.mulComm a b\n",
    );
    eprintln!("INT-ONLY LOADED: {loaded:?}");
    assert!(loaded.contains(&"Int/Int.sw".to_string()), "{loaded:?}");
    assert!(
        !loaded.contains(&"List/Toolkit.sw".to_string()),
        "{loaded:?}"
    );
    assert!(!loaded.contains(&"Int/Sums.sw".to_string()), "{loaded:?}");
    // A program using the lemmas loads the file.
    let sums = std_loaded_by(
        "import Std (Int, List)\ntheorem t (xs: List Nat): (List.sumBy xs (n => n)).toInt = List.sumBy xs (n => n.toInt) :=\n  Int.toIntSumBy (n => n) xs\n",
    );
    assert!(sums.contains(&"Int/Sums.sw".to_string()), "{sums:?}");
}

#[test]
fn a_longer_cycle_names_each_file() {
    let files = [
        ("A.sw", "def Nat.cycA (n: Nat): Nat := Nat.cycB n\n"),
        ("B.sw", "def Nat.cycB (n: Nat): Nat := Nat.cycC n\n"),
        ("C.sw", "def Nat.cycC (n: Nat): Nat := Nat.cycA n\n"),
    ];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    let errors = session
        .load("t.sw", "import Std (Nat)\ndef x : Nat := Nat.cycB 1\n")
        .unwrap_err();
    let text = messages(&errors);
    for f in ["std/A.sw", "std/B.sw", "std/C.sw"] {
        assert!(text.contains(f), "{text}");
    }
}

#[test]
fn a_library_file_that_doesnt_check_is_reported_as_a_broken_library() {
    let files = [("A.sw", "def Nat.bad (n: Nat): Nat := True\n")];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    let errors = session
        .load("t.sw", "import Std (Nat)\ndef x : Nat := Nat.bad 1\n")
        .unwrap_err();
    let error = first_error(&errors).expect("an error");
    assert_eq!(error.code, "E-STD-BROKEN");
    assert!(error.message.contains("std/A.sw"));
    assert!(errors.len() > 1);
}

/// Whoever asks for a library file with errors is told them, also after
/// another has been, and whether it is the file itself that is asked for or
/// one that needs it (SW-1931).
#[test]
fn a_broken_library_file_gives_its_errors_to_every_request() {
    let files = [
        ("A.sw", "def Nat.bad (n: Nat): Nat := True\n"),
        ("B.sw", "def Nat.worse (n: Nat): Nat := Nat.bad n\n"),
        ("C.sw", "def Nat.good (n: Nat): Nat := n\n"),
    ];
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    let mut ask = |name: &str| session.elab.load_library_name(name);
    let errors = ask("Nat.bad").unwrap_err();
    assert_eq!(first_error(&errors).unwrap().code, "E-STD-BROKEN");
    assert_eq!(ask("Nat.bad").unwrap_err(), errors);
    assert_eq!(ask("Nat.worse").unwrap_err(), errors);
    assert_eq!(ask("Nat.worse").unwrap_err(), errors);
    assert_eq!(ask("Nat.good").unwrap().as_deref(), Some("Std.Nat.good"));
    for _ in 0..2 {
        let told = session.parse_expression("typed", "Std.Nat.bad 1");
        let told = told.expect_err("its file has errors");
        assert_eq!(told.code, "E-STD-BROKEN");
    }
    let program = "import Std (Nat)\ndef x: Nat := Nat.bad 1\n";
    assert_eq!(session.load("t.sw", program).unwrap_err(), errors);
}

/// A reading declared in the core before the built-in its proof needs
/// (`Bool.decTrue`, for the `if`) fails the core's load; the error names the
/// reading and says to move it (SW-3089).
#[test]
fn a_core_reading_loaded_before_what_it_needs_is_named() {
    let early = "@[reading]\n\
        theorem Nat.leqSelfEarly ∀ (m: Nat): Nat.leq m m ↔ Nat.LessEq m m := match m with\n  \
        | Zero => { forward = h => h, backward = h => h }\n  \
        | Succ k => { forward = h => h, backward = h => if Nat.leq k k then h else h }\n\n";
    let anchor = "--| The built-in names:";
    assert!(prelude().contains(anchor), "the core's first file moved");
    let broken = prelude().replacen(anchor, &format!("{early}{anchor}"), 1);
    let error = Session::try_with_prelude(&broken)
        .err()
        .expect("a reading before its builtin fails the core");
    assert!(
        error.contains("this needs the prelude's `Bool.decTrue`"),
        "{error}"
    );
    assert!(
        error.contains("the reading `Nat.leqSelfEarly` is loaded before the built-in it needs"),
        "{error}"
    );
    assert!(error.contains("order.txt"), "{error}");
}

// --------------------------------------------------------------------- D58

/// Every decision procedure that the library declares outside the core, the
/// file that declares it, and a program that states a proposition it decides.
/// One goes on this list only if no program can state the proposition without
/// loading the file (`every_decision_procedure_is_loaded_with_the_propositions_it_decides`).
const DECISION_PROCEDURES: &[(&str, &str, &str)] = &[
    (
        "Std.Nat.decPowSuccNotZero",
        "Nat/Arith.sw",
        "import Std (Nat)\ndef p (b e: Nat): Prop := Nat.pow (Succ b) e ≠ 0\n",
    ),
    (
        "Std.List.decMem",
        "List/Toolkit.sw",
        "def p (x: Nat) (xs: List Nat): Prop := x ∈ xs\n",
    ),
    (
        "Std.List.decSubset",
        "List/Toolkit.sw",
        "def p (xs ys: List Nat): Prop := xs ⊆ ys\n",
    ),
    (
        "Std.List.decAllMem",
        "List/Toolkit.sw",
        "def p (xs: List Nat): Prop := ∀ (x ∈ xs) => x < 3\n",
    ),
    (
        "Std.List.decAnyMem",
        "List/Toolkit.sw",
        "def p (xs: List Nat): Prop := ∃ (x ∈ xs) => x < 3\n",
    ),
    (
        "Std.List.decDistinct",
        "List/Toolkit.sw",
        "import Std (List)\ndef p (xs: List Nat): Prop := List.Distinct xs\n",
    ),
    (
        "Std.List.decLeHead",
        "List/Sort.sw",
        "import Std (List)\ndef p (xs: List Nat): Prop := List.LeHead (a b => a <= b) 0 xs\n",
    ),
    (
        "Std.List.decSorted",
        "List/Sort.sw",
        "import Std (List)\ndef p (xs: List Nat): Prop := List.Sorted (a b => a <= b) xs\n",
    ),
    (
        "Std.NonEmptyList.decEq",
        "NonEmptyList/Basics.sw",
        "import Std (NonEmptyList)\ndef p (xs ys: NonEmptyList Nat): Prop := xs = ys\n",
    ),
    (
        "Std.NonEmptyList.decMem",
        "NonEmptyList/NonEmptyList.sw",
        "import Std (NonEmptyList)\ndef p (x: Nat) (xs: NonEmptyList Nat): Prop := x ∈ xs\n",
    ),
    (
        "Std.Float.decEq",
        "Float/Float.sw",
        "import Std (Float)\ndef p (x y: Float): Prop := x = y\n",
    ),
    (
        "Std.Float.decLessEq",
        "Float/Float.sw",
        "import Std (Float)\ndef p (x y: Float): Prop := x <= y\n",
    ),
    (
        "Std.Float.decLessThan",
        "Float/Float.sw",
        "import Std (Float)\ndef p (x y: Float): Prop := x < y\n",
    ),
    (
        "Std.Map.decEq",
        "Map/Map.sw",
        "import Std (Map)\ndef p (m n: Map Nat Nat): Prop := m = n\n",
    ),
    (
        "Std.Set.decEq",
        "Set/Set.sw",
        "import Std (Set)\ndef p (a b: Set Nat): Prop := a = b\n",
    ),
    (
        "Std.Set.decSubset",
        "Set/Spec.sw",
        "import Std (Set)\ndef p (a b: Set Nat): Prop := a ⊆ b\n",
    ),
    (
        "Std.BiMap.decEq",
        "BiMap/BiMap.sw",
        "import Std (BiMap)\ndef p (a b: BiMap Nat Nat): Prop := a = b\n",
    ),
    (
        "Std.Bag.decEq",
        "Bag/Bag.sw",
        "import Std (Bag)\ndef p (a b: Bag Nat): Prop := a = b\n",
    ),
    (
        "Std.Sql.Shape.decWhole",
        "Sql/Sql.sw",
        "import Std (Sql)\ndef p (again: Nat → Nat): Prop := Sql.Shape.Whole Nat again\n",
    ),
    (
        "Std.Http.RecordPath.decWhole",
        "Http/RecordPath.sw",
        "import Std (Http)\ndef p (again: Nat → Nat): Prop := Http.RecordPath.Whole Nat again\n",
    ),
    (
        "Std.Spelling.Open.decKeeps",
        "Spelling/Open.sw",
        "import Std (Spelling)\ndef p (told: Text → Text): Prop := Spelling.Open.Keeps told\n",
    ),
    (
        "Std.Sql.Table.decAlikeBefore",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (rows: List Nat) (field: Sql.Field Nat): Prop := Sql.Table.Alike Nat rows field\n",
    ),
    (
        "Std.Sql.Table.decAlikeBeforeTwo",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (rows: List Nat) (field: Sql.Field Nat): Prop := Sql.Table.Alike Nat rows field\n",
    ),
    (
        "Std.Sql.Table.decAlikeLast",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (rows: List Nat) (field: Sql.Field Nat): Prop := Sql.Table.Alike Nat rows field\n",
    ),
    (
        "Std.Sql.Table.decAlikeNone",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (rows: List Nat) (fields: List (Sql.Field Nat)): Prop := Sql.Table.AllAlike Nat rows fields\n",
    ),
    (
        "Std.Sql.Table.decAlikeEach",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (rows: List Nat) (fields: List (Sql.Field Nat)): Prop := Sql.Table.AllAlike Nat rows fields\n",
    ),
    (
        "Std.Sql.Table.decKeyAlikeFirst",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (rows: List Nat) (keys: List (Sql.Unique Nat)): Prop := Sql.Table.KeyAlike Nat rows keys\n",
    ),
    (
        "Std.Sql.Table.decKeyAlikeLater",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (rows: List Nat) (keys: List (Sql.Unique Nat)): Prop := Sql.Table.KeyAlike Nat rows keys\n",
    ),
    (
        "Std.Sql.Table.decAmongAll",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (all rows: List Nat): Prop := Sql.Table.Among Nat all rows\n",
    ),
    (
        "Std.Sql.Table.decAmongKept",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (all rows: List Nat): Prop := Sql.Table.Among Nat all rows\n",
    ),
    (
        "Std.Sql.Table.decFindsOne",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (state: Nat) (rows: List Nat): Prop := Sql.Table.FindsOne Nat Nat table state rows\n",
    ),
    (
        "Std.Sql.Table.decSameByFact",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (after before: List Nat): Prop := Sql.Table.SameRows Nat after before\n",
    ),
    (
        "Std.Sql.Table.decSameKept",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (after before: List Nat): Prop := Sql.Table.SameRows Nat after before\n",
    ),
    (
        "Std.Sql.Table.decSameRows",
        "Sql/FindsOne.sw",
        "import Std (Sql)\ndef p (after before: List Nat): Prop := Sql.Table.SameRows Nat after before\n",
    ),
    (
        "Std.Sql.Table.decSame",
        "Sql/Enforced.sw",
        "import Std (Sql)\ndef p (x y: Nat): Prop := Sql.Table.Same Nat x y\n",
    ),
    (
        "Std.Sql.Table.refersFirst",
        "Sql/Enforced.sw",
        "import Std (Sql)\ndef p (r: Sql.Reference Nat Nat) (rs: List (Sql.Reference Nat Nat)): Prop := Sql.Table.Refers Nat Nat r rs\n",
    ),
    (
        "Std.Sql.Table.refersSecond",
        "Sql/Enforced.sw",
        "import Std (Sql)\ndef p (r: Sql.Reference Nat Nat) (rs: List (Sql.Reference Nat Nat)): Prop := Sql.Table.Refers Nat Nat r rs\n",
    ),
    (
        "Std.Sql.Table.decNumbers",
        "Sql/AddsLaws.sw",
        "import Std (Sql)\ndef p (c: Sql.Column Nat Nat) (read: Nat → Nat → Nat) (put: Nat → List Nat → List Nat → Nat): Prop := Sql.Table.Numbers Nat Nat None c read put put (s => s)\n",
    ),
    (
        "Std.Sql.decNarrows",
        "Sql/Laws.sw",
        "import Std (Sql)\ndef p (xs ys: List Nat): Prop := Sql.Narrows Nat xs ys\n",
    ),
    (
        "Std.Float.decEqFrom",
        "Float/Float.sw",
        "import Std (Float)\ndef p (x y: Float): Prop := x = y\n",
    ),
    (
        "Std.Sql.Query.decNarrowsAll",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (query: Sql.Query Nat Nat): Prop := Sql.Query.Narrows Nat Nat table query\n",
    ),
    (
        "Std.Sql.Query.decNarrowsThat",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (query: Sql.Query Nat Nat): Prop := Sql.Query.Narrows Nat Nat table query\n",
    ),
    (
        "Std.Sql.Query.decNarrowsGiven",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (query: Sql.Query Nat Nat): Prop := Sql.Query.Narrows Nat Nat table query\n",
    ),
    (
        "Std.Sql.Query.decNarrowsThatGiven",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (query: Sql.Query Nat Nat): Prop := Sql.Query.Narrows Nat Nat table query\n",
    ),
    (
        "Std.Sql.Query.decNarrowsAny",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (query: Sql.Query Nat Nat): Prop := Sql.Query.Narrows Nat Nat table query\n",
    ),
    (
        "Std.Sql.Query.decNarrowsNone",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (query: Sql.Query Nat Nat): Prop := Sql.Query.Narrows Nat Nat table query\n",
    ),
    (
        "Std.Sql.Ordered.decNarrowsOrdered",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (ordered: Sql.Ordered Nat Nat Nat): Prop := Sql.Ordered.Narrows Nat Nat Nat table ordered\n",
    ),
    (
        "Std.Sql.Ordered.decNarrowsThenBy",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (ordered: Sql.Ordered Nat Nat Nat): Prop := Sql.Ordered.Narrows Nat Nat Nat table ordered\n",
    ),
    (
        "Std.Sql.Ordered.decNarrowsSelect",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (table: Sql.Table Nat Nat) (ordered: Sql.Ordered Nat Nat Nat): Prop := Sql.Ordered.Narrows Nat Nat Nat table ordered\n",
    ),
    (
        "Std.Sql.Ranked.decApartNat",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (ranked: Sql.Ranked Nat): Prop := Sql.Ranked.Apart Nat ranked\n",
    ),
    (
        "Std.Sql.Ranked.decApartInt",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (ranked: Sql.Ranked Int): Prop := Sql.Ranked.Apart Int ranked\n",
    ),
    (
        "Std.Sql.Ranked.decApartSafeNat",
        "Sql/PagingKeys.sw",
        "import Std (SafeNat, Sql)\ndef p (ranked: Sql.Ranked SafeNat): Prop := Sql.Ranked.Apart SafeNat ranked\n",
    ),
    (
        "Std.Sql.Ranked.decApartSafeInt",
        "Sql/PagingKeys.sw",
        "import Std (SafeInt, Sql)\ndef p (ranked: Sql.Ranked SafeInt): Prop := Sql.Ranked.Apart SafeInt ranked\n",
    ),
    (
        "Std.Sql.Ranked.decApartInstant",
        "Sql/PagingKeys.sw",
        "import Std (Instant, Sql)\ndef p (ranked: Sql.Ranked Instant): Prop := Sql.Ranked.Apart Instant ranked\n",
    ),
    (
        "Std.Sql.Ranked.decApartDate",
        "Sql/PagingKeys.sw",
        "import Std (Date, Sql)\ndef p (ranked: Sql.Ranked Date): Prop := Sql.Ranked.Apart Date ranked\n",
    ),
    (
        "Std.Sql.Ranked.apartThrough",
        "Sql/PagingKeys.sw",
        "import Std (Sql)\ndef p (a: Type) (ranked: Sql.Ranked a): Prop := Sql.Ranked.Apart a ranked\n",
    ),
    (
        "Std.Sql.Order.decTellsAscending",
        "Sql/PagingKeys.sw",
        "import Std (FieldOf, Sql)\ndef p (order: Sql.Order Nat) (of: FieldOf Nat Nat): Prop := Sql.Order.Tells Nat Nat order of\n",
    ),
    (
        "Std.Sql.Order.decTellsDescending",
        "Sql/PagingKeys.sw",
        "import Std (FieldOf, Sql)\ndef p (order: Sql.Order Nat) (of: FieldOf Nat Nat): Prop := Sql.Order.Tells Nat Nat order of\n",
    ),
    (
        "Std.Sql.Order.decTellsTextAscending",
        "Sql/PagingKeys.sw",
        "import Std (FieldOf, Sql)\ndef p (order: Sql.Order Nat) (of: FieldOf Nat Text): Prop := Sql.Order.Tells Nat Text order of\n",
    ),
    (
        "Std.Sql.Order.decTellsTextDescending",
        "Sql/PagingKeys.sw",
        "import Std (FieldOf, Sql)\ndef p (order: Sql.Order Nat) (of: FieldOf Nat Text): Prop := Sql.Order.Tells Nat Text order of\n",
    ),
    (
        "Std.Sql.Ordered.decTellsOrdered",
        "Sql/PagingKeys.sw",
        "import Std (FieldOf, Sql)\ndef p (ordered: Sql.Ordered Nat Nat Nat) (of: FieldOf Nat Nat): Prop := Sql.Ordered.Tells Nat Nat Nat Nat ordered of\n",
    ),
    (
        "Std.Sql.Ordered.decTellsEarlier",
        "Sql/PagingKeys.sw",
        "import Std (FieldOf, Sql)\ndef p (ordered: Sql.Ordered Nat Nat Nat) (of: FieldOf Nat Nat): Prop := Sql.Ordered.Tells Nat Nat Nat Nat ordered of\n",
    ),
    (
        "Std.Sql.Ordered.decTellsLast",
        "Sql/PagingKeys.sw",
        "import Std (FieldOf, Sql)\ndef p (ordered: Sql.Ordered Nat Nat Nat) (of: FieldOf Nat Nat): Prop := Sql.Ordered.Tells Nat Nat Nat Nat ordered of\n",
    ),
    (
        "Std.Sql.Ordered.decTellsSelect",
        "Sql/PagingKeys.sw",
        "import Std (FieldOf, Sql)\ndef p (ordered: Sql.Ordered Nat Nat Nat) (of: FieldOf Nat Nat): Prop := Sql.Ordered.Tells Nat Nat Nat Nat ordered of\n",
    ),
    (
        "Std.Sql.Order.decResumesAscending",
        "Sql/PagingLaws.sw",
        "import Std (Sql)\ndef p (order: Sql.Order Nat): Prop := Sql.Order.Resumes Nat order\n",
    ),
    (
        "Std.Sql.Order.decResumesDescending",
        "Sql/PagingLaws.sw",
        "import Std (Sql)\ndef p (order: Sql.Order Nat): Prop := Sql.Order.Resumes Nat order\n",
    ),
    (
        "Std.Sql.Order.decResumesTextAscending",
        "Sql/PagingLaws.sw",
        "import Std (Sql)\ndef p (order: Sql.Order Nat): Prop := Sql.Order.Resumes Nat order\n",
    ),
    (
        "Std.Sql.Order.decResumesTextDescending",
        "Sql/PagingLaws.sw",
        "import Std (Sql)\ndef p (order: Sql.Order Nat): Prop := Sql.Order.Resumes Nat order\n",
    ),
    (
        "Std.Sql.Ordered.decResumesOrdered",
        "Sql/PagingLaws.sw",
        "import Std (Sql)\ndef p (ordered: Sql.Ordered Nat Nat Nat): Prop := Sql.Ordered.Resumes Nat Nat Nat ordered\n",
    ),
    (
        "Std.Sql.Ordered.decResumesThenBy",
        "Sql/PagingLaws.sw",
        "import Std (Sql)\ndef p (ordered: Sql.Ordered Nat Nat Nat): Prop := Sql.Ordered.Resumes Nat Nat Nat ordered\n",
    ),
    (
        "Std.Sql.Ordered.decResumesSelect",
        "Sql/PagingLaws.sw",
        "import Std (Sql)\ndef p (ordered: Sql.Ordered Nat Nat Nat): Prop := Sql.Ordered.Resumes Nat Nat Nat ordered\n",
    ),
];

#[test]
fn no_library_file_declares_a_decision_procedure() {
    with_stack(STACK, || {
        let session = Session::eager_for_stack(STACK);
        // Except `Float`'s equality (docs/proposals/float.md, "As built"): it
        // decides only equations between `Float`s, which no program can write
        // without loading std/Float/Float.sw, so `auto` still can't depend on
        // what else is loaded. It is a definition of its own because the kernel
        // binds a native to it. The same holds for `Map`'s and `Set`'s equality
        // (docs/proposals/map-equality.md §8.3): an equation between maps or sets
        // needs their file loaded. So does `List.decMem` (D1201), which decides
        // `List.Mem`, declared beside it in std/List/Toolkit.sw. So does
        // `List.decDistinct` (SW-983), which decides `List.Distinct`, declared
        // beside it in the same file: only a goal that is or unfolds to
        // `List.Distinct` matches it, and that needs the toolkit loaded. And `Float.decLessEq` and
        // `Float.decLessThan`, which decide `Float.LessEq` and `Float.LessThan`,
        // what `x <= y` and `x < y` on `Float` are, declared beside them. And
        // `Nat.decPowSuccNotZero`, which decides `Nat.pow (Succ b) e ≠ 0`: only a
        // goal that is or unfolds to a `Nat.pow` matches it, and `Nat.pow` is
        // declared beside it in std/Nat/Arith.sw. And `List.decSorted` with its
        // helper `List.decLeHead` (SW-1273), which decide `List.Sorted` and
        // `List.LeHead`, declared beside them in std/List/Sort.sw. And
        // `NonEmptyList.decEq`, which decides equality of `NonEmptyList`s: an
        // equation between them needs std/NonEmptyList/Basics.sw loaded. And
        // `Bag.decEq` (SW-5501), likewise for bags and std/Bag/Bag.sw. And
        // `List.decSubset` (SW-5735), which decides `∀ x => List.Mem x xs →
        // List.Mem x ys`, declared beside `List.Mem` in std/List/Toolkit.sw
        // as `List.decMem` is, and `List.decAllMem` (SW-9438), which decides
        // `∀ x => List.Mem x xs → p x`, and `List.decAnyMem` (SW-9451), which
        // decides `∃ x => List.Mem x xs ∧ p x`, beside it; `Set.decSubset` (std/Set/Spec.sw),
        // `NonEmptyList.decMem` and `BiMap.decEq` (SW-6140), and
        // `Sql.Shape.decWhole` (SW-8113), `Http.RecordPath.decWhole` (SW-8451)
        // and `Spelling.Open.decKeeps` (SW-8717), each deciding a
        // proposition about its own file's type. So
        // do the `Sql.Table` ones and `Sql.decNarrows`, for the facts a table's
        // declaration is to give (Enforced.sw, AddsLaws.sw, Laws.sw) or a
        // read finds (FindsOne.sw), and those of PagingKeys.sw and PagingLaws.sw,
        // for what the theorems about pages ask of a query and its order.
        // The compiler's own `%` names (a derived equality's `T.%decide`) are
        // no file's declaration, and `auto` takes them only as instances.
        // Sorted: they come in the order their files load, which moves
        // whenever a file's needs do and is nothing this test is about.
        let mut procedures: Vec<String> = session
            .elab
            .library_decision_procedures()
            .into_iter()
            .filter(|p| {
                !p.rsplit('.')
                    .next()
                    .is_some_and(|last| last.starts_with('%'))
            })
            .collect();
        procedures.sort();
        let mut allowed: Vec<&str> = DECISION_PROCEDURES.iter().map(|p| p.0).collect();
        allowed.sort_unstable();
        assert_eq!(
            procedures, allowed,
            "every `Decidable` procedure stays in the core (D58), so `auto` never \
         depends on what is loaded"
        );
        // The check does find one.
        let files = [(
            "A.sw",
            "def Nat.libDec (n: Nat): Decidable (n = n) := Nat.decEq n n\n",
        )];
        let session = Session::with_library_files(&files, true, false).unwrap();
        assert_eq!(
            session.elab.library_decision_procedures(),
            ["Std.Nat.libDec"]
        );
    });
}

/// The library files each program has in reach, in one session: a program
/// with a session of its own loads exactly those (`Elaborator::load_reach`),
/// and `auto` tries only their instances whatever else is loaded. So the
/// library is loaded once for them all, from the test cache where that has
/// it: only the programs are what is tested (SW-8577). Each program's
/// definition is called `p`.
fn std_reached_by(programs: &[&str]) -> Vec<BTreeSet<String>> {
    with_session(STACK, Session::for_stack, |session| {
        session.use_test_std_cache();
        programs
            .iter()
            .enumerate()
            .map(|(i, program)| {
                let program = program.replacen("def p ", &format!("def p{i} "), 1);
                session
                    .load("t.sw", &program)
                    .unwrap_or_else(|e| panic!("{program}{}", messages(&e)));
                session.elab.library_files_in_reach()
            })
            .collect()
    })
}

/// A program that can state the proposition a decision procedure decides
/// must load the file that declares the procedure, or `byDecision` on it
/// would work only where something else loaded the file (T2: what a program
/// proves mustn't depend on what else loaded; SW-6158).
#[test]
fn every_decision_procedure_is_loaded_with_the_propositions_it_decides() {
    let index = standard_index();
    let programs: Vec<&str> = DECISION_PROCEDURES.iter().map(|p| p.2).collect();
    let mut missing = Vec::new();
    for ((procedure, file, program), reached) in
        DECISION_PROCEDURES.iter().zip(std_reached_by(&programs))
    {
        let owner = index.owner(procedure).map(|f| index.files[f].path.as_str());
        assert_eq!(owner, Some(*file), "the file that declares `{procedure}`");
        if !reached.contains(*file) {
            missing.push(format!(
                "`{procedure}` ({file}) isn't loaded by `{}`: loaded {reached:?}",
                program.trim()
            ));
        }
    }
    assert!(missing.is_empty(), "{}", missing.join("\n"));
}

/// `std_reached_by` says what a session of the program's own loads, also
/// after programs that load more.
#[test]
fn a_programs_reach_is_what_it_loads_alone() {
    let programs = [
        "import Std (Float)\ndef p (x y: Float): Prop := x <= y\n",
        "def p (xs: List Nat): List Nat := xs.sort\n",
        "def p (x: Nat) (xs: List Nat): Prop := x ∈ xs\n",
        "import Std (Nat)\ndef p (b e: Nat): Prop := Nat.pow (Succ b) e ≠ 0\n",
        "def p (n: Nat): Nat := n\n",
    ];
    for (program, reached) in programs.iter().zip(std_reached_by(&programs)) {
        let alone: BTreeSet<String> = std_loaded_by(program).into_iter().collect();
        assert_eq!(reached, alone, "{program}");
    }
}

/// A program that reads a query's rows, or pages of them, and proves nothing
/// about pages doesn't load the theorems about them, with their instances.
#[test]
fn reading_pages_loads_no_theorem_about_them() {
    let shop = "import Std (Sql)\n\
        @[sql]\ntype Job = { id: Nat, owner: Text }\n\
        type Shop = { jobs: List Job }\n\
        def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)\n\
        def jobsOf (owner: Text): Sql.Ordered Shop Job Job :=\n  \
        Jobs.table.all |> .whereIs .owner owner |> .ordered (Sql.ascending .id)\n";
    let rows = format!("{shop}def p (state: Shop): List Job := (jobsOf \"a\").run state\n");
    let page = format!(
        "{shop}def p (state: Shop) (cursor: Text): Option (List Job) :=\n  \
         (jobsOf \"a\").after cursor |> .map (rest => (rest.limit 10).run state)\n"
    );
    // A session each: both declare the shop.
    for (program, pages) in [(&rows, false), (&page, true)] {
        let reached = &std_reached_by(&[program])[0];
        assert_eq!(reached.contains("Sql/Paging.sw"), pages, "{reached:?}");
        for theorems in ["Sql/PagingLaws.sw", "Sql/PagingKeys.sw"] {
            assert!(!reached.contains(theorems), "{theorems} in {reached:?}");
        }
    }
}

// ------------------------------------------------------------------ natives

fn every_builtin_is_bound_once_every_file_has_loaded(session: &Session) {
    session
        .elab
        .check_registry_complete()
        .expect("the registry is complete");
}

#[test]
fn a_builtins_home_says_which_file_declares_it() {
    let index = standard_index();
    for b in Builtin::ALL {
        let name = match b.kind() {
            Kind::Ctor(parent) => parent.name(),
            _ => b.name(),
        };
        let owner = index
            .owner(&format!("Std.{name}"))
            .unwrap_or_else(|| panic!("`{name}` isn't declared"));
        match b.home() {
            Home::Core => assert_eq!(owner, 0, "`{name}` is a core built-in"),
            Home::Library => assert_ne!(owner, 0, "`{name}` is a library built-in"),
        }
    }
}

// ------------------------------------------------------------ the core alone

/// What loading a source does in a session: whether it was accepted, the
/// errors rendered, and the hash of every declaration it made.
struct Run {
    accepted: bool,
    errors: String,
    hashes: BTreeMap<String, String>,
}

fn hashes(session: &Session) -> BTreeMap<String, String> {
    let g = &session.elab.ev();
    let show =
        |h: stitchwort_core::budget::Result<Option<stitchwort_core::hash::ContentHash>>| match h {
            Ok(Some(h)) => h.hex(),
            _ => "<none>".to_string(),
        };
    let mut out = BTreeMap::new();
    for i in 0..g.env.datas().len() {
        out.insert(
            format!("data {}", g.env.datas()[i].path()),
            show(data_hash(g, DataId(i))),
        );
    }
    for i in 0..g.env.defs().len() {
        out.insert(
            g.env.defs()[i].path().to_string(),
            show(def_hash(g, DefId(i))),
        );
    }
    out
}

enum Source {
    File(String, String),
    Project(String, PathBuf),
}

fn run(session: &mut Session, source: &Source) -> Run {
    let result = match source {
        Source::File(name, text) => session.load(name, text).map(|_| ()),
        Source::Project(name, path) => {
            let files = DiskFiles { root: path.clone() };
            session
                .load_project(&files, name, &Target::Everything)
                .map(|_| ())
        }
    };
    let errors = match &result {
        Ok(()) => String::new(),
        Err(ds) => ds
            .iter()
            .map(|d| render(&session.sources, d, false))
            .collect(),
    };
    Run {
        accepted: result.is_ok(),
        errors,
        hashes: hashes(session),
    }
}

fn examples_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples")
}

fn example_files(dir: &str) -> Vec<Source> {
    let Ok(entries) = std::fs::read_dir(examples_dir().join(dir)) else {
        return Vec::new();
    };
    let mut paths: Vec<PathBuf> = entries
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "sw"))
        .collect();
    paths.sort();
    paths
        .into_iter()
        .map(|p| {
            Source::File(
                format!("{dir}/{}", p.file_name().unwrap().to_string_lossy()),
                std::fs::read_to_string(&p).unwrap(),
            )
        })
        .collect()
}

fn example_projects(dir: &str) -> Vec<Source> {
    let root = examples_dir().join("projects").join(dir);
    let Ok(entries) = std::fs::read_dir(&root) else {
        return Vec::new();
    };
    let mut dirs: Vec<PathBuf> = entries
        .map(|e| e.unwrap().path())
        .filter(|p| p.is_dir())
        .collect();
    dirs.sort();
    dirs.into_iter()
        .map(|p| Source::Project(p.file_name().unwrap().to_string_lossy().to_string(), p))
        .collect()
}

fn aoc() -> Vec<Source> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../aoc");
    assert!(
        root.join("stitchwort.yaml").exists(),
        "aoc/ must be in the build's sources (flake.nix)"
    );
    vec![Source::Project("aoc".to_string(), root)]
}

fn name(source: &Source) -> &str {
    match source {
        Source::File(n, _) | Source::Project(n, _) => n,
    }
}

/// Loads each source in a lazy session and an eager one, and checks they
/// agree: accepted or rejected, the same errors, and the same hash for every
/// declaration the program made and every library declaration that
/// was loaded (§4.0).
///
/// A corpus sweep: about every eighth source in the broad tier (a fixed
/// sample chosen by name), all of them in the all tier
/// ([`tier_sample_by`]); the AoC project only in the all tier.
fn assert_lazy_is_eager(sources: Vec<Source>) {
    assert_lazy_is_eager_on_all(tier_sample_by(sources, 8, name));
}

/// [`assert_lazy_is_eager`] on exactly these sources, with no sampling.
fn assert_lazy_is_eager_on_all(sources: Vec<Source>) {
    // Each worker keeps one eager session (loading the whole library takes a
    // second or two) and rewinds it before each source as the test sweeps
    // do, logs too (`rewind_fresh`): a plain rewind keeps the failed
    // declarations, which an instance search's notes read, so an earlier
    // source's failed instance would show in a later one's errors.
    let eager_worker = || {
        let mut eager = Session::eager_from_source_for_stack(STACK);
        let mark = eager.mark_fresh();
        (eager, mark)
    };
    let loaded = par_map_with(STACK, &sources, eager_worker, |(eager, mark), source| {
        let mut lazy = Session::for_stack(STACK);
        eager.rewind_fresh(mark);
        let a = run(&mut lazy, source);
        let b = run(eager, source);
        let n = name(source);
        assert_eq!(
            a.accepted, b.accepted,
            "{n}: accepted lazily and not eagerly"
        );
        assert_eq!(a.errors, b.errors, "{n}: its errors differ");
        // Everything the lazy session made, the eager one made the same.
        for (decl, hash) in &a.hashes {
            assert_eq!(
                b.hashes.get(decl),
                Some(hash),
                "{n}: `{decl}` differs between a lazy and an eager session"
            );
        }
        // And what the program made is all that the eager one has beyond
        // the library.
        let user = |m: &BTreeMap<String, String>| -> BTreeSet<String> {
            m.keys().filter(|k| !k.contains("Std.")).cloned().collect()
        };
        assert_eq!(user(&a.hashes), user(&b.hashes), "{n}");
        lazy.elab.loaded_library_files()
    });
    let library_loaded: BTreeSet<_> = loaded.into_iter().flatten().collect();
    eprintln!("library files some program loaded: {library_loaded:?}");
}

#[test]
fn lazy_loading_changes_nothing_for_the_accepted_examples() {
    let mut sources = example_files("accept");
    sources.extend(example_files("extract"));
    assert!(!sources.is_empty());
    assert_lazy_is_eager(sources);
}

#[test]
fn lazy_loading_changes_nothing_for_the_rejected_examples() {
    let mut sources = example_files("reject");
    sources.extend(example_files("soundness"));
    assert!(!sources.is_empty());
    assert_lazy_is_eager(sources);
}

/// A type of the program that shares its name with a library type
/// (`Stream`) prints its projections the same whether or not the library
/// type is loaded (SW-5475).
#[test]
fn lazy_loading_prints_a_user_type_named_like_a_library_type_the_same() {
    let sources: Vec<Source> = example_files("reject")
        .into_iter()
        .filter(|s| name(s) == "reject/eta-by-shape-recursive.sw")
        .collect();
    assert_eq!(sources.len(), 1);
    assert_lazy_is_eager_on_all(sources);
}

/// Both theorems bind `next`, `Parse`'s operation, in an arm, and call it
/// (SW-8527).
#[test]
fn lazy_loading_changes_nothing_for_the_mixtures_laws() {
    assert_lazy_is_eager_on_all(vec![Source::File(
        "turnSound".to_string(),
        "import Std.Sql.Mixture (turnSound)\n\
         import Std.Sql.Attempts.Mixture (turnSound as attemptsTurnSound)\n"
            .to_string(),
    )]);
}

#[test]
fn lazy_loading_changes_nothing_for_the_example_projects() {
    let mut sources = example_projects("accept");
    sources.extend(example_projects("reject"));
    assert!(!sources.is_empty());
    assert_lazy_is_eager(sources);
}

#[test]
fn lazy_loading_changes_nothing_for_the_aoc_project() {
    if !all_tier("lazy_loading_changes_nothing_for_the_aoc_project") {
        return;
    }
    assert_lazy_is_eager(aoc());
}

/// The core stands on its own: everything an example does that doesn't use a
/// library name works with the core alone. (A program that does use one is
/// refused as an unknown name.)
#[test]
fn the_core_alone_runs_every_example_that_uses_no_library_name() {
    let mut sources = example_files("accept");
    sources.extend(example_files("extract"));
    // Outside the all tier, a fixed sample: what is checked is the core's
    // independence of the library, which a sample of the examples shows.
    let sources = tier_sample_by(sources, 4, name);
    // Whether each source used no library name (and so the core alone ran it).
    // Each worker keeps one session of each kind and rewinds them before each
    // source (a rewound session gives what a fresh one does: `rewind.rs`);
    // loading the core is most of what a small example costs.
    let workers = || {
        let mut core = Session::core_alone();
        core.elab.options.limits = stitchwort_core::Limits::for_stack(STACK);
        let mut full = Session::for_stack(STACK);
        // The library's files are not what is compared (the core alone has
        // none): replaying them gives the program the same declarations.
        full.use_test_std_cache();
        let marks = (core.mark(), full.mark());
        (core, full, marks)
    };
    let ran_alone = par_map_with(STACK, &sources, workers, |(core, full, marks), source| {
        core.rewind(&marks.0);
        full.rewind(&marks.1);
        let a = run(core, source);
        let b = run(full, source);
        let n = name(source);
        if full.elab.loaded_library_files().is_empty() {
            // It uses no library file: the core alone does the same.
            assert_eq!(a.accepted, b.accepted, "{n}");
            assert_eq!(a.errors, b.errors, "{n}");
            assert_eq!(a.hashes, b.hashes, "{n}");
            true
        } else {
            // It uses a library name, which the core alone doesn't have.
            assert!(b.accepted, "{n}: {}", b.errors);
            false
        }
    });
    let ran = ran_alone.iter().filter(|r| **r).count();
    let used_the_library = ran_alone.len() - ran;
    eprintln!("core alone ran {ran}; {used_the_library} use a library name");
    // The sample shrinks with the tier (`tier_sample_by`): about 125 sources
    // in all, a quarter in broad, a sixteenth in quick and lanes.
    use stitchwort_driver::driver::{Tier, tier};
    let enough = match tier() {
        Tier::All => 50,
        Tier::Broad => 10,
        Tier::Quick | Tier::Lane => 3,
    };
    assert!(ran > enough, "only {ran} examples ran on the core alone");
}

/// Every compiler path that names a declaration, in a session whose library
/// is absent: records, `deriving`-style `==`, `calc`, `auto`, abilities,
/// `if`, text, `++`.
#[test]
fn the_core_alone_handles_what_the_compiler_names() {
    let program = "\
type Point = { x: Nat, y: Nat }

def origin: Point := { x = 0, y = 0 }

type Colour = | Red | Green

test \"derived equality\" := origin == { x = 0, y = 0 }

test \"derived equality on data\" := not (Red == Green)

test \"auto proves the divisor isn't zero\" := 7 / 2 == 3

theorem chain (a: Nat) (b: Nat) (h: a <= b): a <= b :=
  calc a
    _ = a := byComputing
    _ <= b := h

ability Counter where
  tick: () -> {Counter} Nat

def runCounter (prog: () -> {Counter | e} a): {e} a :=
  handle prog() with
    | return x    => x
    | tick u, k   => k 7

def label (n: Nat) : Text := if n == 0 then \"zero\" else \"many\" ++ \"!\"

test \"text\" := label 0 == \"zero\"
";
    let mut session = Session::core_alone();
    if let Err(errors) = session.load("t.sw", program) {
        panic!("{}", render_all(&session, &errors));
    }
    for r in session.run_tests(&Cache::disabled()) {
        assert_eq!(r.outcome, Outcome::Passed, "{}", r.name);
    }
}

fn render_all(session: &Session, errors: &[Diagnostic]) -> String {
    errors
        .iter()
        .map(|d| render(&session.sources, d, false))
        .collect()
}

/// A report, not a check: what building the index costs (stage 1 measures it,
/// §4.3). `cargo test --release -p stitchwort-driver --test std_library
/// index_cost -- --ignored --nocapture`.
#[test]
#[ignore = "a report, not a check"]
fn index_cost() {
    for _ in 0..3 {
        let started = std::time::Instant::now();
        let index = LibraryIndex::build(prelude(), library_files(), STACK).unwrap();
        let names: usize = index.files.iter().map(|f| f.names.len()).sum();
        eprintln!("index build: {:?} ({names} names)", started.elapsed());
    }
    let started = std::time::Instant::now();
    let _ = LibraryIndex::standard(STACK).unwrap();
    eprintln!("standard index (first use): {:?}", started.elapsed());
    let started = std::time::Instant::now();
    let _ = Session::core_alone();
    eprintln!("a session, core alone: {:?}", started.elapsed());
    let started = std::time::Instant::now();
    let _ = Session::new();
    eprintln!(
        "a session with the library's names: {:?}",
        started.elapsed()
    );
}

/// What `auto` may use in a typed-in expression is the enclosing module's
/// setting, not the last library file loaded for it (SW-1150).
#[test]
fn a_nested_library_load_keeps_the_outer_units_omega_for_auto() {
    // Before any module, the default; loading the library files an
    // expression names (`List.lengthAppend` is in a file that reaches
    // `arithmetic`'s) must not leave that file's value behind.
    let mut session = Session::new();
    assert!(!session.elab.omega_for_auto());
    let ds = session.add_imports("<i>", "import Std (List)\n");
    assert!(ds.is_empty(), "{}", messages(&ds));
    let _ = session.parse_expression("<t>", "List.lengthAppend [1] [2]");
    assert!(
        session
            .elab
            .loaded_library_files()
            .iter()
            .any(|f| f == "List/Append.sw")
    );
    assert!(!session.elab.omega_for_auto());

    // After a module that doesn't load `arithmetic`'s library, and after one that
    // does, an expression sees that module's value, whatever it loads.
    let mut session = Session::new();
    session
        .load("t.sw", "import Std (Nat)\ndef x: Nat := 1\n")
        .unwrap();
    let _ = session.parse_expression("<t>", "List.lengthAppend [1] [2]");
    assert!(!session.elab.omega_for_auto());
    let mut session = Session::new();
    let omega_module = "import Std (Nat)\n\
        theorem gap (low: Nat) (high: Nat) (below: low < high): 0 < high - low := arithmetic\n";
    session
        .load("t.sw", omega_module)
        .unwrap_or_else(|e| panic!("{}", messages(&e)));
    assert!(session.elab.omega_for_auto());
    let _ = session.parse_expression("<t>", "List.lengthAppend [1] [2]");
    assert!(session.elab.omega_for_auto());
}

/// An arm the checker proves can't happen says so (`W-UNREACHABLE`, and the
/// arm can be deleted), and the library is kept free of them: programs
/// never see its warnings, so nothing else would notice (SW-3020).
fn the_library_has_no_unreachable_arms(session: &Session) {
    let mut found: Vec<String> = Vec::new();
    let warnings = session
        .elab
        .library_warnings()
        .iter()
        .chain(&session.warnings);
    for d in warnings.filter(|d| d.code == "W-UNREACHABLE") {
        let span = d.primary_span().expect("a warning about an arm");
        let file = &session.sources.get(span.file);
        let line = file.text[..span.start as usize].matches('\n').count() + 1;
        found.push(format!("{}:{line}: {}", file.name, d.message));
    }
    assert!(
        found.is_empty(),
        "the library has {} arm(s) it proves can't happen:\n{}",
        found.len(),
        found.join("\n")
    );
}

/// A statement is written `∀ (x: T) => P`, never `(x: T) -> P`
/// (`L-FORALL-ARROW`, D3462), and the library is kept free of the warning:
/// programs never see its warnings, so nothing else would notice.
fn the_library_writes_its_statements_with_forall(session: &Session) {
    let mut found: Vec<String> = Vec::new();
    let warnings = session
        .elab
        .library_warnings()
        .iter()
        .chain(&session.warnings);
    for d in warnings.filter(|d| d.code == "L-FORALL-ARROW") {
        let span = d.primary_span().expect("a warning about a binder");
        let file = &session.sources.get(span.file);
        let line = file.text[..span.start as usize].matches('\n').count() + 1;
        found.push(format!("{}:{line}", file.name));
    }
    assert!(
        found.is_empty(),
        "the library has {} statement(s) written with `->` for `∀`:\n{}",
        found.len(),
        found.join("\n")
    );
}

/// A `rules` declaration in a library file is a name like any other
/// (SW-3655): the index lists it, a program that names it loads its file,
/// and the set rewrites there; one declared twice is refused.
#[test]
fn a_rule_set_in_a_library_file_is_found_by_name() {
    let files = [(
        "A.sw",
        "def Nat.libDouble (n: Nat): Nat := n + n\n\
         \n\
         rules libSteps := [Nat.libDouble]\n",
    )];
    let index = LibraryIndex::build(prelude(), &files, STACK).expect("the set indexes");
    let names: Vec<&str> = (index.files.iter())
        .flat_map(|f| f.names.iter().map(|n| n.key.as_str()))
        .collect();
    assert!(names.contains(&"Std.libSteps"), "{names:?}");
    let program = "import Std (Nat, libSteps)\n\
                   theorem t ∀ (m: Nat) (h: m + m = 4): Nat.libDouble m = 4 := rewrite repeatedly [libSteps]\n";
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    session
        .load("t.sw", program)
        .unwrap_or_else(|e| panic!("{}", messages(&e)));
    // Written in full, with nothing imported, it loads the file as well.
    let full = "import Std (Nat)\n\
                theorem t ∀ (m: Nat) (h: m + m = 4): Nat.libDouble m = 4 := rewrite repeatedly [Std.libSteps]\n";
    let mut session = Session::with_library_files(&files, false, false).unwrap();
    session
        .load("t.sw", full)
        .unwrap_or_else(|e| panic!("{}", messages(&e)));
    let twice = [
        ("A.sw", "rules libTwice := [Nat.add]\n"),
        ("B.sw", "def libTwice: Nat := 0\n"),
    ];
    let error = LibraryIndex::build(prelude(), &twice, STACK).err();
    assert!(
        error.is_some_and(|e| e.code == "E-DUPLICATE" && e.message.contains("Std.libTwice")),
        "a set's name is taken"
    );
}

/// A library file's references are resolved with the file's own imports
/// (SW-3944): a name it imports and writes short names the file that
/// declares it, so the loader loads that file with it.
#[test]
fn a_library_file_s_imported_short_name_is_an_edge_to_its_file() {
    let files = [
        ("A.sw", "def Lib.Tools.double (n: Nat): Nat := n + n\n"),
        (
            "B.sw",
            "import Lib.Tools (double)\n\
             def Lib.quadruple (n: Nat): Nat := double (double n)\n",
        ),
    ];
    let index = LibraryIndex::build(prelude(), &files, STACK).expect("the files index");
    let a = index
        .owner("Std.Lib.Tools.double")
        .expect("A.sw declares `double`");
    let b = index
        .owner("Std.Lib.quadruple")
        .expect("B.sw declares `quadruple`");
    assert!(
        index.files[b].edges.contains(&a),
        "B.sw uses A.sw's `double` through its import: {:?}",
        index.files[b].edges
    );
}

// ------------------------------------------------- what syntax needs loaded

/// Each construct of the table (`construct_needs`) loads the files of the
/// names it refers to, written nowhere in the program.
#[test]
fn each_construct_loads_the_files_its_row_lists() {
    let index = standard_index();
    for row in stitchwort_elab::construct_needs::TABLE {
        let owners: Vec<String> = row
            .refers_to
            .iter()
            .chain(row.also)
            .map(|name| {
                // A name written short resolves under `Std`.
                let f = index
                    .owner(name)
                    .or_else(|| index.owner(&format!("Std.{name}")))
                    .unwrap_or_else(|| panic!("{:?}: {name} is not in the library", row.construct));
                index.files[f].path.clone()
            })
            .collect();
        if row.sample.is_empty() {
            continue;
        }
        let mut session = Session::new();
        session
            .load("t.sw", row.sample)
            .unwrap_or_else(|e| panic!("{:?}: {}", row.construct, messages(&e)));
        let loaded = session.elab.loaded_library_files();
        for (name, owner) in row.refers_to.iter().zip(&owners) {
            // The core is always loaded.
            if owner == "core" {
                continue;
            }
            assert!(
                loaded.contains(owner),
                "{:?} should load {owner} (for {name}); loaded {loaded:?}",
                row.construct
            );
        }
    }
}

// ------------------------------------------ what `main` can't have (SW-8651)

/// The handler that a message advises for each ability `main` can't have,
/// found by its type: those of the machine the program runs on. A new one
/// is found by itself and belongs in this list; one missing here means that
/// its type no longer says what it does.
#[test]
fn the_handlers_for_a_main_are_found_by_their_types() {
    use stitchwort_elab::main_abilities::{handler_of, nesting};
    let index = LibraryIndex::standard(STACK).unwrap();
    let handlers = index.host_handlers();
    let advised: Vec<String> = (index.abilities().iter())
        .filter_map(|ability| {
            let round = nesting(&handlers, handler_of(&handlers, ability)?)?;
            let names: Vec<&str> = round.iter().map(|h| h.key.as_str()).collect();
            Some(names.join(" "))
        })
        .collect();
    assert_eq!(
        advised,
        [
            "Std.Clock.real",
            "Std.Entropy.system",
            "Std.Env.real",
            "Std.Files.onDisk",
            "Std.Net.real Std.Clock.real Std.Http.Client.overNet",
            "Std.Net.real",
            "Std.Net.real Std.Clock.real Std.Entropy.system Std.Sql.overPostgres",
            "Std.Terminal.toIO",
        ]
    );
}

/// The handler that a message names for an ability performed where it isn't
/// allowed, in a function other than `main` (SW-9018), found by its type.
#[test]
fn the_handlers_for_other_functions_are_found_by_their_types() {
    let index = LibraryIndex::standard(STACK).unwrap();
    let named: Vec<String> = (index.own_handlers().iter())
        .map(|h| format!("{} {}", h.key, h.arguments.join(" ")))
        .collect();
    assert_eq!(
        named,
        [
            "Std.Abort.toOption ",
            "Std.Each.collectIn ",
            "Std.Emit.toListIn ",
            "Std.Fail.toResult ",
            "Std.IO.simulate input",
            "Std.State.run init",
            "Std.Throw.toResult ",
        ]
    );
}

/// What the messages say `main` may have is what the runner takes.
#[test]
fn the_abilities_of_main_are_the_runners() {
    let runners: Vec<String> = (stitchwort_rt::ir::MainRow::FAIL_IO.abilities().iter())
        .map(|a| format!("Std.{a}"))
        .collect();
    assert_eq!(stitchwort_elab::main_abilities::MAIN_ABILITIES[..], runners);
}

/// The advised handlers, nested as the message nests them, are a program
/// that checks, for each ability whose handler needs only the program.
#[test]
fn the_advised_nesting_checks() {
    use stitchwort_elab::main_abilities::{handler_of, nesting};
    let index = LibraryIndex::standard(STACK).unwrap();
    let handlers = index.host_handlers();
    let mut source = String::new();
    for (i, ability) in index.abilities().iter().enumerate() {
        let Some(round) = handler_of(&handlers, ability).and_then(|h| nesting(&handlers, h)) else {
            continue;
        };
        if round.iter().any(|h| !h.arguments.is_empty()) {
            continue;
        }
        let body = (round.iter().rev()).fold("IO.print \"x\"".to_string(), |inner, h| {
            format!("{} (() => {inner})", h.key)
        });
        source.push_str(&format!("def main{i}(): {{IO}} () := {body}\n"));
    }
    assert!(source.contains("overNet"), "{source}");
    let found = with_stack(STACK, move || {
        let mut session = Session::new();
        let loaded = session.load("main.sw", &source);
        loaded.err().map(|d| messages(&d)).unwrap_or_default()
    });
    assert_eq!(found, "");
}

/// The notes of the refusal to run `source`'s `main`, found by its full name
/// after its namespace is left, or as `run` finds it in a file.
fn main_type_notes(source: &str, by_full_name: bool) -> Vec<String> {
    let source = source.to_string();
    with_stack(STACK, move || {
        let mut session = Session::new();
        (session.load("main.sw", &source)).unwrap_or_else(|d| panic!("{}", messages(&d)));
        let found = if by_full_name {
            session.elab.leave_namespace();
            session.main_by_full_name("Desk.main")
        } else {
            session.main()
        };
        let refused = found.err().expect("`main` should be refused");
        assert_eq!(refused.code, "E-MAIN-TYPE");
        refused.notes.clone()
    })
}

/// A `main` whose type has abilities it can't have is told what a call in
/// `main` is told: the library's function that handles each, and what goes
/// outside that. An ability with no such function is only named, and a type
/// that is wrong otherwise gets the types that do (SW-8656).
#[test]
fn a_main_with_an_ability_in_its_type_is_told_what_handles_it() {
    let notes = |header: &str| {
        let source = format!(
            "import Std (Clock, ExitStatus, Files, IO, Net, State)\nimport Std.Http (Client)\n\n\
             def {header}\n"
        );
        main_type_notes(&source, false).join("\n")
    };
    let only = "`main` can have only `IO`, `Fail` and `Partial` in its type: handle";
    assert_eq!(
        notes("main(): {Files, IO} () := ()"),
        format!("{only} `Files` in it, as in `Files.onDisk (() => …)`")
    );
    assert_eq!(
        notes("main(): {Client, IO} ExitStatus := ExitStatus.success"),
        format!(
            "{only} `Http.Client` in it, as in \
             `Net.real (() => Clock.real (() => Client.overNet (() => …)))`"
        )
    );
    assert_eq!(
        notes("main(): {Client, Files, IO} () := ()"),
        format!(
            "{only} `Files` and `Http.Client` in it, as in \
             `Net.real (() => Clock.real (() => Files.onDisk (() => Client.overNet (() => …))))`"
        )
    );
    assert_eq!(
        notes("main(): {State Nat, IO} () := ()"),
        format!("{only} `State` in it")
    );
    let own = "import Std (IO)\n\nability Files where\n  ping: () → {Files} ()\n\n\
               def main(): {Files, IO} () := ()\n";
    assert_eq!(
        main_type_notes(own, false),
        [format!("{only} `Files` in it")],
        "a program's own `Files` isn't the library's"
    );
    for otherwise in [
        "main (n: Nat): {Files, IO} () := ()",
        "main(): {Files, IO} Nat := 3",
        "main(): Nat := 3",
    ] {
        let notes = notes(otherwise);
        assert!(notes.starts_with("for example"), "{otherwise}: {notes}");
    }
}

/// The same note for a `main` found by its full name, whose namespace has
/// been left: `main` alone means nothing there.
#[test]
fn a_main_found_by_its_full_name_is_told_what_handles_its_abilities() {
    let source = "namespace Desk\n\nimport Std (Files, IO)\n\ndef main(): {Files, IO} () := ()\n";
    let [note] = &main_type_notes(source, true)[..] else {
        panic!("one note");
    };
    assert!(
        note.ends_with("as in `Std.Files.onDisk (() => …)`"),
        "{note}"
    );
}

// ------------------------------- names of a file that isn't loaded (SW-8658)

/// Two interfaces of a library file that isn't loaded yet are two, however
/// an import calls them. The mark gives `Size` a
/// `Json.Key` unless the module has one, which was looked for by the name's
/// last part: under another name it was taken for a second instance.
#[test]
fn an_instance_of_a_renamed_interface_takes_the_marks_place() {
    let errors = |source: &'static str| {
        with_stack(STACK, move || {
            let loaded = Session::new().load("main.sw", source);
            loaded.err().map(|d| messages(&d)).unwrap_or_default()
        })
    };
    let found = errors(
        "import Std (Json, Map, Result, SafeNat, Text)\n\
         import Std.Json (Key as MapKey)\n\n\
         @[json]\ntype Size = | Small | Large\n\n\
         instance Size.key: MapKey Size :=\n  \
         Json.Key.of (match | Small => \"S\" | Large => \"L\")\n    \
         (match | \"S\" => Ok Small | \"L\" => Ok Large | _ => Err \"no\")\n\n\
         theorem own: Json.encodeText ([(Small, 3)].toMap: Map Size SafeNat) = \"{\\\"S\\\":3}\" := byComputing\n",
    );
    assert_eq!(found, "");
}
