//! Definition records (docs/proposals/cache-end-state.md stage 5, D4023):
//! a namespace that misses its entry takes each component that isn't a
//! plain theorem's (data types, instances, definitions, tests) from its
//! record when its text and every answer on its read list are unchanged.
//! Each test takes a small project through an edit; every warm run must
//! give exactly what a fresh one gives (the canonical dump and the
//! diagnostics), `--verify-cache` must find nothing stale, and the counts
//! say which components were elaborated.

use super::proof_records::{assert_verifies, checked, project};
use super::*;

/// `P.A`: a data type with derived instances, a record with an instance
/// of its own and a definition that finds it, a chain of definitions,
/// tests, and a theorem.
const DEFS: &str = "namespace P.A
import Std (Show)

type Color = | Red | Green

def Color.code: Color -> Nat
  | Red => 1
  | Green => 2

type Point = { x: Nat, y: Nat }

def Point.toText (p: Point): Text := \"(${p.x}, ${p.y})\"

instance Point.instShow: Show Point := Show.fromText Point.toText

def origin: Point := { x = 0, y = 0 }

def shown: Text := \"${origin}\"

def double (n: Nat): Nat := n + n

def quad (n: Nat): Nat := double (double n)

def other (n: Nat): Nat := n + 1

test \"quad\" := quad 1 == 4

test \"shown\" := shown == \"(0, 0)\"

theorem quadTwo: quad 2 = 8 := byComputing
";

/// The components of [`DEFS`] that get definition records: all but the
/// theorem.
const COMPONENTS: usize = 12;

/// Replayed, elaborated, written.
fn defs(stats: &Stats) -> (usize, usize, usize) {
    (stats.def_hits, stats.def_misses, stats.def_written)
}

/// A cold check of [`DEFS`], into a new cache: every component recorded.
fn cold(name: &str) -> (PathBuf, PathBuf) {
    let dir = project(name, DEFS);
    let cache = temp_dir(&format!("{name}-cache"));
    let cold = checked(&dir, &cache);
    assert_eq!(defs(&cold), (0, COMPONENTS, COMPONENTS), "{cold:?}");
    assert_eq!(cold.def_uncacheable, 0, "{cold:?}");
    (dir, cache)
}

fn edit(dir: &Path, from: &str, to: &str) {
    assert_eq!(DEFS.matches(from).count(), 1, "{from}");
    write_file(dir, "src/P/A.sw", &DEFS.replace(from, to));
}

fn clean(dir: &Path, cache: &Path) {
    let _ = std::fs::remove_dir_all(dir);
    let _ = std::fs::remove_dir_all(cache);
}

/// A body edit nothing else reads elaborates that definition alone; every
/// other component, the data types and instances included, is replayed.
#[test]
fn an_edit_nothing_reads_elaborates_only_the_edited_definition() {
    let (dir, cache) = cold("def-unread");
    edit(&dir, "n + 1", "1 + n");
    let warm = checked(&dir, &cache);
    assert_eq!(defs(&warm), (COMPONENTS - 1, 1, 1), "{warm:?}");
    assert_eq!((warm.proof_hits, warm.proof_misses), (1, 0), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&dir, &cache);
}

/// A body edit elaborates the definition and what read it, through the
/// chain (`quad` reads `double`, the test reads `quad`, and so does the
/// theorem's proof); nothing else.
#[test]
fn an_edit_elaborates_the_definition_and_its_readers() {
    let (dir, cache) = cold("def-readers");
    edit(&dir, "n + n", "2 * n");
    let warm = checked(&dir, &cache);
    assert_eq!(defs(&warm), (COMPONENTS - 3, 3, 3), "{warm:?}");
    assert_eq!((warm.proof_hits, warm.proof_misses), (0, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    // And the undo (without the namespace entry, which would be a hit on
    // its own) replays everything: the records of both texts are kept.
    write_file(&dir, "src/P/A.sw", DEFS);
    super::proof_records::drop_namespace_entries(&cache);
    let undone = checked(&dir, &cache);
    assert_eq!(defs(&undone), (COMPONENTS, 0, 0), "{undone:?}");
    assert_eq!(undone.proof_hits, 1, "{undone:?}");
    assert_verifies(&dir, &cache);
    clean(&dir, &cache);
}

/// Declarations elaborated after replayed data types, constructors,
/// derived and written instances and records see what a fresh check
/// would give them: the dumps agree, and the new code runs.
#[test]
fn what_comes_after_replayed_data_types_and_instances_sees_them() {
    let (dir, cache) = cold("def-after");
    let more = format!(
        "{DEFS}
def more: Text := \"${{origin}}${{Color.code Green}}\"

test \"more\" := more == \"(0, 0)2\"

test \"colors\" := Red != Green
"
    );
    write_file(&dir, "src/P/A.sw", &more);
    let warm = checked(&dir, &cache);
    assert_eq!(defs(&warm), (COMPONENTS, 3, 3), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&dir, &cache);
}

/// A component with an error is never recorded (D4022), and the namespace
/// with it isn't either: fixing it finds the namespace's entry from before.
#[test]
fn an_error_is_never_recorded() {
    let (dir, cache) = cold("def-error");
    edit(&dir, "n + 1", "n + true");
    let broken = checked(&dir, &cache);
    assert_eq!(defs(&broken), (COMPONENTS - 1, 1, 0), "{broken:?}");
    write_file(&dir, "src/P/A.sw", DEFS);
    let fixed = checked(&dir, &cache);
    assert_eq!(defs(&fixed), (0, 0, 0), "{fixed:?}");
    assert_verifies(&dir, &cache);
    clean(&dir, &cache);
}

/// An edit to an instance changes the answer to the instance search a
/// reader made: that reader, and what read it, are elaborated.
#[test]
fn an_edited_instance_elaborates_what_searched_for_it() {
    let (dir, cache) = cold("def-instance");
    edit(
        &dir,
        "Show.fromText Point.toText",
        "Show.fromText (p => Point.toText p)",
    );
    let warm = checked(&dir, &cache);
    // The instance, `shown` (which found it), and the test of `shown`.
    assert_eq!(defs(&warm), (COMPONENTS - 3, 3, 3), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&dir, &cache);
}

/// What a recursive definition elaborates holds positions in the core's
/// text (its generated code is the core's), which are written as
/// references to it; the record replays like any other.
const RECURSIVE: &str = "namespace P.A

def valueAt [auto eq: DecEq k] (fallback: v): (keys: List k) → (values: List v) → (key: k) → v
  | [key, .._], [value, .._], key => value
  | [_, ..rest], [_, ..values], key => valueAt fallback rest values key
  | _, _, _ => fallback

def other (n: Nat): Nat := n + 1

test \"at\" := valueAt 0 [1, 2] [10, 20] 2 == 20
";

/// A component whose record holds a position in another file (the core's)
/// is recorded, and an edit it doesn't read replays it (SW-6403). Before,
/// the record was refused and the definition elaborated on every edit.
#[test]
fn a_recursive_definition_records_a_position_in_another_file() {
    let dir = project("def-foreign", RECURSIVE);
    let cache = temp_dir("def-foreign-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(defs(&cold), (0, 3, 3), "{cold:?}");
    assert_eq!(cold.def_uncacheable, 0, "{cold:?}");
    write_file(&dir, "src/P/A.sw", &RECURSIVE.replace("n + 1", "1 + n"));
    let warm = checked(&dir, &cache);
    assert_eq!(defs(&warm), (2, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&dir, &cache);
}

/// A recursive theorem, which no proof record takes, has a definition
/// record: an edit it doesn't read replays it.
#[test]
fn a_recursive_theorem_is_replayed_from_its_definition_record() {
    let (dir, cache) = cold("def-recursive");
    let recursive = format!(
        "{DEFS}
theorem addZero ∀ (n: Nat): n + 0 = n := match n with
  | Zero => byComputing
  | Succ m => Std.Eq.cong Succ (addZero m)
"
    );
    write_file(&dir, "src/P/A.sw", &recursive);
    let added = checked(&dir, &cache);
    assert_eq!(defs(&added), (COMPONENTS, 1, 1), "{added:?}");
    write_file(&dir, "src/P/A.sw", &recursive.replace("n + 1", "1 + n"));
    let unread = checked(&dir, &cache);
    assert_eq!(defs(&unread), (COMPONENTS, 1, 1), "{unread:?}");
    assert_verifies(&dir, &cache);
    clean(&dir, &cache);
}
