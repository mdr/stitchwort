//! Proof records in an abstract type's home (SW-9047). A theorem there
//! unfolds every sealed definition of the home before it, and the kernel
//! checks its proof under exactly those. So its record holds for those, by
//! content and in order: an edit that leaves them alone replays the proof,
//! and one that changes, adds, removes or moves one, or seals it no longer,
//! checks the proof again. Every warm run is compared with a fresh one
//! ([`checked`]), and the counts say which proofs were elaborated.

use super::proof_records::{assert_verifies, checked, drop_namespace_entries};
use super::*;

const SEALED: &str = "\
def Floor.empty: Floor := { taken = 0 }

def Floor.spare (floor: Floor): Nat := floor.taken + 7

def Floor.count (floor: Floor): Nat := floor.taken

def Floor.book (floor: Floor): Floor := { taken = floor.taken + 1 }
";

/// Theorems that only hold by the sealed definitions' bodies, one whose
/// proof has a `match` lifted out of it (a helper, opaque with its
/// theorem's list), and one that uses nothing of the home.
const THEOREMS: &str = "\
theorem emptyCount: Floor.empty.count = 0 := byComputing

theorem bookCount ∀ (floor: Floor): floor.book.count = floor.count + 1 := byComputing

theorem byCases ∀ (n: Nat): Floor.empty.book.count + n = n + 1 := match n with
  | 0 => byComputing
  | _ => arithmetic [bookCount Floor.empty, emptyCount]

theorem plain: 3 = 3 := byComputing
";

/// How many theorems [`THEOREMS`] has.
const N: usize = 4;

/// The home `P`: its type, the sealed definitions and the theorems.
fn home(sealed: &str, theorems: &str) -> String {
    format!("namespace P\n\nabstract type Floor = {{ taken: Nat }}\n\n{sealed}\n{theorems}")
}

/// Proofs replayed and proofs elaborated.
fn proofs(stats: &Stats) -> (usize, usize) {
    (stats.proof_hits, stats.proof_misses)
}

fn accepted(dir: &Path) -> bool {
    let source = Source::Project("p".to_string(), dir.to_path_buf());
    run_baseline(&source, false).dump.contains("accepted true")
}

/// A project checked once, with every proof recorded, and edited after.
struct Edited {
    dir: TempFolder,
    cache: TempFolder,
}

impl Edited {
    fn new(name: &str, files: &[(&str, &str)], theorems: usize) -> Edited {
        let dir = temp_project(&format!("home-{name}"), files);
        let cache = temp_cache(&format!("home-{name}-cache"));
        let cold = checked(&dir, &cache);
        assert_eq!(proofs(&cold), (0, theorems), "{name}: {cold:?}");
        assert_eq!(cold.proof_written, theorems, "{name}: {cold:?}");
        assert_eq!(cold.shadow_coarse, 0, "{name}: a scan is on a list");
        Edited { dir, cache }
    }

    /// Checks the project with `text` as its file `path`: the proofs
    /// replayed and elaborated.
    fn edit(&self, path: &str, text: &str) -> (usize, usize) {
        write_file(&self.dir, path, text);
        let warm = checked(&self.dir, &self.cache);
        assert_eq!((warm.refused, warm.shadow_differ), (0, 0), "{warm:?}");
        proofs(&warm)
    }
}

/// `text` with `from`, which it has, replaced by `to`.
fn with(text: &str, from: &str, to: &str) -> String {
    assert!(text.contains(from), "{from}");
    text.replace(from, to)
}

/// Edits that change nothing a theorem unfolds: only the theorems edited
/// or added, and those after a definition added among them, are elaborated.
#[test]
fn an_edit_in_a_home_checks_only_the_theorems_it_can_change() {
    let added = "\ntheorem added: Floor.empty.book.book.count = 2 := byComputing\n";
    let definition = "def Floor.late (floor: Floor): Nat := floor.taken + 2\n\n";
    let cases: [(&str, String, (usize, usize)); 6] = [
        ("a theorem added", format!("{THEOREMS}{added}"), (N, 1)),
        (
            "a definition added after them",
            format!("{THEOREMS}\n{definition}"),
            (N, 0),
        ),
        (
            "a definition added before the last",
            with(
                THEOREMS,
                "theorem plain",
                &format!("{definition}theorem plain"),
            ),
            (N - 1, 1),
        ),
        (
            "a proof edited",
            with(THEOREMS, "3 = 3 := byComputing", "3 = 3 := refl"),
            (N - 1, 1),
        ),
        (
            "a theorem deleted",
            with(THEOREMS, "theorem plain: 3 = 3 := byComputing\n", ""),
            (N - 1, 0),
        ),
        ("a line added", format!("\n{THEOREMS}"), (N, 0)),
    ];
    for (k, (what, theorems, expected)) in cases.iter().enumerate() {
        let project = Edited::new(
            &format!("few-{k}"),
            &[("src/P.sw", &home(SEALED, THEOREMS))],
            N,
        );
        let found = project.edit("src/P.sw", &home(SEALED, theorems));
        assert_eq!(found, *expected, "{what}");
        assert_verifies(&project.dir, &project.cache);
    }
}

/// Edits to a sealed definition before the theorems: every one of them is
/// elaborated again, the ones that don't name it too, since the kernel is
/// given all of them to unfold. The edits that make a theorem false are
/// refused; a record taken in spite of the edit would accept it.
#[test]
fn a_change_to_a_sealed_definition_before_a_theorem_checks_it_again() {
    let spare = "def Floor.spare (floor: Floor): Nat := floor.taken + 7\n\n";
    let count = "def Floor.count (floor: Floor): Nat := floor.taken\n\n";
    let without = with(SEALED, spare, "");
    let cases: [(&str, String, bool); 6] = [
        (
            "changed, and a theorem is false",
            with(
                SEALED,
                count,
                &with(count, ":= floor.taken", ":= floor.taken + 1"),
            ),
            false,
        ),
        (
            "changed, and every theorem holds",
            with(
                SEALED,
                count,
                &with(count, ":= floor.taken", ":= 0 + floor.taken"),
            ),
            true,
        ),
        (
            "one that no theorem names changed",
            with(SEALED, "+ 7", "+ 8"),
            true,
        ),
        ("one removed", without.clone(), true),
        (
            "one added",
            format!("{SEALED}\ndef Floor.more: Floor := Floor.empty.book\n"),
            true,
        ),
        (
            "two reordered",
            with(SEALED, count, "").replace(spare, &format!("{count}{spare}")),
            true,
        ),
    ];
    for (k, (what, sealed, holds)) in cases.iter().enumerate() {
        let before = home(SEALED, THEOREMS);
        let project = Edited::new(&format!("all-{k}"), &[("src/P.sw", &before)], N);
        let found = project.edit("src/P.sw", &home(sealed, THEOREMS));
        assert_eq!(found, (0, N), "{what}");
        assert_eq!(accepted(&project.dir), *holds, "{what}");
        assert_verifies(&project.dir, &project.cache);
        // The records from before the edit are still there, and hold again.
        write_file(&project.dir, "src/P.sw", &before);
        drop_namespace_entries(&project.cache);
        let undone = checked(&project.dir, &project.cache);
        assert_eq!(proofs(&undone), (N, 0), "{what}, undone: {undone:?}");
    }
}

/// The type made abstract, and no longer: with nothing sealed a theorem's
/// list is empty, so no record of one is taken for the other.
#[test]
fn making_the_type_abstract_or_not_checks_every_theorem_again() {
    let sealed = home(SEALED, THEOREMS);
    let open = with(&sealed, "abstract type", "type");
    for (name, before, after) in [("opened", &sealed, &open), ("closed", &open, &sealed)] {
        let project = Edited::new(name, &[("src/P.sw", before)], N);
        assert_eq!(project.edit("src/P.sw", after), (0, N), "{name}");
        assert_verifies(&project.dir, &project.cache);
    }
}

/// A definition that a theorem of the home computes with, in a namespace
/// outside it, made opaque: the theorem that reads it no longer holds, and
/// is checked again; made transparent again, it holds. The others don't
/// read it, and are replayed.
#[test]
fn a_definition_made_opaque_or_not_checks_the_theorem_that_reads_it_again() {
    let step = "namespace Q\n\ndef step (n: Nat): Nat := n + 1\n";
    let closed = with(step, "def step", "opaque def step");
    let uses = format!("{THEOREMS}\ntheorem stepped: step 1 = 2 := byComputing\n");
    let home = with(
        &home(SEALED, &uses),
        "namespace P\n",
        "namespace P\n\nimport Q (step)\n",
    );
    let files = [("src/P.sw", &home[..]), ("src/Q.sw", step)];
    let project = Edited::new("opaque", &files, N + 1);
    assert_eq!(project.edit("src/Q.sw", &closed), (N, 1));
    assert!(!accepted(&project.dir), "`step` doesn't compute now");
    write_file(&project.dir, "src/Q.sw", step);
    drop_namespace_entries(&project.cache);
    let undone = checked(&project.dir, &project.cache);
    assert_eq!(proofs(&undone), (N + 1, 0), "{undone:?}");
    assert_verifies(&project.dir, &project.cache);
}

/// What a sealed definition unfolds of another namespace, every declaration
/// after it unfolds too, and no hash says so (`width` is `0`, and can't
/// reach `secret`; SW-9114). When it unfolds something else, a theorem and a
/// definition that needed that are checked again, and refused: whether the
/// list that changes is the sealed definition's own, or that of one it
/// lists.
#[test]
fn a_change_to_what_a_sealed_definition_unfolds_checks_the_home_again() {
    let q = "namespace Q\n\nopaque def secret: Nat := 5\n\nopaque def other: Nat := 6\n\n\
         opaque def width: Nat\n    unfolding secret\n:= 0\n";
    let needs = "theorem secretIsFive: secret = 5 := byComputing\n\n\
         def five: Vec Nat secret := [1, 2, 3, 4, 5]\n\n\
         theorem plain: 3 = 3 := byComputing\n";
    let p = |unfolds: &str| {
        format!(
            "namespace P\n\nimport Q (secret, width)\nimport Std (Vec)\n\n\
             abstract type Floor = {{ taken: Nat }}\n\n\
             opaque def outer: Nat\n    unfolding {unfolds}\n:= 0\n\n{needs}"
        )
    };
    let cases = [
        ("own", "secret", "src/P.sw", p("Q.other")),
        (
            "listed",
            "width",
            "src/Q.sw",
            with(q, "unfolding secret", "unfolding other"),
        ),
    ];
    for (name, unfolds, path, after) in cases {
        let before = p(unfolds);
        let files = [("src/P.sw", &before[..]), ("src/Q.sw", q)];
        let project = Edited::new(&format!("closure-{name}"), &files, 2);
        assert!(accepted(&project.dir), "{name}");
        assert_eq!(project.edit(path, &after), (0, 2), "{name}");
        assert!(!accepted(&project.dir), "{name}");
        assert_verifies(&project.dir, &project.cache);
    }
}

/// Outside the home a closed computation (`booked`) is proved by a helper
/// that unfolds the sealed definitions it reaches. The proof is checked again
/// when one of those changes, or is sealed no longer; and when one that they
/// unfold does, since the kernel reads all of those to work out what the
/// helper unfolds. A theorem that only mentions `Floor.count` isn't checked
/// again for what that unfolds.
#[test]
fn a_theorem_outside_the_home_is_checked_again_for_what_it_reaches() {
    let user = "namespace R\n\nimport P (Floor)\n\n\
         theorem booked: Floor.empty.book.count = 1 := byComputing\n\n\
         theorem mentions ∀ (floor: Floor): floor.count = floor.count := byComputing\n";
    let count = "def Floor.count (floor: Floor): Nat := floor.taken\n";
    let more = "def Floor.more (floor: Floor): Nat := floor.taken + 9\n\n";
    let before = home(SEALED, "");
    let cases: [(&str, String, (usize, usize), bool); 4] = [
        (
            "one it reaches changed",
            with(
                &before,
                count,
                &with(count, "floor.taken", "floor.taken + 1"),
            ),
            (0, 2),
            false,
        ),
        ("another changed", with(&before, "+ 7", "+ 8"), (1, 1), true),
        (
            "another added before them",
            with(
                &before,
                "def Floor.empty",
                &format!("{more}def Floor.empty"),
            ),
            (2, 0),
            true,
        ),
        (
            "none sealed",
            with(&before, "abstract type", "type"),
            (0, 2),
            true,
        ),
    ];
    for (k, (what, after, expected, holds)) in cases.iter().enumerate() {
        let files = [("src/P.sw", &before[..]), ("src/R.sw", user)];
        let project = Edited::new(&format!("outside-{k}"), &files, 2);
        assert_eq!(project.edit("src/P.sw", after), *expected, "{what}");
        assert_eq!(accepted(&project.dir), *holds, "{what}");
        assert_verifies(&project.dir, &project.cache);
    }
}

/// A sealed definition with an error isn't unfolded by the theorems after
/// it, which are checked without it, and recorded. Mended, it is, so they
/// are checked again.
#[test]
fn mending_a_sealed_definition_checks_the_theorems_after_it_again() {
    let broken = with(SEALED, "floor.taken + 7", "floor.nothing");
    let project = Edited::new("mended", &[("src/P.sw", &home(&broken, THEOREMS))], N);
    assert!(!accepted(&project.dir));
    assert_eq!(project.edit("src/P.sw", &home(SEALED, THEOREMS)), (0, N));
    assert!(accepted(&project.dir));
    assert_verifies(&project.dir, &project.cache);
}

/// `P.Rooms`, beneath the home of [`SEALED`], with a sealed definition of
/// its own.
const ROOMS: &str = "\
namespace P.Rooms

import P (Floor)

def two: Floor := Floor.empty.book.book

theorem twoCount: two.count = 2 := byComputing

theorem alone: 5 = 5 := byComputing
";

/// Its own sealed definition changed checks again the theorems of `P.Rooms`.
/// `P` is replayed whole, from its namespace's entry, so its theorem counts
/// as neither.
#[test]
fn a_sealed_definition_beneath_the_home_changed_checks_the_theorems_after_it() {
    let before = home(SEALED, "theorem plain: 3 = 3 := byComputing\n");
    let files = [("src/P.sw", &before[..]), ("src/P/Rooms.sw", ROOMS)];
    let project = Edited::new("own", &files, 3);
    let after = with(ROOMS, "empty.book.book", "empty.book");
    assert_eq!(project.edit("src/P/Rooms.sw", &after), (0, 2));
    assert!(!accepted(&project.dir));
    assert_verifies(&project.dir, &project.cache);
}

/// `P.Rooms` is beneath the home and uses it, so its theorems unfold the
/// sealed definitions of `P` as well as its own. One of `P`'s changed, or
/// moved, checks them again; a theorem of `P` changed doesn't.
#[test]
fn a_used_namespaces_sealed_definition_changed_checks_the_theorems_that_unfold_it() {
    let theorem = "theorem plain: 3 = 3 := byComputing\n";
    let count = "def Floor.count (floor: Floor): Nat := floor.taken\n";
    let files = |sealed: &str, theorems: &str| home(sealed, theorems);
    let before = files(SEALED, theorem);
    let cases: [(&str, String, (usize, usize), bool); 4] = [
        (
            "a theorem",
            files(SEALED, &with(theorem, "3 = 3", "4 = 4")),
            (2, 1),
            true,
        ),
        (
            "a definition a theorem unfolds",
            files(
                &with(SEALED, count, &with(count, "floor.taken", "0")),
                theorem,
            ),
            (0, 3),
            false,
        ),
        (
            "a definition none names",
            files(&with(SEALED, "+ 7", "+ 8"), theorem),
            (0, 3),
            true,
        ),
        (
            "their order",
            files(&format!("{count}\n{}", with(SEALED, count, "")), theorem),
            (0, 3),
            true,
        ),
    ];
    for (k, (what, after, expected, holds)) in cases.iter().enumerate() {
        let project = Edited::new(
            &format!("used-{k}"),
            &[("src/P.sw", &before), ("src/P/Rooms.sw", ROOMS)],
            3,
        );
        assert_eq!(project.edit("src/P.sw", after), *expected, "{what}");
        assert_eq!(accepted(&project.dir), *holds, "{what}");
        assert_verifies(&project.dir, &project.cache);
    }
}

/// The definitions' records replayed and the definitions elaborated, the
/// abstract type counting as one of them, after `edit`.
fn definitions(project: &Edited, path: &str, text: &str) -> (usize, usize) {
    write_file(&project.dir, path, text);
    let warm = checked(&project.dir, &project.cache);
    assert_eq!((warm.refused, warm.shadow_differ), (0, 0), "{warm:?}");
    assert_verifies(&project.dir, &project.cache);
    (warm.def_hits, warm.def_misses)
}

/// The abstract type and its [`SEALED`] definitions.
const DEFINITIONS: usize = 5;

/// An abstract type is replayed after an edit elsewhere in its namespace, as
/// any type is: its own row in the table of homes isn't on its read list
/// (SW-9124). An abstract type declared after it changes nothing for it, only
/// for what comes after both.
#[test]
fn an_abstract_type_is_replayed_after_an_edit_elsewhere() {
    let before = home(SEALED, THEOREMS);
    let gate = "abstract type Gate = { open: Bool }\n\n";
    let cases: [(&str, String, (usize, usize)); 2] = [
        (
            "a definition edited",
            with(&before, "+ 7", "+ 8"),
            (2, DEFINITIONS - 2),
        ),
        (
            "an abstract type added after it",
            with(
                &before,
                "def Floor.empty",
                &format!("{gate}def Floor.empty"),
            ),
            (1, DEFINITIONS),
        ),
    ];
    for (k, (what, after, expected)) in cases.iter().enumerate() {
        let project = Edited::new(&format!("type-{k}"), &[("src/P.sw", &before)], N);
        let found = definitions(&project, "src/P.sw", after);
        assert_eq!(found, *expected, "{what}");
        assert!(accepted(&project.dir), "{what}");
    }
}

/// An abstract type is checked again when its representation changes, when it
/// is made abstract, and when a home from before it does: another type of its
/// namespace, or one of a namespace that it uses.
#[test]
fn an_abstract_type_is_checked_again_when_it_or_a_home_before_it_changes() {
    let q = "namespace Q\n\ntype Gate = { open: Bool }\n\n\
         def Gate.shut (gate: Gate): Bool := !gate.open\n";
    let p = with(
        &home(SEALED, THEOREMS),
        "namespace P\n",
        "namespace P\n\nimport Q (Gate)\nimport Std (Bool)\n",
    );
    let gate = "abstract type Door = { open: Bool }\n\n";
    let cases = [
        (
            "its representation changed",
            "src/P.sw",
            with(&p, "{ taken: Nat }", "{ taken: Nat, left: Nat }"),
            (0, DEFINITIONS),
            false,
        ),
        (
            "no longer abstract",
            "src/P.sw",
            with(&p, "abstract type", "type"),
            (0, DEFINITIONS),
            true,
        ),
        (
            "an abstract type before it",
            "src/P.sw",
            with(&p, "abstract type", &format!("{gate}abstract type")),
            (0, DEFINITIONS + 1),
            true,
        ),
        (
            "a used type made abstract",
            "src/Q.sw",
            with(q, "type Gate", "abstract type Gate"),
            (0, DEFINITIONS + 2),
            true,
        ),
    ];
    for (k, (what, path, after, expected, holds)) in cases.iter().enumerate() {
        let files = [("src/P.sw", &p[..]), ("src/Q.sw", q)];
        let project = Edited::new(&format!("homes-{k}"), &files, N);
        let found = definitions(&project, path, after);
        assert_eq!(found, *expected, "{what}");
        assert_eq!(accepted(&project.dir), *holds, "{what}");
    }
}
