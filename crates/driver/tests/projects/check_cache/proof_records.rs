//! Proof records (docs/proposals/cache-end-state.md stage 2, D4020 to
//! D4022): a namespace that misses its entry checks its definitions and
//! statements again, and takes each theorem's proof from its record when
//! nothing it was made with changed. Each test takes a small project
//! through edits; every warm run must give exactly what a fresh one gives
//! (the canonical dump and the diagnostics), and the counts say which
//! proofs were elaborated. Navigation is off: records aren't made with it.

use super::*;

/// `P.A`: a definition, then four theorems: one whose statement has a
/// `match` lifted out of it, and one whose proof has one.
const PROOFS: &str = "namespace P.A

def double (n: Nat): Nat := n + n

theorem first: double 1 = 2 := byComputing

theorem doubleTwo: double 2 = 4 := byComputing

theorem inStatement: (match 3 with
  | 0 => 0
  | _ => 1) = 1 := byComputing

theorem viaMatch (n: Nat): double n = n + n := match n with
  | 0 => byComputing
  | _ => byComputing
";

pub(super) fn project(name: &str, text: &str) -> TempFolder {
    temp_project(name, &[("src/P/A.sw", text)])
}

/// Deletes the namespace entries in `cache`, so the next check of a text
/// that has one is decided by the records alone.
pub(super) fn drop_namespace_entries(cache: &Path) {
    for entry in std::fs::read_dir(cache.join("check")).unwrap().flatten() {
        if entry.file_name().to_string_lossy().contains("-ns.") {
            std::fs::remove_file(entry.path()).unwrap();
        }
    }
}

/// [`fresh_and_cached`] without navigation, which proof records need.
pub(super) fn checked(dir: &Path, cache: &Path) -> Stats {
    let source = Source::Project("p".to_string(), dir.to_path_buf());
    let fresh = run_baseline(&source, false);
    let cached = run(&source, false, Some(cache));
    assert!(
        cached.dump == fresh.dump,
        "the cache changed the result: {}",
        first_difference(&fresh.dump, &cached.dump)
    );
    cached.stats
}

/// The project at `dir` again with `--verify-cache` over the cache each
/// test leaves (SW-6349 finding 4): nothing stale, and what a fresh check
/// gives.
pub(super) fn assert_verifies(dir: &Path, cache: &Path) {
    let source = Source::Project("p".to_string(), dir.to_path_buf());
    let fresh = run_baseline(&source, false);
    let verified = run_with(dir, cache, |s| s.elab.set_verify_cache(true));
    assert!(
        !verified.dump.contains("E-CACHE-STALE"),
        "{}",
        verified.dump
    );
    // Every list that held agrees with elaborating its component afresh.
    assert_eq!(verified.stats.shadow_differ, 0, "{:?}", verified.stats);
    assert!(
        verified.dump == fresh.dump,
        "verifying changed the result: {}",
        first_difference(&fresh.dump, &verified.dump)
    );
}

/// Hits, misses and records written.
fn proofs(stats: &Stats) -> (usize, usize, usize) {
    (stats.proof_hits, stats.proof_misses, stats.proof_written)
}

/// A cold check records every proof; a theorem appended is the only proof
/// elaborated the next time.
#[test]
fn appending_a_theorem_checks_only_its_proof() {
    let dir = project("append", PROOFS);
    let cache = temp_cache("append-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(proofs(&cold), (0, 4, 4), "{cold:?}");
    assert_eq!(cold.proof_uncacheable, 0);
    write_file(
        &dir,
        "src/P/A.sw",
        &format!("{PROOFS}\ntheorem appended: double 5 = 10 := byComputing\n"),
    );
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (4, 1, 1), "{warm:?}");
    assert_eq!(warm.namespace_written, 1);
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// An edited proof is elaborated; the others, the ones after it moved down
/// the file included, are replayed.
#[test]
fn editing_a_proof_checks_only_that_proof() {
    let dir = project("edit-proof", PROOFS);
    let cache = temp_cache("edit-proof-cache");
    checked(&dir, &cache);
    let edited = PROOFS.replace(
        "doubleTwo: double 2 = 4 := byComputing",
        "doubleTwo: double 2 = 4 :=\n  let _ := 1\n  byComputing",
    );
    write_file(&dir, "src/P/A.sw", &edited);
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (3, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// An edited statement is elaborated; the proofs after it, which don't
/// read it, are replayed (stage 4: a proof's record is found by what it
/// read, not by everything checked before it).
#[test]
fn editing_a_statement_checks_only_it() {
    let dir = project("edit-statement", PROOFS);
    let cache = temp_cache("edit-statement-cache");
    checked(&dir, &cache);
    let edited = PROOFS.replace("double 2 = 4", "double 2 = 2 + 2");
    write_file(&dir, "src/P/A.sw", &edited);
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (3, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A record whose proof holds a position in another project file: the
/// derived order's comparison for `Spot` is a `match` whose span is where
/// the type is declared, in `P.A`.
const FOREIGN: &[(&str, &str)] = &[
    (
        "src/P/A.sw",
        "namespace P.A\n\ntype Spot = { x: Int, y: Int }\n",
    ),
    (
        "src/P/B.sw",
        "namespace P.B\n\nimport P.A (Spot)\nimport Std (Int)\n\n\
         theorem Spot.compareCostAtMost ∀ (a b: Spot): Ord.compare.cost a b ≤ 11 :=\n  \
         arithmetic [\n    Int.compareTimeAtMost a.x b.x,\n    Int.compareTimeAtMost a.y b.y,\n    \
         Std.Ordering.andThenTimeIs (a.x.compare b.x) (a.y.compare b.y)\n  ]\n",
    ),
];

/// A proof whose record holds a position in a file it names is recorded,
/// and an edit it doesn't read replays it (SW-6405). Before, the record was
/// refused and the proof elaborated on every edit.
#[test]
fn a_proof_holding_a_position_in_another_file_is_replayed() {
    let dir = temp_project("proof-foreign", FOREIGN);
    let cache = temp_cache("proof-foreign-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(proofs(&cold), (0, 1, 1), "{cold:?}");
    assert_eq!(cold.proof_uncacheable, 0, "{cold:?}");
    let edited = format!("{}\n", FOREIGN[1].1);
    write_file(&dir, "src/P/B.sw", &edited);
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (1, 0, 0), "{warm:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A proof whose helper's type names another helper, which is still
/// pending when the record's definitions are declared (SW-6405).
const DEPENDENT_HELPERS: &str = "namespace P.A

import Std (Exists, List, Option)

def positionsWhere (cells: List (Nat, a)) (keep: a → Bool): List Nat :=
  cells.filterMap (match some | (position, here) if keep here => position)

theorem keptCell ∀ (keep: a → Bool) (at: Nat) (tile: a) (position: Nat)
    (kept: (match some | (here, tile) if keep tile => here) (at, tile) = Some position):
    at = position ∧ keep tile = True :=
  match c: keep tile with | True => Both (Option.someInjective kept) byComputing

theorem keepsCell ∀ (keep: a → Bool) (at: Nat) (tile: a)
    (passes: keep tile = True):
    (match some | (here, tile) if keep tile => here) (at, tile) = Some at :=
  match c: keep tile with | True => byComputing

theorem memPositionsWhere ∀ (cells: List (Nat, a)) (keep: a → Bool) (position: Nat):
    (position ∈ positionsWhere cells keep) ↔ (∃ (tile: a) => (position, tile) ∈ cells ∧ keep tile = True) :=
  {
    forward = member =>
      Exists.elim
        ((List.memFilterMap (match some | (here, tile) if keep tile => here) position cells).forward member)
        (entry both =>
          match entry with
            | (at, tile) =>
              let (Both inCells kept) := both
              let (Both same passes) := keptCell keep at tile position kept
              Witness tile (Both (rewrite <- same then inCells) passes)),
    backward = found =>
      Exists.elim found (tile both =>
        let (Both inCells passes) := both
        (List.memFilterMap (match some | (here, kept) if keep kept => here) position cells).backward
          (Witness (position, tile) (Both inCells (keepsCell keep position tile passes))))
  }
";

/// A record whose helpers must be declared and admitted in dependency
/// order replays; before, its replay saw a type naming a still-pending
/// helper and refused it as malformed (SW-6405).
#[test]
fn a_proof_whose_helper_types_depend_on_each_other_is_replayed() {
    let dir = project("proof-helpers", DEPENDENT_HELPERS);
    let cache = temp_cache("proof-helpers-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(proofs(&cold), (0, 3, 3), "{cold:?}");
    assert_eq!(cold.proof_uncacheable, 0, "{cold:?}");
    write_file(&dir, "src/P/A.sw", &format!("{DEPENDENT_HELPERS}\n"));
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (3, 0, 0), "{warm:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// An edited statement, then the edit undone: the records the first check
/// wrote are still there for the proofs after it, so every proof is replayed
/// (SW-6366: a unit keeps a record per key, not only the newest).
#[test]
fn undoing_an_edit_replays_the_records_from_before_it() {
    let dir = project("undo", PROOFS);
    let cache = temp_cache("undo-cache");
    checked(&dir, &cache);
    let edited = PROOFS.replace("double 2 = 4", "double 2 = 2 + 2");
    write_file(&dir, "src/P/A.sw", &edited);
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (3, 1, 1), "{warm:?}");
    write_file(&dir, "src/P/A.sw", PROOFS);
    drop_namespace_entries(&cache);
    let undone = checked(&dir, &cache);
    assert_eq!(proofs(&undone), (4, 0, 0), "{undone:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// An edit and its undo: the namespace's entry for the text before the edit
/// is still there, so the undo is a whole-namespace hit and elaborates
/// nothing (SW-6404: a unit keeps its newest few namespace entries).
#[test]
fn undoing_an_edit_is_a_whole_namespace_hit() {
    let dir = project("undo-namespace", PROOFS);
    let cache = temp_cache("undo-namespace-cache");
    checked(&dir, &cache);
    let edited = PROOFS.replace("double 2 = 4", "double 2 = 2 + 2");
    write_file(&dir, "src/P/A.sw", &edited);
    let warm = checked(&dir, &cache);
    assert_eq!(warm.namespace_hits, 0, "{warm:?}");
    write_file(&dir, "src/P/A.sw", PROOFS);
    let undone = checked(&dir, &cache);
    assert_eq!(
        (undone.namespace_hits, undone.namespace_misses),
        (1, 0),
        "{undone:?}"
    );
    assert_eq!(proofs(&undone), (0, 0, 0), "{undone:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A definition edited, then the edit undone: the proofs that read it
/// were elaborated against the edit, with a new read list each beside the
/// one from before, so after the undo every proof is replayed again.
#[test]
fn undoing_a_definition_edit_replays_every_proof() {
    let dir = project("undo-definition", PROOFS);
    let cache = temp_cache("undo-definition-cache");
    checked(&dir, &cache);
    let edited = PROOFS.replace("(n: Nat): Nat := n + n", "(m: Nat): Nat := m + m");
    write_file(&dir, "src/P/A.sw", &edited);
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (1, 3, 3), "{warm:?}");
    write_file(&dir, "src/P/A.sw", PROOFS);
    drop_namespace_entries(&cache);
    let undone = checked(&dir, &cache);
    assert_eq!(proofs(&undone), (4, 0, 0), "{undone:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A definition edited above the proofs: the three proofs that read it
/// are elaborated again, and the one that doesn't is replayed.
#[test]
fn editing_a_definition_checks_the_proofs_that_read_it() {
    let dir = project("edit-definition", PROOFS);
    let cache = temp_cache("edit-definition-cache");
    checked(&dir, &cache);
    let edited = PROOFS.replace("(n: Nat): Nat := n + n", "(m: Nat): Nat := m + m");
    write_file(&dir, "src/P/A.sw", &edited);
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (1, 3, 3), "{warm:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `P.A` with a definition no proof reads above [`PROOFS`]' own.
fn with_unread(body: &str) -> String {
    PROOFS.replace(
        "def double",
        &format!("def unread (n: Nat): Nat := {body}\n\ndef double"),
    )
}

/// A definition no proof read, edited: every proof is replayed, though
/// the namespace's entry misses and its definitions are checked again.
#[test]
fn editing_a_definition_no_proof_read_replays_every_proof() {
    let dir = project("edit-unread", &with_unread("n"));
    let cache = temp_cache("edit-unread-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/A.sw", &with_unread("n + 1"));
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (4, 0, 0), "{warm:?}");
    assert_eq!(warm.namespace_written, 1);
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A definition whose body a statement computes with, edited so that the
/// statement's text is the same but its meaning isn't: the theorem is
/// elaborated again (its statement and its read list both changed), the
/// other replayed.
#[test]
fn a_definition_edit_that_changes_a_statement_checks_its_proof() {
    let text = |body: &str| {
        format!(
            "namespace P.A\n\ndef double (n: Nat): Nat := {body}\n\n\
             theorem first: double 1 = 2 := byComputing\n\n\
             theorem other: 3 = 3 := byComputing\n"
        )
    };
    let dir = project("edit-meaning", &text("n + n"));
    let cache = temp_cache("edit-meaning-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/A.sw", &text("2 * n"));
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (1, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// Across namespaces: `P.B`'s proofs, one reading `P.A.double` and one
/// reading nothing of `P.A`. An edit to a definition of `P.A` that neither
/// reads replays both, though `P.A`'s digest changed; an edit to `double`
/// elaborates only the proof that reads it.
#[test]
fn an_edit_in_a_namespace_below_checks_only_the_proofs_that_read_it() {
    let below = |unread: &str, double: &str| {
        format!(
            "namespace P.A\n\ndef unread (n: Nat): Nat := {unread}\n\n\
             def double (n: Nat): Nat := {double}\n"
        )
    };
    let above = "namespace P.B\n\nimport P.A (double)\n\n\
                 theorem doubled: double 2 = 4 := byComputing\n\n\
                 theorem alone: 5 = 5 := byComputing\n";
    let dir = temp_project(
        "edit-below",
        &[("src/P/A.sw", &below("n", "n + n")), ("src/P/B.sw", above)],
    );
    let cache = temp_cache("edit-below-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(proofs(&cold), (0, 2, 2), "{cold:?}");
    write_file(&dir, "src/P/A.sw", &below("n + 1", "n + n"));
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (2, 0, 0), "{warm:?}");
    write_file(&dir, "src/P/A.sw", &below("n + 1", "2 * n"));
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (1, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// With an error in another theorem, the namespace has no entry, but its
/// good proofs are recorded (D4022) and replayed while the error stays;
/// the error is reported fresh every time. Fixing it elaborates only it.
#[test]
fn a_file_with_an_error_elsewhere_records_and_replays_its_good_proofs() {
    let broken = format!("{PROOFS}\ntheorem wrong: double 2 = 5 := byComputing\n");
    let dir = project("error-elsewhere", &broken);
    let cache = temp_cache("error-elsewhere-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(proofs(&cold), (0, 5, 4), "{cold:?}");
    assert_eq!(cold.namespace_written, 0);
    let again = checked(&dir, &cache);
    assert_eq!(proofs(&again), (4, 1, 0), "{again:?}");
    write_file(&dir, "src/P/A.sw", &broken.replace("= 5", "= 4"));
    let fixed = checked(&dir, &cache);
    assert_eq!(proofs(&fixed), (4, 1, 1), "{fixed:?}");
    assert_eq!(fixed.namespace_written, 1);
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A proof that uses a declaration that failed is never recorded.
#[test]
fn a_proof_using_a_failed_declaration_is_not_recorded() {
    let text = format!(
        "{PROOFS}\ndef broken: Nat := True\n\ntheorem usesBroken: broken = broken := byComputing\n"
    );
    let dir = project("uses-failed", &text);
    let cache = temp_cache("uses-failed-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(proofs(&cold), (0, 5, 4), "{cold:?}");
    let again = checked(&dir, &cache);
    assert_eq!(proofs(&again), (4, 1, 0), "{again:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A lint in a proof that reads what elaborating the proof noted (here
/// that both sides of a `∀ (x ∈ a) => x ∈ b` are collections, for
/// `L-SUBSET`) is kept in the record: replay notes nothing, so linting the
/// replayed proof would miss it.
#[test]
fn a_replayed_proof_keeps_its_lints() {
    let text = "namespace P.A

theorem within (xs: List Nat) (ys: List Nat) (h: ∀ (x ∈ xs) => x ∈ ys): 1 = 1 :=
  let again: ∀ (x ∈ xs) => x ∈ ys := h
  byComputing
";
    let dir = project("lints", text);
    let cache = temp_cache("lints-cache");
    let source = Source::Project("p".to_string(), dir.clone());
    let fresh = run_baseline(&source, false);
    assert!(fresh.dump.contains("L-SUBSET"), "{}", fresh.dump);
    checked(&dir, &cache);
    write_file(&dir, "src/P/A.sw", &format!("{text}\n-- a comment\n"));
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (1, 0, 0), "{warm:?}");
    // A comment inside the proof moves the lint within the theorem, where
    // the record measures its positions from: the proof is checked again.
    let moved = text.replace("  let again", "  -- a comment\n  let again");
    write_file(&dir, "src/P/A.sw", &moved);
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (0, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// The `calc` that a nest of `trans` can be written as is found as its proof is
/// checked, so the namespace's entry and the proof's record keep it.
#[test]
fn a_replayed_proof_keeps_the_calc_it_can_be() {
    let text = "namespace P.A

import Std (Eq)

theorem joined ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d): a = d := Eq.trans ab (Eq.trans bc cd)
";
    let dir = project("calc", text);
    let cache = temp_cache("calc-cache");
    let source = Source::Project("p".to_string(), dir.clone());
    let calc = "replaced by =\na\n9 11 b\n22 24 c\n25 27 d\n";
    // Not the whole dump, which has the library's declarations.
    let messages = |run: &Run| run.dump.split("\naccepted ").last().map(str::to_string);
    let cold = run(&source, false, Some(&cache));
    assert!(cold.dump.contains(calc), "{:?}", messages(&cold));
    let entry = run(&source, false, Some(&cache));
    assert_eq!(entry.stats.namespace_hits, 1, "{:?}", entry.stats);
    assert!(entry.dump.contains(calc), "{:?}", messages(&entry));
    write_file(&dir, "src/P/A.sw", &format!("{text}\n-- a comment\n"));
    let record = run(&source, false, Some(&cache));
    assert_eq!(proofs(&record.stats), (1, 0, 0), "{:?}", record.stats);
    assert!(record.dump.contains(calc), "{:?}", messages(&record));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// `P.A` with a proof that reads `src/P/in.txt` (`x`) with `include`, and
/// one that reads nothing.
const INCLUDING: &str = "namespace P.A

theorem viaFile: ∃ (n: Nat) => n = 1 := Witness (include \"in.txt\").length byComputing

theorem other: 2 = 2 := byComputing
";

fn including_project(name: &str) -> TempFolder {
    temp_project(name, &[("src/P/A.sw", INCLUDING), ("src/P/in.txt", "x")])
}

/// A proof's record holds the files its proof included: after one
/// changes, the proof is elaborated again (and here fails, as a fresh check
/// does), not replayed (SW-6349 finding 1a, SW-6350).
#[test]
fn a_change_to_a_file_a_proof_included_is_a_miss() {
    let dir = including_project("include-proof");
    let cache = temp_cache("include-proof-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(proofs(&cold), (0, 2, 2), "{cold:?}");
    write_file(&dir, "src/P/in.txt", "xy");
    // `other` reads nothing of `viaFile`, now failed, and is replayed.
    let changed = checked(&dir, &cache);
    assert_eq!(proofs(&changed), (1, 1, 0), "{changed:?}");
    // Put back, the file is as the cold check's entry has it again.
    write_file(&dir, "src/P/in.txt", "x");
    let restored = checked(&dir, &cache);
    assert_eq!(restored.namespace_hits, 1, "{restored:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// The entry written after a namespace whose including proof was replayed
/// still lists the file, so a change to it afterwards is noticed
/// (SW-6349 finding 1b, SW-6350).
#[test]
fn an_entry_written_after_a_replay_keeps_the_proofs_includes() {
    let dir = including_project("include-replayed");
    let cache = temp_cache("include-replayed-cache");
    checked(&dir, &cache);
    let edited = INCLUDING.replace(
        "2 = 2 := byComputing",
        "2 = 2 :=\n  let _ := 1\n  byComputing",
    );
    write_file(&dir, "src/P/A.sw", &edited);
    let replayed = checked(&dir, &cache);
    assert_eq!(proofs(&replayed), (1, 1, 1), "{replayed:?}");
    assert_eq!(replayed.namespace_written, 1, "{replayed:?}");
    // The entry written after the replay is the one a fresh check writes.
    let verified = run_with(&dir, &cache, |s| s.elab.set_verify_cache(true));
    assert!(
        !verified.dump.contains("E-CACHE-STALE"),
        "{}",
        verified.dump
    );
    write_file(&dir, "src/P/in.txt", "xy");
    let changed = checked(&dir, &cache);
    assert_eq!(changed.namespace_hits, 0, "{changed:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// Runs the project at `dir` through the cache in `cache` with `set_up`
/// applied to the session first.
pub(super) fn run_with(dir: &Path, cache: &Path, set_up: impl FnOnce(&mut Session) + Send) -> Run {
    let source = Source::Project("p".to_string(), dir.to_path_buf());
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session.use_check_cache(cache);
        set_up(&mut session);
        finish_run(session, &source)
    })
}

/// `check --verify-cache` elaborates every proof and finds a record that
/// isn't what checking gives (a test hook writes each record with a
/// warning its theorem never gave): `E-CACHE-STALE`. An ordinary warm
/// check would have used it, and shows the warning. Over records that are
/// right, verifying finds nothing, and reports what a fresh check does.
#[test]
fn verifying_the_cache_finds_a_corrupt_record() {
    let dir = project("verify", PROOFS);
    let cache = temp_cache("verify-cache");
    let source = Source::Project("p".to_string(), dir.clone());
    let fresh = run_baseline(&source, false);
    let cold = run_with(&dir, &cache, |_| {});
    assert_eq!(proofs(&cold.stats), (0, 4, 4));
    let clean = run_with(&dir, &cache, |s| s.elab.set_verify_cache(true));
    assert_eq!(clean.stats.proof_stale, 0, "{:?}", clean.stats);
    assert_eq!(clean.stats.namespace_hits, 0);
    assert!(
        clean.dump == fresh.dump,
        "verifying changed the result: {}",
        first_difference(&fresh.dump, &clean.dump)
    );
    // Records written by a session that corrupts them.
    let corrupt_cache = temp_cache("verify-corrupt-cache");
    run_with(&dir, &corrupt_cache, |s| s.elab.corrupt_proof_records());
    write_file(&dir, "src/P/A.sw", &format!("{PROOFS}\n-- a comment\n"));
    let used = run_with(&dir, &corrupt_cache, |_| {});
    assert_eq!(proofs(&used.stats), (4, 0, 0));
    assert!(used.dump.contains("W-TEST-CORRUPT"), "{}", used.dump);
    let verified = run_with(&dir, &corrupt_cache, |s| s.elab.set_verify_cache(true));
    assert_eq!(verified.stats.proof_stale, 4, "{:?}", verified.stats);
    assert!(verified.dump.contains("E-CACHE-STALE"), "{}", verified.dump);
    assert!(!verified.dump.contains("W-TEST-CORRUPT"));
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&corrupt_cache);
}

/// Without a check cache (`--no-cache`), no record is read or written,
/// whatever a cache directory holds.
#[test]
fn without_a_cache_no_record_is_read() {
    let dir = project("no-cache", PROOFS);
    let cache = temp_cache("no-cache-cache");
    checked(&dir, &cache);
    let source = Source::Project("p".to_string(), dir.clone());
    let fresh = run(&source, false, None);
    assert_eq!(proofs(&fresh.stats), (0, 0, 0));
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

// ---- Library files a record's key covers (SW-6361) ----

/// A library of two files: `Near.sw`, which `P.Proofs` uses, and
/// `Far.sw`, which only `P.Extra` does.
fn near_and_far(near: &str) -> [(&'static str, String); 2] {
    [
        ("Near.sw", near.to_string()),
        (
            "Far.sw",
            "def Nat.farTriple (n: Nat): Nat := n + n + n\n".to_string(),
        ),
    ]
}

const NEAR: &str = "def Nat.nearDouble (n: Nat): Nat := n + n\n";

/// `P.Extra` loads `Far.sw`; `P.Proofs` reaches only `Near.sw`. `Extra`
/// sorts first, so a check of the whole project has `Far.sw` loaded while
/// `Proofs`'s proofs are checked.
fn reach_project(name: &str, proofs: &str) -> TempFolder {
    temp_project(
        name,
        &[
            (
                "src/P/Extra.sw",
                "namespace P.Extra\n\nimport Std (Nat)\n\ndef tripled: Nat := Nat.farTriple 2\n",
            ),
            ("src/P/Proofs.sw", proofs),
        ],
    )
}

const REACH_PROOFS: &str = "namespace P.Proofs

import Std (Nat)

theorem four: Nat.nearDouble 2 = 4 := byComputing

theorem six: Nat.nearDouble 3 = 6 := byComputing
";

/// `target` of the project at `dir`, its library `library`, through the
/// cache in `cache` if there is one, without navigation: the dump (with
/// the diagnostics), the statistics and the library files loaded.
fn run_reach(
    library: &[(&str, String)],
    dir: &Path,
    names: &[&str],
    cache: Option<&Path>,
) -> (String, Stats, Vec<String>) {
    let files: Vec<(&str, &str)> = library.iter().map(|(p, t)| (*p, t.as_str())).collect();
    with_stack(STACK, || {
        let mut session = Session::with_library_files(&files, false, false).expect("a session");
        if let Some(cache) = cache {
            session.use_check_cache(cache);
        }
        let result = session.load_project(
            &DiskFiles {
                root: dir.to_path_buf(),
            },
            "p",
            &target(names),
        );
        let mut dump = canonical_dump(&session.elab);
        let diagnostics = match &result {
            Ok(_) => session.warnings.clone(),
            Err(ds) => ds.clone(),
        };
        dump.push_str(&format!("accepted {}\n", result.is_ok()));
        for d in &diagnostics {
            dump.push_str(&render(&session.sources, d, false));
        }
        (
            dump,
            session.elab.check_cache_stats(),
            session.elab.loaded_library_files(),
        )
    })
}

/// A record written in a session that also loaded a library file outside
/// the namespace's reach (a whole-project check) is found in one that
/// didn't (`check P.Proofs`, or a `--jobs` worker), and replays to what a
/// check without the cache gives.
#[test]
fn a_record_is_found_in_a_session_that_loaded_fewer_library_files() {
    let library = near_and_far(NEAR);
    let dir = reach_project("reach-fewer", REACH_PROOFS);
    let cache = temp_cache("reach-fewer-cache");
    let (dump, cold, loaded) = run_reach(&library, &dir, &[], Some(&cache));
    assert!(loaded.iter().any(|f| f == "Far.sw"), "{loaded:?}\n{dump}");
    assert_eq!(proofs(&cold), (0, 2, 2), "{cold:?}");
    // An edit that misses the namespace's entry but no proof's record.
    let edited = format!("{REACH_PROOFS}\ntheorem eight: Nat.nearDouble 4 = 8 := byComputing\n");
    write_file(&dir, "src/P/Proofs.sw", &edited);
    let (fresh, _, _) = run_reach(&library, &dir, &["P.Proofs"], None);
    let (warm, stats, loaded) = run_reach(&library, &dir, &["P.Proofs"], Some(&cache));
    assert!(!loaded.iter().any(|f| f == "Far.sw"), "{loaded:?}");
    assert_eq!(proofs(&stats), (2, 1, 1), "{stats:?}");
    assert!(
        warm == fresh,
        "the cache changed the result: {}",
        first_difference(&fresh, &warm)
    );
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A change to a library file inside the reach that changes nothing the
/// proofs read (here, a comment) replays them: a record is found by what
/// its proof read, not by the files' text.
#[test]
fn a_comment_in_a_library_file_in_the_reach_replays_the_records() {
    let dir = reach_project("reach-change", REACH_PROOFS);
    let cache = temp_cache("reach-change-cache");
    let (_, cold, _) = run_reach(&near_and_far(NEAR), &dir, &["P.Proofs"], Some(&cache));
    assert_eq!(proofs(&cold), (0, 2, 2), "{cold:?}");
    let edited = format!("{REACH_PROOFS}\ntheorem eight: Nat.nearDouble 4 = 8 := byComputing\n");
    write_file(&dir, "src/P/Proofs.sw", &edited);
    let library = near_and_far(&format!("-- Doubles.\n{NEAR}"));
    let (fresh, _, _) = run_reach(&library, &dir, &["P.Proofs"], None);
    let (warm, stats, _) = run_reach(&library, &dir, &["P.Proofs"], Some(&cache));
    assert_eq!(proofs(&stats), (2, 1, 1), "{stats:?}");
    assert!(
        warm == fresh,
        "the cache changed the result: {}",
        first_difference(&fresh, &warm)
    );
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// A change to a library definition the proofs read misses their records.
#[test]
fn a_change_to_a_library_definition_the_proofs_read_misses_the_records() {
    let dir = reach_project("reach-read", REACH_PROOFS);
    let cache = temp_cache("reach-read-cache");
    let (_, cold, _) = run_reach(&near_and_far(NEAR), &dir, &["P.Proofs"], Some(&cache));
    assert_eq!(proofs(&cold), (0, 2, 2), "{cold:?}");
    let library = near_and_far(&NEAR.replace("n + n", "2 * n"));
    let (fresh, _, _) = run_reach(&library, &dir, &["P.Proofs"], None);
    let (warm, stats, _) = run_reach(&library, &dir, &["P.Proofs"], Some(&cache));
    assert_eq!(proofs(&stats), (0, 2, 2), "{stats:?}");
    assert!(
        warm == fresh,
        "the cache changed the result: {}",
        first_difference(&fresh, &warm)
    );
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// Three helpers, the second's type naming the first and the third
/// independent: the helpers are declared in id order, the second waiting
/// for the first's group, so the third isn't declared at the second's id
/// (SW-6413, finding 6 of the SW-6412 review). Before, the record was
/// refused on every run.
#[test]
fn a_proof_whose_middle_helper_waits_for_the_first_is_replayed() {
    let three = DEPENDENT_HELPERS.replace(
        "(keepsCell keep position tile passes)",
        "(keepsCell keep position tile (match passes with | p => p))",
    );
    assert_ne!(three, DEPENDENT_HELPERS);
    let dir = project("proof-three-helpers", &three);
    let cache = temp_cache("proof-three-helpers-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(proofs(&cold), (0, 3, 3), "{cold:?}");
    write_file(&dir, "src/P/A.sw", &format!("{three}\n"));
    let warm = checked(&dir, &cache);
    assert_eq!(proofs(&warm), (3, 0, 0), "{warm:?}");
    assert_eq!(warm.refused, 0, "{warm:?}");
    assert_verifies(&dir, &cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&cache);
}

/// As `def_records`' test of the same, through a proof record: a proof
/// whose `auto` argument only `arithmetic` proves is elaborated again once
/// the namespace's only use of `arithmetic` is deleted; before, the proof
/// was replayed (SW-7318).
#[test]
fn deleting_the_namespaces_only_arithmetic_misses_a_proof_auto_proved_by_it() {
    super::def_records::deleting_the_only_arithmetic_is_a_miss(
        "proof-auto-arithmetic",
        "\ntheorem viaPer ∀ (n d: Nat) (big: 2 * d > 4): n = n :=\n  \
         let q := per n d\n  byComputing\n",
    );
}
