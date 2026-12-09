//! Read lists in shadow (docs/proposals/cache-end-state.md stage 3, §4.3):
//! each component of a project namespace checked with a cache writes the
//! questions its elaboration asked beside the blunt key, and a later check
//! counts whether that list would have hit. Nothing is decided by it, so
//! every run must still give what a fresh one gives (`checked` compares).
//! Each test makes one edit of a §4.3 row and asserts the verdicts: the
//! components the edit can't affect would hit, and their fresh result
//! agrees with the stored one; the ones it reaches would miss. A would-hit
//! whose result differs would be the recorder missing a read, so `differ`
//! is always 0.

use super::proof_records::{assert_verifies, checked, project, run_with};
use super::*;

/// Would hit, agreed, would miss, no list stored.
fn shadow(stats: &Stats) -> (usize, usize, usize, usize) {
    assert_eq!(stats.shadow_differ, 0, "{stats:?}");
    assert_eq!(stats.shadow_holes, 0, "{stats:?}");
    (
        stats.shadow_would_hit,
        stats.shadow_agree,
        stats.shadow_would_miss,
        stats.shadow_no_list,
    )
}

fn clean(dirs: &[&Path]) {
    for dir in dirs {
        let _ = std::fs::remove_dir_all(dir);
    }
}

/// Row D: a body edited two definitions above a computing theorem that
/// doesn't use it. The blunt key misses for everything below the edit;
/// the theorem's list, which read only `double`, would hit, and so would
/// the definitions above the edit. The edited definition, and the theorem
/// that computes with it, would miss.
#[test]
fn a_body_edit_misses_only_what_reads_it() {
    let text = "namespace P.A

def double (n: Nat): Nat := n + n

def edited (n: Nat): Nat := n + 1

def filler (n: Nat): Nat := n

theorem usesDouble: double 2 = 4 := byComputing

theorem usesEdited: edited 2 = 3 := byComputing
";
    let dir = project("shadow-body", text);
    let cache = temp_dir("shadow-body-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(shadow(&cold), (0, 0, 0, 5), "{cold:?}");
    assert_eq!(cold.shadow_written, 5);
    let edit = text.replace("n + 1\n", "1 + n\n");
    write_file(&dir, "src/P/A.sw", &edit);
    let warm = checked(&dir, &cache);
    // `double`, `filler` and `usesDouble` would hit; `edited`'s own key
    // changed with its text, so it has no list.
    assert_eq!(shadow(&warm), (3, 3, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// Row N, the SW-6327 probe: a definition appended to `P.A` hides the
/// `helper` that `twice`, above it, took from `import P.B (..)`. Whatever
/// the blunt key says, the lists of `twice` and the theorem that computes
/// with it must miss (a hit would keep the old meaning); a theorem that
/// doesn't use it would hit.
#[test]
fn a_new_definition_hiding_an_import_misses_its_readers() {
    let a = "namespace P.A

import P.B (..)

def twice (n: Nat): Nat := helper n

theorem twiceTwo: twice 2 = 4 := byComputing

theorem other: 1 + 1 = 2 := byComputing
";
    let b = "namespace P.B

def helper (n: Nat): Nat := n + n
";
    let dir = temp_project("shadow-hiding", &[("src/P/A.sw", a), ("src/P/B.sw", b)]);
    let cache = temp_dir("shadow-hiding-cache");
    checked(&dir, &cache);
    let appended = format!("{a}\ndef helper (n: Nat): Nat := n\n");
    write_file(&dir, "src/P/A.sw", &appended);
    let warm = checked(&dir, &cache);
    // Only `other` would hit; `helper` is new.
    let (hit, _, missed, new) = shadow(&warm);
    assert_eq!((hit, missed, new), (1, 2, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// Row R: a field default changed. The definition that used it (its body
/// holds the default) and the theorem that computes with that would miss;
/// a theorem that reads neither would hit.
#[test]
fn a_changed_field_default_misses_its_users() {
    let text = "namespace P.A

type Twice = { x: Nat, twice: Nat := x + x }

def two: Twice := { x = 2 }

theorem twiceTwo: two.twice = 4 := byComputing

theorem other: 1 + 1 = 2 := byComputing
";
    let dir = project("shadow-default", text);
    let cache = temp_dir("shadow-default-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/A.sw", &text.replace("x + x }", "2 * x }"));
    let warm = checked(&dir, &cache);
    // `other` would hit; `two` and `twiceTwo` would miss; `Twice`'s own
    // text changed, so it has no list.
    assert_eq!(shadow(&warm), (1, 1, 2, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// Row I: an instance for `Box` that clashes with the one there, and one
/// for an unrelated type, declared above two theorems that use instances.
/// The theorem about `Bag` would hit: no question it asked has another
/// answer. The one about `Box` would miss.
#[test]
fn a_new_instance_misses_only_searches_for_its_type() {
    let text = "namespace P.A

interface Size (a: Type) = { size: a → Nat }

type Box = { n: Nat }

type Bag = { m: Nat }

instance Box.instSize: Size Box := { size = b => b.n }

instance Bag.instSize: Size Bag := { size = b => b.m }

def box: Box := { n = 2 }

def bag: Bag := { m = 3 }

theorem boxSize: Size.size box = 2 := byComputing

theorem bagSize: Size.size bag = 3 := byComputing
";
    let dir = project("shadow-instance", text);
    let cache = temp_dir("shadow-instance-cache");
    checked(&dir, &cache);
    let added = text.replace(
        "def box:",
        "instance Box.instSizeToo: Size Box := { size = b => 0 }

type Cup = { k: Nat }

instance Cup.instSize: Size Cup := { size = c => c.k }

def box:",
    );
    write_file(&dir, "src/P/A.sw", &added);
    let warm = checked(&dir, &cache);
    // The clashing instance is refused (`E-INSTANCE-OVERLAP`), so no
    // search finds another answer: all nine components there were would
    // hit, and agree; the three new ones have no list.
    assert_eq!(shadow(&warm), (9, 9, 0, 3), "{warm:?}");
    assert_verifies(&dir, &cache);
    // `Box`'s instance changed: the searches for it (`boxSize`'s, and the
    // clashing instance's overlap check) have another answer; `bagSize`'s
    // doesn't. The edited instance, and the clashing one (which failed, so
    // wrote none), have no list.
    write_file(
        &dir,
        "src/P/A.sw",
        &added.replace("b => b.n }", "b => b.n + 0 }"),
    );
    let changed = checked(&dir, &cache);
    let (hit, agree, missed, new) = shadow(&changed);
    assert_eq!((missed, new), (2, 2), "{changed:?}");
    assert_eq!(hit, agree, "{changed:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// Row P, coarse: `auto` asks which lemmas are written above it, a scan.
/// Moving a lemma above a theorem whose proof asks `auto` makes that
/// theorem's list miss, though its proof never uses the lemma.
#[test]
fn moving_a_lemma_above_an_auto_proof_misses_it() {
    let text = "namespace P.A

import Std (byDecision)

theorem plain: 1 + 1 = 2 := byComputing

theorem viaAuto: 3 ≠ 4 := byDecision

theorem moved: 2 + 2 = 4 := byComputing
";
    let dir = project("shadow-moved", text);
    let cache = temp_dir("shadow-moved-cache");
    let cold = checked(&dir, &cache);
    assert!(cold.shadow_coarse >= 1, "{cold:?}");
    let lemma = "theorem moved: 2 + 2 = 4 := byComputing\n";
    let moved = text
        .replace(lemma, "")
        .replace("theorem viaAuto", &format!("{lemma}\ntheorem viaAuto"));
    write_file(&dir, "src/P/A.sw", &moved);
    let warm = checked(&dir, &cache);
    // `plain` is replayed from its record; `moved` would hit (its own
    // text, measured from its start, is the same) and agrees; `viaAuto`
    // would miss.
    assert_eq!(shadow(&warm), (2, 1, 1, 0), "{warm:?}");
    assert_eq!(warm.shadow_replayed, 1, "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// `P.A` with a proof that reads `src/P/in.txt` with `include`, and one
/// that reads nothing.
const INCLUDING: &str = "namespace P.A

theorem viaFile: ∃ (n: Nat) => n = 1 := Witness (include \"in.txt\").length byComputing

theorem other: 2 = 2 := byComputing
";

/// Row F: a change to an included file. The proof that included it would
/// miss; the one after it would hit, though the blunt key misses it (the
/// earlier theorem's status, now failed, is in its key).
#[test]
fn a_changed_included_file_misses_only_its_reader() {
    let dir = temp_project(
        "shadow-include",
        &[("src/P/A.sw", INCLUDING), ("src/P/in.txt", "x")],
    );
    let cache = temp_dir("shadow-include-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/in.txt", "xy");
    let warm = checked(&dir, &cache);
    assert_eq!(shadow(&warm), (1, 1, 1, 0), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// Proofs replayed from their record are counted apart: they asked
/// nothing, so there is no fresh result to compare. Verifying the cache
/// afterwards elaborates them all and compares every would-hit list with a
/// fresh result, after the earlier components were checked in the same
/// session.
#[test]
fn replayed_proofs_are_counted_and_verifying_compares_them() {
    let text = "namespace P.A

def double (n: Nat): Nat := n + n

theorem first: double 1 = 2 := byComputing

theorem second: double 2 = 4 := byComputing
";
    let dir = project("shadow-replayed", text);
    let cache = temp_dir("shadow-replayed-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/A.sw", &format!("{text}\n-- a comment\n"));
    let warm = checked(&dir, &cache);
    assert_eq!(warm.proof_hits, 2, "{warm:?}");
    assert_eq!(warm.shadow_replayed, 2, "{warm:?}");
    let verify = run_with(&dir, &cache, |s| s.elab.set_verify_cache(true));
    assert_eq!(verify.stats.shadow_replayed, 0, "{:?}", verify.stats);
    assert_eq!(verify.stats.shadow_would_hit, 3, "{:?}", verify.stats);
    assert_eq!(verify.stats.shadow_agree, 3, "{:?}", verify.stats);
    clean(&[&dir, &cache]);
}

/// Fail-closed: a list file that is damaged reads as no list (never a
/// hit), and is replaced by the next check. (The edit above the theorem
/// makes its blunt key miss, so it is elaborated, not replayed.)
#[test]
fn a_damaged_list_reads_as_none() {
    let text = "namespace P.A

def unused (n: Nat): Nat := n

theorem first: 1 + 1 = 2 := byComputing
";
    let dir = project("shadow-damaged", text);
    let cache = temp_dir("shadow-damaged-cache");
    checked(&dir, &cache);
    let mut damaged = 0;
    for entry in walk(&cache) {
        if entry.to_string_lossy().contains("-sh.P.A.") {
            let mut bytes = std::fs::read(&entry).unwrap();
            let middle = bytes.len() / 2;
            bytes[middle] ^= 0xff;
            std::fs::write(&entry, bytes).unwrap();
            damaged += 1;
        }
    }
    assert!(damaged >= 1, "no list was written");
    write_file(&dir, "src/P/A.sw", &text.replace(":= n\n", ":= n + 0\n"));
    let warm = checked(&dir, &cache);
    assert_eq!(warm.proof_hits, 0, "{warm:?}");
    assert_eq!(shadow(&warm), (0, 0, 0, 2), "{warm:?}");
    assert_eq!(warm.shadow_written, 2, "{warm:?}");
    clean(&[&dir, &cache]);
}

/// Every file under `dir`.
fn walk(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let path = entry.path();
        if path.is_dir() {
            out.extend(walk(&path));
        } else {
            out.push(path);
        }
    }
    out
}
