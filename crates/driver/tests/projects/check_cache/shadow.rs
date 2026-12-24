//! Read lists (docs/proposals/cache-end-state.md stages 3 and 4, §4.3):
//! each component of a project namespace checked with a cache writes the
//! questions its elaboration asked, and a later check
//! counts whether that list would have hit. Nothing is decided by it, so
//! every run must still give what a fresh one gives (`checked` compares).
//! Each test makes one edit of a §4.3 row and asserts the verdicts: the
//! components the edit can't affect would hit, and their fresh result
//! agrees with the stored one; the ones it reaches would miss. A would-hit
//! whose result differs would be the recorder missing a read, so `differ`
//! is always 0.

use super::proof_records::{assert_verifies, checked, project, run_with};
use super::*;

/// Would hit, agreed, would miss, no list stored. A would-hit theorem's
/// proof is replayed from its record (stage 4) rather than elaborated and
/// compared; it counts as agreeing, since `checked` compares the whole run
/// with a fresh one and `assert_verifies` elaborates it and compares it
/// with its list.
fn shadow(stats: &Stats) -> (usize, usize, usize, usize) {
    assert_eq!(stats.shadow_differ, 0, "{stats:?}");
    assert_eq!(stats.shadow_holes, 0, "{stats:?}");
    (
        stats.shadow_would_hit,
        stats.shadow_agree + stats.shadow_replayed,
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
/// doesn't use it: the theorem's list, which read only `double`, would
/// hit (and its proof is replayed), and so would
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
    let cache = temp_cache("shadow-body-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(shadow(&cold), (0, 0, 0, 5), "{cold:?}");
    assert_eq!(cold.shadow_written, 5);
    let edit = text.replace("n + 1\n", "1 + n\n");
    write_file(&dir, "src/P/A.sw", &edit);
    let warm = checked(&dir, &cache);
    // `double`, `filler` and `usesDouble` would hit; `edited`'s own key
    // changed with its text, so it has no list.
    assert_eq!(shadow(&warm), (3, 3, 1, 1), "{warm:?}");
    // The lists that would hit are the same, so only the two others are
    // written.
    assert_eq!(warm.shadow_written, 2, "{warm:?}");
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
    let cache = temp_cache("shadow-hiding-cache");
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
    let cache = temp_cache("shadow-default-cache");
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
    let cache = temp_cache("shadow-instance-cache");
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
    // `Box`'s instance changed: the search for it (`boxSize`'s) has
    // another answer; `bagSize`'s doesn't. The edited instance, and the
    // clashing one (which failed, so wrote none), have no list. (`Cup`
    // missed too while its derives' failed searches scanned for named
    // alternatives, SW-6372.)
    write_file(
        &dir,
        "src/P/A.sw",
        &added.replace("b => b.n }", "b => b.n + 0 }"),
    );
    let changed = checked(&dir, &cache);
    let (hit, agree, missed, new) = shadow(&changed);
    assert_eq!((missed, new), (1, 2), "{changed:?}");
    assert_eq!(hit, agree, "{changed:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// Row P: `auto` asks which decision procedures it may try from where it
/// is, those written above among them (`Deciders`, SW-6360; a scan
/// before). Moving a lemma that is no procedure above a theorem whose
/// proof asks `auto` leaves that theorem's list hitting.
#[test]
fn moving_a_lemma_above_an_auto_proof_leaves_it_hitting() {
    let text = "namespace P.A

import Std (byDecision)

theorem plain: 1 + 1 = 2 := byComputing

theorem viaAuto: 3 ≠ 4 := byDecision

theorem moved: 2 + 2 = 4 := byComputing
";
    let dir = project("shadow-moved", text);
    let cache = temp_cache("shadow-moved-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(cold.shadow_coarse, 0, "{cold:?}");
    let lemma = "theorem moved: 2 + 2 = 4 := byComputing\n";
    let moved = text
        .replace(lemma, "")
        .replace("theorem viaAuto", &format!("{lemma}\ntheorem viaAuto"));
    write_file(&dir, "src/P/A.sw", &moved);
    let warm = checked(&dir, &cache);
    // Every list holds: `moved`'s own text, measured from its start, is
    // the same, and `viaAuto` asked only for the procedures above it. So
    // all three are replayed from their records.
    assert_eq!(shadow(&warm), (3, 3, 0, 0), "{warm:?}");
    assert_eq!(warm.shadow_replayed, 3, "{warm:?}");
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
/// miss; the one after it would hit, and is replayed.
#[test]
fn a_changed_included_file_misses_only_its_reader() {
    let dir = temp_project(
        "shadow-include",
        &[("src/P/A.sw", INCLUDING), ("src/P/in.txt", "x")],
    );
    let cache = temp_cache("shadow-include-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/in.txt", "xy");
    let warm = checked(&dir, &cache);
    assert_eq!(shadow(&warm), (1, 1, 1, 0), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// Components replayed from their record (here the two proofs and the
/// definition) are counted apart: they asked nothing, so there is no fresh
/// result to compare. Verifying the cache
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
    let cache = temp_cache("shadow-replayed-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/A.sw", &format!("{text}\n-- a comment\n"));
    let warm = checked(&dir, &cache);
    assert_eq!((warm.proof_hits, warm.def_hits), (2, 1), "{warm:?}");
    assert_eq!(warm.shadow_replayed, 3, "{warm:?}");
    let verify = run_with(&dir, &cache, |s| s.elab.set_verify_cache(true));
    assert_eq!(verify.stats.shadow_replayed, 0, "{:?}", verify.stats);
    assert_eq!(verify.stats.shadow_would_hit, 3, "{:?}", verify.stats);
    assert_eq!(verify.stats.shadow_agree, 3, "{:?}", verify.stats);
    clean(&[&dir, &cache]);
}

/// `--verify-cache` compares only the records a plain check would replay;
/// the others are counted (`verify_not_held`), so that a suppression shows.
#[test]
fn verifying_counts_the_records_it_does_not_compare() {
    let dir = temp_project(
        "shadow-not-held",
        &[("src/P/A.sw", INCLUDING), ("src/P/in.txt", "x")],
    );
    let cache = temp_cache("shadow-not-held-cache");
    checked(&dir, &cache);
    let same = run_with(&dir, &cache, |s| s.elab.set_verify_cache(true));
    assert_eq!(same.stats.verify_not_held, 0, "{:?}", same.stats);
    write_file(&dir, "src/P/in.txt", "xy");
    let edited = run_with(&dir, &cache, |s| s.elab.set_verify_cache(true));
    assert!(edited.stats.verify_not_held > 0, "{:?}", edited.stats);
    clean(&[&dir, &cache]);
}

/// Fail-closed: a list file that is damaged reads as no list (never a
/// hit), and is replaced by the next check. (With no list, the theorem's
/// record isn't found, so it is elaborated, not replayed.)
#[test]
fn a_damaged_list_reads_as_none() {
    let text = "namespace P.A

def unused (n: Nat): Nat := n

theorem first: 1 + 1 = 2 := byComputing
";
    let dir = project("shadow-damaged", text);
    let cache = temp_cache("shadow-damaged-cache");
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

/// `P.B`'s `zzscale`, and the same definition with its parameters' names
/// swapped: the same term up to names, so the same hashes.
const SCALE: &str = "namespace P.B

def zzscale (zzfactor: Nat) (zzbase: Nat): Nat := zzfactor * zzbase + zzbase
";
const SCALE_SWAPPED: &str = "namespace P.B

def zzscale (zzbase: Nat) (zzfactor: Nat): Nat := zzbase * zzfactor + zzfactor
";

/// Row D, the SW-6353 probe `p3`: named arguments read a declaration's
/// parameter names, which no hash covers. Swapping them changes what
/// `zzuses` means (9 becomes 8), so its list, and the theorem's, must miss.
#[test]
fn renamed_parameters_miss_their_named_arguments() {
    let a = "namespace P.A

import P.B (..)

def zzuses: Nat := zzscale (zzfactor := 2) (zzbase := 3)

theorem zzusesNine: zzuses = 9 := byComputing

theorem zzother: 1 + 1 = 2 := byComputing
";
    let dir = temp_project("shadow-names", &[("src/P/A.sw", a), ("src/P/B.sw", SCALE)]);
    let cache = temp_cache("shadow-names-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/B.sw", SCALE_SWAPPED);
    let warm = checked(&dir, &cache);
    // `zzother` would hit; `zzscale`'s own key changed with its text.
    let (hit, agreed, missed, new) = shadow(&warm);
    assert_eq!((hit, agreed, missed, new), (1, 1, 2, 1), "{warm:?}");
    clean(&[&dir, &cache]);
}

/// The fingerprint, the SW-6353 probe `p4`: what a component makes besides
/// its items' own definitions, here a parameter's default
/// (`zzwithdefault.n%default`), is part of its result. The default reads
/// `zzscale`'s parameter names, so after they are swapped `zzwithdefault`
/// must not count as a hit that agrees, and nor may `zzcall`.
#[test]
fn a_changed_generated_default_is_not_an_agreeing_hit() {
    let a = "namespace P.A

import P.B (..)

def zzwithdefault (k: Nat) (n: Nat := zzscale (zzfactor := 2) (zzbase := 3)): Nat := k + n

def zzcall: Nat := zzwithdefault 100

theorem zzother: 1 + 1 = 2 := byComputing
";
    let dir = temp_project(
        "shadow-generated",
        &[("src/P/A.sw", a), ("src/P/B.sw", SCALE)],
    );
    let cache = temp_cache("shadow-generated-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/B.sw", SCALE_SWAPPED);
    let warm = checked(&dir, &cache);
    let (hit, agreed, missed, new) = shadow(&warm);
    assert_eq!((hit, agreed, missed, new), (1, 1, 2, 1), "{warm:?}");
    clean(&[&dir, &cache]);
}

/// A scan, the SW-6353 probe `p1`: a record literal finds its type by its
/// field names among every data type, so a record type added above it with
/// the same fields (which makes the literal ambiguous) must make it miss.
#[test]
fn a_new_record_type_misses_the_literals_it_could_match() {
    let text = "namespace P.A

type Zzpoint = { zzx: Nat, zzy: Nat }

def zzfiller (n: Nat): Nat := n + 41

def zzget: Nat := { zzx = 1, zzy = 2 }.zzx
";
    let dir = project("shadow-scan", text);
    let cache = temp_cache("shadow-scan-cache");
    checked(&dir, &cache);
    let rival = text.replace(
        "def zzget",
        "type Zzrival = { zzx: Nat, zzy: Nat }\n\ndef zzget",
    );
    write_file(&dir, "src/P/A.sw", &rival);
    let warm = checked(&dir, &cache);
    // `Zzpoint` and `zzfiller` would hit; `Zzrival` is new.
    let (hit, agreed, missed, new) = shadow(&warm);
    assert_eq!((hit, agreed, missed, new), (2, 2, 1, 1), "{warm:?}");
    clean(&[&dir, &cache]);
}

/// Row M: a core definition's equations are made on demand, here for the
/// namespace's needs before any component is checked (`module.rs`), so no
/// component makes them: with the first theorem that names one gone, the
/// second still finds them made, and its list would hit and agree. (A
/// component that makes them itself asks `Made`, and its list then holds
/// "not made", which an earlier maker would change.)
#[test]
fn equations_made_for_the_namespace_are_no_components_own() {
    let text = "namespace P.A

import Std (List)

theorem zzfirst (f: Nat → Nat): List.map Nil f = Nil := List.map.eq1 f

theorem zzsecond (f: Nat → Nat): List.map Nil f = Nil := List.map.eq1 f

theorem zzother: 1 + 1 = 2 := byComputing
";
    let dir = project("shadow-made", text);
    let cache = temp_cache("shadow-made-cache");
    checked(&dir, &cache);
    let first = "theorem zzfirst (f: Nat → Nat): List.map Nil f = Nil := List.map.eq1 f\n\n";
    write_file(&dir, "src/P/A.sw", &text.replace(first, ""));
    let warm = checked(&dir, &cache);
    let (hit, agreed, missed, new) = shadow(&warm);
    assert_eq!((hit, agreed, missed, new), (2, 2, 0, 0), "{warm:?}");
    clean(&[&dir, &cache]);
}

/// A library definition's time function is made on demand by whichever
/// component names it first, and read by the ones after (SW-6365). Its
/// questions get the same answer either way, and it is no component's own
/// result: with the first namer gone, the second makes it and its list
/// still hits and agrees, and with the first namer back, so does the list
/// the second wrote as its maker.
#[test]
fn a_library_time_function_is_the_same_read_made_or_not() {
    let text = "namespace P.A

import Std (List)

theorem zzfirst: List.reverse.time [1] = List.reverse.time [1] := byComputing

theorem zzsecond: List.reverse.time [2] = List.reverse.time [2] := byComputing

theorem zzother: 1 + 1 = 2 := byComputing
";
    let dir = project("shadow-product", text);
    let cache = temp_cache("shadow-product-cache");
    checked(&dir, &cache);
    let first = "theorem zzfirst: List.reverse.time [1] = List.reverse.time [1] := byComputing\n\n";
    write_file(&dir, "src/P/A.sw", &text.replace(first, ""));
    let without = checked(&dir, &cache);
    assert_eq!(shadow(&without), (2, 2, 0, 0), "{without:?}");
    let verify = run_with(&dir, &cache, |s| s.elab.set_verify_cache(true));
    assert_eq!(shadow(&verify.stats), (2, 2, 0, 0), "{:?}", verify.stats);
    write_file(&dir, "src/P/A.sw", text);
    let back = run_with(&dir, &cache, |s| s.elab.set_verify_cache(true));
    assert_eq!(shadow(&back.stats), (3, 3, 0, 0), "{:?}", back.stats);
    clean(&[&dir, &cache]);
}

/// A project definition's time function is the project's, not a library
/// product (SW-6396): made by the theorem in another namespace that names
/// it, it is read with its content, so editing the definition's body makes
/// that theorem's list miss. Library products are told by their owner's
/// path, which can't be a project's: every library name starts `Std.`
/// (`std_library`'s `every_library_name_is_under_std`) and no project
/// declaration's does (`E-STD-NAMESPACE`; extending a library type, as
/// `List.zzproj`, is refused the same way).
#[test]
fn a_project_time_function_is_read_with_its_content() {
    let a = "namespace P.A

import Std (List)

def zzproj (xs: List Nat): Nat := xs.length
";
    let b = "namespace P.B

import Std (List)
import P.A (..)

theorem zztime: zzproj.time [1] = zzproj.time [1] := byComputing

theorem zzother: 1 + 1 = 2 := byComputing
";
    let dir = project("shadow-project-time", a);
    write_file(&dir, "src/P/B.sw", b);
    let cache = temp_cache("shadow-project-time-cache");
    checked(&dir, &cache);
    write_file(
        &dir,
        "src/P/A.sw",
        &a.replace("xs.length\n", "xs.length + xs.length\n"),
    );
    let warm = checked(&dir, &cache);
    // `zzother` would hit; `zztime` reads the edited extension's time
    // function, so it would miss; the extension's own key changed.
    assert_eq!(shadow(&warm), (1, 1, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// The same source in another session: `P.B` elaborated the first time
/// and replayed from its entry the second, with `P.A`'s entry and proof
/// records gone so that `P.A` is checked again. Every list must hit and
/// agree, and `--verify-cache` then too: an answer says what a reader
/// sees, not how the session came by it. (The two-jobs case, where the
/// answers did differ, is `parallel::read_lists_hit_in_another_session_with_the_same_source`.)
#[test]
fn another_session_with_the_same_source_hits_every_list() {
    let a = "namespace P.A

import P.B (..)

def zzget (p: Zzpoint): Nat := p.zzx

theorem zzuses: 1 + 1 = 2 := zzbTwo

theorem zzgot: zzget { zzx = 1, zzy = 2 } = 1 := byComputing
";
    let b = "namespace P.B

def zzpick: Bool -> Nat
  | True => 1
  | False => 0

theorem zzbTwo: 1 + 1 = 2 := byComputing

type Zzpoint = { zzx: Nat, zzy: Nat }
";
    let dir = temp_project("shadow-session", &[("src/P/A.sw", a), ("src/P/B.sw", b)]);
    let cache = temp_cache("shadow-session-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(cold.shadow_written, 6, "{cold:?}");
    let mut gone = 0;
    for entry in walk(&cache) {
        let name = entry.to_string_lossy().to_string();
        if name.contains("-ns.P.A-") || name.contains("-pr.P.A.") {
            std::fs::remove_file(&entry).unwrap();
            gone += 1;
        }
    }
    assert!(gone >= 1, "no entry for P.A");
    let warm = checked(&dir, &cache);
    assert_eq!(warm.namespace_hits, 1, "P.B from its entry: {warm:?}");
    assert_eq!(shadow(&warm), (3, 3, 0, 0), "{warm:?}");
    let verify = run_with(&dir, &cache, |s| s.elab.set_verify_cache(true));
    assert_eq!(shadow(&verify.stats), (6, 6, 0, 0), "{:?}", verify.stats);
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// The abilities table is one question, `Abilities`, answered with the
/// table as it was before the component (SW-6358; a scan before). A body
/// edited above a definition that performs an ability leaves its list
/// hitting; a new ability above it makes it miss.
#[test]
fn abilities_are_asked_as_a_table_not_scanned() {
    let text = "namespace P.A

ability Zzlog where
  zzsay: Text → {Zzlog} ()

def zzfiller (n: Nat): Nat := n + 41

def zzgreet: {Zzlog} () := zzsay \"hi\"
";
    let dir = project("shadow-abilities", text);
    let cache = temp_cache("shadow-abilities-cache");
    checked(&dir, &cache);
    let edited = text.replace("n + 41", "41 + n");
    write_file(&dir, "src/P/A.sw", &edited);
    let warm = checked(&dir, &cache);
    // `Zzlog` and `zzgreet` would hit; `zzfiller`'s text changed.
    assert_eq!(shadow(&warm), (2, 2, 0, 1), "{warm:?}");
    let other = edited.replace(
        "def zzgreet",
        "ability Zzother where\n  zzping: () → {Zzother} ()\n\ndef zzgreet",
    );
    write_file(&dir, "src/P/A.sw", &other);
    let warm = checked(&dir, &cache);
    // `Zzlog` and `zzfiller` would hit; `zzgreet` read the abilities,
    // which changed; `Zzother` is new.
    assert_eq!(shadow(&warm), (2, 2, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// Generating a definition's equations asks which of them were recorded
/// as skipped, `Skips` of the definition (SW-6358; a scan of every
/// definition's before): a body edited above it leaves its list hitting.
#[test]
fn skipped_equations_are_asked_of_their_definition() {
    let text = "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

def zzpick (n: Nat): Nat := match n with
  | 0 => 1
  | _ => 2

theorem zzpicked: zzpick 0 = 1 := byComputing
";
    let dir = project("shadow-skips", text);
    let cache = temp_cache("shadow-skips-cache");
    checked(&dir, &cache);
    write_file(&dir, "src/P/A.sw", &text.replace("n + 41", "41 + n"));
    let warm = checked(&dir, &cache);
    // `zzpick` and `zzpicked` would hit; `zzfiller`'s text changed.
    let (hit, _, missed, new) = shadow(&warm);
    assert_eq!((hit, missed, new), (2, 0, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// Checks `text` as `P.A`, then again with `zzfiller`'s body (above
/// everything else) edited: what the warm check's lists said.
fn filler_edited(name: &str, text: &str) -> Stats {
    let dir = project(name, text);
    let cache = temp_cache(&format!("{name}-cache"));
    checked(&dir, &cache);
    write_file(&dir, "src/P/A.sw", &text.replace("n + 41", "41 + n"));
    let warm = checked(&dir, &cache);
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
    warm
}

/// `auto`'s decision procedures are one question, `Deciders` of the item
/// (SW-6360; a scan before, and a read of every definition above): a body
/// edited above an `auto` proof leaves its list hitting.
#[test]
fn auto_searches_are_asked_as_their_procedures() {
    let warm = filler_edited(
        "shadow-deciders",
        "namespace P.A

import Std (byDecision)

def zzfiller (n: Nat): Nat := n + 41

theorem zzviaAuto: 3 ≠ 4 := byDecision
",
    );
    // `zzviaAuto` would hit; `zzfiller`'s text changed.
    assert_eq!(shadow(&warm), (1, 1, 0, 1), "{warm:?}");
}

/// A lookup of the readings filed under a test's head is one question,
/// `Reading` of the key (SW-6360; a scan before): a body edited above a
/// data type, whose derived equality asks it, leaves its list hitting.
#[test]
fn readings_are_asked_by_their_key() {
    let warm = filler_edited(
        "shadow-readings",
        "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

type Zzstripe = | Zzthin | Zzwide
",
    );
    assert_eq!(shadow(&warm), (1, 1, 0, 1), "{warm:?}");
}

/// A dot call that falls back to an alias's functions asks for the keys
/// of that name whose owner the module sees, `AliasMembers` (SW-6360; a
/// scan of every name before): a body edited above it leaves its list
/// hitting.
#[test]
fn alias_fallbacks_are_asked_by_the_name() {
    let warm = filler_edited(
        "shadow-alias-members",
        "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

type Zzbarcode = List Bool

def Zzbarcode.zzwidth (barcode: Zzbarcode): Nat := barcode.length

def zzjoined (barcodes: List Zzbarcode): Nat := barcodes.concat.zzwidth
",
    );
    // `Zzbarcode`, `Zzbarcode.zzwidth` and `zzjoined` would hit.
    assert_eq!(shadow(&warm), (3, 3, 0, 1), "{warm:?}");
}

/// A test's duplicate check asks whether the namespace has a test of its
/// name, `Test` (SW-6360; a scan of the tests before): a body edited above
/// a test leaves its list hitting.
#[test]
fn test_names_are_asked_one_by_one() {
    let warm = filler_edited(
        "shadow-test-names",
        "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

test \"zzone\" := 1 + 1 == 2
",
    );
    assert_eq!(shadow(&warm), (1, 1, 0, 1), "{warm:?}");
}

/// Deriving tries each field's instances and keeps only whether one was
/// found: a failed search there offers no named alternatives, whose search
/// is a scan of every definition (SW-6372). A body edited above a record
/// whose `Finite` isn't derived leaves its list hitting.
#[test]
fn a_derive_that_fails_reads_no_hints() {
    let warm = filler_edited(
        "shadow-derive-hints",
        "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

type Zzpair = { zzleft: Nat, zzright: Nat }
",
    );
    assert_eq!(shadow(&warm), (1, 1, 0, 1), "{warm:?}");
}

/// A generalised `match` whose first try's motive mentions a lifted
/// `match` (`Decidable`'s, here) builds an error it then drops, whose note
/// lists that `match`'s branch equations: the ones the module sees, asked
/// as one question (SW-6380; a scan of every theorem before). A body
/// edited above leaves the theorem's list hitting.
#[test]
fn a_dropped_motive_error_asks_for_branch_equations() {
    let warm = filler_edited(
        "shadow-branch-equations",
        "namespace P.A

import Std (Bool, DecEq, Decidable, Eq, Fail, List, Nat, Option, Result)

def zzfiller (n: Nat): Nat := n + 41

def zzcheck (rows: List Nat): {Fail} List Nat :=
  if empty: rows.length = 0 then Fail.fail \"no rows\"
  else rows

theorem zzkeeps ∀ (rows: List Nat) (out: List Nat)
    (h: Fail.toResult (() => zzcheck rows) = Ok out):
    rows = out :=
  match Nat.decEq rows.length 0 with
    | { holds = False, sound = _, complete = _ } => Result.okInjective h
",
    );
    // `zzcheck` and `zzkeeps` would hit.
    assert_eq!(shadow(&warm), (2, 2, 0, 1), "{warm:?}");
}

/// The field-name rule asks for the record types with the literal's
/// field names that the module sees, `FieldNames` (SW-6372; a scan of
/// every data type before): a body edited above leaves its list hitting,
/// and another record with the same fields makes it miss.
#[test]
fn record_literals_ask_for_their_field_names() {
    let text = "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

type Zzpoint = { zzx: Nat, zzy: Nat }

def zzsum: Nat :=
  let p := { zzx = 1, zzy = 2 }
  p.zzx + p.zzy
";
    let dir = project("shadow-field-names", text);
    let cache = temp_cache("shadow-field-names-cache");
    checked(&dir, &cache);
    let edited = text.replace("n + 41", "41 + n");
    write_file(&dir, "src/P/A.sw", &edited);
    let warm = checked(&dir, &cache);
    // `Zzpoint` and `zzsum` would hit; `zzfiller`'s text changed.
    assert_eq!(shadow(&warm), (2, 2, 0, 1), "{warm:?}");
    let other = edited.replace(
        "def zzsum",
        "type Zzother = { zzy: Nat, zzx: Nat }\n\ndef zzsum",
    );
    write_file(&dir, "src/P/A.sw", &other);
    let warm = checked(&dir, &cache);
    // `zzsum` would miss: its literal could now be either; `Zzother` is
    // new.
    assert_eq!(shadow(&warm), (2, 2, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// A method's time function finds its interface through the method, a
/// read of it (SW-6372; a scan of the interfaces before): a body edited
/// above leaves the list of a theorem about it hitting.
#[test]
fn a_method_time_asks_its_own_interface() {
    let warm = filler_edited(
        "shadow-method-time",
        "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

interface Zzframe (f: Type) = {
  zzup: Nat
}

theorem zzupTimeIs ∀ (frame: Zzframe f): Zzframe.zzup.time [zzframe := frame] = 1 := match frame with
  | { zzup } => byComputing
",
    );
    // `Zzframe` and `zzupTimeIs` would hit.
    assert_eq!(shadow(&warm), (2, 2, 0, 1), "{warm:?}");
}

/// Deciding a relation through a dictionary finds the decider in the
/// interface that declared the relation, a read of it (SW-6372; a scan of
/// the interfaces before): a body edited above leaves the list hitting.
#[test]
fn a_relation_decider_asks_its_own_interface() {
    let warm = filler_edited(
        "shadow-relation-decider",
        "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

def zzfresh [auto eq: DecEq a] (seen xs: List a): List a := xs.filter (item => not (item ∈ seen))
",
    );
    assert_eq!(shadow(&warm), (1, 1, 0, 1), "{warm:?}");
}

/// A `decreasing` definition's equations find its `%step` and
/// `%unfoldStep` by path, a read of each (SW-6379; a search of every
/// definition's name, a scan, before): a body edited above it leaves its
/// list hitting.
#[test]
fn a_decreasing_definitions_step_is_asked_by_its_path() {
    let warm = filler_edited(
        "shadow-decreasing-step",
        "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

def zzhalve (n: Nat): Nat
    decreasing n
:=
  match n with
    | 0 => 0
    | 1 => 0
    | Succ (Succ k) => Succ (zzhalve k)
",
    );
    // `zzhalve` would hit.
    assert_eq!(shadow(&warm), (1, 1, 0, 1), "{warm:?}");
}

/// Printing a type asks whether each `auto` argument is the default
/// dictionary, remembered; a use of what the same component worked out is
/// on its list already (SW-6372; a scan before). A body edited above a
/// record whose field type is printed leaves its list hitting.
#[test]
fn default_dictionaries_remembered_in_the_component_are_no_scan() {
    let warm = filler_edited(
        "shadow-default-dictionaries",
        "namespace P.A

import Std (Map)

def zzfiller (n: Nat): Nat := n + 41

type Zzsums = { zzsums: Map Nat (Map Nat Nat) }
",
    );
    assert_eq!(shadow(&warm), (1, 1, 0, 1), "{warm:?}");
}

/// `rewrite` under a binder looks up the congruence lemmas, remembered; a
/// use of what the same component looked up is on its list already
/// (SW-6372; a scan before). A body edited above leaves the lists hitting.
#[test]
fn congruence_lemmas_remembered_in_the_component_are_no_scan() {
    let warm = filler_edited(
        "shadow-congruence",
        "namespace P.A

import Std (Nat, List)

def zzfiller (n: Nat): Nat := n + 41

def zzdouble (x: Nat): Nat := x + x

theorem zzdoubled ∀ (x: Nat): zzdouble x = x + x := byComputing

theorem zzmapped ∀ (xs: List Nat): xs.map (x => zzdouble x) = xs.map (x => x + x) := rewrite zzdoubled

theorem zzmapped2 ∀ (xs: List Nat): xs.map (x => zzdouble (x + 1)) = xs.map (x => (x + 1) + (x + 1)) := rewrite zzdoubled
",
    );
    assert_eq!(shadow(&warm), (4, 4, 0, 1), "{warm:?}");
}

/// A comparison's notes look for opaque definitions only when the session
/// has one; finding none is the question `Opaque` (SW-6360). A body edited
/// above leaves the list hitting; an opaque definition the module sees,
/// added above, makes it miss, as the walk would now read what it finds.
#[test]
fn no_opaque_definition_is_asked_as_one_question() {
    let text = "namespace P.A

def zzfiller (n: Nat): Nat := n + 41

def zzsmall (n: Nat): Bool := n < 3 && n != 1
";
    let dir = project("shadow-opaque", text);
    let cache = temp_cache("shadow-opaque-cache");
    checked(&dir, &cache);
    let edited = text.replace("n + 41", "41 + n");
    write_file(&dir, "src/P/A.sw", &edited);
    let warm = checked(&dir, &cache);
    assert_eq!(shadow(&warm), (1, 1, 0, 1), "{warm:?}");
    let hidden = edited.replace(
        "def zzsmall",
        "opaque def zzhidden (n: Nat): Nat := n\n\ndef zzsmall",
    );
    write_file(&dir, "src/P/A.sw", &hidden);
    let warm = checked(&dir, &cache);
    // `zzfiller` would hit, `zzsmall` miss; `zzhidden` is new.
    assert_eq!(shadow(&warm), (1, 1, 1, 1), "{warm:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// A list written in a session that loaded an unrelated namespace first
/// hits in one that didn't load it: no answer says what else a session
/// holds (SW-6360). `P.A` has a record with the same field names as
/// `P.B`'s, which the field-name rule's question must not see, as `P.B`
/// doesn't import it.
#[test]
fn a_list_written_beside_an_unrelated_namespace_hits_without_it() {
    let a = "namespace P.A

type Zzpoint = { zzx: Nat, zzy: Nat }

def zzorigin: Zzpoint := { zzx = 0, zzy = 0 }
";
    let b = "namespace P.B

type Zzspot = { zzx: Nat, zzy: Nat }

def zzsum: Nat :=
  let p := { zzx = 1, zzy = 2 }
  p.zzx + p.zzy

type Zzpair = { zzleft: Nat, zzright: Nat }
";
    let dir = temp_project("shadow-unrelated", &[("src/P/A.sw", a), ("src/P/B.sw", b)]);
    let cache = temp_cache("shadow-unrelated-cache");
    let (both, _) = checked_target(&dir, &cache, &Target::Everything);
    assert_eq!(both.shadow_written, 5, "{both:?}");
    for entry in walk(&cache) {
        let name = entry.to_string_lossy().to_string();
        if name.contains("-ns.P.B-") || name.contains("-pr.P.B.") {
            std::fs::remove_file(&entry).unwrap();
        }
    }
    let (alone, checked) = checked_target(&dir, &cache, &target(&["P.B"]));
    assert!(!checked.iter().any(|n| n == "P.A"), "{checked:?}");
    assert_eq!(shadow(&alone), (3, 3, 0, 0), "{alone:?}");
    clean(&[&dir, &cache]);
}

/// What a component wrote is read from the journal's logs, so the journal
/// is open for a namespace checked without a key too: beside a file that
/// doesn't parse, whose namespace and importers have none (SW-7904). Their
/// lists then agree in every session, whatever else it has open; and a proof
/// record made there keeps the names the proof defined, so the namespace
/// that replays it once the other file is fixed is what a fresh check gives.
#[test]
fn a_file_that_does_not_parse_leaves_its_neighbours_records_whole() {
    let a = "namespace P.A

import P.B (one)

theorem outer (n: Nat): n + 0 = n :=
  theorem go (k: Nat): k + 0 = k := match k with
    | 0 => byComputing
    | Succ j => arithmetic
  go n

def two: Nat := one + 1
";
    let b = "namespace P.B

def one: Nat := match 1 with
  | 0 => 0
  | Succ k => Succ k
";
    let c = "namespace P.C

def three: Nat := 3
";
    let broken = format!("{b}\ndef bad: Nat := )\n");
    let dir = temp_project(
        "shadow-unparsed",
        &[
            ("src/P/A.sw", a),
            ("src/P/B.sw", &broken),
            ("src/P/C.sw", c),
        ],
    );
    let cache = temp_cache("shadow-unparsed-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(shadow(&cold).0, 0, "{cold:?}");
    // `P.C` is reported from its entry now, with a mark open around it.
    let warm = checked(&dir, &cache);
    assert_eq!(shadow(&warm).0, 3, "{warm:?}");
    write_file(&dir, "src/P/B.sw", b);
    let fixed = checked(&dir, &cache);
    assert_eq!(shadow(&fixed), (3, 3, 0, 0), "{fixed:?}");
    assert_eq!(fixed.namespace_written, 2, "{fixed:?}");
    assert_verifies(&dir, &cache);
    clean(&[&dir, &cache]);
}

/// A namespace loads its library reach, not what its dot calls reach
/// given what the session has loaded (SW-6397). `P.B`'s `u.zzf` could
/// mean `Zzt.zzf` (in `Zzy.sw`, with an ability) once `Zzt`'s file is
/// loaded, which the unrelated `P.A` does; checked after it, `P.B` loaded
/// `Zzy.sw` too, so `zzg`'s list, which asks of the abilities table, was
/// written with an ability that a check of `P.B` alone doesn't have, and
/// missed there.
#[test]
fn a_dot_call_loads_the_same_library_files_whatever_was_checked_before() {
    let library = [
        ("Zzx.sw", "--| X.\ntype Zzt = | MkZzt (n: Nat)\n"),
        (
            "Zzy.sw",
            "--| Y.\ndef Zzt.zzf (t: Zzt): Nat := 7\n\n--| An ability.\nability Zzya where\n  zzgo: () → {Zzya} Nat\n",
        ),
        (
            "Zzu.sw",
            "--| U.\ntype Zzu = | MkZzu (n: Nat)\n\n--| F.\ndef Zzu.zzf (u: Zzu): Nat := 3\n\n--| An ability.\nability Zzua where\n  zzstop: () → {Zzua} Nat\n",
        ),
    ];
    let a = "namespace P.A\n\nimport Std (Zzt)\n\ndef zza: Zzt := MkZzt 1\n";
    let b = "namespace P.B

import Std (Zzu, Zzua)

def zzb (us: List Zzu): Nat := match us with
  | [u, ..rest] => u.zzf
  | [] => 0

def zzg (n: Nat): {Zzua} Nat := if n == 3 then Zzua.zzstop() else 1
";
    let dir = temp_project("shadow-dot-reach", &[("src/P/A.sw", a), ("src/P/B.sw", b)]);
    let cache = temp_cache("shadow-dot-reach-cache");
    let run = |target: &Target| {
        with_stack(STACK, || {
            let mut session =
                Session::with_library_files(&library, false, false).expect("a session");
            session.use_check_cache(&cache);
            let files = DiskFiles {
                root: dir.to_path_buf(),
            };
            let loaded = session.load_project(&files, "p", target);
            let checked = loaded.map(|l| l.checked).unwrap_or_default();
            (session.elab.check_cache_stats(), checked)
        })
    };
    let (both, checked) = run(&Target::Everything);
    assert_eq!(checked, ["P.A", "P.B"], "{both:?}");
    assert_eq!(both.shadow_written, 3, "{both:?}");
    for entry in walk(&cache) {
        let name = entry.to_string_lossy().to_string();
        if name.contains("-ns.P.B-") || name.contains("-pr.P.B.") {
            std::fs::remove_file(&entry).unwrap();
        }
    }
    let (alone, checked) = run(&target(&["P.B"]));
    assert_eq!(checked, ["P.B"], "{alone:?}");
    assert_eq!(shadow(&alone), (2, 2, 0, 0), "{alone:?}");
    clean(&[&dir, &cache]);
}

/// The abilities table is asked about only as far as the module sees it
/// (SW-6399). `Zzx.sw`'s ability is loaded by the unrelated `P.A`, which
/// `P.B` neither imports nor reaches: `zzg`'s list, which asks of the
/// table, is written the same checked after `P.A` as alone, so a check of
/// `P.B` alone hits it.
#[test]
fn the_abilities_answer_leaves_out_abilities_the_module_cannot_see() {
    let library = [
        (
            "Zzx.sw",
            "--| X.\ntype Zzt = | MkZzt (n: Nat)\n\n--| An ability.\nability Zzxa where\n  zzgo: () → {Zzxa} Nat\n",
        ),
        (
            "Zzu.sw",
            "--| An ability.\nability Zzua where\n  zzstop: () → {Zzua} Nat\n",
        ),
    ];
    let a = "namespace P.A\n\nimport Std (Zzt)\n\ndef zza: Zzt := MkZzt 1\n";
    let b = "namespace P.B\n\nimport Std (Zzua)\n\ndef zzg (n: Nat): {Zzua} Nat := if n == 3 then Zzua.zzstop() else 1\n";
    let dir = temp_project("shadow-abilities", &[("src/P/A.sw", a), ("src/P/B.sw", b)]);
    let cache = temp_cache("shadow-abilities-cache");
    let run = |target: &Target| {
        with_stack(STACK, || {
            let mut session =
                Session::with_library_files(&library, false, false).expect("a session");
            session.use_check_cache(&cache);
            let files = DiskFiles {
                root: dir.to_path_buf(),
            };
            let loaded = session.load_project(&files, "p", target);
            let checked = loaded.map(|l| l.checked).unwrap_or_default();
            (session.elab.check_cache_stats(), checked)
        })
    };
    let (both, checked) = run(&Target::Everything);
    assert_eq!(checked, ["P.A", "P.B"], "{both:?}");
    assert_eq!(both.shadow_written, 2, "{both:?}");
    for entry in walk(&cache) {
        let name = entry.to_string_lossy().to_string();
        if name.contains("-ns.P.B-") || name.contains("-pr.P.B.") {
            std::fs::remove_file(&entry).unwrap();
        }
    }
    let (alone, checked) = run(&target(&["P.B"]));
    assert_eq!(checked, ["P.B"], "{alone:?}");
    assert_eq!(shadow(&alone), (1, 1, 0, 0), "{alone:?}");
    clean(&[&dir, &cache]);
}

/// The coarse question covers the text of every library file the namespace
/// reaches, as the blunt key does, and not only their names (SW-6375): a
/// scan may read any declaration there. A body edited in the library file
/// `P.A` uses, of a definition `zzuse` doesn't read, makes `zzuse`'s list
/// miss when it scanned (here every list does, `scan_in_every_component`),
/// and leaves it hitting when it didn't.
#[test]
fn a_library_body_edit_misses_lists_that_scanned() {
    let library = "def Nat.zzlib (n: Nat): Nat := n\n\ndef Nat.zzother (n: Nat): Nat := n + 1\n";
    let edited = library.replace("n + 1", "n + 2");
    let dir = project(
        "shadow-library-scan",
        "namespace P.A\n\nimport Std (Nat)\n\ndef zzuse: Nat := Nat.zzlib 1\n",
    );
    for (scan, expected) in [(true, (0, 0, 1, 0)), (false, (1, 1, 0, 0))] {
        let cache = temp_dir("shadow-library-scan-cache");
        let run = |library: &str| {
            with_stack(STACK, || {
                let mut session = Session::with_library_files(&[("A.sw", library)], false, false)
                    .expect("a session");
                if scan {
                    session.elab.scan_in_every_component();
                }
                session.use_check_cache(&cache);
                finish_run(session, &Source::Project("p".to_string(), dir.clone()))
            })
        };
        let cold = run(library);
        assert!(cold.dump.contains("accepted true"), "{}", cold.dump);
        assert_eq!(
            cold.stats.shadow_coarse,
            usize::from(scan),
            "{:?}",
            cold.stats
        );
        let warm = run(&edited);
        assert_eq!(
            shadow(&warm.stats),
            expected,
            "scan {scan}: {:?}",
            warm.stats
        );
        clean(&[&cache]);
    }
    clean(&[&dir]);
}

/// Checks `target` of the project at `dir` through the cache in `cache`,
/// without navigation (which keeps no read lists): the counts, and the
/// namespaces it checked.
fn checked_target(dir: &Path, cache: &Path, target: &Target) -> (Stats, Vec<String>) {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session.use_check_cache(cache);
        let files = DiskFiles {
            root: dir.to_path_buf(),
        };
        let loaded = session.load_project(&files, "p", target);
        let checked = loaded.map(|l| l.checked).unwrap_or_default();
        (session.elab.check_cache_stats(), checked)
    })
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
