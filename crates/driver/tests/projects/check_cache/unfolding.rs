//! What an `unfolding` list brings with it (SW-9114). The kernel checks a
//! declaration with the definitions it lists unfolded, and those that they
//! unfold in turn. A listed definition's hash leaves out what its own type
//! and body can't reach of that (SW-6177), though the reader can: `width`
//! below is `0`, and says that `secret` is unfolded. So a change to
//! `width`'s list has to check its readers again, though no hash moved.
//! Every warm run is compared with a fresh one ([`checked`]).

use super::proof_records::{assert_verifies, checked, drop_namespace_entries};
use super::*;

const Q: &str = "namespace Q

opaque def secret: Nat := 5

opaque def other: Nat := 6

opaque def width: Nat
    unfolding secret
:= 0
";

/// Each declaration but the last needs `Q.secret` unfolded, which none of
/// them lists: `width` brings it, or `outer` does, through `width`.
const P: &str = "namespace P

import Q (secret, width)
import Std (Vec)

opaque def outer: Nat
    unfolding width
:= 0

theorem direct: secret = 5
    unfolding width
:= byComputing

theorem byTwoSteps: secret = 5
    unfolding outer
:= byComputing

opaque def five: Vec Nat secret
    unfolding width
:= [1, 2, 3, 4, 5]

theorem alone: 3 = 3 := byComputing
";

/// Definition records replayed and elaborated, and proof records.
fn records(stats: &Stats) -> [usize; 4] {
    [
        stats.def_hits,
        stats.def_misses,
        stats.proof_hits,
        stats.proof_misses,
    ]
}

fn accepted(dir: &Path) -> bool {
    let source = Source::Project("p".to_string(), dir.to_path_buf());
    run_baseline(&source, false).dump.contains("accepted true")
}

#[test]
fn a_change_to_what_a_listed_definition_unfolds_checks_its_readers_again() {
    let dir = temp_project("unfolding", &[("src/P.sw", P), ("src/Q.sw", Q)]);
    let cache = temp_cache("unfolding-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(records(&cold), [0, 7, 0, 1], "{cold:?}");
    assert_eq!((cold.def_written, cold.proof_written), (7, 1), "{cold:?}");
    assert!(accepted(&dir));

    // `width`, and the four that unfold it or `outer`, are checked again,
    // and three of them refused.
    let edited = Q.replace("unfolding secret", "unfolding other");
    write_file(&dir, "src/Q.sw", &edited);
    let warm = checked(&dir, &cache);
    assert_eq!(records(&warm), [2, 5, 1, 0], "{warm:?}");
    assert!(!accepted(&dir));
    assert_verifies(&dir, &cache);

    // The records from before the edit hold again.
    write_file(&dir, "src/Q.sw", Q);
    drop_namespace_entries(&cache);
    let undone = checked(&dir, &cache);
    assert_eq!(records(&undone), [7, 0, 1, 0], "{undone:?}");
    assert_verifies(&dir, &cache);
}

/// A definition that no list brings can change without any reader of a list
/// being checked again.
#[test]
fn a_change_to_a_definition_no_list_brings_leaves_the_readers_alone() {
    let more = format!("{Q}\nopaque def unread: Nat := 7\n");
    let dir = temp_project("unfolding-unread", &[("src/P.sw", P), ("src/Q.sw", &more)]);
    let cache = temp_cache("unfolding-unread-cache");
    let cold = checked(&dir, &cache);
    assert_eq!(records(&cold), [0, 8, 0, 1], "{cold:?}");
    write_file(&dir, "src/Q.sw", &more.replace(":= 7", ":= 8"));
    let warm = checked(&dir, &cache);
    assert_eq!(records(&warm), [7, 1, 1, 0], "{warm:?}");
}
