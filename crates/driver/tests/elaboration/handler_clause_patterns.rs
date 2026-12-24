//! A pattern as a handler clause's argument is sugar
//! (docs/proposals/handler-clause-patterns.md §4): `| op p, k => body` is
//! `| op x, k => body` with `let p := x` as the body's first line, so the two
//! have the same term and content hash (which leaves binders' names out).

use std::collections::BTreeMap;
use std::path::Path;

use stitchwort_core::DefId;
use stitchwort_core::hash::def_hash;
use stitchwort_driver::driver::{Session, with_session};

const STACK: usize = 16 * 1024 * 1024;

/// Each definition written with patterns, in
/// `examples/accept/handler-clause-patterns.sw`, has the hash of the one
/// beside it written by hand: in a plain handler, one with state, one whose
/// operation's result type depends on its argument, one that never resumes,
/// and in `match reify`, in a predicate and in a proof.
#[test]
fn a_pattern_has_the_hash_of_the_let_written_by_hand() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/accept/handler-clause-patterns.sw");
    let text = std::fs::read_to_string(path).unwrap();
    let hashes: BTreeMap<String, String> =
        with_session(STACK, Session::eager_for_stack, |session| {
            let first = session.elab.kernel.env.defs().len();
            if let Err(errors) = session.load("handler-clause-patterns.sw", &text) {
                panic!("{errors:?}");
            }
            let g = &session.elab.ev();
            (first..g.env.defs().len())
                .map(|i| {
                    let hash = def_hash(g, DefId(i)).unwrap().expect("a final definition");
                    (g.env.defs()[i].path().to_string(), hash.hex())
                })
                .collect()
        });
    let mut compared = 0;
    for (by_hand, hash) in &hashes {
        let Some(sugared) = by_hand.strip_suffix("ByHand") else {
            continue;
        };
        assert_eq!(hashes.get(sugared), Some(hash), "{sugared}");
        compared += 1;
    }
    assert_eq!(compared, 6);
}
