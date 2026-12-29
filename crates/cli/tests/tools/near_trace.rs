//! `STITCHWORT_TRACE_NEAR`: what the search for a call like a `match`'s
//! looked at (crates/elab/src/matching/near.rs).

use std::path::Path;
use std::process::Command;

use crate::library::{FRESH, Fresh as _};

/// The trace says that the search stopped where the goal hides more calls
/// than it opens (SW-8420).
#[test]
fn a_search_that_stops_early_says_so() {
    let example = "../../examples/reject/match-near-many-calls.sw";
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", FRESH])
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join(example))
        .env("STITCHWORT_TRACE_NEAR", "1")
        .fresh_output();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let stopped = "once the calls that hide them are opened; stopped after opening 64 calls, \
                   so there may be others";
    assert!(stderr.contains(stopped), "{stderr}");
}
