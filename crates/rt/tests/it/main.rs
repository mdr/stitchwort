//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

// These tests read back with `value::quote` directly (see clippy.toml: the
// entry guards the elaborator's read-backs).
#![allow(clippy::disallowed_methods)]

mod alloc_trace;
#[path = "../../../native/tests/it/array_matches.rs"]
mod array_matches;
mod arrays;
mod backend;
mod cells;
mod clause_kinds;
mod codec;
mod dispatch;
#[macro_use]
mod differential;
mod effect_runtime;
mod interp;
mod linked;
mod live_run;
mod loop_records;
mod lower;
mod machine;
mod partial_handlers;
mod profile;
mod reuse;
mod tick_counts;
mod validate;

use stitchwort_test_alloc as _;

/// [`stitchwort_rt::lower_main`] with the pass that drops what nothing
/// reaches off, for tests that read the optimiser's copies off the IR: a
/// caller that has inlined them leaves them unreached.
fn lower_unpruned(
    g: &stitchwort_core::Ev,
    limits: stitchwort_core::Limits,
    main: &stitchwort_core::Term,
    row: stitchwort_rt::MainRow,
) -> Result<stitchwort_rt::Program, stitchwort_syntax::Diagnostic> {
    stitchwort_rt::prune::with_switch(false, || stitchwort_rt::lower_main(g, limits, main, row))
}
