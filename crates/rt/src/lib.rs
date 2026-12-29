//! The fast runtime (docs/proposals/fast-runtime.md, D381): a separate,
//! untrusted evaluator for running programs. Like the JS backend, it can
//! only get a program's output wrong, never make a false proof check, and
//! it's checked by differential tests against the reference evaluator.
//!
//! Stage 1 is the erased IR ([`ir`]) and the lowering of checked
//! definitions to it ([`lower`]), with a pretty-printer ([`pretty`]).
//! Stage 2 is the machine that runs it: the IR compiled to register code
//! ([`code`]), run with its own frame stack ([`machine`]) on compact values
//! ([`value`]), and a runner for `main` that performs its `IO` ([`run`]).
//! The erasure decisions and native bindings are shared with the JS backend
//! ([`erasure`], [`natives`]; D389).

#[cfg(test)]
use stitchwort_test_alloc as _;

#[cfg(test)]
#[path = "../../driver/tests/support/temp_folder.rs"]
mod temp_folder;

pub mod alloc_trace;
pub mod apply_sites;
pub mod array_matches;
pub mod borrow;
pub mod call_counts;
pub mod cell_cache;
pub mod cells;
pub mod census;
pub mod clauses;
pub mod code;
pub mod codec;
pub mod crypto;
pub mod dead_params;
pub mod direct;
pub mod dispatch;
pub mod effect;
pub mod erasure;
pub mod files;
pub mod final_rows;
pub mod fusion;
pub mod hoist;
pub mod host;
pub mod ir;
pub mod lend;
pub mod linked;
pub mod loop_records;
pub mod lower;
pub mod machine;
pub mod native_abi;
pub mod native_aot;
pub mod natives;
pub mod opt;
pub mod pretty;
mod prims;
pub use prims::{
    ArrayCopies, NO_SITE, array_copies, array_copy_natives, array_copy_note, array_copy_sites,
    reset_array_copies,
};
pub mod bytes;
pub mod profile;
pub mod prune;
pub mod reuse;
pub mod run;
pub mod shared;
pub mod sink;
pub mod slots;
pub mod specialise;
pub mod sums;
pub mod text;
pub mod trmc;
mod validate;
pub mod value;
pub mod value_census;
mod wire;

pub use codec::{CodecError, decode, encode};
pub use ir::{MainRow, Program};
pub use lower::{lower_definitions, lower_global, lower_main};
pub use machine::Machine;
pub use run::{
    Advanced, Executor, LimitScope, LiveLimits, LiveRun, Outcome, Policy, RouteCounts, run_main,
    run_main_counting, run_main_counting_on, run_main_native, run_main_native_with, run_main_on,
    run_main_profiling_on, run_main_with, run_partial, run_partial_on,
};
pub use shared::Limits;
pub use wire::BUILD_MARKER;
