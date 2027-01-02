//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

#[path = "../support/diagnostics.rs"]
mod diagnostics;
#[path = "../support/temp_folder.rs"]
mod temp_folder;

mod builtins;
mod decide_cost;
mod deformat;
mod derive_cost;
mod dictionary_found_late_cost;
mod failed_arm_cost;
mod fmt_hashes;
mod hash_stability;
mod huge_call;
mod import_cost;
mod long_proof_cost;
mod match_split_cost;
mod near_goal_cost;
mod nested_catches_cost;
mod pinned_hashes;
mod reads_chain_cost;
mod search_at;
mod search_at_bench;
mod search_bench;
mod search_match;
mod std_index_cache;
mod std_library;
mod type_in_scope_cost;
mod warning_pins;

// About 12% less CPU on the from-source std checks than the system allocator
// (docs/reviews/SW-1742-mimalloc.md).
use stitchwort_test_alloc as _;
