//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

#[path = "../support/diagnostics.rs"]
mod diagnostics;
#[path = "../support/library.rs"]
mod library;
#[path = "../../../driver/tests/support/temp_folder.rs"]
mod temp_folder;
#[path = "../support/temp_path.rs"]
mod temp_path;

mod caching;
mod check_cache;
mod goal_at;
mod goal_index;
mod live_memory;
mod lsp;
mod navigation;
mod rename;
mod repl;
mod search;
mod session;

// test-alloc: global allocator is stitchwort_bench::alloc::Counting, which wraps mimalloc.
