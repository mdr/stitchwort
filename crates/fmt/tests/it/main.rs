//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

mod api;
mod fuzz;
mod golden;
mod let_values;
mod repo;
mod support;
#[path = "../../../driver/tests/support/temp_folder.rs"]
mod temp_folder;

use stitchwort_test_alloc as _;
