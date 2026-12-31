//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

#[path = "../../../driver/tests/support/temp_folder.rs"]
mod temp_folder;

mod effect_differential;
mod extract;
mod programs;

use stitchwort_test_alloc as _;
