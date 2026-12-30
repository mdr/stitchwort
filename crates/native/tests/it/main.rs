//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

mod array_matches;
mod arrays;
mod backend;
mod borrow;
mod common;
mod constants;
mod copy_model;
#[macro_use]
#[path = "../../../rt/tests/it/differential.rs"]
mod differential;
mod determined_fields;
mod frames;
mod handler_direct;
mod inline_numbers;
mod large;
mod loop_records;
mod machine_native;
mod n1;
mod n2b;
mod n3;
mod n4;
mod nat_shaped;
mod object;
mod partial_direct;
mod prologue;
mod relocatable;
mod reuse;
mod roots;
mod s6;
mod sink;
mod small_numbers;
mod specialised;
mod spike;
mod tail_shapes;
#[path = "../../../driver/tests/support/temp_folder.rs"]
mod temp_folder;

use stitchwort_test_alloc as _;
