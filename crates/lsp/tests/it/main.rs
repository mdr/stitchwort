//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

mod aoc_cache_order;
mod common;
mod faults;
mod features;
mod memory;
mod partial_library;
mod profile;
mod rename;
mod split_replay;

use stitchwort_test_alloc as _;
