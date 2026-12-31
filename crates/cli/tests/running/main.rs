//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

#[path = "../support/library.rs"]
mod library;
#[cfg(unix)]
#[path = "../support/signals.rs"]
mod signals;
#[path = "../../../driver/tests/support/temp_folder.rs"]
mod temp_folder;
#[path = "../support/temp_source.rs"]
mod temp_source;

mod common;
#[cfg(unix)]
mod pty;

mod aoc_answers;
mod build;
mod bytes;
mod calls;
mod copied_binary;
mod copy_model;
mod crypto;
mod effect_runtime;
mod examples;
mod facts_expand;
mod files;
mod float;
mod float_paths;
mod handler_audit;
mod host;
#[cfg(unix)]
mod keys_mode;
#[cfg(unix)]
mod net;
#[cfg(feature = "native")]
mod optimize;
mod partial_handlers;
mod run;
mod run_js;
mod run_reference;
mod test_files;
#[cfg(unix)]
mod trace_host;
mod walk_expand;

use stitchwort_test_alloc as _;
