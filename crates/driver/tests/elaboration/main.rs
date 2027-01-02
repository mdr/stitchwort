//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

// These tests read back with `value::quote` directly (see clippy.toml: the
// entry guards the elaborator's read-backs).
#![allow(clippy::disallowed_methods)]

#[path = "../support/diagnostics.rs"]
mod diagnostics;

mod ability_errors;
mod admitted_matches;
mod at;
mod bool_clash;
mod bool_props;
mod bound_performers;
mod chars;
mod checked_further;
mod closed_arms;
mod ctor_fields;
mod division;
mod dot_prefix;
mod empty_row_kernel;
mod erasure;
mod float;
mod handler_clause_patterns;
mod held_lambdas;
mod indexed_families;
mod int;
mod int_patterns;
mod interfaces;
mod known_arms;
mod known_parts;
mod lambda_migration;
mod lambda_printer;
mod law_notes;
mod lexical_recovery;
mod lints;
mod named_arguments;
mod natives;
mod negative_arguments;
mod nested_functions;
mod nesting;
mod number_patterns;
mod open_counts;
mod operators;
mod other_arms;
mod own_calls;
mod pipe_forms;
mod postponement;
mod prelude_errors;
mod readings;
mod records;
mod row_order;
mod signature_defaults;
mod signature_types;
mod syntax_recovery;
mod test_bodies;
mod text_interpolation;
mod update_lemmas;

use stitchwort_test_alloc as _;
