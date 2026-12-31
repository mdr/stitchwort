//! The crate's integration tests in one binary (docs/proposals/fewer-test-binaries.md).

#[path = "../support/diagnostics.rs"]
mod diagnostics;
#[path = "../support/library.rs"]
mod library;
#[cfg(unix)]
#[path = "../support/signals.rs"]
mod signals;
#[path = "../../../driver/tests/support/temp_folder.rs"]
mod temp_folder;
#[path = "../support/temp_path.rs"]
mod temp_path;

mod agent_guide;
mod audit;
mod auto_membership_speed;
mod axioms;
mod binder_chain_speed;
mod broken_pipe;
mod check_early;
mod check_fix;
mod codes;
mod dead_branch_big_number;
mod decide_trace;
mod dev_cache;
mod dev_doc;
mod dev_hashes;
mod dev_term;
mod dev_tree;
mod dev_verdicts;
mod doc;
mod doc_equations;
mod doc_examples;
mod effects_memo;
mod env_switches;
mod fmt;
mod guide;
mod indexed_families;
mod json_contract;
mod kernel_dump;
mod lambda_shadow;
mod lint_fix;
mod match_memory;
mod near_trace;
mod no_effect;
mod only_files;
mod opcode_census;
mod open_goals;
mod oracle;
mod project;
mod receiver_first;
mod redundant_arms;
mod scope;
mod sealed_theorems;
mod shared_library;
mod slow_failures;
mod stack_overflow;
mod statement_style;
mod std_dir;
mod step_counts;
mod stuck_operand_cost;
mod sweep;
mod test_failures;
mod test_json;
mod timings;
mod trial_edits;
mod uses;
mod warning_pins;
mod work_limit;

use stitchwort_test_alloc as _;
