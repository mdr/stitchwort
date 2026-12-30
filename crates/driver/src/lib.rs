//! The compiler pipeline, diagnostic rendering and the runner for `main`,
//! shared by the `stitchwort` command and the browser playground.

#[cfg(test)]
use stitchwort_test_alloc as _;

#[cfg(test)]
#[path = "../tests/support/temp_folder.rs"]
mod temp_folder;

pub mod at;
pub mod audit;
pub mod axioms;
pub mod binder_sweep;
pub mod cache_tools;
pub mod check_cache;
pub mod completion;
pub mod comprehension_hover;
pub mod cost_bounds;
pub mod counterexample;
pub mod declhash;
pub mod def_coverage;
pub mod doc;
pub mod driver;
pub mod fingerprint;
pub mod fixes;
pub mod float_gate;
pub mod hash_snapshot;
pub mod hint_quote;
pub mod library_cache;
pub mod library_fill;
pub mod lint;
pub mod lint_fix;
pub mod live;
pub mod marks;
pub mod meanings;
pub mod natives_off;
pub mod nav;
pub mod nested_arm;
pub mod only_files;
pub mod only_verdicts;
pub mod operator_hover;
pub mod palette;
pub mod parallel;
pub mod project;
pub mod reliance;
pub mod rename;
pub mod render;
pub mod rewind;
pub mod run;
pub mod search;
pub mod search_at;
pub mod search_duplicates;
pub mod search_in;
pub mod std_terms;
pub mod tactic_hover;
pub mod test_run;
pub mod trust;
mod underline;
pub mod uses;
