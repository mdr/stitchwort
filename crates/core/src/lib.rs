//! The core language: core terms, the evaluator (normalisation by evaluation)
//! and the checker for core terms.
//!
//! The checker here is the small trusted kernel that re-checks every
//! definition the elaborator produces (DESIGN.md §11). See `docs/core.md`.

// clippy.toml's `disallowed-methods` entry for `value::quote_folded` guards
// the elaborator's read-backs; the kernel reads back as it always has.
#![allow(clippy::disallowed_methods)]

#[cfg(test)]
use stitchwort_test_alloc as _;

pub mod assumption;
pub mod backend;
pub mod budget;
pub mod caches;
pub mod cast_stops;
pub mod chars;
pub mod check;
pub mod collections;
pub mod determined;
pub mod env;
pub mod env_flag;
pub mod env_metrics;
pub mod erase;
pub mod ev;
pub mod float;
pub mod globals;
pub mod hash;
pub mod js_repr;
pub mod machine;
pub mod nat_add;
pub mod native;
pub mod open_counts;
pub mod partial;
pub mod pins;
pub mod pretty;
pub mod proof_counts;
#[cfg(any(test, feature = "reference"))]
pub mod reference;
pub mod registry;
pub mod row_shortcut;
pub mod sct;
pub mod step;
pub mod term;
pub mod termination;
pub mod unify_index;
pub mod value;

pub use budget::{Limits, ResourceError};
pub use env::Env;
pub use ev::{Ev, Metas, NoMetas, NoShown, Shown};
pub use globals::Kernel;
pub use num_bigint::BigUint;
pub use term::{DataId, DefId, Icit, MAX_LEVEL, Name, ProofMark, QuotForm, Sort, Term};
pub use value::Value;
