//! Native code for Stitchwort through Cranelift, JIT-compiled in-process
//! (docs/proposals/native-compilation.md, route (c)).
//!
//! - Stage N0, a spike: hand-built functions that check Cranelift does what
//!   the backend needs (`spike`), and the checks and measurements of them
//!   (`checks`), which `stitchwort dev native-spike` prints.
//! - Stage N1 (`n1`): the machine's bytecode for whole reachable islands
//!   compiled to machine code, which `stitchwort run --native` runs.
//! - Stage S5 of standalone-executables.md (`aot`): the same code in an
//!   object file, which `stitchwort build --native` links into an
//!   executable. With `--optimize` clang makes the machine code instead, from
//!   the same IR written as C (`c_backend`, `clang`).
//!
//! Cranelift is optional where it matters: the `stitchwort` binary takes this
//! crate only with its `native` feature, and the WebAssembly playground never
//! depends on it. Workspace builds (the test tiers) do build it, so its tests
//! run in the test tiers.

#[cfg(test)]
use stitchwort_test_alloc as _;

#[cfg(test)]
#[path = "../../driver/tests/support/temp_folder.rs"]
mod temp_folder;

/// A hash of this crate's source: part of what code kept between builds is
/// kept under (`code_cache`, `clang`), with what the driver's fingerprint
/// covers.
pub const FINGERPRINT: &str = env!("STITCHWORT_NATIVE_FINGERPRINT");

pub mod aot;
pub mod c_backend;
pub mod checks;
pub mod clang;
pub mod code_cache;
pub mod frames;
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
pub mod map_jit;
pub mod n1;
mod pc_map_file;
pub mod prologue;
mod slots;
pub mod spike;
mod tokens;
