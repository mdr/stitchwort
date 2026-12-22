//! A census of the values a run makes (docs/proposals/compact-values.md,
//! "V0"; docs/reviews/SW-2425-value-census.md): how many cells, closures and
//! other objects it allocates and of what size, what kinds of values it
//! stores into their fields, and the peak of what is live, each counted as
//! the layouts of today and of the note's options C, E and A would size it.
//! A measurement tool; it changes nothing the machine does.
//!
//! With the cargo feature `value-census`, the bytecode machine counts every
//! allocation (cells through [`crate::alloc_trace::alloc`], the rest through
//! the `new_*` constructors) and, when the environment variable
//! `STITCHWORT_VALUE_CENSUS` names a file, writes the counts there as
//! `key value` lines when the process exits. Without the feature every hook
//! is an empty `#[inline(always)]` function, so no shipped or test build pays
//! for it.
//!
//! A native executable is counted too, when it is linked against a runtime
//! library built with the feature: `cargo build --release -p
//! stitchwort-standalone --features value-census` (with its own
//! `CARGO_TARGET_DIR`), then `STITCHWORT_RUNTIME=<that target
//! dir>/release/libstitchwort_standalone.a stitchwort build --native ...`,
//! and run the executable with `STITCHWORT_VALUE_CENSUS` set. Native code
//! allocates its cells in `sw_cell_new`, where the census counts them by
//! field count and size (`cells.native` of `cells.total` came this way); it
//! fills them afterwards, so the `cell_field.*` kinds cover only the cells
//! the runtime built. In such a build native code does not use its cache of
//! freed cells, so every cell passes through the runtime. The executable's
//! start-up self-check adds a constant 7 cells and a few other objects.
//!
//! The sizes of the four models, per object (`n` fields, `k` captures, `v`
//! the number of `Value` slots in the largest variant of an enum):
//!
//! | object | today | C | E | A |
//! |---|---|---|---|---|
//! | cell | 16 + 24n | 8 + 24n | 8 + 16n | 8 + 8n |
//! | `Fun`, `Delay`, `Handler`, `Resume`, `StateRun` (size `S`) | 16 + S | 16 + S | 16 + S - 8v | 8 + S - 16v |
//! | closure's captures if more than two, pap's arguments if more than one (fewer are in the `Fun`) | 24k | 24k | 16k | (in the closure) |
//! | closure / `Pap` under A | | | | 16 + 8k / 24 + 8k |
//! | array of `m` | 40 + 24m | 40 + 24m | 40 + 16m | 24 + 8m |
//! | text, big number | 16 + len, 40 + 8 limbs | same | same | same |
//!
//! Under A a scalar that does not fit 61 bits (a `Nat` of 2^61 or more, an
//! `Int` outside +-2^60, any `Float`) stored in a cell field or a capture is
//! a 16-byte box; those are added to A's allocated bytes.

#[cfg(feature = "value-census")]
mod enabled;

use std::rc::Rc;

use crate::effect::{Handler, StateRun};
use crate::value::{Delay, Fun, Value};

/// A cell of `tag` with these fields has been allocated.
#[inline(always)]
pub(crate) fn cell(fields: &[Value]) {
    #[cfg(feature = "value-census")]
    enabled::cell(fields);
    #[cfg(not(feature = "value-census"))]
    let _ = fields;
}

/// Under the census, `Instr::Ctor` and `CtorReuse` carry in their tag's top
/// byte which of the first eight fields are of enum types (see
/// [`tag_with_enum_fields`]); this takes it off. Without the census the tag
/// is the tag. Native code, which has no use for the mask, strips it too.
#[inline(always)]
pub fn split_tag(tag: u32) -> (u32, u8) {
    #[cfg(feature = "value-census")]
    return (tag & 0x00ff_ffff, (tag >> 24) as u8);
    #[cfg(not(feature = "value-census"))]
    (tag, 0)
}

/// `tag` with the enum-typed fields among the first eight as a mask in its top byte.
#[cfg(feature = "value-census")]
pub(crate) fn tag_with_enum_fields(tag: u32, enum_fields: &[bool]) -> u32 {
    assert!(tag < 1 << 24);
    let mask =
        (enum_fields.iter().take(8).enumerate()).fold(0u32, |m, (i, e)| m | (*e as u32) << i);
    tag | mask << 24
}

/// A cell was built (or refilled in place, `refill`) from these fields, of
/// which the bits of `enum_mask` are declared enum types.
#[inline(always)]
pub(crate) fn stored_cell(enum_mask: u8, fields: &[Value], refill: bool) {
    #[cfg(feature = "value-census")]
    enabled::stored_cell(enum_mask, fields, refill);
    #[cfg(not(feature = "value-census"))]
    let _ = (enum_mask, fields, refill);
}

/// A cell of `n` fields that native code is about to fill has been
/// allocated (`sw_cell_new`). Counted by size only: what it will hold is
/// not known yet, so the `cell_field.*` lines cover the other cells.
#[inline(always)]
pub(crate) fn cell_native(n: usize) {
    #[cfg(feature = "value-census")]
    enabled::cell_native(n);
    #[cfg(not(feature = "value-census"))]
    let _ = n;
}

/// Whether native code must allocate and free every cell through the
/// runtime, not through its cache of freed cells, so that the census sees
/// them all.
pub const SEES_EVERY_CELL: bool = cfg!(feature = "value-census");

/// A cell was refilled in place (`CtorReuse`).
#[inline(always)]
pub(crate) fn cell_reuse(fields: &[Value]) {
    #[cfg(feature = "value-census")]
    enabled::cell_reuse(fields);
    #[cfg(not(feature = "value-census"))]
    let _ = fields;
}

/// A cell's last reference went.
#[inline(always)]
pub(crate) fn cell_freed(len: usize) {
    #[cfg(feature = "value-census")]
    enabled::cell_freed(len);
    #[cfg(not(feature = "value-census"))]
    let _ = len;
}

/// `Rc::new(f)`, counted.
#[inline(always)]
pub fn new_fun(f: Fun) -> Rc<Fun> {
    #[cfg(feature = "value-census")]
    enabled::fun(&f, true);
    Rc::new(f)
}

/// A `Fun` is being dropped (its last reference went).
#[inline(always)]
pub(crate) fn fun_freed(f: &Fun) {
    #[cfg(feature = "value-census")]
    enabled::fun(f, false);
    #[cfg(not(feature = "value-census"))]
    let _ = f;
}

/// `Rc::new(d)`, counted.
#[inline(always)]
pub fn new_delay(d: Delay) -> Rc<Delay> {
    #[cfg(feature = "value-census")]
    enabled::delay(&d, true);
    Rc::new(d)
}

/// A `Delay` is being dropped.
#[inline(always)]
pub(crate) fn delay_freed(d: &Delay) {
    #[cfg(feature = "value-census")]
    enabled::delay(d, false);
    #[cfg(not(feature = "value-census"))]
    let _ = d;
}

/// `Rc::new(r)`, counted.
#[inline(always)]
pub fn new_state_run(r: StateRun) -> Rc<StateRun> {
    #[cfg(feature = "value-census")]
    enabled::state_run();
    Rc::new(r)
}

/// `Rc::new(h)`, counted.
#[inline(always)]
pub fn new_handler(h: Handler) -> Rc<Handler> {
    #[cfg(feature = "value-census")]
    enabled::handler();
    Rc::new(h)
}

/// An array of `len` elements has been made.
#[inline(always)]
pub(crate) fn array(len: usize) {
    #[cfg(feature = "value-census")]
    enabled::array(len);
    #[cfg(not(feature = "value-census"))]
    let _ = len;
}

/// A text of `len` bytes has been made.
#[inline(always)]
pub(crate) fn text(len: usize) {
    #[cfg(feature = "value-census")]
    enabled::text(len);
    #[cfg(not(feature = "value-census"))]
    let _ = len;
}

/// A big number of `limbs` 64-bit digits has been made.
#[inline(always)]
pub(crate) fn big(limbs: usize) {
    #[cfg(feature = "value-census")]
    enabled::big(limbs);
    #[cfg(not(feature = "value-census"))]
    let _ = limbs;
}

/// An element was pushed onto an array in place.
#[inline(always)]
pub(crate) fn array_push() {
    #[cfg(feature = "value-census")]
    enabled::array_push();
}
