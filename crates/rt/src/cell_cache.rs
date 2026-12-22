//! A run's cache of freed cells, which native code takes from and gives
//! back to inline, in front of the global allocator (docs/proposals/cell-allocator.md,
//! option C; a trial, SW-2363).
//!
//! A cached block is the allocation of an `Rc<[Value]>` of 1 to
//! [`ARITIES`] fields that was emptied while it was unique (strong and
//! weak counts 1), and so would otherwise have been freed: by native code's
//! `Unpack`, or by [`CellCache::release`], which native code calls to drop
//! a value's last reference.
//! It is never deallocated while cached, so when it's taken again it's an
//! allocation of exactly the layout an `Rc<[Value]>` of that many fields
//! frees, as [`sw_cell_new`](crate::native_abi::sw_cell_new)'s are, and any
//! Rust drop can free it. A block is in at most one list, and is either
//! cached or live, never both: only the code that held its last reference
//! caches it, and taking it removes it from the list.
//!
//! The lists are threaded through the blocks' strong-count words (the next
//! block's address, or 0); a cached block's weak count stays 1, so taking
//! a block only stores its strong count. Native code fills every field of
//! a taken cell before it's read, as it does a new one.
//!
//! The cache holds at most [`CAP`] bytes. Its `room` is exact: native code
//! takes a block's bytes from it as the block is cached and gives them back
//! as it's taken, so a full cache is told by one comparison and
//! [`CellCache::full`] never walks the lists (walking them chased a pointer
//! per cached block, up to 64 MB of cache misses, SW-2559).
//!
//! The cache belongs to a [`NativeExecutor`](crate::native_abi::NativeExecutor),
//! which lends it to each crossing's [`Context`](crate::native_abi::Context)
//! and takes it back after; dropping it (when the run ends, or a crossing
//! fails) frees every block it holds. Code compiled with `trace_refcounts`
//! doesn't use it, and other code is lent an empty cache with no room while
//! a trace may be recording ([`CellCache::lend`]), so the allocation trace
//! sees every allocation and free; the same in a `value-census` build, so
//! the census does.

use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::native_abi::{RC_VALUE_AT, STRONG_AT, WEAK_AT};
use crate::value::{Fields, Value};

/// Whether native code uses the cache: the one switch. Off, the generated
/// code is as it was before the cache, and the lists stay empty.
pub const ENABLED: bool = true;

/// The most fields a cached cell has (the helpers' fixed sizes).
pub const ARITIES: u64 = 8;

/// The most bytes the cache holds, so the blocks it keeps from the
/// allocator are bounded.
///
/// Native code fills it this far with the cells its matches take apart. A
/// program that takes a structure apart often builds one of the same cells
/// next, so they're likely to be used again soon: with 16 MB here,
/// binary-trees' peak memory rises by 37%.
pub const CAP: u64 = 64 << 20;

/// The bytes in the cache above which [`CellCache::release`] adds no more.
///
/// Less than [`CAP`], since a structure freed whole is often the last of its
/// kind, and its cells, which serve only cells of their own size, would be
/// kept from everything else: with 64 MB here, scan's peak memory rises by
/// 31%, with 16 MB by 8% (docs/proposals/leaner-native-code.md, section 6).
pub const RELEASE_CAP: u64 = 16 << 20;

/// The size of a cell of `n` fields' allocation: what the cache counts
/// against [`CAP`].
pub const fn block_bytes(n: u64) -> u64 {
    RC_VALUE_AT as u64 + n * size_of::<Value>() as u64
}

/// The lists, at the offsets native code reads (`repr(C)`).
#[repr(C)]
pub struct CellCache {
    /// For cells of `n` fields, at `n - 1`: the first cached block's
    /// address (where its counts are), or 0.
    pub heads: [u64; ARITIES as usize],
    /// The bytes more the cache may hold: [`CAP`] less the bytes of the
    /// blocks in the lists. Native code keeps it exact as it caches and
    /// takes a block.
    pub room: u64,
}

impl CellCache {
    /// The offset of the list of cells of `n` fields (1 to [`ARITIES`]).
    pub const fn head_at(n: u64) -> i32 {
        assert!(n >= 1 && n <= ARITIES);
        (std::mem::offset_of!(CellCache, heads) + (n as usize - 1) * 8) as i32
    }

    pub const ROOM_AT: i32 = std::mem::offset_of!(CellCache, room) as i32;

    /// The cache for a crossing's context, taken from the run's. While an
    /// allocation trace may be recording, an empty one with no room, so
    /// native code makes and frees every cell through the runtime, which
    /// records it (the tests compare untraced code's trace with the
    /// machine's too).
    pub(crate) fn lend(&mut self) -> CellCache {
        if crate::alloc_trace::recording() || crate::value_census::SEES_EVERY_CELL {
            *self = CellCache::default();
            CellCache {
                heads: [0; ARITIES as usize],
                room: 0,
            }
        } else {
            std::mem::take(self)
        }
    }
}

impl CellCache {
    /// Native code's push of the emptied cell of `n` fields at `cell` found
    /// too little room: the cache is full, so the cell is freed (as native
    /// code's own free of an uncached cell is). `room` is exact, so
    /// nothing is counted or walked.
    ///
    /// # Safety
    /// `cell` is the address of a unique `Rc<[Value]>` allocation of `n`
    /// fields (1 to [`ARITIES`]), all moved out, that native code gives up.
    #[allow(unsafe_code)]
    pub(crate) unsafe fn full(&mut self, cell: u64, n: u64) {
        debug_assert!(self.room < block_bytes(n));
        // SAFETY: the caller's contract.
        unsafe { crate::native_abi::free_emptied(cell, n) };
    }

    /// Drops `v`, putting its cell and every cell it alone owns in the
    /// cache (or, with [`RELEASE_CAP`] bytes in it or more than [`ARITIES`]
    /// fields, freeing them). What dropping it does otherwise, in the same order: a cell
    /// before its fields, the last field first.
    ///
    /// Depth costs no stack and no memory: cells still to be emptied wait
    /// in a list threaded through themselves ([`Waiting`]). Any other kind
    /// of value goes to its own `Drop`, which frees what is under it,
    /// cells included, with a work list and never comes back here.
    ///
    /// Records nothing, so not for use while a trace or census must see
    /// every free ([`CellCache::lend`]).
    #[allow(unsafe_code)]
    pub fn release(&mut self, v: Value) {
        let mut waiting = Waiting(0);
        waiting.give_up(v);
        while let Some((cell, n)) = waiting.pop() {
            let fields = (cell + RC_VALUE_AT as u64) as *mut Value;
            // For the call counts alone.
            let mut deep = false;
            for i in 0..n as usize {
                // SAFETY: one of the `n` live fields of a cell that only
                // this loop holds. One that owns a reference is moved out,
                // once; the cell's memory is then never read as a value.
                unsafe {
                    let field = fields.add(i);
                    deep |= (*field).is_deep();
                    if (*field).owns() {
                        waiting.give_up(field.read());
                    }
                }
            }
            crate::call_counts::hit_free(crate::call_counts::Free::cell(n as usize), deep);
            // SAFETY: the cell came off the list with counts of 1, and its
            // fields are all moved out or own nothing.
            unsafe { self.put(cell, n) };
        }
    }

    /// Caches the emptied cell of `n` fields at `cell`, or frees it if it
    /// is too big or would take the cache over [`RELEASE_CAP`].
    ///
    /// # Safety
    /// As [`CellCache::full`]'s, for any `n`.
    #[allow(unsafe_code)]
    #[inline(always)]
    unsafe fn put(&mut self, cell: u64, n: u64) {
        let bytes = block_bytes(n);
        // SAFETY: the caller's contract; the strong count is the link.
        unsafe {
            match self.heads.get_mut((n as usize).wrapping_sub(1)) {
                Some(head) if self.room >= CAP - RELEASE_CAP + bytes => {
                    count(cell, STRONG_AT).write(*head);
                    *head = cell;
                    self.room -= bytes;
                }
                _ => crate::native_abi::free_emptied(cell, n),
            }
        }
    }
}

/// Dead cells whose fields [`CellCache::release`] hasn't given up yet: the
/// address of the first, or 0. Each is held by nothing else, so its counts
/// are free to use: the strong count's word has the next cell's address,
/// the weak count's the number of fields.
struct Waiting(u64);

#[allow(unsafe_code)]
impl Waiting {
    /// Gives up one reference: a cell's last puts it in the list.
    #[inline(always)]
    fn give_up(&mut self, v: Value) {
        match v {
            // No `Weak` is ever made to a cell ([`WEAK_AT`]). Were there
            // one, the cell's memory would be its too, so it isn't taken.
            Value::Data(_, Fields(ref cell)) if Rc::weak_count(cell) == 0 => {
                let fields = Rc::as_ptr(cell);
                if Rc::strong_count(cell) == 1 {
                    let at = fields.cast::<u8>() as u64 - RC_VALUE_AT as u64;
                    let n = cell.len() as u64;
                    std::mem::forget(v);
                    // SAFETY: the last reference was `v`'s, now forgotten,
                    // so the cell is the list's alone.
                    unsafe {
                        count(at, STRONG_AT).write(self.0);
                        count(at, WEAK_AT).write(n);
                    }
                    self.0 = at;
                } else {
                    std::mem::forget(v);
                    // SAFETY: `v`'s reference, forgotten and so still
                    // counted; others remain.
                    unsafe { Rc::decrement_strong_count(fields) };
                }
            }
            v => drop(v),
        }
    }

    /// Takes the first cell, its counts 1 again, and its number of fields.
    #[inline(always)]
    fn pop(&mut self) -> Option<(u64, u64)> {
        let cell = self.0;
        if cell == 0 {
            return None;
        }
        // SAFETY: a cell in the list, whose count words are as `give_up`
        // left them.
        unsafe {
            self.0 = count(cell, STRONG_AT).read();
            let n = count(cell, WEAK_AT).read();
            count(cell, STRONG_AT).write(1);
            count(cell, WEAK_AT).write(1);
            Some((cell, n))
        }
    }
}

/// The count word at `at` ([`STRONG_AT`], [`WEAK_AT`]) of the cell at `cell`.
#[inline(always)]
fn count(cell: u64, at: i32) -> *mut u64 {
    (cell + at as u64) as *mut u64
}

/// The next block in the list after the cached `block`.
///
/// # Safety
/// `block` is a cached block.
#[allow(unsafe_code)]
unsafe fn next(block: u64) -> u64 {
    // SAFETY: the caller's contract; the strong-count word is the link.
    unsafe {
        (block as *const u8)
            .add(STRONG_AT as usize)
            .cast::<u64>()
            .read()
    }
}

impl Default for CellCache {
    fn default() -> CellCache {
        CellCache {
            heads: [0; ARITIES as usize],
            room: CAP,
        }
    }
}

/// Blocks freed by draining caches, in this process: for tests, to see
/// that a run cached something.
static DRAINED: AtomicU64 = AtomicU64::new(0);

/// How many cached blocks caches have freed so far, in this process.
pub fn drained() -> u64 {
    DRAINED.load(Ordering::Relaxed)
}

impl Drop for CellCache {
    #[allow(unsafe_code)]
    fn drop(&mut self) {
        let mut freed = 0;
        for (i, head) in self.heads.iter_mut().enumerate() {
            let n = i as u64 + 1;
            let mut block = std::mem::take(head);
            while block != 0 {
                // SAFETY: a cached block is an `Rc<[Value]>` allocation of
                // `n` fields that nothing else refers to (the module's
                // invariant), whose strong-count word holds the next.
                unsafe {
                    let at = block as *const u8;
                    debug_assert_eq!(at.add(WEAK_AT as usize).cast::<u64>().read(), 1);
                    let after = next(block);
                    free_block(block, n);
                    block = after;
                }
                freed += 1;
            }
        }
        self.room = CAP;
        if freed > 0 {
            DRAINED.fetch_add(freed, Ordering::Relaxed);
        }
    }
}

/// Frees the block of a cell of `n` fields at `cell`, as
/// [`sw_cell_free`](crate::native_abi::sw_cell_free) frees an emptied
/// cell, once its strong count (the list's link) is 1 again.
///
/// # Safety
/// `cell` is the address of an `Rc<[Value]>` allocation of `n` fields
/// that nothing else refers to, with a weak count of 1.
#[allow(unsafe_code)]
unsafe fn free_block(cell: u64, n: u64) {
    // SAFETY: the caller's contract.
    unsafe {
        (cell as *mut u64).add(STRONG_AT as usize / 8).write(1);
        crate::native_abi::free_emptied(cell, n);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A new cell of `n` fields, given up as `Unpack` gives one up.
    #[allow(unsafe_code)]
    fn emptied(n: u64) -> u64 {
        // SAFETY: its fields are never read: the cache frees it as
        // `MaybeUninit` values.
        unsafe { crate::native_abi::sw_cell_new(0, n) }
    }

    fn len(cache: &CellCache, n: u64) -> u64 {
        let mut block = cache.heads[n as usize - 1];
        let mut len = 0;
        while block != 0 {
            len += 1;
            // SAFETY: a cached block.
            #[allow(unsafe_code)]
            let after = unsafe { next(block) };
            block = after;
        }
        len
    }

    #[test]
    #[allow(unsafe_code)]
    fn full_frees_the_cell_and_leaves_the_lists_alone() {
        let mut cache = CellCache {
            heads: [0; ARITIES as usize],
            room: 0,
        };
        let cell = emptied(3);
        // SAFETY: as native code pushes, onto the list of its size.
        unsafe { (cell as *mut u64).write(0) };
        cache.heads[2] = cell;
        cache.room = block_bytes(2) - 1;
        // SAFETY: an emptied cell of 2 fields.
        unsafe { cache.full(emptied(2), 2) };
        assert_eq!(len(&cache, 3), 1);
        assert_eq!(len(&cache, 2), 0);
        assert_eq!(cache.room, block_bytes(2) - 1);
    }
}
