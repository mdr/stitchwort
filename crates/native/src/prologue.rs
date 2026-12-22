//! On arm64, entries and exits that move the stack pointer once (SW-7466).
//!
//! Cranelift 0.136.2 saves registers with a chain of pushes, each needing
//! the stack pointer the one before made, and restores them the same way:
//!
//! ```text
//! stp x29, x30, [sp, #-16]!        sub sp, sp, #0x40
//! add x29, sp, #0                  str x28, [sp, #0x20]
//! str x28, [sp, #-16]!       =>    stp x19, x20, [sp, #0x10]
//! stp x19, x20, [sp, #-16]!        stp x29, x30, [sp, #0x30]
//! sub sp, sp, #0x10                add x29, sp, #0x30
//! ```
//!
//! On Apple's cores the chain stalls: code that is mostly short calls ran
//! 1.8 times faster without it (docs/reviews/SW-7460-clang-spike.md,
//! section 5). Cranelift has no setting for it, so [`finished`] rewrites the
//! compiled code before `code_cache` defines the function. A rewritten
//! stretch has as many instructions, and puts the same registers at the same
//! addresses in the same frame, so relocations, source locations and frame
//! sizes all still hold; and at no point is anything live below the stack
//! pointer, where a signal handler would write over it.
//!
//! **What may be rewritten.** The entry must be, from the function's first
//! instruction to its first block, exactly what Cranelift writes for a frame
//! of the size its frame layout gives. An exit must be the whole of the exit
//! that undoes that entry, inside one block, met by stepping through the
//! block's instructions ([`exits`]), so that data between them (a jump table, an
//! address) is never read as code. Anything else is left as it is, which is
//! always right: each stretch means the same before and after, whatever was
//! done to the others. So these are left alone: a frame of a page or more,
//! whose stack is probed first; one that saves vector registers; and, on
//! macOS, the trampolines from the runtime, few and seldom run, which sign
//! their return address with the stack pointer, a form [`BEFORE`] leaves out.
//! (Elsewhere Cranelift signs nothing, so they are rewritten too.)
//!
//! `tests/it/prologue.rs` runs every rewritten stretch of real programs on a
//! symbolic machine, before and after, and fails if Cranelift's pattern
//! changes, when the speed would otherwise be lost in silence.

use cranelift_codegen::CompiledCode;
use cranelift_codegen::isa::TargetIsa;

/// The rewrite's version, part of the code cache's key: the compiler's
/// fingerprint doesn't cover this crate. Raise it with any change to what
/// [`finished`] writes.
pub(crate) const VERSION: u8 = 1;

/// The switch that leaves Cranelift's pushes as they are, to compare speed
/// or rule the rewrite out of a bug.
const PUSHES: &str = "STITCHWORT_NATIVE_PUSHES";

/// What [`finished`] did with a function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// The entry and this many exits move the stack pointer once (twice for
    /// a frame too large for the saves' offsets).
    Rewritten { exits: usize },
    /// Only x29 and x30 are saved: no chain to shorten.
    NoSaves,
    /// Not the entry this module knows, so left alone.
    Unknown,
}

/// Whether code for `isa` is rewritten: arm64's, unless
/// `STITCHWORT_NATIVE_PUSHES` is set.
pub(crate) fn applies(isa: &dyn TargetIsa) -> bool {
    isa.name() == "aarch64" && !stitchwort_core::env_flag::env_flag(PUSHES)
}

const SP: u32 = 31;
/// `stp x29, x30, [sp, #-16]!`
const PUSH_FRAME: u32 = 0xA9BF_7BFD;
/// `stp x29, x30, [sp]`
const STORE_FRAME: u32 = 0xA900_7BFD;
/// `add x29, sp, #0`, and the immediate is at bit 10.
const SET_FP: u32 = 0x9100_03FD;
/// `sub sp, sp, #0` and `add sp, sp, #0`, the immediate at bit 10.
const SUB_SP: u32 = 0xD100_03FF;
const ADD_SP: u32 = 0x9100_03FF;
/// What may come before the entry's saves: return addresses signed without
/// the stack pointer (`paciaz`, `pacibz`), or a branch target (`bti c`).
const BEFORE: [u32; 3] = [0xD503_231F, 0xD503_235F, 0xD503_245F];
/// The largest offset of a pair's load or store.
const MAX_PAIR_OFFSET: u32 = 504;

/// The registers of one 16-byte save.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Save {
    One(u32),
    Two(u32, u32),
}

const FRAME: Save = Save::Two(29, 30);

impl Save {
    /// The save that `word` pushes, if it is a push of callee-saved
    /// registers.
    fn pushed_by(word: u32) -> Option<Save> {
        let saved = |r: u32| (19..=28).contains(&r);
        let (first, second) = (word & 31, word >> 10 & 31);
        [Save::One(first), Save::Two(first, second)]
            .into_iter()
            .find(|save| save.push(16) == word)
            .filter(|_| saved(first))
            .filter(|save| *save == Save::One(first) || saved(second))
    }

    fn registers(self) -> u32 {
        match self {
            Save::One(r) => r,
            Save::Two(r, s) => s << 10 | r,
        }
    }

    /// `op`, one of a pair of opcodes for one register and for two, with
    /// `offset` bytes from the stack pointer in its scaled field.
    fn at(self, one: u32, two: u32, offset: u32) -> u32 {
        let field = match self {
            Save::One(_) => one | (offset / 8) << 10,
            Save::Two(..) => two | (offset / 8) << 15,
        };
        field | SP << 5 | self.registers()
    }

    fn store(self, offset: u32) -> u32 {
        self.at(0xF900_0000, 0xA900_0000, offset)
    }

    fn load(self, offset: u32) -> u32 {
        self.at(0xF940_0000, 0xA940_0000, offset)
    }

    /// The store that first moves the stack pointer down by `by`:
    /// `[sp, #-by]!`.
    fn push(self, by: u32) -> u32 {
        let field = match self {
            Save::One(_) => 0xF800_0C00 | (by.wrapping_neg() & 0x1FF) << 12,
            Save::Two(..) => 0xA980_0000 | ((by / 8).wrapping_neg() & 0x7F) << 15,
        };
        field | SP << 5 | self.registers()
    }

    /// The load that then moves the stack pointer up by `by`: `[sp], #by`.
    fn pop(self, by: u32) -> u32 {
        let field = match self {
            Save::One(_) => 0xF840_0400 | by << 12,
            Save::Two(..) => 0xA8C0_0000 | (by / 8) << 15,
        };
        field | SP << 5 | self.registers()
    }
}

/// An entry of Cranelift's.
struct Entry {
    /// The word its rewritten part starts at.
    start: usize,
    /// The saves from there, in order.
    saves: Vec<Save>,
    /// Whether the first of them is x29 and x30. It isn't where the body's
    /// tail calls need more room for arguments than it was given: x29 and
    /// x30 are first moved down, which stays as it is.
    frame_first: bool,
    /// What the frame has below the saves, in bytes.
    size: u32,
}

/// The entry that `words`, everything before the first block, is, for a
/// stack pointer `fp_offset` bytes below x29.
fn entry(words: &[u32], fp_offset: u32) -> Option<Entry> {
    let immediate = |word: &u32| word >> 10 & 0xFFF;
    let sub_sp = |word: &&u32| **word == SUB_SP | immediate(word) << 10;
    let mut at = usize::from(BEFORE.contains(words.first()?));
    if words.get(at..at + 2)? != [PUSH_FRAME, SET_FP] {
        return None;
    }
    let (mut start, mut saves) = (at, vec![FRAME]);
    at += 2;
    if let Some([room, reload, STORE_FRAME, SET_FP]) = words.get(at..at + 4)
        && let Some(room) = Some(room).filter(sub_sp).map(immediate)
        // `ldr x29, [sp, #room]`, in the form for small offsets or large.
        && [0xF840_0000 | (room & 0xFF) << 12, 0xF940_0000 | (room / 8) << 10]
            [usize::from(room > 255)]
            | SP << 5
            | 29
            == *reload
    {
        at += 4;
        (start, saves) = (at, Vec::new());
    }
    let frame_first = !saves.is_empty();
    let mut below_fp = 0;
    while let Some(save) = words.get(at).copied().and_then(Save::pushed_by) {
        saves.push(save);
        below_fp += 16;
        at += 1;
    }
    let size = words.get(at).filter(sub_sp).map(immediate);
    at += usize::from(size.is_some());
    let size = size.unwrap_or(0);
    (at == words.len() && below_fp + size == fp_offset).then_some(Entry {
        start,
        saves,
        frame_first,
        size,
    })
}

impl Entry {
    /// Whether one move covers the saves and the frame below them: not if a
    /// save would be out of its offsets' reach. The exit always has x29 and
    /// x30 to restore, so it decides for both.
    fn one_move(&self) -> bool {
        let saves = self.saves.len() + usize::from(!self.frame_first);
        self.size > 0 && self.size + 16 * (saves as u32 - 1) <= MAX_PAIR_OFFSET
    }

    /// The words to write from `start`: the saves by one move of the stack
    /// pointer, the frame's own among it if `one_move`.
    fn words(&self) -> Vec<u32> {
        let depth = 16 * self.saves.len() as u32;
        let offsets = (0..depth).step_by(16).rev();
        let mut slots: Vec<(Save, u32)> = self.saves.iter().copied().zip(offsets).collect();
        let mut words = Vec::new();
        let mut below = 0;
        if self.one_move() {
            below = self.size;
            words.push(SUB_SP | (below + depth) << 10);
        } else if let Some((lowest, _)) = slots.pop() {
            words.push(lowest.push(depth));
        }
        // x29 and x30 last, just before x29 is set to point at them.
        if self.frame_first {
            slots.rotate_left(1);
        }
        words.extend(slots.iter().map(|(save, at)| save.store(below + at)));
        if self.frame_first {
            words.push(SET_FP | (below + depth - 16) << 10);
        }
        words
    }

    /// The exit that undoes this entry, as Cranelift writes it and as
    /// rewritten.
    fn exit(&self) -> (Vec<u32>, Vec<u32>) {
        let mut saves = self.saves.clone();
        if !self.frame_first {
            saves.insert(0, FRAME);
        }
        saves.reverse();
        let free = (self.size > 0).then_some(ADD_SP | self.size << 10);
        let mut old: Vec<u32> = free.into_iter().collect();
        old.extend(saves.iter().map(|save| save.pop(16)));
        let depth = 16 * saves.len() as u32;
        let mut slots = saves.iter().zip((0..depth).step_by(16));
        let mut new = Vec::new();
        if self.one_move() {
            new.extend(slots.map(|(save, at)| save.load(self.size + at)));
            new.push(ADD_SP | (self.size + depth) << 10);
        } else {
            new.extend(free);
            let lowest = slots.next().map(|(save, _)| save.pop(depth));
            new.extend(slots.map(|(save, at)| save.load(at)));
            new.extend(lowest);
        }
        (old, new)
    }
}

/// Where a direct branch at word `at` goes, and whether it always does.
fn branch(word: u32, at: usize) -> Option<(usize, bool)> {
    let field = |low: u32, bits: u32| {
        let shift = 32 - bits;
        ((word >> low << shift) as i32 >> shift) as isize
    };
    let (offset, always) = if word >> 26 == 0b000101 {
        (field(0, 26), true)
    } else if word >> 24 == 0b0101_0100 || word >> 25 & 0x3F == 0b01_1010 {
        // `b.cond`; `cbz` and `cbnz`.
        (field(5, 19), false)
    } else if word >> 25 & 0x3F == 0b01_1011 {
        // `tbz` and `tbnz`.
        (field(5, 14), false)
    } else {
        return None;
    };
    at.checked_add_signed(offset).map(|to| (to, always))
}

/// Whether nothing runs on past `word`: a return, a jump to a register, or
/// a trap (`udf`). A call to a register does.
fn ends(word: u32) -> bool {
    let to_register = word >> 25 == 0b110_1011;
    let call = word >> 21 & 1 == 1;
    (to_register && !call) || word >> 16 == 0
}

/// Where `exit` stands in `words`, in the blocks that start at `starts`
/// (sorted). Each block is stepped through as it runs, over the branches
/// inside it, so only instructions are compared, never data between them.
fn exits(words: &[u32], starts: &[usize], exit: &[u32]) -> Vec<usize> {
    let mut found = Vec::new();
    let mut targets: Vec<usize> = Vec::new();
    for (i, &start) in starts.iter().enumerate() {
        let end = starts.get(i + 1).map_or(words.len(), |&next| next);
        let end = end.min(words.len());
        targets.clear();
        let mut at = start;
        while at < end {
            let after = at + exit.len();
            if after <= end
                && words[at..after] == *exit
                && !targets.iter().any(|t| (at + 1..after).contains(t))
            {
                found.push(at);
                at = after;
                continue;
            }
            let mut stops = ends(words[at]);
            if let Some((to, always)) = branch(words[at], at) {
                stops = always;
                if at < to && to < end {
                    targets.push(to);
                }
            }
            at = if stops {
                // On at the nearest place something jumped to.
                let next = targets.iter().copied().filter(|t| *t > at).min();
                next.unwrap_or(end)
            } else {
                at + 1
            };
        }
    }
    found
}

/// `compiled`'s machine code, compiled for arm64 with
/// `machine_code_cfg_info` on, with the stack pointer moved once in its
/// entry and in each exit where they are as Cranelift writes them (the
/// module's doc), and what was done.
pub fn finished(compiled: &CompiledCode) -> (Vec<u8>, Outcome) {
    let mut code = compiled.code_buffer().to_vec();
    let mut starts: Vec<usize> = compiled.bb_starts.iter().map(|s| *s as usize / 4).collect();
    starts.sort_unstable();
    let words: Vec<u32> = code
        .as_chunks()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect();
    let known = (|| {
        let before = words.get(..*starts.first()?)?;
        entry(before, compiled.buffer.frame_layout()?.frame_to_fp_offset)
    })();
    let Some(entry) = known else {
        return (code, Outcome::Unknown);
    };
    if entry.saves.len() == usize::from(entry.frame_first) {
        return (code, Outcome::NoSaves);
    }
    let mut write = |at: usize, new: &[u32]| {
        let bytes = new.iter().flat_map(|word| word.to_le_bytes());
        for (to, byte) in code[at * 4..].iter_mut().zip(bytes) {
            *to = byte;
        }
    };
    write(entry.start, &entry.words());
    let (old, new) = entry.exit();
    let exits = exits(&words, &starts, &old);
    for &at in &exits {
        write(at, &new);
    }
    let exits = exits.len();
    (code, Outcome::Rewritten { exits })
}

#[cfg(test)]
mod tests {
    use super::*;

    const EXIT: [u32; 2] = [0xA8C1_4FF4, 0xA8C1_7BFD];
    const RET: u32 = 0xD65F_03C0;
    const NOP: u32 = 0xD503_201F;

    /// `exits` of a function whose blocks start at `starts`.
    fn found(words: &[&[u32]], starts: &[usize]) -> Vec<usize> {
        exits(&words.concat(), starts, &EXIT)
    }

    #[test]
    fn an_exit_is_found_only_where_code_runs() {
        assert_eq!(found(&[&[NOP], &EXIT, &[RET]], &[0]), [1]);
        // Data after a jump through a table (`br x8`), and after a return.
        assert!(found(&[&[0xD61F_0100], &EXIT, &[RET]], &[0]).is_empty());
        assert!(found(&[&[RET], &EXIT, &[RET]], &[0]).is_empty());
        // The block after the table.
        assert_eq!(found(&[&[0xD61F_0100], &EXIT, &EXIT], &[0, 3]), [3]);
        // Data a branch goes over (`b +12`), and what follows it.
        assert_eq!(found(&[&[0x1400_0003], &EXIT, &EXIT], &[0]), [3]);
        // A trap that a branch goes over (`b.eq +8`).
        assert_eq!(found(&[&[0x5400_0040, 0xC11F], &EXIT], &[0]), [2]);
        // A call to a register runs on (`blr x8`).
        assert_eq!(found(&[&[0xD63F_0100], &EXIT], &[0]), [1]);
    }

    #[test]
    fn an_exit_entered_part_way_is_left_alone() {
        // A block that starts inside it.
        assert!(found(&[&[NOP], &EXIT, &[RET]], &[0, 2]).is_empty());
        // A branch to its second instruction (`cbz x0, +8`).
        assert!(found(&[&[0xB400_0040], &EXIT, &[RET]], &[0]).is_empty());
        // Cut short by the end of the code.
        assert!(found(&[&[NOP], &EXIT[..1]], &[0]).is_empty());
    }

    /// The entry's frame must be the one the layout gives, and all there is
    /// before the first block.
    #[test]
    fn an_entry_of_another_size_is_unknown() {
        let words = [
            PUSH_FRAME,
            SET_FP,
            Save::Two(19, 20).push(16),
            SUB_SP | 32 << 10,
        ];
        assert!(entry(&words, 48).is_some());
        assert!(entry(&words, 64).is_none());
        assert!(entry(&words[..3], 48).is_none());
        assert!(entry(&[&words[..], &[NOP]].concat(), 48).is_none());
        // `stp d8, d9, [sp, #-16]!` among the saves.
        let vectors = [PUSH_FRAME, SET_FP, words[2], 0x6DBF_27E8];
        assert!(entry(&vectors, 32).is_none());
    }
}
