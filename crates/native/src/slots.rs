//! Which stack slots of a function might be read before they are written.
//!
//! In Cranelift's IR such a read gives whatever the memory holds. In C it is
//! undefined, so [`crate::c_backend`] marks these slots as written at the
//! start. It doesn't mark the others, because that keeps clang from holding
//! them in registers (measured: up to a tenth of a program's time).
//!
//! A forward analysis over the blocks: at each point, the bytes of every slot
//! that all paths there have written. A runtime function given a slot's
//! address may write any of it, and clang, which can't see that function, has
//! to assume so; after that call nothing in the slot is undefined. Where an
//! address goes somewhere this doesn't follow, the slot must be all written
//! by then, or it is marked.

use std::collections::{BTreeMap, BTreeSet};

use cranelift_codegen::flowgraph::ControlFlowGraph;
use cranelift_codegen::ir::{
    Block, FuncRef, Function, Inst, InstructionData, Opcode, StackSlot, Value,
};

/// One bit for each byte of each slot.
type Bytes = Vec<u64>;

/// The slots of `func` that might be read before they are written.
/// `opaque`: whether clang can't see the body of the function called.
pub(crate) fn unfilled(func: &Function, opaque: &dyn Fn(FuncRef) -> bool) -> BTreeSet<StackSlot> {
    let mut starts = BTreeMap::new();
    let mut total = 0usize;
    for (slot, data) in func.sized_stack_slots.iter() {
        starts.insert(slot, (total, data.size as usize));
        total += data.size as usize;
    }
    let mut slots = Slots {
        func,
        opaque,
        starts,
        addresses: BTreeMap::new(),
        marked: BTreeSet::new(),
    };
    if total == 0 {
        return slots.marked;
    }
    slots.find_addresses();
    let cfg = ControlFlowGraph::with_function(func);
    let words = total.div_ceil(64);
    let Some(entry) = func.layout.entry_block() else {
        return slots.marked;
    };
    // What is written on entry to each block reached so far; it only shrinks.
    let mut before: BTreeMap<Block, Bytes> = BTreeMap::from([(entry, vec![0; words])]);
    let mut waiting = BTreeSet::from([entry]);
    while let Some(block) = waiting.pop_first() {
        let mut written = before[&block].clone();
        for inst in func.layout.block_insts(block) {
            slots.step(inst, &mut written, false);
        }
        for next in cfg.succ_iter(block) {
            let changed = match before.get_mut(&next) {
                None => {
                    before.insert(next, written.clone());
                    true
                }
                Some(old) => {
                    let mut changed = false;
                    for (old, new) in old.iter_mut().zip(&written) {
                        changed |= *old & !new != 0;
                        *old &= new;
                    }
                    changed
                }
            };
            if changed {
                waiting.insert(next);
            }
        }
    }
    for (block, mut written) in before {
        for inst in func.layout.block_insts(block) {
            slots.step(inst, &mut written, true);
        }
    }
    slots.marked
}

struct Slots<'a> {
    func: &'a Function,
    opaque: &'a dyn Fn(FuncRef) -> bool,
    /// Where each slot's bytes begin, and how many there are.
    starts: BTreeMap<StackSlot, (usize, usize)>,
    /// The values known to be a place in a slot.
    addresses: BTreeMap<Value, (StackSlot, i64)>,
    marked: BTreeSet<StackSlot>,
}

impl Slots<'_> {
    /// `stack_addr`s, and those with a constant added. One made from an
    /// address laid out after it isn't found; `step` then takes that address
    /// to have gone somewhere unknown.
    fn find_addresses(&mut self) {
        let dfg = &self.func.dfg;
        for block in self.func.layout.blocks() {
            for inst in self.func.layout.block_insts(block) {
                let place = match dfg.insts[inst] {
                    InstructionData::StackAddr {
                        stack_slot, offset, ..
                    } => Some((stack_slot, i64::from(i32::from(offset)))),
                    _ => self.moved(inst),
                };
                if let Some(place) = place {
                    self.addresses.insert(dfg.first_result(inst), place);
                }
            }
        }
    }

    /// The place `inst` computes by adding a constant to another.
    fn moved(&self, inst: Inst) -> Option<(StackSlot, i64)> {
        let InstructionData::Binary {
            opcode: Opcode::Iadd,
            args: [a, b],
        } = self.func.dfg.insts[inst]
        else {
            return None;
        };
        let (base, by) = match self.place(a) {
            Some(base) => (base, self.constant(b)?),
            None => (self.place(b)?, self.constant(a)?),
        };
        Some((base.0, base.1.checked_add(by)?))
    }

    fn constant(&self, v: Value) -> Option<i64> {
        let dfg = &self.func.dfg;
        let inst = dfg.value_def(dfg.resolve_aliases(v)).inst()?;
        match dfg.insts[inst] {
            InstructionData::UnaryImm {
                opcode: Opcode::Iconst,
                imm,
            } => Some(imm.bits()),
            _ => None,
        }
    }

    fn place(&self, v: Value) -> Option<(StackSlot, i64)> {
        self.addresses
            .get(&self.func.dfg.resolve_aliases(v))
            .copied()
    }

    /// The bits of `size` bytes at `place`, if they are all in the slot.
    fn range(&self, place: (StackSlot, i64), size: u32) -> Option<std::ops::Range<usize>> {
        let (start, length) = self.starts[&place.0];
        let at = usize::try_from(place.1).ok()?;
        let end = at.checked_add(size as usize)?;
        (end <= length).then_some(start + at..start + end)
    }

    /// What `inst` does to `written`; with `mark`, notes the slots it needs
    /// written that might not be.
    fn step(&mut self, inst: Inst, written: &mut Bytes, mark: bool) {
        let dfg = &self.func.dfg;
        let data = dfg.insts[inst];
        // An address used as anything but an address.
        let mut loose: Vec<Value> = Vec::new();
        match data {
            InstructionData::StackAddr { .. } => {}
            InstructionData::Load {
                opcode,
                arg,
                offset,
                ..
            } => {
                if let Some((slot, at)) = self.place(arg) {
                    let size = match opcode {
                        Opcode::Uload8 | Opcode::Sload8 => 1,
                        Opcode::Uload16 | Opcode::Sload16 => 2,
                        Opcode::Uload32 | Opcode::Sload32 => 4,
                        _ => dfg.value_type(dfg.first_result(inst)).bytes(),
                    };
                    let range = self.range((slot, at + i64::from(i32::from(offset))), size);
                    if mark && !range.is_some_and(|range| all(written, range)) {
                        self.marked.insert(slot);
                    }
                }
            }
            InstructionData::Store {
                opcode,
                args: [value, to],
                offset,
                ..
            } => {
                loose.push(value);
                if let Some((slot, at)) = self.place(to) {
                    let size = match opcode {
                        Opcode::Istore8 => 1,
                        Opcode::Istore16 => 2,
                        Opcode::Istore32 => 4,
                        _ => dfg.value_type(value).bytes(),
                    };
                    match self.range((slot, at + i64::from(i32::from(offset))), size) {
                        Some(range) => fill(written, range),
                        None if mark => {
                            self.marked.insert(slot);
                        }
                        None => {}
                    }
                }
            }
            InstructionData::Call { func_ref, .. } if (self.opaque)(func_ref) => {
                for &arg in dfg.inst_args(inst) {
                    if let Some((slot, _)) = self.place(arg) {
                        let (start, length) = self.starts[&slot];
                        fill(written, start..start + length);
                    }
                }
            }
            // Followed, unless its base was laid out after it.
            _ if (dfg.inst_results(inst).iter()).any(|r| self.addresses.contains_key(r)) => {}
            _ => loose.extend(dfg.inst_values(inst)),
        }
        if mark {
            for value in loose {
                if let Some((slot, _)) = self.place(value) {
                    let (start, length) = self.starts[&slot];
                    if !all(written, start..start + length) {
                        self.marked.insert(slot);
                    }
                }
            }
        }
    }
}

fn fill(bytes: &mut Bytes, range: std::ops::Range<usize>) {
    for bit in range {
        bytes[bit / 64] |= 1 << (bit % 64);
    }
}

fn all(bytes: &Bytes, mut range: std::ops::Range<usize>) -> bool {
    range.all(|bit| bytes[bit / 64] & (1 << (bit % 64)) != 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_codegen::ir::{
        AbiParam, InstBuilder, MemFlagsData, Signature, StackSlotData, StackSlotKind, types::I64,
    };
    use cranelift_codegen::isa::CallConv;
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

    /// Whether the one 16-byte slot of the function `body` builds is marked.
    /// `body` is given the slot's address and a parameter.
    fn marked(body: impl FnOnce(&mut FunctionBuilder, StackSlot, Value, Value)) -> bool {
        let mut func = Function::new();
        func.signature = Signature::new(CallConv::Tail);
        func.signature.params.push(AbiParam::new(I64));
        let mut context = FunctionBuilderContext::new();
        let mut b = FunctionBuilder::new(&mut func, &mut context);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let slot =
            b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
        let at = b.ins().stack_addr(I64, slot, 0);
        let param = b.block_params(entry)[0];
        body(&mut b, slot, at, param);
        b.ins().return_(&[]);
        b.seal_all_blocks();
        let isa = crate::n1::host_isa(true).expect("this machine's");
        b.finalize(isa.frontend_config());
        !unfilled(&func, &|_| true).is_empty()
    }

    const MEMORY: MemFlagsData = MemFlagsData::trusted();

    #[test]
    fn a_slot_is_marked_unless_every_path_writes_what_is_read() {
        assert!(!marked(|b, _, at, x| {
            b.ins().store(MEMORY, x, at, 8);
            b.ins().load(I64, MEMORY, at, 8);
        }));
        assert!(marked(|b, _, at, x| {
            b.ins().store(MEMORY, x, at, 0);
            b.ins().load(I64, MEMORY, at, 8);
        }));
        // Written on one side of a branch only, and on both.
        for both in [false, true] {
            let half = marked(|b, _, at, x| {
                let [yes, no, after] = [(); 3].map(|()| b.create_block());
                b.ins().brif(x, yes, &[], no, &[]);
                b.switch_to_block(yes);
                b.ins().store(MEMORY, x, at, 0);
                b.ins().jump(after, &[]);
                b.switch_to_block(no);
                if both {
                    b.ins().store(MEMORY, x, at, 0);
                }
                b.ins().jump(after, &[]);
                b.switch_to_block(after);
                b.ins().load(I64, MEMORY, at, 0);
            });
            assert_eq!(half, !both);
        }
    }

    #[test]
    fn an_address_that_goes_somewhere_unknown_needs_the_slot_written() {
        let leaks = |first: bool| {
            marked(move |b, _, at, x| {
                if first {
                    b.ins().store(MEMORY, x, at, 0);
                    b.ins().store(MEMORY, x, at, 8);
                }
                b.ins().store(MEMORY, at, x, 0);
            })
        };
        assert!(leaks(false));
        assert!(!leaks(true));
    }

    /// The blocks aren't laid out in the order they run in.
    #[test]
    fn an_address_made_from_one_laid_out_later_is_not_followed() {
        assert!(marked(|b, slot, _, _| {
            let entry = b.current_block().expect("in the entry");
            let [middle, late] = [(); 2].map(|()| b.create_block());
            b.ins().jump(late, &[]);
            b.insert_block_after(middle, entry);
            b.switch_to_block(late);
            let at = b.ins().stack_addr(I64, slot, 0);
            b.ins().jump(middle, &[]);
            b.switch_to_block(middle);
            let next = b.ins().iadd_imm_s(at, 8);
            b.ins().load(I64, MEMORY, next, 0);
        }));
    }
}
