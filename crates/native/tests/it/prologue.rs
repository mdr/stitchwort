//! Entries and exits that move the stack pointer once on arm64
//! (`stitchwort_native::prologue`, SW-7466): each does what Cranelift's own
//! does, on a symbolic machine; and Cranelift still writes them the way the
//! rewrite knows, so that an upgrade can't lose the speed in silence.

use std::collections::BTreeMap;

use cranelift_codegen::Context;
use cranelift_codegen::ir::{
    self, AbiParam, InstBuilder, MemFlagsData, Signature, StackSlotData, StackSlotKind,
    UserFuncName, types,
};
use cranelift_codegen::isa::{CallConv, lookup_by_name};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use stitchwort_native::prologue::{Outcome, finished};

/// What a register or a word of memory holds: a register's value at the
/// start, or (`SP`) an address so far from the stack pointer's.
type Value = (u32, i64);
const SP: u32 = 31;
/// Memory as it was, at an address relative to the stack pointer.
const MEMORY: u32 = 32;

#[derive(Default, PartialEq, Debug)]
struct Machine {
    sp: i64,
    registers: BTreeMap<u32, Value>,
    memory: BTreeMap<i64, Value>,
}

impl Machine {
    /// Runs `word`: a load or store of 64-bit registers by the stack
    /// pointer, or the stack pointer plus a constant. Nothing else belongs
    /// in a rewritten stretch.
    fn run(&mut self, word: u32) {
        let signed = |low: u32, bits: u32| {
            let shift = 32 - bits;
            i64::from((word >> low << shift) as i32 >> shift)
        };
        let base = word >> 5 & 31;
        assert_eq!(base, SP, "{word:#010x} isn't by the stack pointer");
        let (first, second) = (word & 31, word >> 10 & 31);
        if matches!(word >> 24, 0x91 | 0xD1) && word >> 22 & 1 == 0 {
            let by = i64::from(word >> 10 & 0xFFF);
            let to = self.sp + if word >> 24 == 0x91 { by } else { -by };
            if first == SP {
                self.sp = to;
                self.check_aligned(word);
            } else {
                self.registers.insert(first, (SP, to));
            }
            return;
        }
        // (registers, a load, moves first, moves after, offset)
        let (registers, load, pre, post, offset) = match word >> 22 {
            0x2A6 | 0x2A7 => (2, word >> 22 & 1 == 1, true, false, signed(15, 7) * 8),
            0x2A4 | 0x2A5 => (2, word >> 22 & 1 == 1, false, false, signed(15, 7) * 8),
            0x2A2 | 0x2A3 => (2, word >> 22 & 1 == 1, false, true, signed(15, 7) * 8),
            0x3E4 | 0x3E5 => {
                let offset = i64::from(word >> 10 & 0xFFF) * 8;
                (1, word >> 22 & 1 == 1, false, false, offset)
            }
            0x3E0 | 0x3E1 if word >> 21 & 1 == 0 && word >> 10 & 1 == 1 => {
                let pre = word >> 11 & 1 == 1;
                (1, word >> 22 & 1 == 1, pre, !pre, signed(12, 9))
            }
            _ => panic!("{word:#010x} isn't expected in a rewritten stretch"),
        };
        let at = if post { self.sp } else { self.sp + offset };
        if pre {
            self.sp = at;
        }
        // A signal handler may write over anything below.
        assert!(at >= self.sp, "{word:#010x} reaches below the stack");
        for (i, register) in [first, second][..registers].iter().enumerate() {
            let at = at + 8 * i as i64;
            if load {
                let value = self.memory.get(&at).copied().unwrap_or((MEMORY, at));
                self.registers.insert(*register, value);
            } else {
                let value = self.registers.get(register).copied();
                self.memory.insert(at, value.unwrap_or((*register, 0)));
            }
        }
        if post {
            self.sp += offset;
        }
        self.check_aligned(word);
    }

    /// Arm64 faults on a load or store by a stack pointer that isn't a
    /// multiple of 16.
    fn check_aligned(&self, word: u32) {
        assert_eq!(self.sp % 16, 0, "{word:#010x} leaves sp unaligned");
    }
}

fn words(code: &[u8]) -> Vec<u32> {
    code.as_chunks()
        .0
        .iter()
        .map(|word| u32::from_le_bytes(*word))
        .collect()
}

/// Checks every stretch in which `after` differs from `before`: both leave
/// the same registers, stack pointer and memory. Gives how many there are.
fn same_stretches(name: &str, before: &[u8], after: &[u8]) -> usize {
    assert_eq!(before.len(), after.len(), "{name}");
    let (before, after) = (words(before), words(after));
    let differs = |i: usize| before.get(i) != after.get(i);
    let (mut i, mut stretches) = (0, 0);
    while i < before.len() {
        if !differs(i) {
            i += 1;
            continue;
        }
        let mut end = i;
        // An instruction may be the same by chance inside a stretch; one
        // that isn't by the stack pointer, such as a return, ends it.
        let by_sp = |i: usize| before.get(i).is_some_and(|w| w >> 5 & 31 == SP);
        while differs(end) || (differs(end + 1) && by_sp(end)) {
            end += 1;
        }
        let run = |words: &[u32]| {
            let mut machine = Machine::default();
            words.iter().for_each(|word| machine.run(*word));
            machine
        };
        assert_eq!(
            run(&before[i..end]),
            run(&after[i..end]),
            "{name}, instructions {i} to {end}: {:x?} became {:x?}",
            &before[i..end],
            &after[i..end],
        );
        stretches += 1;
        i = end;
    }
    stretches
}

/// How many pushes in a row `code` starts with, after what sets up x29 and
/// makes room for a tail call.
fn pushes_left(code: &[u8]) -> usize {
    let words = words(code);
    let push = |w: &u32| w & 0xFFFF_83E0 == 0xA9BF_03E0 || w & 0xFFFF_FFE0 == 0xF81F_0FE0;
    (0..words.len().min(12))
        .map(|i| words[i..].iter().take_while(|w| push(w)).count())
        .max()
        .unwrap_or(0)
}

/// A function to compile for arm64 as `n1` does, whose entry and exits take
/// each form.
#[derive(Clone, Copy)]
struct Shape {
    convention: CallConv,
    /// Whether return addresses are signed.
    signed: bool,
    /// Values live across a call, which take a register each to save.
    live: usize,
    /// Bytes of stack slot.
    slot: u32,
    /// Arguments to a tail call, or a return.
    tail: Option<usize>,
}

/// Cranelift's code for `shape` and what [`finished`] makes of it. It has
/// two exits, one of them in a cold block.
fn compiled(shape: &Shape) -> (Vec<u8>, Vec<u8>, Outcome) {
    let mut flags = settings::builder();
    for (name, value) in [
        ("opt_level", "speed"),
        ("preserve_frame_pointers", "true"),
        ("enable_pinned_reg", "true"),
        ("enable_probestack", "true"),
        ("probestack_strategy", "inline"),
        ("probestack_size_log2", "12"),
        ("machine_code_cfg_info", "true"),
    ] {
        flags.set(name, value).unwrap();
    }
    let mut isa = lookup_by_name("aarch64-apple-darwin").unwrap();
    if shape.signed {
        // As `cranelift_native` sets it on a Mac.
        isa.enable("sign_return_address").unwrap();
        isa.enable("sign_return_address_with_bkey").unwrap();
    }
    let isa = isa.finish(settings::Flags::new(flags)).unwrap();
    let signature = |convention: CallConv, params: usize| {
        let mut signature = Signature::new(convention);
        let word = AbiParam::new(types::I64);
        signature.params.extend(vec![word; params]);
        signature.returns.push(word);
        signature
    };
    let mut func =
        ir::Function::with_name_signature(UserFuncName::default(), signature(shape.convention, 2));
    let mut builder_context = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut func, &mut builder_context);
        let [entry, usual, cold] = [(); 3].map(|()| b.create_block());
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let slot = (shape.slot > 0).then(|| {
            let data = StackSlotData::new(StackSlotKind::ExplicitSlot, shape.slot, 3);
            b.create_sized_stack_slot(data)
        });
        let (x, callee) = (b.block_params(entry)[0], b.block_params(entry)[1]);
        let flags = MemFlagsData::trusted();
        let live: Vec<_> = (0..shape.live)
            .map(|i| b.ins().load(types::I64, flags, x, 8 * i as i32))
            .collect();
        if let Some(slot) = slot {
            b.ins().stack_store(isa.pointer_type(), x, slot, 0);
        }
        let one = b.import_signature(signature(CallConv::Tail, 1));
        let call = b.ins().call_indirect(one, callee, &[x]);
        let mut sum = b.inst_results(call)[0];
        for value in live {
            sum = b.ins().iadd(sum, value);
        }
        if let Some(slot) = slot {
            let kept = b.ins().stack_load(isa.pointer_type(), types::I64, slot, 0);
            sum = b.ins().iadd(sum, kept);
        }
        b.set_cold_block(cold);
        b.ins().brif(sum, usual, &[], cold, &[]);
        b.switch_to_block(cold);
        b.ins().return_(&[sum]);
        b.switch_to_block(usual);
        if let Some(arguments) = shape.tail {
            let wide = b.import_signature(signature(CallConv::Tail, arguments));
            b.ins()
                .return_call_indirect(wide, callee, &vec![sum; arguments]);
        } else {
            let twice = b.ins().iadd(sum, sum);
            b.ins().return_(&[twice]);
        }
        b.seal_all_blocks();
        b.finalize(isa.frontend_config());
    }
    let mut context = Context::for_function(func);
    let code = context.compile(&*isa, &mut Default::default()).unwrap();
    let (after, outcome) = finished(code);
    (code.code_buffer().to_vec(), after, outcome)
}

/// Cranelift's entries and exits are the ones the rewrite knows: saves of
/// every number of registers, frames that one move covers and larger ones,
/// and room for a tail call's arguments. If this fails after an upgrade of
/// Cranelift, look at what its `gen_clobber_save` writes now: if it moves
/// the stack pointer once itself, `prologue` can go; if it only changed its
/// pattern, `prologue` must follow, or call-heavy programs run nearly twice
/// slower on Apple's cores.
#[test]
fn cranelift_still_writes_the_entries_and_exits_the_rewrite_knows() {
    for live in 1..=9 {
        for slot in [0, 16, 368, 400, 448, 480, 512, 1024, 3800] {
            for (tail, signed) in [
                (None, true),
                (None, false),
                (Some(1), false),
                (Some(12), true),
                (Some(60), false),
            ] {
                let shape = Shape {
                    convention: CallConv::Tail,
                    signed,
                    live,
                    slot,
                    tail,
                };
                let name =
                    format!("{live} live, {slot} bytes, tail call {tail:?}, signed: {signed}");
                let (before, after, outcome) = compiled(&shape);
                // Past a page, it is probed.
                if slot == 3800 && tail == Some(60) {
                    assert_eq!(outcome, Outcome::Unknown, "{name}");
                    assert_eq!(before, after, "{name}");
                    continue;
                }
                assert_eq!(outcome, Outcome::Rewritten { exits: 2 }, "{name}");
                assert!(pushes_left(&after) < 2, "{name}: {:x?}", words(&after));
                let stretches = same_stretches(&name, &before, &after);
                assert!((2..=3).contains(&stretches), "{name}: {stretches}");
            }
        }
    }
}

/// What the rewrite doesn't know, it leaves alone: a frame of a page or
/// more, whose stack is probed, and a function of the host's convention
/// that signs its return address with the stack pointer, as the runtime's
/// ways into native code do.
#[test]
fn other_entries_are_left_alone() {
    let plain = Shape {
        convention: CallConv::Tail,
        signed: true,
        live: 6,
        slot: 16,
        tail: None,
    };
    let host = CallConv::AppleAarch64;
    let large = [4096, 5000, 20_000].map(|slot| Shape { slot, ..plain });
    let shapes = large.into_iter().chain([Shape {
        convention: host,
        ..plain
    }]);
    for shape in shapes {
        let (before, after, outcome) = compiled(&shape);
        assert_eq!(outcome, Outcome::Unknown, "{}", shape.slot);
        assert_eq!(before, after, "{}", shape.slot);
    }
    let nothing_live = Shape {
        live: 0,
        slot: 0,
        ..plain
    };
    let (before, after, outcome) = compiled(&nothing_live);
    assert_eq!((before, outcome), (after, Outcome::NoSaves));
}

/// Programs as `build --native` compiles them, with the rewrite and
/// without.
#[cfg(target_arch = "aarch64")]
mod programs {
    use super::*;
    use crate::common::*;
    use object::{Object as _, ObjectSection as _, ObjectSymbol as _};
    use stitchwort_driver::driver::with_stack;
    use stitchwort_native::n1::Options;
    use stitchwort_rt::Program;

    /// The code of each function of `program`'s object, by symbol.
    fn functions(program: &Program) -> BTreeMap<String, Vec<u8>> {
        let image = stitchwort_rt::code::compile(program);
        let options = Options {
            trace_refcounts: false,
            count_bodies: false,
            pc_map: false,
            number_words: false,
        };
        let limits = stitchwort_rt::Limits::from_core(Default::default());
        let compiled =
            stitchwort_native::aot::compile_object(program, &image, options, &limits, None)
                .expect("compiles");
        let bytes = compiled.object.write().expect("writes");
        let file = object::File::parse(&*bytes).expect("parses");
        let text = file
            .sections()
            .find(|s| s.kind() == object::SectionKind::Text)
            .expect("a text section");
        let (start, code) = (text.address(), text.data().expect("its code"));
        let mut symbols: Vec<(u64, String)> = file
            .symbols()
            .filter(|s| s.section_index() == Some(text.index()))
            .map(|s| (s.address() - start, s.name().expect("a name").to_string()))
            .filter(|(_, name)| !name.starts_with("ltmp"))
            .collect();
        symbols.sort();
        let ends = symbols.iter().skip(1).map(|s| s.0 as usize);
        let ends: Vec<usize> = ends.chain([code.len()]).collect();
        symbols
            .iter()
            .zip(ends)
            .map(|((at, name), end)| (name.clone(), code[*at as usize..end].to_vec()))
            .collect()
    }

    fn set_pushes(value: &str) {
        // SAFETY: nextest runs each test in a process of its own, so no
        // other thread reads the environment while it is set.
        #[allow(unsafe_code)]
        unsafe {
            std::env::set_var("STITCHWORT_NATIVE_PUSHES", value);
        }
    }

    #[test]
    fn every_rewritten_stretch_of_real_programs_does_what_cranelifts_does() {
        let mut sources: Vec<(String, String)> = ["effects.sw", "closures.sw", "set_nat.sw"]
            .map(|name| (name.to_string(), bench(name)))
            .into();
        sources.extend(
            crate::n2b::tail_shapes()
                .into_iter()
                .map(|(name, source)| (name.to_string(), source.replace("{N}", "10"))),
        );
        let (mut all, mut rewritten, mut stretches) = (0, 0, 0);
        for (name, source) in sources {
            let (before, after) = with_stack(STACK, move || {
                let (program, _) = lowered(&source);
                set_pushes("1");
                let before = functions(&program);
                set_pushes("0");
                (before, functions(&program))
            });
            assert!(before.keys().eq(after.keys()), "{name}");
            for (symbol, before) in &before {
                let after = &after[symbol];
                let what = format!("{name}: {symbol}");
                let found = same_stretches(&what, before, after);
                if found == 0 {
                    println!("left alone: {what}, {} instructions", before.len() / 4);
                }
                all += 1;
                rewritten += usize::from(found > 0);
                stretches += found;
                // The ones left alone have no chain, or are the runtime's
                // ways in.
                assert!(
                    pushes_left(after) < 2 || symbol.contains("sw_cross_"),
                    "{what} still has a chain of pushes: {:x?}",
                    words(after).iter().take(16).collect::<Vec<_>>()
                );
            }
        }
        println!("{rewritten} of {all} functions rewritten, {stretches} stretches");
        assert!(rewritten * 10 > all * 7, "{rewritten} of {all} rewritten");
        assert!(stretches > 2 * rewritten, "{stretches} of {rewritten}");
    }

    /// A body of more than a page of frame, whose stack is probed and whose
    /// entry is left alone, runs among rewritten ones.
    #[test]
    fn a_probed_frame_runs_among_rewritten_ones() {
        let source = crate::n2b::wide_recursion(100, 50);
        agrees(&source);
        let (before, after) = with_stack(STACK, move || {
            let (program, _) = lowered(&source);
            set_pushes("1");
            let before = functions(&program);
            set_pushes("0");
            (before, functions(&program))
        });
        // The probe is a store of nothing a page down: `sub sp, sp, #1,
        // lsl #12`, then `stur wzr, [sp]`.
        let probed = |code: &Vec<u8>| {
            words(code)
                .windows(2)
                .any(|w| w == [0xD140_07FF, 0xB800_03FF])
        };
        let (probed, others): (Vec<_>, Vec<_>) = before.iter().partition(|(_, code)| probed(code));
        assert!(
            probed.iter().any(|(_, code)| pushes_left(code) >= 2),
            "no frame of over a page saves registers"
        );
        assert!(probed.iter().all(|(name, code)| after[*name] == **code));
        assert!(others.iter().any(|(name, code)| after[*name] != **code));
    }
}
