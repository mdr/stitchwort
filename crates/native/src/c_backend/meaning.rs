//! The C means what the IR means: small functions, compiled by Cranelift's
//! JIT and through C by clang, give the same results on many pairs of words.
//! Each kind of instruction the emitter writes is in one of them, but for
//! traps that fire, which are read in the C.

use super::*;
use cranelift_codegen::ir::types::{F64, I8, I16, I32, I64};
use cranelift_codegen::ir::{
    AbiParam, FuncRef, GlobalValue, InstBuilder, MemFlagsData, SigRef, Signature, StackSlotData,
    StackSlotKind, TrapCode,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch};
use cranelift_module::default_libcall_names;

use crate::clang::{Build, Clang};

const MEMORY: MemFlagsData = MemFlagsData::new();

/// The words a `wide` body takes: more than there are registers for.
const WIDE: usize = 12;

/// Bodies the cases call, in the convention of ours that `swiftcall` stands
/// for, and data they read.
#[derive(Clone, Copy)]
struct Bodies {
    /// Takes one word, and more steps the larger it is.
    step: FuncId,
    /// Takes [`WIDE`] words, each of which matters by its place.
    wide: FuncId,
    /// Tail-calls `wide` with its own words in reverse, by name and through a
    /// pointer.
    reversed: FuncId,
    reversed_by_pointer: FuncId,
    /// Takes two words and tail-calls `wide`.
    widened: FuncId,
    /// Gives the step counter from before and after a call that takes steps.
    counted: FuncId,
    data: DataId,
}

/// A case's function being built, and the bodies as it names them.
struct Case<'a, 'b> {
    b: &'a mut FunctionBuilder<'b>,
    step: FuncRef,
    wide: FuncRef,
    reversed: FuncRef,
    reversed_by_pointer: FuncRef,
    widened: FuncRef,
    counted: FuncRef,
    wide_signature: SigRef,
    narrow_signature: SigRef,
    data: GlobalValue,
}

type Make = Box<dyn Fn(&mut Case, Value, Value) -> Value>;

fn body_signature(words: usize) -> Signature {
    let mut signature = Signature::new(CallConv::Tail);
    signature.params.extend(vec![AbiParam::new(I64); words]);
    signature.returns.extend([AbiParam::new(I64); 3]);
    signature
}

/// Defines `id` as what `make` builds from the parameters.
fn define(
    module: &mut dyn Module,
    id: FuncId,
    signature: Signature,
    make: impl FnOnce(&mut dyn Module, &mut FunctionBuilder, Vec<Value>),
) {
    let mut context = module.make_context();
    context.func.signature = signature;
    context.func.name = ir::UserFuncName::user(0, id.as_u32());
    let mut builder_context = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut context.func, &mut builder_context);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let params = b.block_params(entry).to_vec();
    make(module, &mut b, params);
    b.seal_all_blocks();
    b.finalize(module.target_config());
    module.define_function(id, &mut context).expect("defines");
}

fn define_bodies(module: &mut dyn Module) -> Bodies {
    let mut declare = |name: &str, words| {
        module
            .declare_function(name, Linkage::Local, &body_signature(words))
            .expect("declares")
    };
    let step = declare("step", 1);
    let [wide, reversed, reversed_by_pointer] =
        ["wide", "reversed", "reversed_by_pointer"].map(|name| declare(name, WIDE));
    let widened = declare("widened", 2);
    let counted = declare("counted", 1);
    // Calls itself twice, so that clang can't inline it and see the counter
    // change.
    define(module, step, body_signature(1), |module, b, p| {
        let left = b.ins().get_pinned_reg(I64);
        let left = b.ins().iadd_imm_s(left, -1);
        b.ins().set_pinned_reg(left);
        let [more, end] = [(); 2].map(|()| b.create_block());
        b.ins().brif(p[0], more, &[], end, &[]);
        b.switch_to_block(more);
        let fewer = b.ins().iadd_imm_s(p[0], -1);
        let callee = module.declare_func_in_func(step, b.func);
        let first = b.ins().call(callee, &[fewer]);
        let first = b.inst_results(first)[0];
        let second = b.ins().call(callee, &[fewer]);
        let second = b.inst_results(second)[1];
        b.ins().return_(&[first, second, p[0]]);
        b.switch_to_block(end);
        b.ins().return_(&[p[0], p[0], p[0]]);
    });
    define(module, wide, body_signature(WIDE), |_, b, p| {
        let mut mixed = p[0];
        for &word in &p[1..] {
            mixed = b.ins().imul_imm_s(mixed, 31);
            mixed = b.ins().iadd(mixed, word);
        }
        b.ins().return_(&[mixed, p[WIDE - 1], p[WIDE - 2]]);
    });
    for (id, by_pointer) in [(reversed, false), (reversed_by_pointer, true)] {
        define(module, id, body_signature(WIDE), |module, b, mut p| {
            p.reverse();
            let callee = module.declare_func_in_func(wide, b.func);
            if by_pointer {
                let signature = b.import_signature(body_signature(WIDE));
                let at = b.ins().func_addr(I64, callee);
                b.ins().return_call_indirect(signature, at, &p);
            } else {
                b.ins().return_call(callee, &p);
            }
        });
    }
    define(module, widened, body_signature(2), |module, b, p| {
        let words: Vec<Value> = (0..WIDE)
            .map(|i| b.ins().iadd_imm_s(p[i % 2], i as i64))
            .collect();
        let callee = module.declare_func_in_func(wide, b.func);
        b.ins().return_call(callee, &words);
    });
    define(module, counted, body_signature(1), |module, b, p| {
        let before = b.ins().get_pinned_reg(I64);
        let callee = module.declare_func_in_func(step, b.func);
        let depth = b.ins().band_imm_u(p[0], 3);
        b.ins().call(callee, &[depth]);
        let after = b.ins().get_pinned_reg(I64);
        b.ins().return_(&[before, after, p[0]]);
    });
    let data = module
        .declare_data("numbers", Linkage::Local, false, false)
        .expect("declares");
    let mut description = DataDescription::new();
    description.define((1..=32).collect());
    description.set_align(8);
    module.define_data(data, &description).expect("defines");
    Bodies {
        step,
        wide,
        reversed,
        reversed_by_pointer,
        widened,
        counted,
        data,
    }
}

/// `v` cut to `ty`, and widened again.
fn cut(b: &mut FunctionBuilder, ty: Type, v: Value) -> Value {
    if ty == I64 { v } else { b.ins().ireduce(ty, v) }
}

fn grow(b: &mut FunctionBuilder, v: Value) -> Value {
    if b.func.dfg.value_type(v) == I64 {
        v
    } else {
        b.ins().uextend(I64, v)
    }
}

fn slot(b: &mut FunctionBuilder, bytes: u32, at: i32) -> Value {
    let data = StackSlotData::new(StackSlotKind::ExplicitSlot, bytes, 3);
    let slot = b.create_sized_stack_slot(data);
    b.ins().stack_addr(I64, slot, at)
}

/// The conditions the emitter compares floats by.
const FLOAT_CONDITIONS: [FloatCC; 4] = [
    FloatCC::Equal,
    FloatCC::LessThan,
    FloatCC::LessThanOrEqual,
    FloatCC::Unordered,
];

fn double(b: &mut FunctionBuilder, bits: Value) -> Value {
    b.ins().bitcast(F64, MEMORY, bits)
}

/// A float's bits, or 0 for a NaN: which NaN an operation gives isn't said.
/// The jump carries a float, as a block's parameter.
fn number_bits(b: &mut FunctionBuilder, v: Value) -> Value {
    let end = b.create_block();
    b.append_block_param(end, F64);
    let nan = b.ins().fcmp(FloatCC::Unordered, v, v);
    let zero = b.ins().iconst(I64, 0);
    let zero = double(b, zero);
    b.ins().brif(nan, end, &[zero.into()], end, &[v.into()]);
    b.switch_to_block(end);
    let v = b.block_params(end)[0];
    b.ins().bitcast(I64, MEMORY, v)
}

/// Three words as one, each by its place.
fn mix(b: &mut FunctionBuilder, words: &[Value]) -> Value {
    let mut mixed = words[0];
    for &word in &words[1..] {
        mixed = b.ins().imul_imm_s(mixed, 1_000_003);
        mixed = b.ins().bxor(mixed, word);
    }
    mixed
}

fn cases() -> Vec<(String, Make)> {
    let mut all: Vec<(String, Make)> = Vec::new();
    let mut add = |name: String, make: Make| all.push((name, make));
    for ty in [I8, I16, I32, I64] {
        macro_rules! binary {
            ($($op:ident),*) => {$(
                add(format!("{} {ty}", stringify!($op)), Box::new(move |c, x, y| {
                    let (x, y) = (cut(c.b, ty, x), cut(c.b, ty, y));
                    let r = c.b.ins().$op(x, y);
                    grow(c.b, r)
                }));
            )*};
        }
        binary!(
            iadd, isub, imul, band, bor, bxor, ishl, ushr, sshr, umin, umax
        );
        macro_rules! division {
            ($($op:ident),*) => {$(
                add(format!("{} {ty}", stringify!($op)), Box::new(move |c, x, y| {
                    let (x, y) = (cut(c.b, ty, x), cut(c.b, ty, y));
                    let y = c.b.ins().bor_imm_u(y, 1);
                    let r = c.b.ins().$op(x, y);
                    grow(c.b, r)
                }));
            )*};
        }
        division!(udiv, urem);
        macro_rules! overflowing {
            ($($op:ident),*) => {$(
                add(format!("{} {ty}", stringify!($op)), Box::new(move |c, x, y| {
                    let (x, y) = (cut(c.b, ty, x), cut(c.b, ty, y));
                    let (r, over) = c.b.ins().$op(x, y);
                    let words = [grow(c.b, r), grow(c.b, over)];
                    mix(c.b, &words)
                }));
            )*};
        }
        overflowing!(uadd_overflow, usub_overflow, umul_overflow);
        overflowing!(sadd_overflow, ssub_overflow, smul_overflow);
        for cc in IntCC::all() {
            add(
                format!("icmp {cc} {ty}"),
                Box::new(move |c, x, y| {
                    let (x, y) = (cut(c.b, ty, x), cut(c.b, ty, y));
                    let r = c.b.ins().icmp(*cc, x, y);
                    grow(c.b, r)
                }),
            );
        }
        add(
            format!("bnot, ineg {ty}"),
            Box::new(move |c, x, y| {
                let (x, y) = (cut(c.b, ty, x), cut(c.b, ty, y));
                let (x, y) = (c.b.ins().bnot(x), c.b.ins().ineg(y));
                let words = [grow(c.b, x), grow(c.b, y)];
                mix(c.b, &words)
            }),
        );
        if ty != I64 {
            add(
                format!("sextend {ty}"),
                Box::new(move |c, x, _| {
                    let x = cut(c.b, ty, x);
                    c.b.ins().sextend(I64, x)
                }),
            );
        }
        add(
            format!("select, brif {ty}"),
            Box::new(move |c, x, y| {
                let b = &mut *c.b;
                let test = cut(b, ty, x);
                let picked = b.ins().select(test, x, y);
                let [yes, no, end] = [(); 3].map(|()| b.create_block());
                b.append_block_param(end, I64);
                b.ins().brif(test, yes, &[], no, &[]);
                b.switch_to_block(yes);
                let less = b.ins().iadd_imm_s(picked, -7);
                b.ins().jump(end, &[less.into()]);
                b.switch_to_block(no);
                b.ins().jump(end, &[picked.into()]);
                b.switch_to_block(end);
                b.block_params(end)[0]
            }),
        );
        // A store of each size among other bytes, unaligned, read back whole.
        add(
            format!("load, store {ty}"),
            Box::new(move |c, x, y| {
                let b = &mut *c.b;
                let at = slot(b, 24, 8);
                for offset in [-8, 0, 8] {
                    b.ins().store(MEMORY, y, at, offset);
                }
                let v = cut(b, ty, x);
                b.ins().store(MEMORY, v, at, 3);
                let part = b.ins().load(ty, MEMORY, at, 5);
                let part = grow(b, part);
                let low = b.ins().load(I64, MEMORY, at, 0);
                let high = b.ins().load(I64, MEMORY, at, 8);
                mix(b, &[part, low, high])
            }),
        );
    }
    add(
        "narrow loads and stores".into(),
        Box::new(|c, x, y| {
            let b = &mut *c.b;
            let at = slot(b, 16, 0);
            b.ins().store(MEMORY, y, at, 0);
            b.ins().store(MEMORY, y, at, 8);
            b.ins().istore8(MEMORY, x, at, 1);
            b.ins().istore16(MEMORY, x, at, 4);
            b.ins().istore32(MEMORY, x, at, 9);
            let words = [
                b.ins().uload8(I64, MEMORY, at, 1),
                b.ins().uload16(I64, MEMORY, at, 5),
                b.ins().uload32(MEMORY, at, 7),
                b.ins().load(I64, MEMORY, at, 0),
                b.ins().load(I64, MEMORY, at, 8),
            ];
            mix(b, &words)
        }),
    );
    macro_rules! floats {
        ($($op:ident),*) => {$(
            add(stringify!($op).into(), Box::new(|c, x, y| {
                let (x, y) = (double(c.b, x), double(c.b, y));
                let r = c.b.ins().$op(x, y);
                number_bits(c.b, r)
            }));
        )*};
    }
    floats!(fadd, fsub, fmul, fdiv);
    // clang must not make one instruction of the two, which rounds once.
    add(
        "fmul, fadd, fsub".into(),
        Box::new(|c, x, y| {
            let (x, y) = (double(c.b, x), double(c.b, y));
            let product = c.b.ins().fmul(x, x);
            let (sum, difference) = (c.b.ins().fadd(product, y), c.b.ins().fsub(y, product));
            let words = [number_bits(c.b, sum), number_bits(c.b, difference)];
            mix(c.b, &words)
        }),
    );
    add(
        "sqrt, fcvt_from_uint".into(),
        Box::new(|c, x, y| {
            let root = double(c.b, x);
            let root = c.b.ins().sqrt(root);
            let whole = c.b.ins().fcvt_from_uint(F64, y);
            let words = [number_bits(c.b, root), number_bits(c.b, whole)];
            mix(c.b, &words)
        }),
    );
    for cc in FLOAT_CONDITIONS {
        add(
            format!("fcmp {cc}"),
            Box::new(move |c, x, y| {
                let (x, y) = (double(c.b, x), double(c.b, y));
                let r = c.b.ins().fcmp(cc, x, y);
                grow(c.b, r)
            }),
        );
    }
    // A jump that swaps block parameters, in a loop, then a jump table.
    add(
        "swap, loop, br_table".into(),
        Box::new(|c, x, y| {
            let b = &mut *c.b;
            let [head, body, end, last] = [(); 4].map(|()| b.create_block());
            for _ in 0..3 {
                b.append_block_param(head, I64);
            }
            b.append_block_param(last, I64);
            let n = b.ins().band_imm_u(x, 7);
            b.ins().jump(head, &[x.into(), y.into(), n.into()]);
            b.switch_to_block(head);
            let [p, q, n] = [0, 1, 2].map(|i| b.block_params(head)[i]);
            b.ins().brif(n, body, &[], end, &[]);
            b.switch_to_block(body);
            let fewer = b.ins().iadd_imm_s(n, -1);
            b.ins().jump(head, &[q.into(), p.into(), fewer.into()]);
            b.switch_to_block(end);
            let mut switch = Switch::new();
            let arms: Vec<_> = (0..6).map(|_| b.create_block()).collect();
            for (i, arm) in arms.iter().take(5).enumerate() {
                switch.set_entry(i as u128, *arm);
            }
            let k = b.ins().band_imm_u(y, 7);
            switch.emit(b, k, arms[5]);
            for (i, arm) in arms.into_iter().enumerate() {
                b.switch_to_block(arm);
                let v = b.ins().iadd_imm_s(p, i as i64 * 100);
                b.ins().jump(last, &[v.into()]);
            }
            b.switch_to_block(last);
            let v = b.block_params(last)[0];
            mix(b, &[v, q])
        }),
    );
    let words = |b: &mut FunctionBuilder, x, y| -> Vec<Value> {
        (0..WIDE)
            .map(|i| b.ins().iadd_imm_s(if i % 3 == 0 { x } else { y }, i as i64))
            .collect()
    };
    macro_rules! calls {
        ($($body:ident),*) => {$(
            add(format!("call of {}", stringify!($body)), Box::new(move |c, x, y| {
                let words = words(c.b, x, y);
                let call = c.b.ins().call(c.$body, &words);
                let results = c.b.inst_results(call).to_vec();
                mix(c.b, &results)
            }));
        )*};
    }
    calls!(wide, reversed, reversed_by_pointer);
    add(
        "call of widened".into(),
        Box::new(|c, x, y| {
            let call = c.b.ins().call(c.widened, &[x, y]);
            let results = c.b.inst_results(call).to_vec();
            mix(c.b, &results)
        }),
    );
    add(
        "call_indirect".into(),
        Box::new(move |c, x, y| {
            let words = words(c.b, x, y);
            let at = c.b.ins().func_addr(I64, c.reversed);
            let call = c.b.ins().call_indirect(c.wide_signature, at, &words);
            let results = c.b.inst_results(call).to_vec();
            mix(c.b, &results)
        }),
    );
    add(
        "the step counter across a call".into(),
        Box::new(|c, x, y| {
            let b = &mut *c.b;
            let hosts = b.ins().get_pinned_reg(I64);
            b.ins().set_pinned_reg(x);
            let y = b.ins().band_imm_u(y, 7);
            // One of two bodies, so that clang doesn't inline it here, where
            // the counter is written.
            let [counted, step] = [c.counted, c.step].map(|f| b.ins().func_addr(I64, f));
            let body = b.ins().select(y, counted, step);
            let call = b.ins().call_indirect(c.narrow_signature, body, &[y]);
            let mut words = b.inst_results(call).to_vec();
            words.push(b.ins().get_pinned_reg(I64));
            b.ins().set_pinned_reg(hosts);
            mix(b, &words)
        }),
    );
    add(
        "symbol_value".into(),
        Box::new(|c, x, _| {
            let b = &mut *c.b;
            let at = b.ins().symbol_value(I64, c.data);
            let byte = b.ins().band_imm_u(x, 15);
            let at = b.ins().iadd(at, byte);
            b.ins().load(I64, MEMORY, at, 3)
        }),
    );
    // On odd `y` the slot is written. On even `y` it holds something else,
    // whatever that is, so the answer is no. A compiler that may take reading
    // it to be undefined answers yes to both.
    add(
        "a slot written on one path".into(),
        Box::new(|c, x, y| {
            let b = &mut *c.b;
            let at = slot(b, 8, 0);
            let y_part = b.ins().imul_imm_s(y, 0x5851_f42d_4c95_7f2d);
            let mixed = mix(b, &[x, y_part]);
            let mixed = b.ins().iadd_imm_s(mixed, 0x1405_7b7e_f767_814f);
            let [write, read] = [(); 2].map(|()| b.create_block());
            let odd = b.ins().band_imm_u(y, 1);
            b.ins().brif(odd, write, &[], read, &[]);
            b.switch_to_block(write);
            b.ins().store(MEMORY, mixed, at, 0);
            b.ins().jump(read, &[]);
            b.switch_to_block(read);
            let held = b.ins().load(I64, MEMORY, at, 0);
            let same = b.ins().icmp(IntCC::Equal, held, mixed);
            grow(b, same)
        }),
    );
    all
}

fn define_cases(module: &mut dyn Module, cases: &[(String, Make)]) -> Vec<FuncId> {
    let bodies = define_bodies(module);
    let mut signature = module.make_signature();
    signature.params.extend([AbiParam::new(I64); 2]);
    signature.returns.push(AbiParam::new(I64));
    let mut ids = Vec::new();
    for (i, (_, make)) in cases.iter().enumerate() {
        let id = module
            .declare_function(&format!("case{i}"), Linkage::Export, &signature)
            .expect("declares");
        define(module, id, signature.clone(), |module, b, p| {
            let mut named = |id| module.declare_func_in_func(id, b.func);
            let [step, wide, reversed, reversed_by_pointer, widened, counted] = [
                bodies.step,
                bodies.wide,
                bodies.reversed,
                bodies.reversed_by_pointer,
                bodies.widened,
                bodies.counted,
            ]
            .map(&mut named);
            let data = module.declare_data_in_func(bodies.data, b.func);
            let [wide_signature, narrow_signature] =
                [WIDE, 1].map(|words| b.import_signature(body_signature(words)));
            let mut case = Case {
                b,
                step,
                wide,
                reversed,
                reversed_by_pointer,
                widened,
                counted,
                wide_signature,
                narrow_signature,
                data,
            };
            let result = make(&mut case, p[0], p[1]);
            b.ins().return_(&[result]);
        });
        ids.push(id);
    }
    ids
}

fn c_module() -> CModule {
    let isa = crate::n1::host_isa(true).expect("this machine's");
    let builder = cranelift_object::ObjectBuilder::new(isa, "cases", default_libcall_names());
    CModule::new(ObjectModule::new(builder.expect("a builder")))
}

/// Edges of each width, and others at random.
fn words() -> Vec<u64> {
    let mut words = vec![0, 1, 2, 3, 5, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 127];
    words.extend([128, 255, 256, 0x7fff, 0x8000, 0xffff, 0x7fff_ffff]);
    words.extend([0x8000_0000, 0xffff_ffff, 1 << 32, i64::MAX as u64]);
    words.extend([1 << 63, u64::MAX, u64::MAX - 1, 0x1234_5678_9abc_def0]);
    // As floats: whole numbers and others, the largest, the infinities, NaNs,
    // and `1 + 2^-27` and `-(1 + 2^-26)`, whose square and sum round twice.
    words.extend(
        [
            1.0f64,
            -1.5,
            0.1,
            3e8,
            f64::MAX,
            f64::INFINITY,
            -f64::INFINITY,
        ]
        .map(f64::to_bits),
    );
    words.extend([0x7ff8 << 48, 0xfff8 << 48, (0x7ff0 << 48) + 1]);
    words.extend([0x3ff0000002000000, 0xbff0000004000000]);
    let mut next = 88_172_645_463_325_252u64;
    for _ in 0..30 {
        next ^= next << 13;
        next ^= next >> 7;
        next ^= next << 17;
        words.push(next);
    }
    words
}

/// Calls the finished code of a case.
#[allow(unsafe_code)]
fn call(code: *const u8, x: u64, y: u64) -> u64 {
    // SAFETY: `code` is a function of [`define_cases`]'s, in memory that
    // outlives the test's calls: two words in, one out, in C's convention.
    let code: extern "C" fn(u64, u64) -> u64 = unsafe { std::mem::transmute(code) };
    code(x, y)
}

#[test]
#[allow(unsafe_code)]
fn the_c_means_what_cranelift_means() {
    let clang = match Clang::find() {
        Ok(clang) => clang,
        Err(why) if why[0].contains("on the PATH") => {
            eprintln!("skipped: no clang");
            return;
        }
        Err(why) => panic!("{why:?}"),
    };
    let cases = cases();
    let isa = crate::n1::host_isa(false).expect("this machine's");
    let builder = cranelift_jit::JITBuilder::with_isa(isa, default_libcall_names());
    let mut jit = cranelift_jit::JITModule::new(builder);
    let ids = define_cases(&mut jit, &cases);
    jit.finalize_definitions().expect("the JIT finishes");

    let mut c = c_module();
    define_cases(&mut c, &cases);
    let parts = c.parts().expect("as C");
    let build = Build {
        clang,
        cache: None,
        jobs: 2,
    };
    let mut objects = build.compile(&parts).expect("clang compiles it").objects;
    objects.push(c.into_object().finish().emit().expect("an object"));

    let dir = std::env::temp_dir().join(format!("stitchwort-meaning-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a folder");
    let library = dir.join("cases.so");
    let mut link = std::process::Command::new("cc");
    let shared = if cfg!(target_os = "macos") {
        "-dynamiclib"
    } else {
        "-shared"
    };
    link.arg(shared).arg("-o").arg(&library);
    for (i, object) in objects.iter().enumerate() {
        let path = dir.join(format!("{i}.o"));
        std::fs::write(&path, object).expect("written");
        link.arg(path);
    }
    let linked = link.output().expect("run cc");
    assert!(
        linked.status.success(),
        "{}",
        String::from_utf8_lossy(&linked.stderr)
    );
    let path = std::ffi::CString::new(library.to_str().expect("a path")).expect("no NUL");
    // SAFETY: the library is ours and runs nothing when loaded; it is never
    // unloaded.
    let loaded = unsafe { libc::dlopen(path.as_ptr(), libc::RTLD_NOW) };
    assert!(!loaded.is_null(), "the library doesn't load");

    let words = words();
    let mut wrong = Vec::new();
    for (i, (name, _)) in cases.iter().enumerate() {
        let symbol = std::ffi::CString::new(format!("case{i}")).expect("no NUL");
        // SAFETY: a loaded library and a string that ends in NUL.
        let clangs = unsafe { libc::dlsym(loaded, symbol.as_ptr()) };
        assert!(!clangs.is_null(), "{name} isn't in the library");
        let cranelifts = jit.get_finalized_function(ids[i]);
        let differs = words
            .iter()
            .flat_map(|&x| words.iter().map(move |&y| (x, y)))
            .map(|(x, y)| (x, y, call(cranelifts, x, y), call(clangs.cast(), x, y)))
            .find(|(_, _, a, b)| a != b);
        if let Some((x, y, a, b)) = differs {
            wrong.push(format!(
                "{name} of {x:#x} and {y:#x}: {a:#x} by Cranelift, {b:#x} by clang"
            ));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// The C of one body, built by `make` from two words.
fn c_of(
    make: impl FnOnce(&mut dyn Module, &mut FunctionBuilder, Vec<Value>),
) -> Result<String, String> {
    let mut c = c_module();
    let signature = body_signature(2);
    let id = (c.declare_function("body", Linkage::Local, &signature)).expect("declares");
    define(&mut c, id, signature, make);
    Ok(c.parts()?.into_iter().map(|part| part.text).collect())
}

/// clang makes these tail calls at `-O1` without being told to, so no result
/// shows that it is told.
#[test]
fn every_tail_call_is_musttail() {
    assert!(PRELUDE.contains("#define TAIL __attribute__((musttail)) return\n"));
    let mut c = c_module();
    define_bodies(&mut c);
    let text: String = (c.parts().expect("as C").into_iter())
        .map(|part| part.text)
        .collect();
    let calls = |how: &str| text.matches(how).count();
    assert_eq!((calls("TAIL f"), calls("TAIL ((BODY")), (2, 1), "{text}");
}

#[test]
fn a_trap_fires_when_its_condition_says() {
    let text = c_of(|_, b, p| {
        let code = TrapCode::unwrap_user(1);
        b.ins().trapz(p[0], code);
        b.ins().trapnz(p[1], code);
        b.ins().trap(code);
    })
    .expect("as C");
    let traps: Vec<&str> = (text.lines())
        .filter(|line| line.contains("__builtin_trap"))
        .map(str::trim)
        .collect();
    assert_eq!(
        traps,
        [
            "if (!v0) __builtin_trap();",
            "if (v1) __builtin_trap();",
            "__builtin_trap();"
        ]
    );
}

/// Instructions that aren't translated are refused by name.
#[test]
fn what_is_not_translated_is_refused() {
    let thread_local = c_of(|module, b, p| {
        let data = module
            .declare_data("own", Linkage::Import, false, true)
            .expect("declares");
        let data = module.declare_data_in_func(data, b.func);
        let at = b.ins().tls_value(I64, data);
        b.ins().return_(&[at, p[0], p[1]]);
    });
    let said = thread_local.expect_err("thread-local data");
    assert!(said.contains("tls_value"), "{said}");
    let big = MEMORY.with_endianness(ir::Endianness::Big);
    let load = c_of(|_, b, p| {
        let word = b.ins().load(I64, big, p[0], 0);
        b.ins().return_(&[word, word, word]);
    });
    assert!(load.is_err(), "a big-endian load");
    let store = c_of(|_, b, p| {
        b.ins().store(big, p[1], p[0], 0);
        b.ins().return_(&[p[0], p[0], p[0]]);
    });
    assert!(store.is_err(), "a big-endian store");
    let rotated = c_of(|_, b, p| {
        let word = b.ins().rotl(p[0], p[1]);
        b.ins().return_(&[word, word, word]);
    });
    let said = rotated.expect_err("a rotation");
    assert!(said.contains("rotl"), "{said}");
}
