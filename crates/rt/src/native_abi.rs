//! The interface between the machine and native code (stage N1 of
//! docs/proposals/native-compilation.md): what `stitchwort-native`'s
//! compiled code reads and calls, and the executor that runs it.
//!
//! **Values.** Native code works on the machine's own [`Value`]s, in its
//! own layout: `Value` is `repr(u8)`, so its tag is the first byte and each
//! variant's fields follow in order (a number at byte 8, a constructor's tag
//! at byte 4 and its cell at bytes 8–23). Native code also reads the
//! reference count of an `Rc`'s allocation, which `std` lays out as the
//! strong count, the weak count, then the value (`RcInner` is `repr(C)`),
//! and a slice's fat pointer as the address then the length. Those are facts
//! about `std` rather than guarantees, so [`probe_layout`] checks every one
//! at run time before any native code runs: `build --native` and `run
//! --native` refuse to compile if one fails, and a built executable refuses
//! to start.
//!
//! **The crossing** ([`NativeIslands`], [`NativeExecutor`]). Since stage
//! NO4 of docs/proposals/native-only.md native code runs every body `main`
//! reaches, the entry included, or none of them, and the machine has no part
//! in a native run: the runner (`run::Runner`) drives native code through
//! [`NativeExecutor`], which calls it through three trampolines from the
//! top of the stack, so nothing nests:
//!
//! - **`enter`** runs the compiled entry, counting its step and frame as
//!   the machine's `entry` does.
//! - **`apply`** (one or two arguments) applies a function value through
//!   the apply stubs, as the machine's `call` does.
//! - **`step`** runs the effect runtime's loop on a computation with
//!   `Handler::Step`, as the machine's `step_comp` does.
//!
//! Each time:
//!
//! - **Counting.** The executor passes its counters in: the steps so far,
//!   and the frames pending. Native code counts on from there by the
//!   machine's rules (a step and a frame for a call, a step for a tail
//!   call) and hands the steps back, so a run counts the same whichever
//!   runner did the work.
//! - **Ownership.** The arguments are moved into native code, which owns
//!   them from then on. The result is moved back. Inside native code, a
//!   global's borrowed parameters ([`crate::borrow`]) hold their values
//!   without a reference: only direct calls between compiled bodies lend,
//!   never this crossing or a function value's apply.
//! - **Errors.** Running out of steps or frames sets an error in the
//!   [`Context`]; every native frame then drops its registers and returns,
//!   and the executor returns the [`ResourceError`]. Nothing is leaked and
//!   nothing panics through native frames.
//! - **Constants** are the executor's: native code reads and fills its
//!   cache of global values ([`NativeRun::globals`]), so a constant is
//!   computed once per run.
//! - **Function values** (stage N3) are the machine's as they are: a `Fun`
//!   is `repr(u8)` too (its variant byte first, a global's or lambda's
//!   index at byte 4, a closure's captures, or their address, from byte
//!   8: [`FUN_CAPTURES_AT`]), so native code
//!   reads a closure's captures and keys its apply caches on the first word
//!   (`fun_key`). Native code applies a function value through the code
//!   [`Context`] lists for each global and lambda, or through
//!   [`sw_apply_prepare`], which does what the machine's `apply` does.
//!   A function value whose body isn't compiled is an internal error: the
//!   plan compiles every body or none.

use crate::value_census::{new_fun, new_handler};
use std::mem::MaybeUninit;
use std::rc::Rc;

use stitchwort_core::ResourceError;

use crate::call_counts::{Made, hit_made};
use crate::cell_cache::CellCache;
use crate::code::{Image, Instr, NO_REG};
use crate::effect::{EffectCounts, EffectOp, Handler, Resume};
use crate::ir::{MainRow, PrimOp, Program, Shapes};
use crate::linked::{Kind, Outline};
use crate::shared::{Limits, NumTable, Ticks};
use crate::text::Text;
use crate::value::{Fields, Fun, Value};

// ------------------------------------------------------------ the layout

/// `Value`'s tags (its first byte), in declaration order.
pub const TAG_ERASED: u8 = 0;
pub const TAG_NAT: u8 = 1;
pub const TAG_BIG_NAT: u8 = 2;
pub const TAG_INT: u8 = 3;
pub const TAG_BIG_INT: u8 = 4;
pub const TAG_TEXT: u8 = 5;
pub const TAG_FLOAT: u8 = 6;
pub const TAG_TAG: u8 = 7;
pub const TAG_DATA: u8 = 8;
pub const TAG_FUN: u8 = 9;
pub const TAG_DELAY: u8 = 10;
pub const TAG_ARRAY: u8 = 11;
pub const TAG_BYTES: u8 = 12;

/// The tags of the values that hold a reference ([`Value::owns`]): bit `t`
/// is set for tag `t`. Each of them keeps an `Rc`'s address at byte 8.
pub const OWNING_TAGS: u64 = (1 << TAG_BIG_NAT)
    | (1 << TAG_BIG_INT)
    | (1 << TAG_TEXT)
    | (1 << TAG_DATA)
    | (1 << TAG_FUN)
    | (1 << TAG_DELAY)
    | (1 << TAG_ARRAY)
    | (1 << TAG_BYTES);

/// A value is three words: the tag (byte 0) and a constructor's tag (bytes
/// 4–7) in the first, then the payload.
pub const VALUE_SIZE: usize = 24;
/// Where a constructor's tag is (`Value::Tag`, `Value::Data`).
pub const CTOR_TAG_AT: i32 = 4;
/// Where a number, or an `Rc`'s address, is.
pub const PAYLOAD_AT: i32 = 8;
/// Where a slice's length is (`Value::Data`'s cell).
pub const LEN_AT: i32 = 16;
/// Where a text's start and length are, each a `u32` count of characters
/// into its buffer, whose `Rc` address is at [`PAYLOAD_AT`].
pub const TEXT_START_AT: i32 = 16;
pub const TEXT_LEN_AT: i32 = 20;
/// In an `Rc`'s allocation: the strong and weak counts, then the value.
pub const STRONG_AT: i32 = 0;
/// Invariant: no `Weak` is ever made to a runtime value, so the weak count
/// is always 1 and native uniqueness tests look at the strong count alone.
pub const WEAK_AT: i32 = 8;
pub const RC_VALUE_AT: i32 = 16;
/// In an `Array`'s `Rc` allocation (an `RcInner<Vec<Value>>`): where the
/// `Vec`'s buffer address and its length are. `Vec`'s field order is
/// unspecified; [`probe_layout`] checks these.
pub const ARRAY_ITEMS_AT: i32 = RC_VALUE_AT + 8;
pub const ARRAY_LEN_AT: i32 = RC_VALUE_AT + 16;

/// A function value's variant ([`Fun`] is `repr(u8)`): its first byte.
pub const FUN_GLOBAL: u8 = 0;
pub const FUN_CLOSURE: u8 = 1;
/// In a [`Fun`]: where a `Closure`'s [`Captures`](crate::value::Captures)
/// are: the values themselves, one after another, for a closure of at most
/// [`INLINE_CAPTURES`] of them; otherwise a slice's address, then its
/// length. A `Global`'s index and a `Closure`'s lambda are at byte 4.
pub const FUN_CAPTURES_AT: i32 = 8;
pub use crate::value::INLINE_CAPTURES;
/// What [`ApplyCache`] keys on: a function value's first word (its variant
/// and its index or lambda), without the padding bytes between them.
pub const FUN_KEY_MASK: u64 = 0xffff_ffff_0000_00ff;

/// The words of a value, as native code holds it.
#[allow(unsafe_code)]
fn words(v: &Value) -> [u64; 3] {
    let p = (v as *const Value).cast::<u8>();
    // SAFETY: reads within the 24 bytes of `v`, and only bytes its variant
    // initialises: the tag byte always, a constructor's `u32` tag at bytes
    // 4-7 for `Tag` and `Data`, the payload at bytes 8-15 for every variant
    // that has one, the length at bytes 16-23 for `Data`, and the start and
    // length at bytes 16-19 and 20-23 for `Text` and `Bytes`. The padding (bytes 1-3,
    // and 4-7 elsewhere) is never read; the words it would fill stay 0.
    unsafe {
        let mut out = [0u64; 3];
        out[0] = u64::from(*p);
        let tag = *p;
        if matches!(tag, TAG_TAG | TAG_DATA) {
            out[0] |= u64::from(*(p.add(4).cast::<u32>())) << 32;
        }
        if tag != TAG_ERASED && tag != TAG_TAG {
            out[1] = *(p.add(8).cast::<u64>());
        }
        if matches!(tag, TAG_DATA | TAG_TEXT | TAG_BYTES) {
            out[2] = *(p.add(16).cast::<u64>());
        }
        out
    }
}

/// The address an owning value keeps at byte 8 (its `Rc`'s allocation), read
/// as a pointer rather than through [`words`], so that it keeps its
/// provenance and the probe can follow it (and Miri can check the probe).
#[allow(unsafe_code)]
fn allocation(v: &Value) -> *const u8 {
    // SAFETY: called only on an owning value, whose bytes 8-15 are an
    // initialised `Rc`'s pointer ([`probe_layout`] is checking that the
    // address is its allocation's).
    unsafe {
        (v as *const Value)
            .cast::<u8>()
            .add(PAYLOAD_AT as usize)
            .cast::<*const u8>()
            .read()
    }
}

/// The strong and weak counts of the `Rc` whose allocation is at `at`.
#[allow(unsafe_code)]
fn counts_at(at: *const u8) -> (u64, u64) {
    // SAFETY: called only on the address of a live owning value's
    // allocation, an `RcInner` (as [`probe_layout`] is checking), whose
    // counts (initialised) are its first two words.
    unsafe {
        let p = at.cast::<u64>();
        (p.read(), p.add(1).read())
    }
}

/// The buffer address and length of the `Vec` in the array allocation at `at`.
#[allow(unsafe_code)]
fn array_words_at(at: *const u8) -> (*const Value, u64) {
    // SAFETY: called only on the address of a live array's allocation, an
    // `RcInner<Vec<Value>>` ([`probe_layout`] is checking the offsets), whose
    // `Vec` words are initialised.
    unsafe {
        (
            at.add(ARRAY_ITEMS_AT as usize)
                .cast::<*const Value>()
                .read(),
            at.add(ARRAY_LEN_AT as usize).cast::<u64>().read(),
        )
    }
}

/// Checks every fact about the layout of values that native code relies on
/// (the module comment), on real values: `Err` says which one failed, and
/// then no native code may run. Probed once per process: the probe's own
/// values appear in an allocation trace running then, so a host that traces
/// probes first.
///
/// A test hook: with `STITCHWORT_TEST_LAYOUT_PROBE_FAILS` set in the
/// environment, the probe fails, so tests can show what `build --native`,
/// `run --native` and a built executable do then (stage NO5 of
/// docs/proposals/native-only.md).
pub fn probe_layout() -> Result<(), String> {
    if std::env::var_os(PROBE_FAILS).is_some() {
        return Err(format!(
            "the layout of values isn't as native code expects: forced by {PROBE_FAILS}"
        ));
    }
    static PROBED: std::sync::OnceLock<Result<(), String>> = std::sync::OnceLock::new();
    PROBED.get_or_init(probe).clone()
}

/// The environment variable that makes [`probe_layout`] fail, for tests.
pub const PROBE_FAILS: &str = "STITCHWORT_TEST_LAYOUT_PROBE_FAILS";

fn probe() -> Result<(), String> {
    let check = |ok: bool, what: &str| {
        if ok {
            Ok(())
        } else {
            Err(format!(
                "the layout of values isn't as native code expects: {what}"
            ))
        }
    };
    check(
        std::mem::size_of::<Value>() == VALUE_SIZE,
        "a value isn't 24 bytes",
    )?;
    let tags = [
        (Value::Erased, TAG_ERASED),
        (Value::Nat(7), TAG_NAT),
        (
            Value::nat(num_bigint::BigUint::from(u64::MAX) + 1u32),
            TAG_BIG_NAT,
        ),
        (Value::Int(-7), TAG_INT),
        (
            Value::int(num_bigint::BigInt::from(i64::MIN) - 1),
            TAG_BIG_INT,
        ),
        (Value::Text(Text::from("abc")), TAG_TEXT),
        (Value::float(1.5), TAG_FLOAT),
        (Value::Tag(3), TAG_TAG),
        (Value::data(5, [Value::Nat(1), Value::Nat(2)]), TAG_DATA),
        (Value::Fun(new_fun(Fun::Global(9))), TAG_FUN),
        (
            Value::Delay(crate::value_census::new_delay(crate::value::Delay::Now(
                Value::Erased,
            ))),
            TAG_DELAY,
        ),
        (Value::array(vec![Value::Nat(1)]), TAG_ARRAY),
        (
            Value::Bytes(crate::bytes::Bytes::from(&b"abc"[..])),
            TAG_BYTES,
        ),
    ];
    for (v, tag) in &tags {
        check(words(v)[0] as u8 == *tag, &format!("{v:?}'s tag"))?;
        check(
            v.owns() == ((OWNING_TAGS >> tag) & 1 == 1),
            &format!("whether {v:?} owns"),
        )?;
    }
    let none: Option<Value> = None;
    // SAFETY: reads the first byte of an `Option<Value>`, which is its tag
    // or niche whether or not it holds a value.
    #[allow(unsafe_code)]
    let none_tag = unsafe { *(&raw const none).cast::<u8>() };
    check(
        none_tag == TAG_NONE && size_of::<Option<Value>>() == 24,
        &format!(
            "an empty global slot's tag ({none_tag}, in {} bytes)",
            size_of::<Option<Value>>()
        ),
    )?;
    check(
        words(&Value::Nat(0x1234_5678_9abc))[1] == 0x1234_5678_9abc,
        "a `Nat`'s number",
    )?;
    check(
        words(&Value::Tag(0xabcd))[0] >> 32 == 0xabcd,
        "a `Tag`'s tag",
    )?;
    let data = Value::data_vec(0x77, vec![Value::Nat(1), Value::Nat(2), Value::Nat(3)]);
    let Value::Data(_, fields) = &data else {
        unreachable!("a constructor")
    };
    let w = words(&data);
    check(w[0] >> 32 == 0x77, "a constructor's tag")?;
    check(w[2] == 3, "a cell's length")?;
    check(
        w[1] + RC_VALUE_AT as u64 == Rc::as_ptr(&fields.0).cast::<u8>() as u64,
        "where a cell's fields are",
    )?;
    let copy = fields.clone();
    check(counts_at(allocation(&data)) == (2, 1), "a cell's counts")?;
    drop(copy);
    check(
        counts_at(allocation(&data)) == (1, 1),
        "a cell's counts after a drop",
    )?;
    let text = Text::from("hello");
    let tv = Value::Text(text.clone().slice(1, 4));
    let tw = words(&tv);
    let half = |at: i32| (tw[at as usize / 8] >> (at % 8 * 8)) as u32;
    check(
        tw[1] + RC_VALUE_AT as u64 == text.units_address() as u64
            && half(TEXT_START_AT) == 1
            && half(TEXT_LEN_AT) == 3,
        "a text's buffer address, start and length",
    )?;
    check(counts_at(allocation(&tv)).0 == 2, "a text's count")?;
    // A `Bytes` is laid out as a text is: native code counts its buffer's
    // references through the same word.
    let bytes = crate::bytes::Bytes::from(&b"hello"[..]);
    let bv = Value::Bytes(bytes.slice(1, 4));
    let bw = words(&bv);
    let half = |at: i32| (bw[at as usize / 8] >> (at % 8 * 8)) as u32;
    check(
        bw[1] + RC_VALUE_AT as u64 == bytes.buffer_address() as u64
            && half(TEXT_START_AT) == 1
            && half(TEXT_LEN_AT) == 3,
        "a `Bytes`'s buffer address, start and length",
    )?;
    check(counts_at(allocation(&bv)).0 == 2, "a `Bytes`'s count")?;
    // A spare capacity, so the capacity word can't be mistaken for the length.
    let mut items = Vec::with_capacity(7);
    items.extend([Value::Nat(1), Value::Nat(2), Value::Nat(3)]);
    let items = Rc::new(crate::value::ArrayItems(items));
    let array = Value::Array(items.clone());
    let at = allocation(&array);
    let (buffer, len) = array_words_at(at);
    check(
        buffer == items.as_ptr() && len == 3,
        "an array's buffer address and length",
    )?;
    probe_cells()?;
    probe_functions()?;
    for v in [&tags[2].0, &tags[4].0, &tags[9].0, &tags[10].0, &tags[11].0] {
        let copy = v.clone();
        let ok = counts_at(allocation(v)).0 == 2;
        drop(copy);
        check(
            ok && counts_at(allocation(v)).0 == 1,
            &format!("{v:?}'s count"),
        )?;
    }
    Ok(())
}

/// The facts [`sw_cell_new`] relies on, on its fixed-size paths and its
/// general one: a cell's fields are [`RC_VALUE_AT`] after the word it
/// returns, its counts start at one each, and filled and held as a
/// `Value::Data`'s words it's the constructor of those fields.
#[allow(unsafe_code)]
fn probe_cells() -> Result<(), String> {
    for n in [0, 1, 3, FIXED_CELL, FIXED_CELL + 1] {
        let cell = cell_new(0x55, n);
        let at = (cell + RC_VALUE_AT as u64) as *mut Value;
        for i in 0..n {
            // SAFETY: within the new cell's `n` fields.
            unsafe { at.add(i as usize).write(Value::Nat(i)) };
        }
        // SAFETY: the words of a filled cell, as native code holds it.
        let v = unsafe { from_words(u64::from(TAG_DATA) | (0x55 << 32), cell, n) };
        let ok = counts_at(cell as *const u8) == (1, 1)
            && matches!(&v, Value::Data(0x55, fields)
                if Rc::as_ptr(&fields.0).cast::<Value>() == at.cast_const()
                    && fields.0.len() as u64 == n
                    && fields.0.iter().zip(0..).all(|(f, i)| matches!(f, Value::Nat(j) if *j == i)));
        drop(v);
        if !ok {
            return Err(format!(
                "the layout of values isn't as native code expects: a new cell of {n} fields"
            ));
        }
    }
    Ok(())
}

/// The facts about [`Fun`]'s layout that native code relies on: the
/// variant byte, a `Global`'s index, a `Closure`'s lambda and captures, as
/// [`ApplyCache`]'s key and `Captured` read them.
#[allow(unsafe_code)]
fn probe_functions() -> Result<(), String> {
    let check = |ok: bool, what: &str| {
        if ok {
            Ok(())
        } else {
            Err(format!(
                "the layout of function values isn't as native code expects: {what}"
            ))
        }
    };
    let closure = Value::Fun(new_fun(Fun::Closure {
        lambda: 0x1234_5678,
        captures: vec![Value::Nat(5), Value::Nat(6), Value::Nat(7)].into(),
    }));
    let inline: Vec<Value> = (0..INLINE_CAPTURES as u64).map(Value::Nat).collect();
    let small = Value::Fun(new_fun(Fun::Closure {
        lambda: 1,
        captures: inline.into(),
    }));
    let global = Value::Fun(new_fun(Fun::Global(0x0abc_def0)));
    let pap = Value::Fun(new_fun(Fun::Pap {
        head: global.clone(),
        args: vec![Value::Nat(1)].into(),
    }));
    // The address of a function value's `Fun`.
    let at = |v: &Value| allocation(v).wrapping_add(RC_VALUE_AT as usize);
    check(cfg!(target_endian = "little"), "the byte order")?;
    // SAFETY: each address is a live `Rc<Fun>`'s value (`probe` checked
    // that an owning value keeps its allocation's address at byte 8). Every
    // variant's first byte is initialised, and a `Closure`'s lambda (bytes
    // 4-7) and captures (a slice's address and length, bytes 8-23) are;
    // the padding (bytes 1-3) isn't read.
    let (variant, key, captures, len) = unsafe {
        let base = at(&closure);
        (
            base.read(),
            fun_key_at(base),
            base.add(FUN_CAPTURES_AT as usize).cast::<u64>().read(),
            base.add(FUN_CAPTURES_AT as usize + 8).cast::<u64>().read(),
        )
    };
    check(variant == FUN_CLOSURE, "a closure's variant")?;
    check(
        key == fun_key(FUN_CLOSURE, 0x1234_5678),
        "a closure's lambda",
    )?;
    let Value::Fun(f) = &closure else {
        unreachable!("a function")
    };
    let Fun::Closure { captures: c, .. } = &**f else {
        unreachable!("a closure")
    };
    check(
        captures == c.as_ptr() as u64 && len == 3,
        "a closure's captures",
    )?;
    // A closure of few captures holds them at the same place, inline.
    let Value::Fun(f) = &small else {
        unreachable!("a function")
    };
    let Fun::Closure { captures: c, .. } = &**f else {
        unreachable!("a closure")
    };
    check(
        c.as_ptr().cast::<u8>() == at(&small).wrapping_add(FUN_CAPTURES_AT as usize)
            && c.iter()
                .zip(0..)
                .all(|(v, i)| matches!(v, Value::Nat(j) if *j == i)),
        "a closure's inline captures",
    )?;
    // SAFETY: as above; a `Global`'s index is at bytes 4-7.
    let key = unsafe { fun_key_at(at(&global)) };
    check(
        key == fun_key(FUN_GLOBAL, 0x0abc_def0),
        "a global function's index",
    )?;
    // SAFETY: as above; every variant's first byte is initialised.
    let first = unsafe { at(&pap).read() };
    check(
        first != FUN_GLOBAL && first != FUN_CLOSURE,
        "a partial application's variant",
    )
}

/// The [`ApplyCache`] key of the `Fun` at `base`: what native code gets by
/// masking its first word with [`FUN_KEY_MASK`] (on a little-endian
/// target), read here as the two initialised parts of that word, the
/// variant byte (offset 0) and the index or lambda (offset 4). Bytes 1-3
/// are padding, which Rust doesn't promise is initialised, so reading the
/// whole word as an integer would be undefined behaviour even masked
/// (SW-1122); native code isn't bound by that, Rust code is.
///
/// # Safety
/// `base` points at a live `Fun::Global` or `Fun::Closure`.
#[allow(unsafe_code)]
const unsafe fn fun_key_at(base: *const u8) -> u64 {
    // SAFETY: the caller's contract: both variants initialise their first
    // byte and a `u32` at offset 4, which is aligned since `Fun` is.
    unsafe { fun_key(base.read(), base.add(4).cast::<u32>().read()) }
}

/// Rust's constant evaluator rejects a read of uninitialised bytes as an
/// integer, so this checks at compile time that [`fun_key_at`] reads only
/// initialised ones (a whole-word read is rejected: SW-1122). A test build
/// only: a different layout is for [`probe_layout`] to report, not a reason
/// the runtime won't build.
#[cfg(test)]
#[allow(unsafe_code)]
const _: () = {
    let f = std::mem::ManuallyDrop::new(Fun::Global(0x0abc_def0));
    // SAFETY: `f` is a live `Fun::Global`.
    let key = unsafe { fun_key_at((&raw const f).cast()) };
    assert!(key == fun_key(FUN_GLOBAL, 0x0abc_def0));
};

/// [`ApplyCache`]'s key for a function value of `variant` and `index`.
const fn fun_key(variant: u8, index: u32) -> u64 {
    variant as u64 | (index as u64) << 32
}

// ------------------------------------------------------------ the context

/// No error.
pub const OK: u64 = 0;
/// More steps than the limit: [`ResourceError::Work`].
pub const OUT_OF_STEPS: u64 = 1;
/// More frames than the limit, or the native stack's safety margin reached:
/// [`ResourceError::Depth`].
pub const OUT_OF_FRAMES: u64 = 2;
/// Reached code with nothing to run, in the body [`Context::reached`]
/// names: [`ResourceError::Unreachable`].
pub const UNREACHABLE: u64 = 3;
/// A text longer than a text can hold, of the characters
/// [`Context::reached`] says ([`u64::MAX`] where that isn't known):
/// [`ResourceError::TextTooLong`].
pub const TEXT_TOO_LONG: u64 = 4;
/// A `Bytes` longer than one can hold, of the bytes [`Context::reached`]
/// says: [`ResourceError::BytesTooLong`].
pub const BYTES_TOO_LONG: u64 = 5;
/// An array that takes more steps to make than the limit, of the elements
/// [`Context::reached`] says ([`u64::MAX`] where that isn't known):
/// [`ResourceError::ArrayTooLong`].
pub const ARRAY_TOO_LONG: u64 = 6;

/// What native code shares with the runtime, by pointer, as every
/// function's first argument. `repr(C)`: compiled code reads and writes the
/// fields at the offsets [`Context`]'s `*_AT` constants give.
#[repr(C)]
pub struct Context {
    /// The machine's step counter: frames entered since the stretch began.
    /// Read when native code starts and written when it returns; in
    /// between, compiled code keeps the steps left in a register.
    pub steps: u64,
    pub step_limit: u64,
    /// Frames pending when native code starts; compiled code passes the
    /// count on from frame to frame.
    pub frames: u64,
    pub frame_limit: u64,
    /// 1 if [`Limits::number_words`] is on: a big number's operations and
    /// building a text are then charged by size ([`charge_prim`]), as the
    /// machine's are.
    pub number_words: u64,
    /// [`OK`], or why the run stopped. Once set, every native frame drops
    /// its registers and returns.
    pub error: u64,
    /// The lowest stack address native code may call from: a safety margin
    /// behind the frame limit, never the limit itself (§4.3). 0 for none.
    pub stack_limit: u64,
    /// For `Apply`: each global function's compiled code as a function
    /// value's (the entry that takes the function value last, and drops
    /// it), or null.
    pub functions: *const *const u8,
    /// For `Apply`: each lambda's compiled code (taking its closure last),
    /// or null.
    pub lambdas: *const *const u8,
    /// The run this is part of.
    pub(crate) run: *mut NativeRun<'static>,
    /// What compiled code refers to by number ([`Tables`]): it holds no
    /// address of the host's, so the same code can go into an object file.
    pub tables: *const Tables,
    /// 1 if the code has the effect runtime's bodies (stage NO2 of
    /// docs/proposals/native-only.md): [`sw_apply_prepare`] then has an
    /// eager resumption run by them ([`RESUME_CODE`]) rather than by the
    /// machine.
    pub resumes: u64,
    /// How many function values native code has put off dropping
    /// ([`sw_defer_fun`]): compiled code drops them ([`sw_drop_deferred`])
    /// when this isn't 0, at the next point it drops a function value it
    /// was given to drop.
    pub deferred: u64,
    /// The run's freed cells, lent for the call ([`crate::cell_cache`]).
    pub cells: CellCache,
    /// With [`UNREACHABLE`]: the body (as the image numbers them) that
    /// stopped. With [`TEXT_TOO_LONG`], [`BYTES_TOO_LONG`] and
    /// [`ARRAY_TOO_LONG`]: how long the value would be.
    pub reached: u64,
    /// The run's ticks: compiled code takes one the limit allows itself,
    /// and calls [`sw_prim`] to refuse one.
    pub ticks: *mut Ticks,
    /// The run's cache of global values ([`NativeRun::globals`]), one
    /// `Option<Value>` slot (24 bytes) per global: compiled code reads a
    /// slot that holds a value itself, and calls [`sw_global`] for one that
    /// doesn't ([`TAG_NONE`]). The slots are only ever filled during a call,
    /// never moved.
    pub globals: *const Option<Value>,
}

/// The first byte of an empty `Option<Value>` slot: the niche the compiler
/// gives `None` in `Value`'s tag byte. Not promised by Rust, so the layout
/// probe ([`probe_layout`]) checks it, and native code is refused if it
/// differs.
pub const TAG_NONE: u8 = 255;

impl Context {
    pub const GLOBALS_AT: i32 = std::mem::offset_of!(Context, globals) as i32;
    pub const STEPS_AT: i32 = std::mem::offset_of!(Context, steps) as i32;
    pub const STEP_LIMIT_AT: i32 = std::mem::offset_of!(Context, step_limit) as i32;
    pub const FRAMES_AT: i32 = std::mem::offset_of!(Context, frames) as i32;
    pub const FRAME_LIMIT_AT: i32 = std::mem::offset_of!(Context, frame_limit) as i32;
    pub const ERROR_AT: i32 = std::mem::offset_of!(Context, error) as i32;
    pub const STACK_LIMIT_AT: i32 = std::mem::offset_of!(Context, stack_limit) as i32;
    pub const TABLES_AT: i32 = std::mem::offset_of!(Context, tables) as i32;
    pub const DEFERRED_AT: i32 = std::mem::offset_of!(Context, deferred) as i32;
    pub const CELLS_AT: i32 = std::mem::offset_of!(Context, cells) as i32;
    pub const REACHED_AT: i32 = std::mem::offset_of!(Context, reached) as i32;
    pub const TICKS_AT: i32 = std::mem::offset_of!(Context, ticks) as i32;

    /// The error native code stopped with, if any.
    pub fn result(&self) -> Result<(), ResourceError> {
        let known_length = || Some(self.reached).filter(|&length| length != u64::MAX);
        match self.error {
            OK => Ok(()),
            OUT_OF_STEPS => Err(ResourceError::Work),
            UNREACHABLE => Err(ResourceError::Unreachable),
            TEXT_TOO_LONG => Err(ResourceError::TextTooLong(known_length())),
            BYTES_TOO_LONG => Err(ResourceError::BytesTooLong(self.reached)),
            ARRAY_TOO_LONG => Err(ResourceError::ArrayTooLong(known_length())),
            _ => Err(ResourceError::Depth),
        }
    }
}

// ------------------------------------------------------------- the tables

/// The things compiled code uses that live in the host's memory, which it
/// reaches through [`Context::tables`] by number rather than by an address
/// baked into the code (stage S4 of docs/proposals/standalone-executables.md:
/// the same code then works in an object file, linked into another process).
/// `repr(C)`: compiled code reads `pool` and `caches` at
/// [`Tables::POOL_AT`] and [`Tables::CACHES_AT`]; the helpers read the rest.
///
/// The numbering is [`Numbering`]'s, a function of the image alone. An
/// executable built with `--native` carries the tables in that order
/// (`crate::linked`, stage NO6 of docs/proposals/native-only.md).
#[repr(C)]
pub struct Tables {
    /// The image's constant pool: constant `k` at `pool + 24·k`.
    pub pool: *const Value,
    /// The program's shapes, for the native operations.
    pub shapes: *const Shapes,
    /// Every body's number tables, numbered by [`Numbering::num_table`].
    pub num_tables: *const *const NumTable,
    /// The operations of the image's `Prim`s and `Test`s, numbered by
    /// [`Numbering::op`].
    pub ops: *const PrimOp,
    /// One cache per `Apply` site of the compiled code, numbered by the
    /// compiler.
    pub caches: *mut ApplyCache,
    pub n_caches: u64,
}

impl Tables {
    pub const POOL_AT: i32 = std::mem::offset_of!(Tables, pool) as i32;
    pub const CACHES_AT: i32 = std::mem::offset_of!(Tables, caches) as i32;
}

/// How compiled code numbers an image's operations and number tables: in
/// the order the image's bodies, then their instructions, first use them.
/// Deterministic: the compiler numbers by it, and writes an executable's
/// tables in its order (`crate::linked::encode`).
pub struct Numbering {
    /// Each distinct operation of a `Prim` or `Test`, in order of first use.
    pub ops: Vec<PrimOp>,
    /// For each body, the number of its first number table.
    num_table_base: Vec<u32>,
    /// How many number tables the image has.
    num_tables: u32,
}

impl Numbering {
    pub fn of(image: &Image) -> Numbering {
        let mut ops = Vec::new();
        let mut num_table_base = Vec::with_capacity(image.codes.len());
        let mut num_tables = 0u32;
        for code in &image.codes {
            num_table_base.push(num_tables);
            num_tables += code.num_tables.len() as u32;
            for instr in &code.instrs {
                if let Instr::Prim { op, .. } | Instr::Test { op, .. } = instr
                    && !ops.contains(op)
                {
                    ops.push(*op);
                }
            }
        }
        Numbering {
            ops,
            num_table_base,
            num_tables,
        }
    }

    /// The number of `op`, which the image uses in a `Prim` or `Test`.
    pub fn op(&self, op: PrimOp) -> u32 {
        self.ops
            .iter()
            .position(|o| *o == op)
            .expect("the image uses the operation") as u32
    }

    /// The number of body `code`'s number table `table`.
    pub fn num_table(&self, code: u32, table: u32) -> u32 {
        self.num_table_base[code as usize] + table
    }
}

/// The memory a [`Tables`] points into that it owns (a copy of the
/// shapes, the number tables' addresses, the operations, the caches); the
/// pool and the number tables are the image's (`run --native`) or the
/// executable's tables (`crate::linked::LinkedTables`), which must outlive
/// any code that reads them. The store only records their addresses and
/// never reads through them itself, so making one is safe; the promise
/// that they live is made where code is given the store,
/// [`Crossing::new`]. The shapes are copied because they sit inside the
/// `Program`, which moves: `run --native` read the copy left behind in a
/// returned stack frame, which Linux overwrote (stage NO7 of
/// docs/proposals/native-only.md).
pub struct TableStore {
    tables: *mut Tables,
    shapes: *mut Shapes,
    num_tables: *mut [*const NumTable],
    ops: *mut [PrimOp],
    caches: *mut [ApplyCache],
}

impl TableStore {
    /// The tables for compiled code of `image` (of `program`) with
    /// `n_caches` `Apply` sites.
    pub fn new(program: &Program, image: &Image, n_caches: usize) -> TableStore {
        let numbering = Numbering::of(image);
        let store = TableStore::from_parts(
            &program.shapes,
            &image.pool,
            image.codes.iter().flat_map(|code| &code.num_tables),
            numbering.ops.into_boxed_slice(),
            n_caches,
        );
        // SAFETY: `num_tables` was made from a boxed slice just above.
        #[allow(unsafe_code)]
        let len = unsafe { (&(*store.num_tables)).len() };
        debug_assert_eq!(len, numbering.num_tables as usize);
        store
    }

    /// The tables for compiled code whose constant pool is `pool`, whose
    /// number tables are `num_tables` and operations `ops` (both in
    /// [`Numbering`]'s order), with `n_caches` `Apply` sites. `pool` and
    /// `num_tables` must outlive code that reads them through the store,
    /// and not move ([`Crossing::new`]); `shapes` is copied.
    pub fn from_parts<'t>(
        shapes: &Shapes,
        pool: &[Value],
        num_tables: impl IntoIterator<Item = &'t NumTable>,
        ops: Box<[PrimOp]>,
        n_caches: usize,
    ) -> TableStore {
        let num_tables: Box<[*const NumTable]> = num_tables
            .into_iter()
            .map(|t| t as *const NumTable)
            .collect();
        let caches: Box<[ApplyCache]> = (0..n_caches).map(|_| ApplyCache::new()).collect();
        // Raw from here on: compiled code reads and writes through them.
        let num_tables = Box::into_raw(num_tables);
        let ops = Box::into_raw(ops);
        let caches = Box::into_raw(caches);
        let shapes = Box::into_raw(Box::new(*shapes));
        let tables = Box::into_raw(Box::new(Tables {
            pool: pool.as_ptr(),
            shapes,
            num_tables: num_tables.cast::<*const NumTable>(),
            ops: ops.cast::<PrimOp>(),
            caches: caches.cast::<ApplyCache>(),
            n_caches: n_caches as u64,
        }));
        TableStore {
            tables,
            shapes,
            num_tables,
            ops,
            caches,
        }
    }

    /// For [`Context::tables`].
    pub fn tables(&self) -> *const Tables {
        self.tables
    }
}

impl Drop for TableStore {
    #[allow(unsafe_code)]
    fn drop(&mut self) {
        // SAFETY: each came from `Box::into_raw` in `new` and is freed once;
        // no compiled code runs once the store is dropped.
        unsafe {
            drop(Box::from_raw(self.tables));
            drop(Box::from_raw(self.shapes));
            drop(Box::from_raw(self.num_tables));
            drop(Box::from_raw(self.ops));
            drop(Box::from_raw(self.caches));
        }
    }
}

/// What native code counts on from and reads, for the length of one call
/// from the runtime into it ([`Crossing`]): the run's constants cache and
/// effect counts, its counters, and what frames gave up on an error exit.
pub(crate) struct NativeRun<'a> {
    pub outline: &'a Outline,
    /// Each global's value, once known: a constant's, or a function value
    /// (stage NO4 of docs/proposals/native-only.md: the run's own, where it
    /// was the machine's). Native code reads and fills it, so a constant is
    /// computed once per run.
    pub globals: &'a mut [Option<Value>],
    /// Each capture-free lambda's shared closure, once built
    /// (`Instr::StaticClosure`), by lambda number.
    pub statics: &'a mut [Option<Value>],
    /// The effect runtime's work so far, which native code adds to.
    pub counts: &'a mut EffectCounts,
    /// Steps so far in this stretch; native code's steps are added.
    pub steps: u64,
    /// The run's ticks, which `%tick()` takes ([`sw_prim`]).
    pub ticks: &'a mut Ticks,
    /// Frames pending, the called body's included.
    pub frames: u64,
    pub limits: Limits,
    /// Values frames gave up on leaving with an error ([`sw_unwind`]), in
    /// the order they left.
    pub unwound: Vec<Vec<Value>>,
    /// A tail call's arguments, dropped after the rest.
    pub tail: Vec<Value>,
    /// Each native frame's closure and pending arguments, as it left: the
    /// machine keeps them in its frames, which it clears before registers.
    pub held: Vec<Vec<Value>>,
    /// The function values put off dropping ([`sw_defer_fun`]), as words,
    /// the last put off last.
    pub deferred: Vec<u64>,
    /// The body of each native frame that left with an error
    /// ([`sw_unwind`]'s mode 2), innermost first: what the depth note counts,
    /// as the machine counts its frames (`Machine::depth_report`).
    pub bodies: Vec<u32>,
    /// [`Context::stack_limit`]: the lowest stack address native code may
    /// call from.
    pub stack_floor: u64,
    /// The run's freed cells, lent to each call's context.
    pub cells: &'a mut CellCache,
    /// The body that stopped with [`UNREACHABLE`], if one did.
    pub reached: Option<u32>,
}

impl NativeRun<'_> {
    /// After a failed call: drops what the frames gave up as the machine
    /// drops its frames and registers after a failed run
    /// (`State::release_failed`): every frame's closure and pending
    /// arguments, outermost first, then every frame's registers likewise,
    /// then a tail call's fetched arguments. Frames left innermost first.
    pub fn release_failed(&mut self) {
        let held = std::mem::take(&mut self.held);
        for group in held.into_iter().rev() {
            drop(group);
        }
        let unwound = std::mem::take(&mut self.unwound);
        for segment in unwound.into_iter().rev() {
            drop(segment);
        }
        drop(std::mem::take(&mut self.tail));
    }
}

/// A program's compiled code, wherever it is (JIT-compiled memory, or
/// linked into a standalone executable): what [`NativeExecutor`] runs.
///
/// Safe to implement: the only way to have a [`Crossing`] is the unsafe
/// [`Crossing::new`], whose caller promises that what the crossing points
/// into lives as long as it does. An implementation holds its crossing
/// together with that storage (`stitchwort_native::n1::Islands` owns the
/// image; a standalone executable's tables are in the process forever).
pub trait NativeIslands {
    /// The code's tables, the ways into it, and the program it's for.
    fn crossing(&self) -> &Crossing;
}

// ------------------------------------------------------------ the crossing

/// The trampoline into the compiled entry body: `(context, result)`, in
/// the host's C calling convention. It calls the body with the context's
/// frames pending (its own included) and writes the result.
pub type EnterTrampoline = unsafe extern "C" fn(*mut Context, *mut Value);

/// A trampoline into an apply stub (`apply{n}`, one per number of
/// arguments the runner passes): `(context, function value, arguments,
/// result)`, in the host's C calling convention. The function value and
/// the arguments are moved in; the stub counts the step and the frame as
/// the machine's `apply` does, with the context's frames pending.
pub type ApplyTrampoline = unsafe extern "C" fn(*mut Context, *mut Value, *mut Value, *mut Value);

/// The trampoline into the effect runtime's loop (`rt_loop`) for a runner
/// that takes computations apart: `(context, computation, handler's word,
/// result)`, in the host's C calling convention; the computation and the
/// handler are moved in.
pub type StepTrampoline = unsafe extern "C" fn(*mut Context, *mut Value, u64, *mut Value);

/// Room kept above the end of the thread's stack, so that the lowest
/// address native code may touch is clear of the guard page (which some
/// systems count in the stack the thread reports).
const STACK_MARGIN: u64 = 256 * 1024;

/// The lowest address of the calling thread's stack, from the system's
/// record of it (macOS: `pthread_get_stackaddr_np` and
/// `pthread_get_stacksize_np`; Linux: `pthread_getattr_np` and
/// `pthread_attr_getstack`), or `None` if it can't be found or the
/// platform isn't one of those: a native run is then refused rather than
/// trusted.
#[cfg(target_os = "macos")]
#[allow(unsafe_code)]
pub fn thread_stack_low() -> Option<u64> {
    // SAFETY: both only read the calling thread's own record.
    let (top, size) = unsafe {
        let me = libc::pthread_self();
        (
            libc::pthread_get_stackaddr_np(me) as usize,
            libc::pthread_get_stacksize_np(me),
        )
    };
    top.checked_sub(size).map(|low| low as u64)
}

/// As above, for Linux.
#[cfg(target_os = "linux")]
#[allow(unsafe_code)]
pub fn thread_stack_low() -> Option<u64> {
    // SAFETY: `attr` is initialised by `pthread_getattr_np` (which we
    // check) before anything reads it, and destroyed once; `base` and
    // `size` are locals it writes.
    unsafe {
        let mut attr = std::mem::MaybeUninit::<libc::pthread_attr_t>::uninit();
        if libc::pthread_getattr_np(libc::pthread_self(), attr.as_mut_ptr()) != 0 {
            return None;
        }
        let mut base = std::ptr::null_mut::<libc::c_void>();
        let mut size: libc::size_t = 0;
        let ok = libc::pthread_attr_getstack(attr.as_ptr(), &mut base, &mut size) == 0;
        libc::pthread_attr_destroy(attr.as_mut_ptr());
        (ok && !base.is_null()).then_some(base as u64)
    }
}

/// Other platforms can't say, so a native run there is refused.
#[cfg(not(any(target_os = "macos", target_os = "linux")))]
pub fn thread_stack_low() -> Option<u64> {
    None
}

/// What the host (the driver, the runner, the CLI) may have used above
/// the crossing into native code, and [`ONCE_ROOM`]: so the host itself may
/// use that much less.
pub const HOST_ROOM: usize = 8 * 1024 * 1024;
/// What a runtime helper may use at the bottom of the stack (freeing a
/// value, a big number's arithmetic, a native operation). It has that much
/// below the stack-pointer check's floor when the frame counter stops a run,
/// and [`ONCE_ROOM`] less when the check does.
pub const HELPER_ROOM: usize = 8 * 1024 * 1024;

/// What the frames of large loops may use that are pending once at most, all
/// told, as they aren't counted in the widest frame (`n1`'s `runs_once`).
/// It isn't added to the stack, so that no program gets fewer frames under
/// [`STACK_CAP`]: the floor is that much lower ([`floor_depth`]), which takes
/// it from [`HOST_ROOM`].
pub const ONCE_ROOM: usize = 256 * 1024;

/// The most stack a native run may reserve (D1299 of
/// docs/proposals/native-only.md): `build --native` and `run --native` fail
/// for a program whose frames, at its frame limit, would need more.
pub const STACK_CAP: u64 = 64 * 1024 * 1024 * 1024;

/// The stack a native run reserves (§3 of docs/proposals/native-only.md):
/// room for `frame_limit` frames of at most `max_frame` bytes each, and one
/// more (the check runs before a call pushes its frame), so that the frame
/// counter always fires before the stack-pointer check behind it
/// ([`counter_fires_first`]), with the host's and the helpers' room, rounded
/// up to a whole MiB. `None` if that passes [`STACK_CAP`].
pub fn native_stack(frame_limit: u64, max_frame: usize) -> Option<usize> {
    const MIB: u64 = 1024 * 1024;
    let needed = frame_limit
        .checked_add(1)?
        .checked_mul(max_frame as u64)?
        .checked_add((HOST_ROOM + HELPER_ROOM) as u64)?;
    let rounded = needed.div_ceil(MIB).checked_mul(MIB)?;
    if rounded > STACK_CAP {
        return None;
    }
    usize::try_from(rounded).ok()
}

/// The frame limit of a native run of code whose frames are at most
/// `max_frame` bytes, when the most it may have is `ceiling` frames
/// (`Limits::native_frames`): the ceiling, or fewer if `ceiling` frames
/// would need more than [`STACK_CAP`]. It is the most frames for which
/// [`native_stack`] gives a stack, so a program is never refused for the
/// default depth, only given less of it, and the same program on the same
/// build always stops at the same depth.
pub fn native_frame_limit(ceiling: usize, max_frame: usize) -> usize {
    let room = STACK_CAP.saturating_sub((HOST_ROOM + HELPER_ROOM) as u64);
    // One frame is kept back for the check that runs before a call pushes
    // its frame, as in `native_stack`.
    let fit = (room / (max_frame as u64).max(1)).saturating_sub(1);
    ceiling.min(usize::try_from(fit).unwrap_or(usize::MAX))
}

/// How far below the crossing the stack-pointer check puts its floor, for
/// a stack of `stack_size` bytes and bodies of at most `max_frame`: the
/// whole stack less the host's and helpers' room and one more frame (the
/// check runs before a call pushes its frame), but [`ONCE_ROOM`] deeper, as
/// that much may be used by frames no bound counts. The run still asks for
/// all of [`HELPER_ROOM`] below the floor (`NativeRun::stack_floor`), so a
/// host that has used more than the rest of its room is refused there.
/// `None` if the stack is too small for that.
pub fn floor_depth(stack_size: usize, max_frame: usize) -> Option<usize> {
    Some(stack_size.checked_sub(HOST_ROOM + HELPER_ROOM + max_frame)? + ONCE_ROOM)
}

/// Whether the frame counter always fires before the stack-pointer check:
/// `frame_limit` frames of at most `max_frame`, and [`ONCE_ROOM`], fit above
/// the floor.
pub fn counter_fires_first(frame_limit: u64, stack_size: usize, max_frame: usize) -> bool {
    floor_depth(stack_size, max_frame).is_some_and(|depth| {
        let frames = frame_limit.saturating_mul(max_frame as u64);
        frames.saturating_add(ONCE_ROOM as u64) <= depth as u64
    })
}

/// Compiled code, wherever it is (JIT-compiled memory, or linked into a
/// standalone executable): the tables the code is given in the
/// [`Context`], and the ways into it from the runtime (stage NO4 of
/// docs/proposals/native-only.md): the entry, an apply stub, and the
/// effect runtime's loop. Shared by `run --native`'s JIT and a standalone
/// executable's linked code, so the two can't drift.
///
/// It carries the [`Outline`] of the program the code was compiled from,
/// so the runner can't be given code for one program and the outline of
/// another: [`NativeExecutor::new`] takes the crossing's.
///
/// Its fields are private and it is made only by the unsafe
/// [`Crossing::new`], so what [`Crossing::enter`] and the others call
/// through is what that constructor's caller vouched for.
pub struct Crossing {
    /// For each global: its code as a function value's, or null
    /// ([`Context::functions`]).
    functions: Box<[*const u8]>,
    /// For each lambda: its code, or null ([`Context::lambdas`]).
    lambdas: Box<[*const u8]>,
    /// Into the compiled entry body.
    enter: EnterTrampoline,
    /// Into the body of each constant compiled as a root of its own (the
    /// tests `stitchwort test --native` runs), by global; empty if none
    /// was.
    constants: Box<[Option<EnterTrampoline>]>,
    /// Into the apply stubs for one and two arguments: what the runner
    /// passes.
    apply: [ApplyTrampoline; 2],
    /// Into the effect runtime's loop, if the code has it.
    step: Option<StepTrampoline>,
    /// What the code refers to by number ([`Context::tables`]).
    tables: TableStore,
    /// A bound on the stack one counted frame uses: the widest body with
    /// the runtime's frames that may come with it.
    max_frame: usize,
    /// [`Context::resumes`].
    resumes: bool,
    /// Whether the code stops where an operation on numbers runs out of
    /// steps ([`Crossing::counting_words`]).
    number_words: bool,
    /// What the runtime knows of the program the code was compiled from.
    outline: Outline,
}

/// Where a [`Crossing`]'s code is and what it's like: its tables, its
/// trampolines, a bound on its frames (`max_frame` bytes), and whether it
/// has the effect runtime's bodies that run resumptions (`resumes`,
/// [`Context::resumes`]).
pub struct CrossingCode {
    pub functions: Box<[*const u8]>,
    pub lambdas: Box<[*const u8]>,
    pub enter: EnterTrampoline,
    /// [`Crossing`]'s `constants`: for each global, the trampoline into
    /// its body if it's a constant compiled as a root; may be empty.
    pub constants: Box<[Option<EnterTrampoline>]>,
    pub apply: [ApplyTrampoline; 2],
    pub step: Option<StepTrampoline>,
    pub max_frame: usize,
    pub resumes: bool,
}

impl Crossing {
    /// The crossing for `code`, with `tables`, compiled from the program
    /// `outline` describes.
    ///
    /// # Safety
    /// - `code`'s trampolines are finished code of their kinds (each of
    ///   `constants` an entry trampoline into its global's body), and its
    ///   `functions` and `lambdas` are null or finished code of the
    ///   program's globals and lambdas, compiled against `tables` and
    ///   `outline`'s program (its shapes, numbering and globals), with
    ///   frames of at most `max_frame` bytes, but for bodies that can have
    ///   one frame pending at most, of [`ONCE_ROOM`] bytes in all;
    ///   `resumes` says whether it has
    ///   the effect runtime's bodies.
    /// - That code, and the pool and number tables `tables` points into,
    ///   stay mapped, unchanged and in place for as long as the crossing
    ///   exists. The caller upholds this by owning (or outliving) them
    ///   alongside the crossing, and by not handing the crossing to code
    ///   that could separate the two.
    #[allow(unsafe_code)]
    pub unsafe fn new(code: CrossingCode, tables: TableStore, outline: Outline) -> Crossing {
        let CrossingCode {
            functions,
            lambdas,
            enter,
            constants,
            apply,
            step,
            max_frame,
            resumes,
        } = code;
        Crossing {
            functions,
            lambdas,
            enter,
            constants,
            apply,
            step,
            tables,
            max_frame,
            resumes,
            number_words: false,
            outline,
        }
    }

    /// The crossing for code compiled to be run with
    /// [`Limits::number_words`] on, if `on`. Other code would run on past
    /// its step limit there, so such a run panics.
    pub fn counting_words(mut self, on: bool) -> Crossing {
        self.number_words = on;
        self
    }

    /// A bound on the stack one counted frame uses.
    pub fn max_frame(&self) -> usize {
        self.max_frame
    }

    /// What the runtime knows of the program the code was compiled from.
    pub fn outline(&self) -> &Outline {
        &self.outline
    }

    /// The context for a call from the runtime, with `run`'s counters.
    fn context(&self, run: &mut NativeRun<'_>) -> Context {
        assert!(
            self.number_words || !run.limits.number_words,
            "internal error: native code compiled without counting numbers' words"
        );
        Context {
            steps: run.steps,
            step_limit: run.limits.steps,
            frames: run.frames,
            frame_limit: run.limits.frames as u64,
            number_words: u64::from(run.limits.number_words),
            error: OK,
            stack_limit: run.stack_floor,
            functions: self.functions.as_ptr(),
            lambdas: self.lambdas.as_ptr(),
            run: (run as *mut NativeRun<'_>).cast::<NativeRun<'static>>(),
            tables: self.tables.tables(),
            resumes: u64::from(self.resumes),
            deferred: 0,
            cells: run.cells.lend(),
            reached: 0,
            ticks: &raw mut *run.ticks,
            globals: run.globals.as_ptr(),
        }
    }

    /// The steps and the error a call left in `context`, and its result.
    ///
    /// # Safety
    /// `out` was written by the call (a whole value: `Erased` after an
    /// error).
    #[allow(unsafe_code)]
    unsafe fn finish(
        context: &mut Context,
        out: MaybeUninit<Value>,
        run: &mut NativeRun<'_>,
    ) -> Result<Value, ResourceError> {
        // SAFETY: the caller's contract.
        let result = unsafe { out.assume_init() };
        run.steps = context.steps;
        *run.cells = std::mem::take(&mut context.cells);
        if context.error == UNREACHABLE {
            run.reached = u32::try_from(context.reached).ok();
        }
        context.result().map(|()| result)
    }

    /// Runs the compiled entry body, its frame counted by the caller
    /// (`run.frames` includes it): its value.
    ///
    /// Private, and safe because of who can call it: only
    /// [`NativeExecutor::cross`] makes a [`NativeRun`] (crate-private, and
    /// that is its only constructor), for this crossing's outline, with a
    /// `stack_floor` it checked against the thread's real stack
    /// ([`NativeExecutor::stack_floor`]) to leave [`HELPER_ROOM`] and a
    /// frame of it below. The code and tables are valid by
    /// [`Crossing::new`]'s contract.
    #[allow(unsafe_code)]
    fn enter(&self, run: &mut NativeRun<'_>) -> Result<Value, ResourceError> {
        let mut context = self.context(run);
        let mut out = MaybeUninit::<Value>::uninit();
        // SAFETY: finished entry code with live tables (`Crossing::new`'s
        // contract), on a stack it can't run off (`run.stack_floor`, checked
        // against the thread's); the
        // pointers are to locals.
        unsafe { (self.enter)(&mut context, out.as_mut_ptr()) };
        // SAFETY: the entry wrote a whole value.
        unsafe { Crossing::finish(&mut context, out, run) }
    }

    /// Runs the compiled body of constant `g`, a root of its own, its frame
    /// counted by the caller, as [`Crossing::enter`] runs the entry's: its
    /// value, or `None` if `g` wasn't compiled as a root.
    ///
    /// Private and safe for the reasons [`Crossing::enter`] is.
    #[allow(unsafe_code)]
    fn enter_constant(
        &self,
        g: u32,
        run: &mut NativeRun<'_>,
    ) -> Option<Result<Value, ResourceError>> {
        let trampoline = (*self.constants.get(g as usize)?)?;
        let mut context = self.context(run);
        let mut out = MaybeUninit::<Value>::uninit();
        // SAFETY: as in `enter`: a finished entry trampoline into the
        // constant's body (`Crossing::new`'s contract).
        unsafe { trampoline(&mut context, out.as_mut_ptr()) };
        // SAFETY: the body wrote a whole value.
        Some(unsafe { Crossing::finish(&mut context, out, run) })
    }

    /// Whether constant `g` was compiled as a root of its own.
    pub fn has_constant(&self, g: u32) -> bool {
        matches!(self.constants.get(g as usize), Some(Some(_)))
    }

    /// `f` applied to `args` (one or two) through the apply stub, as the
    /// machine's `apply` does it with `run.frames` pending.
    ///
    /// Private and safe for the reasons [`Crossing::enter`] is.
    #[allow(unsafe_code)]
    fn apply(
        &self,
        f: Value,
        args: Vec<Value>,
        run: &mut NativeRun<'_>,
    ) -> Result<Value, ResourceError> {
        let trampoline = match args.len() {
            1 => self.apply[0],
            2 => self.apply[1],
            n => internal(format_args!("was asked to apply a function to {n} values")),
        };
        let mut context = self.context(run);
        let mut f = std::mem::ManuallyDrop::new(f);
        let mut args = std::mem::ManuallyDrop::new(args);
        let mut out = MaybeUninit::<Value>::uninit();
        // SAFETY: as in `enter`; `f` and `args` are whole values the stub
        // takes (moved: neither is dropped here).
        unsafe { trampoline(&mut context, &mut *f, args.as_mut_ptr(), out.as_mut_ptr()) };
        // SAFETY: the stub took the function value and the arguments
        // (moved), so the vector gives back only its buffer; it wrote a
        // whole value to `out`.
        unsafe {
            args.set_len(0);
            std::mem::ManuallyDrop::drop(&mut args);
            Crossing::finish(&mut context, out, run)
        }
    }

    /// Computation `c` run by the effect runtime's loop for `handler`
    /// (`Handler::Step`: up to its first operation), with `run.frames`
    /// pending.
    ///
    /// Private and safe for the reasons [`Crossing::enter`] is.
    #[allow(unsafe_code)]
    fn step(
        &self,
        c: Value,
        handler: Rc<Handler>,
        run: &mut NativeRun<'_>,
    ) -> Result<Value, ResourceError> {
        let Some(trampoline) = self.step else {
            internal(format_args!(
                "has no effect runtime, but was given a computation to run"
            ))
        };
        let mut context = self.context(run);
        let mut c = std::mem::ManuallyDrop::new(c);
        let handler = Rc::into_raw(handler) as u64;
        let mut out = MaybeUninit::<Value>::uninit();
        // SAFETY: as in `enter`, with the effect runtime's loop, which
        // takes `c` and the handler's count (moved).
        unsafe { trampoline(&mut context, &mut *c, handler, out.as_mut_ptr()) };
        // SAFETY: the loop took the computation and the handler, and wrote
        // a whole value.
        unsafe { Crossing::finish(&mut context, out, run) }
    }
}

// --------------------------------------------------------- the executor

/// Runs a program as native code, for the `IO` runner (`crate::run`'s
/// `Runner`, stage NO4 of docs/proposals/native-only.md): the entry is
/// compiled, a function the runner applies is entered through an apply
/// stub, and a computation it takes apart is run by the effect runtime's
/// loop. Every call starts from the runner, near the top of the stack, so
/// nothing nests; the machine runs nothing.
///
/// It holds what the machine held between calls: the constants computed
/// so far, the effect counts, and the steps of the stretch. What it knows
/// of the program is its code's [`Outline`] (stage NO6,
/// [`Crossing::outline`]): an executable built with `--native` has no
/// program or image.
///
/// It isn't `Send` (its code isn't): the stack floor it fixes at the first
/// crossing is the first caller's thread's.
pub struct NativeExecutor {
    /// The compiled code, which owns (or outlives) what its tables point
    /// into, and the outline of its program.
    code: Box<dyn NativeIslands>,
    globals: Vec<Option<Value>>,
    statics: Vec<Option<Value>>,
    counts: EffectCounts,
    steps: u64,
    ticks: Ticks,
    limits: Limits,
    /// The stack native code runs on, in bytes ([`native_stack`]).
    stack_size: usize,
    /// [`NativeRun::stack_floor`], fixed at the first crossing, whose stack
    /// is the host's, near the top: every crossing is from the runner.
    stack_floor: Option<u64>,
    /// The bodies with the most frames pending when the frame limit was
    /// last hit, as the machine's `deepest`.
    deepest: Vec<(u32, usize)>,
    /// The body that last stopped with [`UNREACHABLE`].
    reached: Option<u32>,
    /// The run's freed cells, freed when it ends.
    cells: CellCache,
}

impl NativeExecutor {
    /// The executor for `code` (which says what program it's for), run on
    /// a stack of `stack_size` bytes: [`native_stack`] for `limits`, so that
    /// the frame counter fires first and the stack-pointer check behind it
    /// never does.
    ///
    /// The claim that the thread has that stack is checked, at the first
    /// crossing, against the thread's real stack ([`thread_stack_low`]):
    /// the thread must have at least `stack_size - HOST_ROOM` bytes of
    /// stack below the place the runner crosses from (a thread whose stack
    /// is `stack_size` bytes, which has used less than [`HOST_ROOM`] of it
    /// by then). If it doesn't, or the platform can't say, the run stops
    /// with [`ResourceError::Depth`] before any native code runs.
    pub fn new(code: Box<dyn NativeIslands>, limits: Limits, stack_size: usize) -> NativeExecutor {
        NativeExecutor {
            globals: vec![None; code.crossing().outline().globals.len()],
            statics: vec![None; code.crossing().outline().lambda_params.len()],
            code,
            counts: EffectCounts::default(),
            steps: 0,
            ticks: Ticks::default(),
            limits,
            stack_size,
            stack_floor: None,
            deepest: Vec::new(),
            reached: None,
            cells: CellCache::default(),
        }
    }

    /// [`NativeRun::stack_floor`]: `stack_size` less the host's and the
    /// helpers' room and one frame below here, at the first crossing, if
    /// the thread's stack reaches that far.
    fn stack_floor(&mut self) -> Result<u64, ResourceError> {
        if let Some(floor) = self.stack_floor {
            return Ok(floor);
        }
        let here = {
            let marker = 0u8;
            std::hint::black_box(&marker) as *const u8 as u64
        };
        let max_frame = self.code.crossing().max_frame();
        let floor = match floor_depth(self.stack_size, max_frame) {
            Some(depth) => {
                // Native code goes down to the floor, then a helper may use
                // `HELPER_ROOM`, and a frame is pushed past the check.
                let floor = here.checked_sub(depth as u64).ok_or(ResourceError::Depth)?;
                let lowest = floor
                    .checked_sub((HELPER_ROOM + max_frame) as u64)
                    .ok_or(ResourceError::Depth)?;
                let real = thread_stack_low().ok_or(ResourceError::Depth)?;
                if lowest < real.saturating_add(STACK_MARGIN) {
                    return Err(ResourceError::Depth);
                }
                floor
            }
            // No room for even one frame: every call stops.
            None => u64::MAX,
        };
        self.stack_floor = Some(floor);
        Ok(floor)
    }

    /// The effect runtime's work so far ([`crate::effect`]), for tests.
    pub fn effect_counts(&self) -> EffectCounts {
        self.counts
    }

    /// The value of global `g`, as the machine's `Machine::global` gives
    /// it: a constant is computed in a frame of its own the first time,
    /// and kept; a function is a function value. For a runner that asks for
    /// a global by name rather than running the entry (`stitchwort test
    /// --native`). `None` if `g` is a constant not yet computed whose body
    /// wasn't compiled as a root ([`Crossing::has_constant`]).
    pub fn global(&mut self, g: u32) -> Option<Result<Value, ResourceError>> {
        if let Some(v) = self.globals.get(g as usize)? {
            return Some(Ok(v.clone()));
        }
        let kind = self.code.crossing().outline().globals[g as usize].kind;
        let value = match kind {
            Kind::Constant => {
                if !self.code.crossing().has_constant(g) {
                    return None;
                }
                // Counted as the machine's `push` of the constant's frame.
                self.steps += 1;
                if self.steps > self.limits.steps {
                    return Some(Err(ResourceError::Work));
                }
                if self.limits.frames == 0 {
                    return Some(Err(ResourceError::Depth));
                }
                // `has_constant` was checked, so the crossing enters it.
                let out = self.cross(1, |crossing, run| {
                    crossing
                        .enter_constant(g, run)
                        .unwrap_or(Err(ResourceError::Work))
                });
                match out {
                    Ok(v) => v,
                    Err(e) => return Some(Err(e)),
                }
            }
            Kind::Native(op) if op.arity() == 0 => Value::Erased,
            _ => Value::Fun(new_fun(Fun::Global(g))),
        };
        self.globals[g as usize] = Some(value.clone());
        Some(Ok(value))
    }

    /// The constants computed so far, taken out, leaving none: to run
    /// something as on a fresh machine (a partial test, which
    /// `stitchwort test` runs on a machine of its own) without losing them
    /// for what comes after ([`NativeExecutor::restore_globals`]).
    pub fn set_aside_globals(&mut self) -> Vec<Option<Value>> {
        let fresh = vec![None; self.globals.len()];
        std::mem::replace(&mut self.globals, fresh)
    }

    /// Puts back what [`NativeExecutor::set_aside_globals`] took out.
    pub fn restore_globals(&mut self, globals: Vec<Option<Value>>) {
        assert_eq!(
            globals.len(),
            self.globals.len(),
            "another program's globals"
        );
        self.globals = globals;
    }

    /// Calls into the code with `frames` pending, as `call` does it, and
    /// drops what its frames gave up if it fails.
    fn cross(
        &mut self,
        frames: u64,
        call: impl FnOnce(&Crossing, &mut NativeRun<'_>) -> Result<Value, ResourceError>,
    ) -> Result<Value, ResourceError> {
        let stack_floor = self.stack_floor()?;
        let crossing = self.code.crossing();
        let mut run = NativeRun {
            outline: crossing.outline(),
            globals: &mut self.globals,
            statics: &mut self.statics,
            counts: &mut self.counts,
            steps: self.steps,
            ticks: &mut self.ticks,
            frames,
            limits: self.limits,
            unwound: Vec::new(),
            tail: Vec::new(),
            held: Vec::new(),
            deferred: Vec::new(),
            bodies: Vec::new(),
            stack_floor,
            cells: &mut self.cells,
            reached: None,
        };
        let out = call(crossing, &mut run);
        self.steps = run.steps;
        if matches!(out, Err(ResourceError::Depth)) {
            // Out of frames (or, were the bound wrong, at the stack check
            // behind them): the frames that left, by body, as the machine
            // counts its own.
            self.deepest = crate::shared::deepest(run.bodies.iter().copied());
        }
        if run.reached.is_some() {
            self.reached = run.reached;
        }
        if out.is_err() {
            run.release_failed();
            // A failed crossing ends the run.
            *run.cells = CellCache::default();
        }
        // Compiled code drops every function value it put off
        // (`sw_defer_fun`) at the next one it was given to drop, so none is
        // left over from a run that returned; one that failed drops any left.
        debug_assert!(
            out.is_err() || run.deferred.is_empty(),
            "a function value put off and never dropped"
        );
        while let Some(fun) = run.deferred.pop() {
            // SAFETY: the word of a function value native code gave up.
            #[allow(unsafe_code)]
            drop(unsafe { from_words(u64::from(TAG_FUN), fun, 0) });
        }
        out
    }
}

impl crate::run::Executor for NativeExecutor {
    fn entry(&mut self) -> Result<Value, ResourceError> {
        // Counted as the machine's `push` of the entry's frame counts it.
        self.steps += 1;
        if self.steps > self.limits.steps {
            return Err(ResourceError::Work);
        }
        if self.limits.frames == 0 {
            return Err(ResourceError::Depth);
        }
        self.cross(1, |crossing, run| crossing.enter(run))
    }

    fn call(&mut self, f: Value, args: Vec<Value>) -> Result<Value, ResourceError> {
        self.cross(0, |crossing, run| crossing.apply(f, args, run))
    }

    fn step_comp(&mut self, c: Value) -> Result<Value, ResourceError> {
        let handler = new_handler(Handler::Step);
        self.cross(0, |crossing, run| crossing.step(c, handler, run))
    }

    fn reset_steps(&mut self) {
        self.steps = 0;
    }

    fn ticks(&mut self) -> &mut Ticks {
        &mut self.ticks
    }

    fn shapes(&self) -> &Shapes {
        &self.code.crossing().outline().shapes
    }

    fn main_row(&self) -> MainRow {
        self.code.crossing().outline().main_row
    }

    fn depth_report(&self) -> Option<String> {
        self.code.crossing().outline().depth_report(&self.deepest)
    }

    fn code_name(&self, code: u32) -> Option<String> {
        self.code.crossing().outline().code_name(code)
    }

    fn unreachable_at(&self) -> Option<Rc<str>> {
        let outline = self.code.crossing().outline();
        let g = crate::shared::global_of_code(&outline.global_code, &outline.folds, self.reached?)?;
        Some(outline.globals[g].name.clone())
    }
}

// ------------------------------------------------------------ the helpers
//
// The runtime functions compiled code calls. Each takes raw pointers, which
// compiled code makes only from: its own registers and temporaries (stack
// slots of whole values, initialised), the tables (constants, number
// tables: the image's, or an executable's), which outlive every run, and the
// context it was given. Each does exactly what the machine's instruction does, in the same
// order, so the allocation trace is the same.

/// Reads a value from the three words native code holds it in.
#[allow(unsafe_code)]
unsafe fn from_words(w0: u64, w1: u64, w2: u64) -> Value {
    let mut out = MaybeUninit::<Value>::uninit();
    let p = out.as_mut_ptr().cast::<u64>();
    // SAFETY: the words are a valid value's (the caller's contract): its
    // tag byte, the variant's fields at their offsets, and padding, which
    // may be anything.
    unsafe {
        p.write(w0);
        p.add(1).write(w1);
        p.add(2).write(w2);
        out.assume_init()
    }
}

// The `sw_*` functions are exported only outside this crate's own test
// target: `cargo test -p stitchwort-rt --lib` links rt twice, once as the
// test crate and once as the rlib that rt's dev-dependencies (driver, elab,
// dev-features) use, so both copies would define every `#[no_mangle]` symbol
// below. In the test build they keep their Rust definitions (tests can call
// them, and their helpers stay used) but not the C names. Release binaries,
// the standalone static library and other crates' test binaries are not
// `cfg(test)` for rt, so they keep the exports.

/// Drops the value held in three words (an owning one whose count may go
/// to zero, or any value under the trace).
///
/// # Safety
/// The words are a value native code owns, and no longer uses.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_drop_words(w0: u64, w1: u64, w2: u64) {
    crate::call_counts::hit(crate::call_counts::Helper::DropWords);
    // SAFETY: the caller's contract.
    drop(unsafe { from_words(w0, w1, w2) });
}

/// Drops the value held in three words, whose last reference native code
/// gives up, putting the cells that frees in the run's cell cache
/// ([`CellCache::release`]).
///
/// The context comes last, so that the value's words go in the registers
/// [`sw_drop_words`] takes them in: with it first, rbmap ran 1.3% more
/// instructions without ever making this call, from the registers chosen
/// around it.
///
/// # Safety
/// As [`sw_drop_words`]'s, with `context` the context native code was given.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_release_words(w0: u64, w1: u64, w2: u64, context: *mut Context) {
    crate::call_counts::hit(crate::call_counts::Helper::ReleaseWords);
    // SAFETY: the caller's contract.
    let v = unsafe { from_words(w0, w1, w2) };
    if crate::alloc_trace::recording() || crate::value_census::SEES_EVERY_CELL {
        return drop(v);
    }
    // SAFETY: the caller's contract; dropping a value runs no native code,
    // so nothing else uses the context meanwhile.
    unsafe { (*context).cells.release(v) };
}

/// Takes a reference to the value held in three words, as `clone` does
/// (for the trace: native code copies the words).
///
/// # Safety
/// The words are a live value native code holds.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_inc(w0: u64, w1: u64, w2: u64) {
    // SAFETY: the caller's contract; the value read from the words isn't
    // dropped, so only the clone's count remains.
    let v = std::mem::ManuallyDrop::new(unsafe { from_words(w0, w1, w2) });
    std::mem::forget(Value::clone(&v));
}

/// Takes the `n` values at `regs` off a frame that is leaving on an error,
/// to be dropped as the machine drops them after a failed run: it clears
/// its frames (each frame's closure and pending arguments, outermost first)
/// and then its registers (one vector for every frame: outermost frame first,
/// each from its lowest register up), then a tail call's fetched arguments.
/// Frames leave innermost first, so [`NativeRun::release_failed`] drops
/// what is kept here last first.
/// `mode`: 0, a frame's registers (a segment); 1, a tail call's arguments;
/// 2, a frame's closure (a group, even of no values: every leaving frame
/// pushes one), with the frame's `body` for the depth note; 3, more for the last group (what the machine keeps in the
/// `Ret` of the frame that just left: an over-application's rest, a
/// `Text.fold`'s function), or, if no frame has left yet (the call failed
/// before its frame was pushed), dropped now, as the machine drops a
/// `Ret` it never pushed.
///
/// # Safety
/// As [`sw_global`]; `regs` points at `n` initialised values, which native
/// code doesn't use again.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_unwind(
    context: *mut Context,
    regs: *mut Value,
    n: u64,
    mode: u64,
    body: u64,
) {
    // SAFETY: the caller's contract.
    let run = unsafe { &mut *(*context).run };
    let values: Vec<Value> = (0..n as usize)
        .map(|i| unsafe { std::mem::take(&mut *regs.add(i)) })
        .collect();
    match mode {
        0 => run.unwound.push(values),
        1 => run.tail.extend(values),
        2 => {
            run.held.push(values);
            run.bodies.push(body as u32);
        }
        _ => match run.held.last_mut() {
            Some(group) => group.extend(values),
            None => drop(values),
        },
    }
}

/// Drops the `n` values at `regs`, lowest first (as a vector of them is
/// dropped).
///
/// # Safety
/// `regs` points at `n` initialised values, which native code doesn't use
/// again.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_release_up(regs: *mut Value, n: u64) {
    for i in 0..n as usize {
        // SAFETY: within the values.
        drop(unsafe { std::mem::take(&mut *regs.add(i)) });
    }
}

/// A frame's registers in memory: `n` `Erased` values, for a body with too
/// many registers to keep them in Cranelift variables (`n1`'s register
/// file). Freed by [`sw_regs_free`] when the frame leaves.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub extern "C" fn sw_regs_new(n: u64) -> *mut Value {
    let file: Box<[Value]> = (0..n).map(|_| Value::Erased).collect();
    Box::into_raw(file).cast()
}

/// Drops the `n` values at `regs`, highest first (as the machine releases a
/// frame's registers), leaving them `Erased`.
///
/// # Safety
/// `regs` points at `n` initialised values.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_release_down(regs: *mut Value, n: u64) {
    for i in (0..n as usize).rev() {
        // SAFETY: within the values.
        drop(unsafe { std::mem::take(&mut *regs.add(i)) });
    }
}

/// Frees a register file from [`sw_regs_new`], dropping whatever is left in
/// it as [`sw_release_down`] does (nothing, when the frame has released or
/// unwound its registers first).
///
/// # Safety
/// `regs` and `n` are a register file's from [`sw_regs_new`], which native
/// code doesn't use again.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_regs_free(regs: *mut Value, n: u64) {
    // SAFETY: the caller's contract.
    unsafe {
        sw_release_down(regs, n);
        drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(
            regs, n as usize,
        )));
    }
}

/// The most fields a cell has on [`sw_cell_new`]'s and [`sw_cell_free`]'s
/// fixed-size paths, whose layout is a constant; larger cells take a
/// slice's general path.
const FIXED_CELL: u64 = 8;

/// `$fixed::<N>($args)` with `N` the constant `$n` if it's at most
/// [`FIXED_CELL`], otherwise `$general`.
macro_rules! by_arity {
    ($n:expr, $fixed:ident($($arg:expr),*), $general:expr) => {
        match $n {
            0 => $fixed::<0>($($arg),*),
            1 => $fixed::<1>($($arg),*),
            2 => $fixed::<2>($($arg),*),
            3 => $fixed::<3>($($arg),*),
            4 => $fixed::<4>($($arg),*),
            5 => $fixed::<5>($($arg),*),
            6 => $fixed::<6>($($arg),*),
            7 => $fixed::<7>($($arg),*),
            8 => $fixed::<8>($($arg),*),
            _ => {
                const _: () = assert!(FIXED_CELL == 8);
                $general
            }
        }
    };
}

/// `Ctor`: a new, unique cell of `n` uninitialised fields, for native code
/// to fill and hold as `Value::Data(tag, ..)`: its words are
/// `TAG_DATA | tag << 32`, the address returned (the `Rc`'s, where its
/// counts are; the fields start [`RC_VALUE_AT`] after it) and `n`.
///
/// The cell is an `Rc<[MaybeUninit<Value>; n]>` unsized to a slice, so its
/// layout is a constant and its allocation is the one an `Rc<[Value]>` of
/// `n` fields frees (the coercion's guarantee). Records the cell's `alloc`,
/// as the machine does when it builds one: filling it records nothing.
///
/// # Safety
/// Native code writes all `n` fields (values it owns, moved in) before the
/// cell is read or dropped, and from then on owns the cell.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_cell_new(tag: u32, n: u64) -> u64 {
    crate::call_counts::hit(crate::call_counts::Helper::CellNew);
    cell_new(tag, n)
}

#[inline(always)]
fn cell_new(tag: u32, n: u64) -> u64 {
    fn fixed<const N: usize>() -> Rc<[MaybeUninit<Value>]> {
        Rc::new([const { MaybeUninit::uninit() }; N])
    }
    let cell = by_arity!(n, fixed(), Rc::<[Value]>::new_uninit_slice(n as usize));
    let fields = Rc::into_raw(cell).cast::<u8>();
    crate::alloc_trace::alloc_at(tag, fields, n as usize);
    crate::value_census::cell_native(n as usize);
    fields as u64 - RC_VALUE_AT as u64
}

/// Frees a unique cell of `n` fields whose fields `Unpack` has all moved
/// out, at `cell` (a `Value::Data`'s payload word): what dropping it does,
/// without the walk over its fields for values to free. The fields are
/// left as they were (native code doesn't erase them), so they're never
/// read: the cell is freed as one of `MaybeUninit` values, which have no
/// drop.
///
/// # Safety
/// `cell` is the payload of a `Value::Data` of `n` fields native code
/// owns, whose cell is unique and whose every field has been moved out (and
/// may still hold the moved value's words). Native code doesn't use it
/// again.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_cell_free(cell: u64, n: u64) {
    crate::call_counts::hit(crate::call_counts::Helper::CellFree);
    let fields = (cell + RC_VALUE_AT as u64) as *const MaybeUninit<Value>;
    crate::alloc_trace::dec_at(fields.cast(), n as usize, true);
    crate::value_census::cell_freed(n as usize);
    // SAFETY: the caller's contract.
    unsafe { free_emptied(cell, n) };
}

/// [`sw_cell_free`], unrecorded: also how the cell cache frees a block.
///
/// # Safety
/// As [`sw_cell_free`]'s.
#[allow(unsafe_code)]
pub(crate) unsafe fn free_emptied(cell: u64, n: u64) {
    debug_assert_eq!(
        counts_at(cell as *const u8),
        (1, 1),
        "freeing a cell that isn't unique"
    );
    let fields = (cell + RC_VALUE_AT as u64) as *const MaybeUninit<Value>;
    // SAFETY (both paths): the cell is an `Rc<[Value]>` of `n` fields
    // (however it was built), so its data has the size and alignment of
    // `n` `MaybeUninit<Value>`s, which is what `Rc::from_raw` asks of a
    // pointer from an `Rc` of another type. Dropping it frees the cell with
    // that layout, without dropping the (moved-out) fields.
    #[allow(clippy::items_after_statements)]
    fn fixed<const N: usize>(fields: *const MaybeUninit<Value>) {
        drop(unsafe { Rc::from_raw(fields.cast::<[MaybeUninit<Value>; N]>()) });
    }
    by_arity!(
        n,
        fixed(fields),
        drop(unsafe { Rc::from_raw(std::ptr::slice_from_raw_parts(fields, n as usize)) })
    );
}

/// Frees a unique, emptied cell as [`sw_cell_free`] does, for native code
/// whose push onto the run's cell cache found too little room: the cache
/// counts its room again and keeps the cell if it can
/// ([`CellCache::full`]).
///
/// # Safety
/// As [`sw_cell_free`]'s, with `n` from 1 to [`crate::cell_cache::ARITIES`],
/// and `context` the context native code was given.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_cell_cache_full(context: *mut Context, cell: u64, n: u64) {
    if crate::alloc_trace::recording() || crate::value_census::SEES_EVERY_CELL {
        // SAFETY: the caller's contract.
        return unsafe { sw_cell_free(cell, n) };
    }
    crate::call_counts::hit(crate::call_counts::Helper::CellCacheFull);
    // SAFETY: the caller's contract.
    unsafe { (*context).cells.full(cell, n) };
}

/// `CtorReuse`, with the `n` field values at `fields` (moved): the cell
/// held by `token` refilled, if it's unique and has `n` fields, otherwise a
/// new one; the token is used up. Put in `out` (uninitialised).
///
/// # Safety
/// `fields` points at `n` values native code owns; `out` at space for one;
/// `token` points at a register.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_ctor_reuse(
    tag: u32,
    fields: *mut Value,
    n: u64,
    token: *mut Value,
    out: *mut Value,
) {
    crate::call_counts::hit(crate::call_counts::Helper::CtorReuse);
    let n = n as usize;
    // SAFETY: the caller's contract.
    let v = match std::mem::take(unsafe { &mut *token }) {
        Value::Data(_, mut cell) if cell.len() == n && unique(&cell.0) => {
            for i in 0..n {
                let v = unsafe { fields.add(i).read() };
                Rc::get_mut(&mut cell.0).expect("unique")[i] = v;
            }
            crate::alloc_trace::reuse(tag, &cell.0);
            Value::Data(tag, cell)
        }
        _ => {
            let cell: Rc<[Value]> = (0..n).map(|i| unsafe { fields.add(i).read() }).collect();
            crate::alloc_trace::alloc(tag, &cell);
            Value::Data(tag, Fields(cell))
        }
    };
    unsafe { out.write(v) };
}

fn unique(cell: &Rc<[Value]>) -> bool {
    Rc::strong_count(cell) == 1 && Rc::weak_count(cell) == 0
}

/// `Unpack`, on a frame's registers `regs`: takes the constructor out of
/// register `src` and puts its fields in registers, as `pairs` (`n` pairs of
/// a field's index and a register) say, keeping the emptied cell in
/// register `token` if it's unique and `token` isn't `NO_REG`.
///
/// # Safety
/// `regs` points at the frame's registers, which every index is within;
/// `pairs` at `2 * n` indices.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_unpack(
    regs: *mut Value,
    src: u32,
    pairs: *const u32,
    n: u64,
    token: u32,
) {
    crate::call_counts::hit(crate::call_counts::Helper::Unpack);
    // SAFETY: the caller's contract.
    let reg = |r: u32| unsafe { &mut *regs.add(r as usize) };
    let pairs = unsafe { std::slice::from_raw_parts(pairs, 2 * n as usize) };
    let Value::Data(tag, mut cell) = std::mem::take(reg(src)) else {
        panic!("internal error: unpacking a value that isn't a constructor")
    };
    if let Some(slice) = Rc::get_mut(&mut cell.0) {
        for p in pairs.as_chunks::<2>().0 {
            let field = std::mem::take(&mut slice[p[0] as usize]);
            if p[1] != NO_REG {
                *reg(p[1]) = field;
            }
        }
        if token != NO_REG {
            for v in slice.iter_mut() {
                *v = Value::Erased;
            }
            *reg(token) = Value::Data(tag, cell);
        }
    } else {
        for p in pairs.as_chunks::<2>().0 {
            if p[1] != NO_REG {
                *reg(p[1]) = cell[p[0] as usize].clone();
            }
        }
        if token != NO_REG {
            *reg(token) = Value::Erased;
        }
    }
}

/// For an `Unpack` of `want` fields given a cell of another number, `n`: a
/// new, unique cell of the first `want`, in its place. The other fields are
/// dropped, as the machine drops the fields an `Unpack` doesn't take. A cell
/// with too few fields stops the process: there's no value to go on with.
///
/// Only a mistake in the runtime gets here (`n1`'s `fitted` says how), so
/// it's made simple, not fast.
///
/// # Safety
/// `cell` is the payload of a `Value::Data` of `n` fields native code owns,
/// and gives up for the one returned.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_fit_cell(cell: u64, n: u64, want: u64) -> u64 {
    // SAFETY: the caller's contract; the constructor's tag isn't read.
    let old = unsafe { from_words(u64::from(TAG_DATA), cell, n) };
    let Value::Data(_, fields) = &old else {
        unreachable!("a constructor")
    };
    assert!(
        n >= want,
        "internal error: unpacking {want} fields of a cell of {n}"
    );
    let fitted = cell_new(0, want);
    let at = (fitted + RC_VALUE_AT as u64) as *mut Value;
    for (i, field) in fields.iter().take(want as usize).enumerate() {
        // SAFETY: within the new cell's `want` fields, each written once.
        unsafe { at.add(i).write(field.clone()) };
    }
    fitted
}

/// `DropReuse` on registers `src` and `token`: compiled code relies on the
/// token being empty, or a cell of `size` fields nothing else refers to.
///
/// # Safety
/// Both point at registers.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_drop_reuse(src: *mut Value, token: *mut Value, size: u64) {
    crate::call_counts::hit(crate::call_counts::Helper::DropReuse);
    // SAFETY: the caller's contract.
    let v = match std::mem::take(unsafe { &mut *src }) {
        Value::Data(tag, mut cell) if cell.len() as u64 == size && unique(&cell.0) => {
            for v in Rc::get_mut(&mut cell.0).expect("unique").iter_mut() {
                *v = Value::Erased;
            }
            Value::Data(tag, cell)
        }
        _ => Value::Erased,
    };
    unsafe { *token = v };
}

/// A native operation on the values at `args` (`n` pointers to registers),
/// written to register `dst` as the machine's `Prim` writes it.
///
/// # Safety
/// `context` is the running context and `op` an operation's number in its
/// tables; `args` points at `n` pointers to live values, `dst` at a
/// register.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_prim(
    context: *const Context,
    op: u32,
    args: *const *const Value,
    n: u64,
    dst: *mut Value,
) {
    // SAFETY: the caller's contract.
    unsafe {
        let number = op;
        let (shapes, op) = shapes_and_op(context, op);
        crate::call_counts::hit_op(number, op, false);
        if op == PrimOp::Tick {
            // As the machine's: refused at the limit (the runner then ends
            // the run as out of ticks), else counted, and a new stretch.
            let context = &mut *context.cast_mut();
            if !(*context.ticks).take() {
                context.steps = context.step_limit;
                context.error = OUT_OF_STEPS;
                return;
            }
            context.steps = 0;
            *dst = Value::Tag(shapes.unit);
            return;
        }
        let refs = arg_refs(args, n);
        if !charge_prim(&mut *context.cast_mut(), shapes, op, refs) {
            return;
        }
        let v = crate::prims::eval(shapes, op, refs);
        *dst = v;
    }
}

/// Charges the steps of a native whose result's size depends on an argument
/// (`Text.repeat`, `Array.replicate`: [`crate::prims::text_repeat_cost`],
/// [`crate::prims::replicate_cost`]), of building a text
/// ([`crate::prims::text_build_cost`]), and of an operation on big numbers when
/// the context counts their words ([`crate::prims::number_cost`]), as the
/// machine does, before the result is built, so a huge count runs out of
/// steps rather than asking for the memory. False if that is over the limit: the context then has
/// [`OUT_OF_STEPS`], with all the steps used, or [`ARRAY_TOO_LONG`] where
/// the array alone takes more than the limit. False too, with
/// [`TEXT_TOO_LONG`] or [`BYTES_TOO_LONG`], for a text or a `Bytes` longer
/// than one can hold.
///
/// The steps in the context must be current: compiled code writes them out
/// before a call that can charge (and reads them back after).
fn charge_prim(context: &mut Context, shapes: &Shapes, op: PrimOp, args: &[&Value]) -> bool {
    use crate::natives::{ArrayNative, BytesNative, TextNative};
    let cost = match op {
        PrimOp::Bytes(
            BytesNative::FromList | BytesNative::Append | BytesNative::Concat | BytesNative::Utf8,
        ) => match crate::prims::bytes_build_cost(shapes, op, args, context.number_words != 0) {
            Ok(cost) => cost,
            // Too long for any step limit, the largest included.
            Err(crate::prims::BytesRefused::TooLong(bytes)) => {
                context.steps = context.step_limit;
                context.reached = bytes;
                context.error = BYTES_TOO_LONG;
                return false;
            }
            // No body is named: the helper doesn't know its caller's.
            Err(crate::prims::BytesRefused::UnprovedByte) => {
                context.reached = u64::MAX;
                context.error = UNREACHABLE;
                return false;
            }
        },
        // A step for each round, so that a count no run could finish ends
        // as out of steps.
        PrimOp::Bytes(BytesNative::Pbkdf2HmacSha256) => crate::crypto::steps(args[2]),
        PrimOp::Array(ArrayNative::Replicate) => crate::prims::replicate_cost(args[0]),
        PrimOp::Text(
            t @ (TextNative::TextRepeat
            | TextNative::TextAppend
            | TextNative::TextJoin
            | TextNative::TextConcat),
        ) => {
            let cost = match t {
                TextNative::TextRepeat => crate::prims::text_repeat_cost(args[0], args[1]),
                _ => crate::prims::text_build_cost(shapes, op, args, context.number_words != 0),
            };
            match cost {
                Ok(cost) => cost,
                Err(crate::prims::TextTooLong(characters)) => {
                    context.steps = context.step_limit;
                    context.reached = characters.unwrap_or(u64::MAX);
                    context.error = TEXT_TOO_LONG;
                    return false;
                }
            }
        }
        _ if context.number_words != 0 => crate::prims::number_cost(op, args),
        _ => return true,
    };
    if cost == 0 {
        return true;
    }
    let steps = context.steps.saturating_add(cost);
    if steps > context.step_limit {
        context.steps = context.step_limit;
        context.error = OUT_OF_STEPS;
        if let PrimOp::Array(ArrayNative::Replicate) = op
            && let ResourceError::ArrayTooLong(elements) =
                crate::prims::replicate_refused(cost, context.step_limit)
        {
            context.reached = elements.unwrap_or(u64::MAX);
            context.error = ARRAY_TOO_LONG;
        }
        return false;
    }
    context.steps = steps;
    true
}

/// Whether compiled code must write its steps out around a call of the
/// helper for `op` ([`charge_prim`]). An operation on numbers charges only
/// where the run counts their words ([`Limits::number_words`]).
pub fn charges_steps(op: PrimOp, number_words: bool) -> bool {
    use crate::natives::{ArrayNative, BytesNative, TextNative};
    matches!(
        op,
        PrimOp::Array(ArrayNative::Replicate)
            | PrimOp::Bytes(
                BytesNative::FromList
                    | BytesNative::Append
                    | BytesNative::Concat
                    | BytesNative::Utf8
                    | BytesNative::Pbkdf2HmacSha256,
            )
            | PrimOp::Text(
                TextNative::TextRepeat
                    | TextNative::TextAppend
                    | TextNative::TextJoin
                    | TextNative::TextConcat
            )
            | PrimOp::Tick
    ) || number_words
        && matches!(
            op,
            PrimOp::Nat(_) | PrimOp::Int(_) | PrimOp::NegSucc | PrimOp::IntEqual
        )
}

/// A native operation that [consumes](PrimOp::consumes) its first operand,
/// on the `n` values at `args` (moved in: the caller doesn't use them
/// again), written to `dst`.
///
/// # Safety
/// As [`sw_prim`], except that `args` points at `n` values native code owns
/// and `dst` at space for one (uninitialised).
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_prim_owned(
    context: *const Context,
    op: u32,
    args: *mut Value,
    n: u64,
    dst: *mut Value,
    site: u32,
) {
    // SAFETY: the caller's contract; each value is read out once, after
    // which the caller treats its slot as empty.
    unsafe {
        let number = op;
        let (shapes, op) = shapes_and_op(context, op);
        crate::call_counts::hit_op(number, op, true);
        // Read lazily: `eval_owned` takes every argument in turn, so none
        // is left in its slot to be dropped twice or leaked.
        let owned = (0..n as usize).map(|i| args.add(i).read());
        let v = crate::prims::eval_owned(shapes, op, owned, site);
        dst.write(v);
    }
}

/// The `n` values at `args` as a slice of references, read in place.
///
/// # Safety
/// `args` points at `n` pointers to live values, which outlive `'a` and
/// aren't changed meanwhile (as [`sw_prim`]'s contract gives them).
#[allow(unsafe_code)]
unsafe fn arg_refs<'a>(args: *const *const Value, n: u64) -> &'a [&'a Value] {
    // SAFETY: `&Value` and `*const Value` have the same size, alignment and
    // representation, and a reference is a non-null, aligned pointer to a
    // live value, which each of the `n` pointers is. The array itself is
    // aligned and non-null even when `n` is 0: native code passes its
    // 8-aligned, at least one-word argument slot (`pointer_array`).
    unsafe { std::slice::from_raw_parts(args.cast::<&Value>(), n as usize) }
}

/// The program's shapes and operation `op`, from the context's tables.
///
/// # Safety
/// As [`sw_prim`].
#[allow(unsafe_code)]
unsafe fn shapes_and_op<'a>(context: *const Context, op: u32) -> (&'a Shapes, PrimOp) {
    // SAFETY: the caller's contract: the tables outlive the native call,
    // and `op` is within them.
    unsafe {
        let tables = &*(*context).tables;
        (&*tables.shapes, *tables.ops.add(op as usize))
    }
}

/// A native test ([`crate::code::is_test`]) on the values at `args`: 1 if
/// it holds. It charges what [`sw_prim`] does ([`charge_prim`]): out of
/// steps, the answer is 0 and the context has the error.
///
/// # Safety
/// As [`sw_prim`], without `dst`.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_test(
    context: *const Context,
    op: u32,
    args: *const *const Value,
    n: u64,
) -> u64 {
    crate::call_counts::hit(crate::call_counts::Helper::Test);
    // SAFETY: the caller's contract.
    unsafe {
        let (s, op) = shapes_and_op(context, op);
        let refs = arg_refs(args, n);
        if !charge_prim(&mut *context.cast_mut(), s, op, refs) {
            return 0;
        }
        match crate::prims::eval(s, op, refs).tag() {
            Some(t) if t == s.true_ => 1,
            Some(t) if t == s.false_ => 0,
            other => panic!("internal error: a test made {other:?}"),
        }
    }
}

/// `NatPred` of a big number, written to register `dst`.
///
/// # Safety
/// Both point at registers.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_nat_pred(src: *const Value, dst: *mut Value) {
    crate::call_counts::hit(crate::call_counts::Helper::NatPred);
    // SAFETY: the caller's contract.
    unsafe {
        let v = match &*src {
            Value::Nat(n) => Value::Nat(n - 1),
            other => Value::nat(other.to_biguint() - 1u32),
        };
        *dst = v;
    }
}

/// Where a `NumSwitch` on the value at `v` jumps.
///
/// # Safety
/// `context` is the running context and `table` a number table's number in
/// its tables; `v` points at a register.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_num_switch(
    context: *const Context,
    table: u32,
    v: *const Value,
) -> u64 {
    crate::call_counts::hit(crate::call_counts::Helper::NumSwitch);
    // SAFETY: the caller's contract: the tables outlive the native call,
    // and `table` is within them.
    let table = unsafe { &**(*(*context).tables).num_tables.add(table as usize) };
    u64::from(crate::prims::num_switch(table, unsafe { &*v }))
}

/// `Global g`: if its value is known (a constant computed, or a function
/// value), writes it to `out` (uninitialised) and returns 1; for a constant
/// not yet computed, returns 0 and native code computes it.
///
/// # Safety
/// `context` is the running context; `out` points at space for a value.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_global(context: *mut Context, g: u32, out: *mut Value) -> u64 {
    // SAFETY: the context's run outlives the native call.
    let run = unsafe { &mut *(*context).run };
    if run.globals[g as usize].is_none()
        && let Kind::Constant = run.outline.globals[g as usize].kind
    {
        return 0;
    }
    unsafe { out.write(function_value(run, g)) };
    1
}

/// Keeps constant `g`'s value, computed by native code, in the cache.
///
/// # Safety
/// As [`sw_global`]; `v` points at a live value.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_global_set(context: *mut Context, g: u32, v: *const Value) {
    // SAFETY: as for `sw_global`.
    let run = unsafe { &mut *(*context).run };
    run.globals[g as usize] = Some(unsafe { (*v).clone() });
}

/// Whether a native operation can be applied by native code (through
/// [`sw_apply_prepare`]): it computes a value from its arguments (not an
/// effect runtime native, which the machine runs on its frames, or
/// `Text.fold`, which calls its function: [`FOLD_CODE`]).
pub fn applicable_native(op: PrimOp) -> bool {
    !matches!(
        op,
        PrimOp::Effect(_) | PrimOp::Text(crate::natives::TextNative::TextFold)
    )
}

/// Stops the process on a broken invariant of native code (a helper can't
/// unwind into compiled code).
fn internal(what: std::fmt::Arguments<'_>) -> ! {
    eprintln!("internal error: native code {what}");
    std::process::abort();
}

/// Global `g`'s value, if it's known: the cached value, or for a function
/// or a native a new function value, kept (the machine's `function_value`).
fn function_value(run: &mut NativeRun<'_>, g: u32) -> Value {
    if let Some(v) = &run.globals[g as usize] {
        return v.clone();
    }
    let v = match &run.outline.globals[g as usize].kind {
        Kind::Native(op) if op.arity() == 0 => Value::Erased,
        _ => Value::Fun(new_fun(Fun::Global(g))),
    };
    run.globals[g as usize] = Some(v.clone());
    v
}

/// One `Apply`'s cache of its last target (the native crate's module
/// comment): the key of the function value last applied there whose code
/// takes exactly the arguments the site passes (a global function's index,
/// or a closure's lambda, with the variant: [`FUN_KEY_MASK`]), and that
/// code. Compiled code compares a function value's first word with `key`
/// and, if they're the same, calls `code` without asking the runtime.
/// Keyed by code rather than by the value, so it keeps nothing alive.
/// `repr(C)`: compiled code reads `key` and `code` at
/// [`ApplyCache::KEY_AT`] and [`ApplyCache::CODE_AT`].
#[repr(C)]
pub struct ApplyCache {
    pub key: u64,
    pub code: u64,
}

impl ApplyCache {
    pub const KEY_AT: i32 = std::mem::offset_of!(ApplyCache, key) as i32;
    pub const CODE_AT: i32 = std::mem::offset_of!(ApplyCache, code) as i32;

    /// Empty: no function value's key is all ones.
    pub fn new() -> ApplyCache {
        ApplyCache {
            key: u64::MAX,
            code: 0,
        }
    }
}

impl Default for ApplyCache {
    fn default() -> ApplyCache {
        ApplyCache::new()
    }
}

/// What `Apply` of the function value at `f` to `n` arguments calls
/// directly, as the machine's `exact` decides: for a closure or a global
/// function taking exactly `n`, its compiled code (the entry taking the
/// function value last), kept in `cache`. 0 for anything else (a partial
/// application, a native, another number of arguments), which goes through
/// [`sw_apply_prepare`]. Native code asks only for a `Fun::Global` or a
/// `Fun::Closure` (it reads the variant byte first), since nothing else
/// can be cached.
///
/// # Safety
/// `context` is the running context; `f` points at a live value; `cache`
/// at a live cache.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_apply_cached(
    context: *mut Context,
    f: *const Value,
    n: u64,
    cache: *mut ApplyCache,
) -> u64 {
    crate::call_counts::hit(crate::call_counts::Helper::ApplyCached);
    if crate::call_counts::ENABLED {
        use crate::call_counts::{Event, hit_event};
        crate::call_counts::hit_site_miss(cache as usize);
        // SAFETY: the caller's contract.
        if unsafe { (*cache).key } == u64::MAX {
            hit_event(Event::CacheCold);
        }
        // SAFETY: the caller's contract, as below.
        let code = unsafe { apply_cached_target(context, f, n, cache) };
        hit_event(if code == 0 {
            Event::CacheMissUnresolved
        } else {
            Event::CacheMissResolved
        });
        return code;
    }
    // SAFETY: the caller's contract.
    unsafe { apply_cached_target(context, f, n, cache) }
}

/// [`sw_apply_cached`]'s work.
///
/// # Safety
/// As [`sw_apply_cached`].
#[allow(unsafe_code)]
unsafe fn apply_cached_target(
    context: *mut Context,
    f: *const Value,
    n: u64,
    cache: *mut ApplyCache,
) -> u64 {
    // SAFETY: the caller's contract; the tables have an entry for every
    // global and every lambda.
    let (program, functions, lambdas) = unsafe {
        (
            (*(*context).run).outline,
            (*context).functions,
            (*context).lambdas,
        )
    };
    let Value::Fun(fun) = (unsafe { &*f }) else {
        return 0;
    };
    let (key, code) = match &**fun {
        Fun::Global(g) => match program.globals[*g as usize].kind {
            Kind::Function { params } if u64::from(params) == n => {
                (fun_key(FUN_GLOBAL, *g), unsafe {
                    *functions.add(*g as usize)
                })
            }
            _ => return 0,
        },
        Fun::Closure { lambda, .. } if u64::from(program.lambda_params[*lambda as usize]) == n => {
            (fun_key(FUN_CLOSURE, *lambda), unsafe {
                *lambdas.add(*lambda as usize)
            })
        }
        _ => return 0,
    };
    if code.is_null() {
        return 0;
    }
    let cache = unsafe { &mut *cache };
    cache.key = key;
    cache.code = code as u64;
    code as u64
}

/// The machine's eval/apply step for native code ([`sw_apply_prepare`]),
/// written to a stack slot of compiled code: either a value now (`code` 0,
/// the value in `value`), or compiled code to call with the first `arity`
/// values after the header and the word `env` last. Either way, the `rest`
/// values after those are an over-application's, for the result to be
/// applied to next. `cap` is how many values there is room for after the
/// header (set by compiled code).
#[repr(C)]
pub struct ApplyPlan {
    pub code: u64,
    pub env: u64,
    pub arity: u64,
    pub rest: u64,
    pub cap: u64,
    pub value: MaybeUninit<Value>,
}

impl ApplyPlan {
    pub const CODE_AT: i32 = std::mem::offset_of!(ApplyPlan, code) as i32;
    pub const ENV_AT: i32 = std::mem::offset_of!(ApplyPlan, env) as i32;
    pub const ARITY_AT: i32 = std::mem::offset_of!(ApplyPlan, arity) as i32;
    pub const REST_AT: i32 = std::mem::offset_of!(ApplyPlan, rest) as i32;
    pub const CAP_AT: i32 = std::mem::offset_of!(ApplyPlan, cap) as i32;
    pub const VALUE_AT: i32 = std::mem::offset_of!(ApplyPlan, value) as i32;
    /// Where the values start.
    pub const ARGS_AT: i32 = std::mem::size_of::<ApplyPlan>() as i32;
}

/// An [`ApplyPlan`]'s `code` for `Text.fold` applied as a function value:
/// the apply stub calls the compiled `Text.fold` (`rt_text_fold`) on the
/// plan's three values, with no step or frame of its own, as the machine's
/// `enter` runs `fold_start` (stage NO1 of docs/proposals/native-only.md).
/// No code is at address 1.
pub const FOLD_CODE: u64 = 1;

/// An [`ApplyPlan`]'s `code` for an eager resumption (`Fun::Resume`, not
/// lazy) applied to the plan's one value: the apply stub calls the
/// effect runtime's `rt_resume` (stage NO2 of docs/proposals/native-only.md)
/// with the value and the resumption, whose reference the plan's `env`
/// holds, with no step or frame of its own, as the machine's `enter` runs
/// `resume`. Only if the code has the runtime's bodies
/// ([`Context::resumes`]). No code is at address 2. Since stage NO3, also a
/// state-passing handler's function of the state (`Fun::StateRun`)
/// applied to the state.
pub const RESUME_CODE: u64 = 2;

/// An [`ApplyPlan`]'s `code` for an effect native that runs a loop (a
/// fold, `translate` or `runPure`) applied as a function value (stage NO3
/// of docs/proposals/native-only.md): the apply stub calls `rt_loop` on the
/// plan's one value (the computation) and the handler, whose word the
/// plan's `env` holds, with no step or frame of its own, as the machine's
/// `enter` runs `effect`. No code is at address 3.
pub const LOOP_CODE: u64 = 3;

/// `Apply` of the function value at `f` (taken) to the `n` values at
/// `args` (moved), as the machine's `apply` and `enter` do it up to the
/// frame: a partial application's arguments joined to the new ones (copies
/// of its own), then a new partial application if they're too few;
/// otherwise the head's arguments split from the rest, and the head
/// entered: a native's value computed (or `Done` made), or the code to call
/// (a global function's, or a closure's with a new reference to the closure
/// as `env`). The function value is dropped last, as `apply` drops it.
/// Writes an [`ApplyPlan`] at `plan`; `args` may point into it (every
/// argument is read before anything is written).
///
/// The effect runtime's function values are planned as the machine's
/// `enter` runs them: its leaves make a value; an eager resumption or a
/// state-passing handler's function of the state is [`RESUME_CODE`]; an
/// effect native's function value is run as the machine's `effect` runs it
/// (stage NO3), [`LOOP_CODE`] for one that runs a loop.
///
/// A head with no code (a body that isn't compiled) is an internal error:
/// since stage NO4 of native-only.md native code runs only when every body
/// `main` reaches is compiled. `frames` (the caller's frames pending) is
/// unused since then; native code has written its steps to the context.
///
/// The one failure is a native's result costing more steps than are left
/// ([`charge_prim`]: `Text.repeat` or `Array.replicate` as a function value
/// given a huge count): the context then has the error, every value passed
/// in has been dropped, and the plan says it holds none (`rest` is 0, the
/// only field compiled code reads after a failure).
///
/// # Safety
/// `context` is the running context; `f` and `args` point at values native
/// code owns; `plan` at an `ApplyPlan` header followed by room for its
/// `cap` values.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_apply_prepare(
    context: *mut Context,
    _frames: u64,
    f: *mut Value,
    args: *mut Value,
    n: u64,
    plan: *mut ApplyPlan,
) {
    crate::call_counts::hit(crate::call_counts::Helper::ApplyPrepare);
    // SAFETY: the caller's contract; the values are moved out and not used
    // again by the caller.
    let (run, functions, lambdas) = unsafe {
        (
            &mut *(*context).run,
            (*context).functions,
            (*context).lambdas,
        )
    };
    let program = run.outline;
    let f = unsafe { f.read() };
    // A compiled global function or closure, bare or partly applied, given
    // at least the rest of its arguments: the common case of `List.map xs
    // (add offset)`, and of a clause given more than it takes. Built in the
    // plan directly, with no vectors: the new arguments moved up (they may
    // lie in the plan), the held ones cloned in front, any beyond the head's
    // arity left after them as an over-application's rest, the function
    // value dropped last, as below. Too few arguments take the general path.
    if let Value::Fun(fun) = &f {
        let (head, held): (&Value, &[Value]) = match &**fun {
            Fun::Pap { head, args } => (head, args),
            _ => (&f, &[]),
        };
        let total = held.len() + n as usize;
        let target = match head {
            Value::Fun(h) => match &**h {
                Fun::Global(g)
                    if matches!(program.globals[*g as usize].kind, Kind::Function { .. }) =>
                {
                    // SAFETY: the table has an entry for every global.
                    Some((h, unsafe { *functions.add(*g as usize) }, false))
                }
                Fun::Closure { lambda, .. } => {
                    // SAFETY: the table has an entry for every lambda.
                    Some((h, unsafe { *lambdas.add(*lambda as usize) }, true))
                }
                _ => None,
            },
            _ => None,
        };
        if let Some((h, code, closure)) = target
            && !code.is_null()
            && total <= unsafe { (*plan).cap } as usize
        {
            let arity = crate::shared::arity(program, head);
            if total >= arity {
                // A closure head's reference becomes the callee's `env`, as
                // below.
                let env = if closure {
                    let held_ref = std::mem::ManuallyDrop::new(Value::Fun(h.clone()));
                    words(&held_ref)[1]
                } else {
                    0
                };
                // SAFETY: the caller's contract: `args` holds `n` values to
                // move, `plan` room for `cap >= total` values after its
                // header.
                unsafe {
                    let to = plan
                        .cast::<u8>()
                        .add(ApplyPlan::ARGS_AT as usize)
                        .cast::<Value>();
                    std::ptr::copy(args, to.add(held.len()), n as usize);
                    for (i, v) in held.iter().enumerate() {
                        to.add(i).write(v.clone());
                    }
                    (*plan).code = code as u64;
                    (*plan).env = env;
                    (*plan).arity = arity as u64;
                    (*plan).rest = (total - arity) as u64;
                }
                if crate::call_counts::ENABLED {
                    crate::call_counts::hit_apply(if held.is_empty() {
                        apply_kind(program, fun)
                    } else {
                        crate::call_counts::ApplyKind::PapFast
                    });
                }
                drop(f);
                return;
            }
        }
    }
    // SAFETY: the running context.
    let resumes = unsafe { (*context).resumes } != 0;
    // The effect runtime's leaves and resumptions given exactly their
    // arguments, planned as the general path below plans them but without
    // collecting the arguments first: the arguments moved, the value made
    // (or a reference to the resumption taken for `env`), then the function
    // value dropped (docs/proposals/apply-fast-paths.md, B).
    if let Value::Fun(fun) = &f {
        let s = &program.shapes;
        // SAFETY: the caller's contract: `args` holds `n` values to move,
        // each read once, before anything is written to the plan.
        let take = |i: usize| unsafe { args.add(i).read() };
        let value = match (&**fun, n) {
            (Fun::DoneK, 1) => Some(crate::effect::done_k(s, take(0))),
            (Fun::StateK(resume), 1) => Some(crate::effect::state_k(s, resume, take(0))),
            (Fun::DelayK(capture), 1) => Some(crate::effect::delay_k(capture, take(0))),
            (Fun::JumpK, 2) => {
                let v = take(0);
                Some(crate::effect::jump_k(v, take(1)))
            }
            (Fun::Resume(true, resume), 1) => {
                Some(crate::effect::resume_lazily(s, run.counts, resume, take(0)))
            }
            _ => None,
        };
        let resuming = n == 1
            && resumes
            && matches!(
                &**fun,
                Fun::Resume(false, _) | Fun::TranslateK(_) | Fun::StateRun(_)
            );
        if value.is_some() || resuming {
            if crate::call_counts::ENABLED {
                crate::call_counts::hit_apply(apply_kind(program, fun));
                crate::call_counts::hit_event(crate::call_counts::Event::RuntimeValueFast);
            }
            // SAFETY: the plan's header, and room for `cap >= 1` values.
            unsafe {
                (*plan).rest = 0;
                match value {
                    Some(v) => {
                        (*plan).code = 0;
                        (*plan).env = 0;
                        (*plan).arity = 0;
                        (*plan).value.write(v);
                    }
                    None => {
                        let y = take(0);
                        let to = plan
                            .cast::<u8>()
                            .add(ApplyPlan::ARGS_AT as usize)
                            .cast::<Value>();
                        to.write(y);
                        (*plan).code = RESUME_CODE;
                        (*plan).env = into_word(fun.clone());
                        (*plan).arity = 1;
                    }
                }
            }
            drop(f);
            return;
        }
    }
    let args: Vec<Value> = (0..n as usize)
        .map(|i| unsafe { args.add(i).read() })
        .collect();
    let mut f = f;
    let mut args = args;
    // The function values applied before `f`: `bind (Done x) k` is `k x`,
    // applied as the machine's `effect` applies it, so `bind`'s function
    // value is dropped after `k`, as the outer `apply` drops it.
    let mut applied: Vec<Value> = Vec::new();
    let mut code: *const u8 = std::ptr::null();
    let mut env = 0u64;
    let mut value = None;
    let mut rest = Vec::new();
    let all = loop {
        let Value::Fun(fun) = &f else {
            internal(format_args!("applied {f:?}, which isn't a function"))
        };
        let (head, held): (&Value, &[Value]) = match &**fun {
            Fun::Pap { head, args } => (head, args),
            _ => (&f, &[]),
        };
        if crate::call_counts::ENABLED {
            crate::call_counts::hit_apply(apply_kind(program, fun));
        }
        let arity = crate::shared::arity(program, head);
        let total = held.len() + args.len();
        let mut all = if held.is_empty() {
            std::mem::take(&mut args)
        } else {
            let mut all = held.to_vec();
            all.append(&mut args);
            all
        };
        if total < arity {
            value = Some(Value::Fun(new_fun(Fun::Pap {
                head: head.clone(),
                args: std::mem::take(&mut all).into(),
            })));
            break all;
        }
        if total > arity {
            // Only the first function value can be over-applied: `k` is
            // given one value.
            rest = all.split_off(arity);
        }
        let Value::Fun(h) = head else {
            unreachable!("a function")
        };
        // `bind (Done x) k`'s `k` and `x`, to go round again with.
        let mut bound = None;
        match &**h {
            Fun::Global(g) => match program.globals[*g as usize].kind {
                Kind::Native(op) if op.consumes() => {
                    value = Some(crate::prims::eval_owned(
                        &program.shapes,
                        op,
                        std::mem::take(&mut all),
                        crate::prims::NO_SITE,
                    ));
                }
                Kind::Native(op) if applicable_native(op) => {
                    let v = {
                        let refs: Vec<&Value> = all.iter().collect();
                        // SAFETY: the caller's contract; `run` is a
                        // separate object from the context.
                        if !charge_prim(unsafe { &mut *context }, &program.shapes, op, &refs) {
                            // The error is in the context; the values this
                            // call owns are dropped as it returns. The plan
                            // is told so: nothing else has written it on
                            // this path, so `rest` is whatever the stack
                            // held (or the count of an earlier step, whose
                            // values were moved out again), and compiled
                            // code releases that many values on a failure.
                            // SAFETY: the caller's contract: `plan` points
                            // at a plan's header.
                            unsafe { (*plan).rest = 0 };
                            return;
                        }
                        crate::prims::eval(&program.shapes, op, &refs)
                    };
                    drop(std::mem::take(&mut all));
                    value = Some(v);
                }
                Kind::Native(PrimOp::Text(crate::natives::TextNative::TextFold)) => {
                    // The compiled `Text.fold` (stage NO1 of
                    // native-only.md), called with no frame of its own, as
                    // the machine's `enter` runs it.
                    code = FOLD_CODE as *const u8;
                }
                // The effect runtime's natives as function values (stage
                // NO3 of native-only.md), as the machine's `effect` runs
                // them: `bind` and a state-passing handler's fold make a
                // value here (or `k x` goes round again); a fold,
                // `translate` or `runPure` is the runtime's `rt_loop` on
                // the handler and computation made here ([`LOOP_CODE`]).
                Kind::Native(PrimOp::Effect(op)) => {
                    let mut taken = std::mem::take(&mut all).into_iter();
                    let mut arg = || taken.next().expect("an effect native's arguments");
                    let s = &program.shapes;
                    match op {
                        EffectOp::Bind => match (arg(), arg()) {
                            (Value::Data(tag, fields), k) if tag == s.done => {
                                bound = Some((k, crate::effect::field(fields, 0)));
                            }
                            (c, k) => {
                                run.counts.binds += 1;
                                count_bind_of(s, &c);
                                crate::call_counts::hit_made(
                                    crate::call_counts::Made::BindNodeApply,
                                    1,
                                );
                                value = Some(crate::cells::bind_node(s, c, k));
                            }
                        },
                        EffectOp::FoldState | EffectOp::FoldStateComp => {
                            value = Some(crate::effect::state_handler(s, op, arg));
                        }
                        // The code has the runtime's bodies: anything that
                        // uses an effect native does (`Context::resumes`).
                        _ => {
                            let (handler, c) = crate::effect::handler_for(s, op, arg);
                            code = LOOP_CODE as *const u8;
                            env = Rc::into_raw(handler) as u64;
                            all = vec![c];
                        }
                    }
                }
                Kind::Function { .. } => {
                    // SAFETY: the table has an entry for every global.
                    code = unsafe { *functions.add(*g as usize) };
                }
                _ => {}
            },
            Fun::Closure { lambda, .. } => {
                // SAFETY: the table has an entry for every lambda.
                code = unsafe { *lambdas.add(*lambda as usize) };
                if !code.is_null() {
                    let closure = std::mem::ManuallyDrop::new(Value::Fun(h.clone()));
                    env = words(&closure)[1];
                }
            }
            // The effect runtime's leaves: a value now, as `enter` makes it.
            Fun::DoneK => {
                let y = all.pop().expect("one argument");
                value = Some(crate::effect::done_k(&program.shapes, y));
            }
            Fun::StateK(resume) => {
                let y = all.pop().expect("one argument");
                value = Some(crate::effect::state_k(&program.shapes, resume, y));
            }
            Fun::JumpK => {
                let s = all.pop().expect("two arguments");
                let v = all.pop().expect("two arguments");
                value = Some(crate::effect::jump_k(v, s));
            }
            Fun::DelayK(capture) => {
                let y = all.pop().expect("one argument");
                value = Some(crate::effect::delay_k(capture, y));
            }
            // A lazy resumption suspends (a value now); an eager one, and a
            // state-passing handler's function of the state, are the
            // effect runtime's `rt_resume` to run (stages NO2 and NO3 of
            // native-only.md), which takes this reference to it.
            Fun::Resume(true, resume) => {
                let y = all.pop().expect("one argument");
                let counts = &mut run.counts;
                value = Some(crate::effect::resume_lazily(
                    &program.shapes,
                    counts,
                    resume,
                    y,
                ));
            }
            Fun::Resume(false, _) | Fun::TranslateK(_) | Fun::StateRun(_) if resumes => {
                code = RESUME_CODE as *const u8;
                env = into_word(h.clone());
            }
            _ => {}
        }
        if let Some((k, x)) = bound {
            applied.push(std::mem::replace(&mut f, k));
            args = vec![x];
            continue;
        }
        break all;
    };
    if value.is_none() && code.is_null() {
        // Native code runs only when every body `main` reaches is compiled
        // (stage NO4 of native-only.md): there is no machine to run one.
        internal(format_args!(
            "applied a function value whose body isn't compiled"
        ))
    }
    let exact = all.len();
    let after = rest.len();
    // SAFETY: the caller's contract: room for `cap` values after the
    // header, checked.
    unsafe {
        if exact + after > (*plan).cap as usize {
            internal(format_args!(
                "applied a function value to more arguments than it made room for"
            ));
        }
        let to = plan
            .cast::<u8>()
            .add(ApplyPlan::ARGS_AT as usize)
            .cast::<Value>();
        for (i, v) in all.into_iter().chain(rest).enumerate() {
            to.add(i).write(v);
        }
        (*plan).code = code as u64;
        (*plan).env = env;
        (*plan).arity = if code.is_null() { 0 } else { exact as u64 };
        (*plan).rest = after as u64;
        if let Some(v) = value {
            (*plan).value.write(v);
        }
    }
    drop(f);
    while let Some(f) = applied.pop() {
        drop(f);
    }
}

/// What kind of function value `fun` is, for the call counts.
fn apply_kind(program: &Outline, fun: &Fun) -> crate::call_counts::ApplyKind {
    use crate::call_counts::ApplyKind as K;
    match fun {
        Fun::Pap { .. } => K::PapSlow,
        Fun::Global(g) => match program.globals[*g as usize].kind {
            Kind::Function { .. } | Kind::Constant => K::GlobalFunction,
            Kind::Native(PrimOp::Effect(EffectOp::Bind)) => K::EffectBind,
            Kind::Native(PrimOp::Effect(_)) => K::EffectOther,
            Kind::Native(_) => K::GlobalNative,
        },
        Fun::Closure { .. } => K::Closure,
        Fun::DoneK => K::DoneK,
        Fun::StateK(_) => K::StateK,
        Fun::JumpK => K::JumpK,
        Fun::DelayK(_) => K::DelayK,
        Fun::Resume(true, _) => K::LazyResume,
        Fun::Resume(false, _) | Fun::TranslateK(_) => K::EagerResume,
        Fun::StateRun(_) => K::StateRun,
        Fun::Jumped(..) => K::Other,
    }
}

/// A closure's address word (its `Rc`'s allocation, as a function value
/// holds it at byte 8), for native code, which owns the reference from then
/// on.
pub fn into_word(f: Rc<Fun>) -> u64 {
    Rc::into_raw(f) as u64 - RC_VALUE_AT as u64
}

/// `Closure`: a closure of `lambda` capturing the `n` values at `args`
/// (moved), put in `out` (uninitialised).
///
/// # Safety
/// `args` points at `n` values native code owns; `out` at space for one.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_closure(lambda: u32, args: *mut Value, n: u64, out: *mut Value) {
    crate::call_counts::hit(crate::call_counts::Helper::Closure);
    // SAFETY: the caller's contract.
    let captures = unsafe { crate::value::Captures::read_from(args, n as usize) };
    unsafe { out.write(Value::Fun(new_fun(Fun::Closure { lambda, captures }))) };
}

/// `StaticClosure`: the shared closure of capture-free `lambda`, built on
/// first use and held by the run (a new reference, put in `out`).
///
/// # Safety
/// As [`sw_global`].
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_static_closure(context: *mut Context, lambda: u32, out: *mut Value) {
    // SAFETY: the context's run outlives the native call.
    let run = unsafe { &mut *(*context).run };
    let v = run.statics[lambda as usize].get_or_insert_with(|| {
        Value::Fun(new_fun(Fun::Closure {
            lambda,
            captures: crate::value::Captures::none(),
        }))
    });
    unsafe { out.write(v.clone()) };
}

/// `Pap`: global `g` (a function or a native) with the `n` values at `args`
/// (moved), put in `out` (uninitialised).
///
/// # Safety
/// As [`sw_global`]; `args` points at `n` values native code owns, `out`
/// at space for one.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_pap(
    context: *mut Context,
    g: u32,
    args: *mut Value,
    n: u64,
    out: *mut Value,
) {
    crate::call_counts::hit(crate::call_counts::Helper::Pap);
    // SAFETY: the caller's contract.
    let held = unsafe { crate::value::PapArgs::read_from(args, n as usize) };
    let run = unsafe { &mut *(*context).run };
    let head = function_value(run, g);
    unsafe { out.write(Value::Fun(new_fun(Fun::Pap { head, args: held }))) };
}

/// `IntCase` of a value that isn't a small `Int`: 1 if it's negative.
///
/// # Safety
/// `v` points at a live value.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_int_negative(v: *const Value) -> u64 {
    // SAFETY: the caller's contract.
    match unsafe { &*v } {
        Value::Int(i) => u64::from(*i < 0),
        Value::BigInt(i) => u64::from(i.sign() == num_bigint::Sign::Minus),
        other => internal(format_args!("matched {other:?} as an `Int`")),
    }
}

/// [`sw_unary`]'s operations: the machine's `IntOfNat`, `IntNegSucc` and
/// `TextChars`.
pub const UNARY_INT_OF_NAT: u32 = 0;
pub const UNARY_INT_NEG_SUCC: u32 = 1;
pub const UNARY_TEXT_CHARS: u32 = 2;

/// One of the machine's one-operand instructions ([`UNARY_INT_OF_NAT`] and
/// so on) on the value at `src`, written to register `dst`.
///
/// # Safety
/// `context` is the running context; both point at registers.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_unary(
    context: *mut Context,
    op: u32,
    src: *const Value,
    dst: *mut Value,
) {
    crate::call_counts::hit(crate::call_counts::Helper::Unary);
    // SAFETY: the caller's contract.
    unsafe {
        let shapes = &(*(*context).run).outline.shapes;
        let src = &*src;
        let v = match op {
            UNARY_INT_OF_NAT => crate::prims::int_to_nat(src),
            UNARY_INT_NEG_SUCC => crate::prims::int_neg_succ(src),
            _ => crate::prims::chars(shapes, crate::prims::text_of(src)),
        };
        *dst = v;
    }
}

// ------------------------------------------------- the effect runtime (N4)
//
// `bind` inline (stage N4), and `Text.fold`'s leaf (stage NO1 of
// docs/proposals/native-only.md). Until stage NO3 the other effect natives
// were run by the machine, nested (`sw_effect`, and `sw_tail_effect` and
// `sw_perform` for a tail position); since NO3 they are all the runtime
// bodies' and the leaves' below.

/// `bind c k`, up to the call: for `c` = `Done x` (the cell taken apart as
/// the machine's `field` does), writes `x` to `out` and returns 1, and
/// native code then applies `k` (which it still owns) to it; otherwise
/// writes the node `Bind c k` (both moved in) and returns 0.
///
/// # Safety
/// `context` is the running context; `c` and `k` point at values native
/// code owns (`c` is taken; `k` only if it returns 0); `out` at space for
/// one.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_bind(
    context: *mut Context,
    c: *mut Value,
    k: *mut Value,
    out: *mut Value,
) -> u64 {
    crate::call_counts::hit(crate::call_counts::Helper::Bind);
    // SAFETY: the caller's contract.
    let run = unsafe { &mut *(*context).run };
    let s = run.outline.shapes;
    match unsafe { c.read() } {
        Value::Data(tag, fields) if tag == s.done => {
            unsafe { out.write(crate::effect::field(fields, 0)) };
            1
        }
        c => {
            let k = unsafe { k.read() };
            run.counts.binds += 1;
            count_bind_of(&s, &c);
            crate::call_counts::hit_made(crate::call_counts::Made::BindNode, 1);
            unsafe { out.write(crate::cells::bind_node(&s, c, k)) };
            0
        }
    }
}

/// A state-passing handler's fold (`op`, its place in [`EffectOp::ALL`]:
/// `FoldState` or `FoldStateComp`) on the three values at `args` (moved):
/// its function of the state to `out`, as the machine's `effect` makes it
/// (`machine::state_handler`; stage NO3 of docs/proposals/native-only.md).
/// A leaf: it runs nothing.
///
/// # Safety
/// `context` is the running context; `args` points at three values native
/// code owns; `out` at space for one.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_eff_state(
    context: *mut Context,
    op: u32,
    args: *mut Value,
    out: *mut Value,
) {
    let op = EffectOp::ALL[op as usize];
    // SAFETY: the caller's contract.
    let shapes = unsafe { &(*(*context).run).outline.shapes };
    let mut i = 0;
    let v = crate::effect::state_handler(shapes, op, || {
        // SAFETY: the caller's contract: the op's values, each read once.
        let v = unsafe { args.add(i).read() };
        i += 1;
        v
    });
    // SAFETY: the caller's contract.
    unsafe { out.write(v) };
}

/// For the compiled `Text.fold` (stage NO1 of docs/proposals/native-only.md),
/// a leaf: the last character of the text at `t` (borrowed) before position
/// `end` (`u64::MAX` for the whole text), as the machine's `fold_step`
/// takes it, written to `out` as a `Char` (`prims::char_value`); returns
/// its position, the next call's `end`. `u64::MAX`, with nothing written,
/// if there is none left.
///
/// # Safety
/// `context` is the running context; `t` points at a `Text`; `out` at space
/// for a value.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_text_last(
    context: *mut Context,
    t: *const Value,
    end: u64,
    out: *mut Value,
) -> u64 {
    // SAFETY: the caller's contract.
    let (shapes, text) = unsafe {
        (
            &(*(*context).run).outline.shapes,
            crate::prims::text_of(&*t),
        )
    };
    let end = if end == u64::MAX {
        text.len()
    } else {
        end as usize
    };
    match end.checked_sub(1).and_then(|i| Some((i, text.get(i)?))) {
        None => u64::MAX,
        Some((i, c)) => {
            // SAFETY: the caller's contract.
            unsafe { out.write(crate::prims::char_value(shapes, c)) };
            i as u64
        }
    }
}

// ------------------------------------- the effect runtime's leaves (NO2)
//
// Stage NO2 of docs/proposals/native-only.md: the run loop (`rt_loop`) and
// an eager resumption (`rt_resume`) are native code, emitted by the compiler
// (`stitchwort_native::n1`), and these are their leaves: they take values
// apart and build them exactly as the machine's `eff_run`, `eff_call` and
// `resume` do, in the same order, and never call program code. A handler is
// held by native code as its `Rc`'s pointer word ([`Rc::into_raw`]), which
// it owns; so is a state-passing handler's resumption while its clause runs
// (stage NO3).

/// What [`sw_eff_step`] found, for `rt_loop` to do next.
/// A `Bind` node: its continuation pushed, the loop goes on with its inner
/// computation.
pub const STEP_AGAIN: u64 = 0;
/// `Done x` with a continuation pending: apply it (the first value) to `x`
/// (the second), and go on with the result; the handler is still the loop's.
pub const STEP_APPLY: u64 = 1;
/// The loop's value (the first), the handler dropped.
pub const STEP_RETURN: u64 = 2;
/// A fold's `done x`: the first value applied to the second in a tail
/// position, the handler dropped.
pub const STEP_DONE: u64 = 3;
/// A fold's `call o k`: the first value applied to the next two in a tail
/// position, the handler gone into `k`.
pub const STEP_CALL: u64 = 4;
/// A `translate`'s operation: the first value (`inject`) applied to the
/// second (`o`), then `Call` of the result and the third (`k`, which has
/// the handler) is the loop's value.
pub const STEP_INJECT: u64 = 5;
/// A state-passing handler's `done x s` (stage NO3): the first value
/// applied to the second, then its result to the loop's state in a tail
/// position (the machine's `Ret::Apply`), the handler dropped.
pub const STEP_STATE_DONE: u64 = 6;
/// A state-passing handler's `call o k jump s` (stage NO3): the first value
/// applied to the next four (the state moved out of the loop's), its result
/// then given to [`sw_state_step`] with the resumption (whose word is
/// written for the loop to hold: the machine's `Ret::Step`), which has the
/// handler.
pub const STEP_STATE_CALL: u64 = 7;

/// The handler a native code word holds, taken.
///
/// # Safety
/// `word` came from [`Rc::into_raw`] of a live handler, and native code
/// gives the reference up.
#[allow(unsafe_code)]
unsafe fn handler_taken(word: u64) -> Rc<Handler> {
    // SAFETY: the caller's contract.
    unsafe { Rc::from_raw(word as *const Handler) }
}

/// The resumption (a `Fun::StateK`) a native code word holds, taken.
///
/// # Safety
/// `word` came from [`Rc::into_raw`] of a live resumption's function value,
/// and native code gives the reference up.
#[allow(unsafe_code)]
unsafe fn resume_taken(word: u64) -> Rc<Fun> {
    // SAFETY: the caller's contract.
    unsafe { Rc::from_raw(word as *const Fun) }
}

/// One of the effect runtime's natives that runs a loop (`op`, its place
/// in [`EffectOp::ALL`]: a fold, `translate` or `runPure`) on the values
/// at `args` (moved): the computation to `c` (uninitialised), and the
/// handler's word (owned by native code), as the machine's `effect` makes
/// them.
///
/// # Safety
/// `context` is the running context; `args` points at the op's values,
/// which native code owns; `c` at space for one.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_eff_begin(
    context: *mut Context,
    op: u32,
    args: *mut Value,
    c: *mut Value,
) -> u64 {
    let op = EffectOp::ALL[op as usize];
    // SAFETY: the caller's contract.
    let shapes = unsafe { &(*(*context).run).outline.shapes };
    let mut i = 0;
    let (handler, comp) = crate::effect::handler_for(shapes, op, || {
        // SAFETY: the caller's contract: the op's values, each read once.
        let v = unsafe { args.add(i).read() };
        i += 1;
        v
    });
    // SAFETY: the caller's contract.
    unsafe { c.write(comp) };
    Rc::into_raw(handler) as u64
}

/// One step of the run loop (the machine's `eff_run`, and `eff_call` at an
/// operation), on the computation at `c` (taken), with the pending list at
/// `pending` and the state at `state` (native code's; replaced) and the
/// handler `handler` (native code's word): what to do next ([`STEP_AGAIN`]
/// and the others), with the values for it written to `out` (room for
/// five, uninitialised), and `c` the next computation for [`STEP_AGAIN`].
/// Where the handler is done with (every outcome but [`STEP_AGAIN`] and
/// [`STEP_APPLY`]) it's taken, and the pending list is then `Erased`; for
/// [`STEP_STATE_CALL`] so is the state, and the resumption's word is
/// written to `resume` (the `Rc<Fun>` of the `StateK` that was given to the
/// clause as `k`, a second reference to it). An operation whose fold's clause only forwards it
/// is [`STEP_RETURN`] with the operation it goes on as
/// ([`crate::effect::forwarded`]), the clause not called. The step itself
/// is native code's to count; the effect counts are counted here.
///
/// # Safety
/// `context` is the running context; `c`, `pending` and `state` point at
/// values native code owns; `handler` is a handler's word native code owns;
/// `out` at space for five values, `resume` for a word.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_eff_step(
    context: *mut Context,
    c: *mut Value,
    pending: *mut Value,
    state: *mut Value,
    handler: u64,
    out: *mut Value,
    resume_out: *mut u64,
) -> u64 {
    crate::call_counts::hit(crate::call_counts::Helper::EffStep);
    // SAFETY: the caller's contract.
    let run = unsafe { &mut *(*context).run };
    let s = &run.outline.shapes;
    let counts = &mut run.counts;
    counts.steps += 1;
    let write = |i: usize, v: Value| {
        // SAFETY: the caller's contract: room for five values.
        unsafe { out.add(i).write(v) }
    };
    // SAFETY: the caller's contract.
    let Value::Data(tag, fields) = (unsafe { c.read() }) else {
        internal(format_args!("ran a value that isn't a computation"))
    };
    if tag == s.bind_node {
        counts.pushes += 1;
        crate::call_counts::hit_event(crate::call_counts::Event::Push);
        // SAFETY: the caller's contract: `pending` is taken and replaced.
        unsafe {
            let (inner, list) = crate::effect::push_pending(fields, pending.read());
            pending.write(list);
            c.write(inner);
        }
        return STEP_AGAIN;
    }
    // SAFETY: the caller's contract: taken, and replaced below.
    let list = unsafe { pending.read() };
    if tag == s.done {
        crate::call_counts::hit_chain_end();
        if let Value::Data(_, cell) = list {
            counts.pops += 1;
            crate::call_counts::hit_event(crate::call_counts::Event::Pop);
            let (k, next) = crate::effect::pop_pending(cell);
            let x = crate::effect::field(fields, 0);
            // SAFETY: as above.
            unsafe { pending.write(next) };
            write(0, k);
            write(1, x);
            return STEP_APPLY;
        }
        // SAFETY: as above (`Erased`).
        unsafe { pending.write(list) };
        crate::call_counts::hit_event(crate::call_counts::Event::Finish);
        // SAFETY: the caller's contract; the loop is done with it.
        let handler = unsafe { handler_taken(handler) };
        return match &*handler {
            Handler::Fold { done, .. } => {
                let done = done.clone();
                write(0, done);
                write(1, crate::effect::field(fields, 0));
                STEP_DONE
            }
            // `done v s`, the state still the loop's.
            Handler::State { done, .. } => {
                let done = done.clone();
                write(0, done);
                write(1, crate::effect::field(fields, 0));
                STEP_STATE_DONE
            }
            Handler::RunPure => {
                write(0, crate::effect::field(fields, 0));
                STEP_RETURN
            }
            Handler::Translate { .. } | Handler::Step => {
                write(0, Value::Data(tag, fields));
                STEP_RETURN
            }
        };
    }
    debug_assert_eq!(tag, s.call);
    // SAFETY: the caller's contract; the loop is done with it.
    let handler = unsafe { handler_taken(handler) };
    // SAFETY: as above.
    unsafe { pending.write(Value::Erased) };
    if let Handler::Step = &*handler
        && matches!(list, Value::Erased)
    {
        // Nothing pending: the operation as it is (the machine's
        // `eff_call`).
        write(0, Value::Data(s.call, fields));
        return STEP_RETURN;
    }
    let (o, rest, spare) = crate::effect::split_call(fields);
    if crate::call_counts::ENABLED {
        crate::call_counts::hit_chain_op();
        crate::call_counts::hit_event(
            if matches!(&rest, Value::Fun(f) if matches!(**f, Fun::DoneK)) {
                crate::call_counts::Event::LoopCallDoneK
            } else {
                crate::call_counts::Event::LoopCallOther
            },
        );
    }
    let o = match &*handler {
        Handler::Fold {
            forwards: Some(table),
            ..
        } => match crate::effect::forwarded(s, table, o) {
            Ok(o) => {
                crate::call_counts::hit_event(crate::call_counts::Event::Forward);
                let resume = Resume {
                    handler,
                    rest,
                    pending: list,
                };
                write(0, crate::effect::skipped(s, counts, o, resume, spare));
                return STEP_RETURN;
            }
            Err(o) => o,
        },
        _ => o,
    };
    // Freed here, before the clause runs, as the cell always was.
    drop(spare);
    if crate::call_counts::ENABLED {
        count_route(run.outline, &handler, &o);
    }
    let resume = |handler| Resume {
        handler,
        rest,
        pending: list,
    };
    match &*handler {
        Handler::Fold { call, lazy, .. } => {
            counts.routes += 1;
            hit_made(Made::ResumeFold, 1);
            let (call, lazy) = (call.clone(), *lazy);
            let k = Value::Fun(new_fun(Fun::Resume(lazy, resume(handler))));
            write(0, call);
            write(1, o);
            write(2, k);
            STEP_CALL
        }
        // `call o k jump s` (the machine's `eff_call`), its result for
        // `sw_state_step` with the resumption.
        Handler::State { call, .. } => {
            counts.routes += 1;
            hit_made(Made::ResumeState, 1);
            let call = call.clone();
            // One object: `k`, and the loop's own reference to it for
            // `sw_state_step`, once the clause has returned.
            let k = new_fun(Fun::StateK(resume(handler)));
            let resume = k.clone();
            let k = Value::Fun(k);
            let jump = Value::Fun(crate::value::shared_jump_k());
            // SAFETY: the caller's contract: the state is taken.
            let st = unsafe { std::mem::take(&mut *state) };
            write(0, call);
            write(1, o);
            write(2, k);
            write(3, jump);
            write(4, st);
            // SAFETY: the caller's contract.
            unsafe { resume_out.write(Rc::into_raw(resume) as u64) };
            STEP_STATE_CALL
        }
        Handler::Translate { inject, .. } => {
            counts.routes += 1;
            hit_made(Made::ResumeTranslate, 1);
            let inject = inject.clone();
            let k = Value::Fun(new_fun(Fun::TranslateK(Rc::new(
                crate::effect::TranslateResume {
                    resume: resume(handler),
                    op: o.clone(),
                },
            ))));
            write(0, inject);
            write(1, o);
            write(2, k);
            STEP_INJECT
        }
        Handler::Step => {
            crate::call_counts::hit_event(crate::call_counts::Event::RouteStep);
            hit_made(Made::ResumeStep, 1);
            hit_made(Made::StepCall, 1);
            let k = Value::Fun(new_fun(Fun::Resume(false, resume(handler))));
            write(0, crate::cells::call(s, o, k));
            STEP_RETURN
        }
        Handler::RunPure => internal(format_args!("an operation reached `runPure`")),
    }
}

/// Counts a `bind` of the computation `c` (not a `Done`) by what `c` is: a
/// fresh perform `Call o DoneK`, split by whether the `Call` cell is unique,
/// is the common case the monad law `bind (Call o DoneK) k = Call o k`
/// would speed up.
#[inline(always)]
fn count_bind_of(s: &Shapes, c: &Value) {
    use crate::call_counts::{Event, hit_event};
    if !crate::call_counts::ENABLED {
        return;
    }
    hit_event(match c {
        Value::Data(tag, fields) if *tag == s.call => {
            if matches!(&fields[1], Value::Fun(f) if matches!(**f, Fun::DoneK)) {
                if Rc::strong_count(&fields.0) == 1 {
                    Event::BindOfPerformUnique
                } else {
                    Event::BindOfPerformShared
                }
            } else {
                Event::BindOfCallOther
            }
        }
        Value::Data(tag, _) if *tag == s.bind_node => Event::BindOfBind,
        _ => Event::BindOfOther,
    });
}

/// Counts an operation `o` reaching `handler`, by the handler's clause and
/// the operation's constructor under its `L`/`R` injections.
fn count_route(program: &Outline, handler: &Handler, o: &Value) {
    let clause = match handler {
        Handler::Fold { call, .. } | Handler::State { call, .. } => call,
        Handler::Translate { inject, .. } => inject,
        _ => return,
    };
    crate::call_counts::hit_event(crate::call_counts::Event::Route);
    crate::call_counts::hit_chain_route();
    let s = &program.shapes;
    crate::call_counts::hit_route(
        || match clause {
            Value::Fun(f) => match &**f {
                Fun::Global(g) => format!("global {}", program.globals[*g as usize].name),
                Fun::Closure { lambda, .. } => format!("lambda {lambda}"),
                Fun::Pap {
                    head: Value::Fun(h),
                    ..
                } => match &**h {
                    Fun::Global(g) => format!("pap of {}", program.globals[*g as usize].name),
                    Fun::Closure { lambda, .. } => format!("pap of lambda {lambda}"),
                    _ => "pap".to_string(),
                },
                _ => "other".to_string(),
            },
            _ => "other".to_string(),
        },
        || {
            let (mut v, mut wraps) = (o, 0);
            while let Value::Data(t, fields) = v
                && (*t == s.left || *t == s.right)
            {
                wraps += 1;
                v = &fields[0];
            }
            match v {
                Value::Data(t, _) => format!("op tag {t} under {wraps} injections"),
                _ => format!("op ? under {wraps} injections"),
            }
        },
    );
}

/// A state-passing handler's clause returned the value at `v` (taken) for
/// the operation whose resumption's word is `resume` (taken): the
/// machine's `state_step` (`machine::state_step`, shared; stage NO3 of
/// docs/proposals/native-only.md). A jump returns 1, with the loop's new
/// handler word written to `handler`, its pending list to `pending` and its
/// state to `state` (both uninitialised: the loop's were moved out), `rest`
/// and the value to go on with to `out`, and the jump's own word to
/// `jumped`, for native code to drop once `rest` is taken apart (the
/// machine drops it after `apply`). Anything else returns 0, with the value
/// as it is at `out`: the handler's result.
///
/// # Safety
/// `context` is the running context; `v` points at a value native code
/// owns; `resume` is a resumption's word native code owns; `out` points at
/// space for two values, `state` and `pending` for one each, `handler` and
/// `jumped` for a word each.
#[allow(unsafe_code, clippy::too_many_arguments)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_state_step(
    context: *mut Context,
    v: *mut Value,
    resume: u64,
    out: *mut Value,
    state: *mut Value,
    pending: *mut Value,
    handler: *mut u64,
    jumped: *mut u64,
) -> u64 {
    // SAFETY: the caller's contract.
    let (run, v, resume) = unsafe { (&mut *(*context).run, v.read(), resume_taken(resume)) };
    let counts = &mut run.counts;
    crate::call_counts::hit_event(crate::call_counts::Event::StateStep);
    crate::call_counts::hit_chain_end();
    match crate::effect::state_step(counts, v, resume) {
        crate::effect::StateStep::Value(v) => {
            // SAFETY: the caller's contract.
            unsafe { out.write(v) };
            0
        }
        crate::effect::StateStep::Jump {
            handler: h,
            rest,
            pending: p,
            y,
            state: st,
            jumped: f,
        } => {
            // SAFETY: the caller's contract.
            unsafe {
                handler.write(Rc::into_raw(h) as u64);
                pending.write(p);
                state.write(st);
                out.write(rest);
                out.add(1).write(y);
                jumped.write(into_word(f));
            }
            1
        }
    }
}

/// For `rt_resume`: an eager resumption, or (stage NO3) a state-passing
/// handler's function of the state (the function value whose `Rc`'s word
/// is `k`, borrowed), called with the value at `y` (taken), taken apart as
/// the machine's `resume` (or `enter` of a `StateRun`) does: the handler's
/// word (a new reference) to `handler`, and to `out` the pending list and
/// `rest` (`Erased` for a function of the state without one), then:
/// - for an eager resumption (returning 0), `y`;
/// - for a `translate`'s (returning 1), `reply`, the operation and `y`;
/// - for a function of the state (returning 2), the computation to run, or
///   to give `rest`, and the state (`y`).
///
/// Copies, made in the machine's order.
///
/// # Safety
/// `k` is the word of a live `Fun::Resume` or `Fun::StateRun`; `y` points
/// at a value native code owns; `out` at space for five values, `handler`
/// for a word.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_resume_begin(
    k: u64,
    y: *mut Value,
    out: *mut Value,
    handler: *mut u64,
) -> u64 {
    crate::call_counts::hit_event(crate::call_counts::Event::ResumeBegin);
    crate::call_counts::hit_chain_end();
    // SAFETY: the caller's contract: borrowed, so not dropped.
    let mut k = std::mem::ManuallyDrop::new(unsafe { from_words(u64::from(TAG_FUN), k, 0) });
    let Value::Fun(fun) = &mut *k else {
        internal(format_args!("resumed a value that isn't a function"))
    };
    let write = |i: usize, v: Value| {
        // SAFETY: the caller's contract: room for five values.
        unsafe { out.add(i).write(v) }
    };
    // SAFETY: the caller's contract.
    let y = unsafe { y.read() };
    // An eager resumption that nothing else holds (a one-shot forward's,
    // always) gives up its fields instead of copying them. The cell is left
    // as `DoneK`, which owns nothing, so the caller's later drop of `k`
    // only frees it.
    if let Some(resume) = crate::effect::Resume::take_unique(fun) {
        // SAFETY: the caller's contract.
        unsafe { handler.write(Rc::into_raw(resume.handler) as u64) };
        write(0, resume.pending);
        write(1, resume.rest);
        write(2, y);
        return 0;
    }
    let fun = &*fun;
    let (resume, translate) = match &**fun {
        Fun::Resume(_, resume) => (resume, None),
        Fun::TranslateK(t) => (&t.resume, Some(t)),
        // The machine's `enter` of a `StateRun`: the handler, then the
        // pending list, `rest` and the computation, or (with no `rest`) the
        // computation and the pending list.
        Fun::StateRun(run) => {
            // SAFETY: the caller's contract.
            unsafe { handler.write(Rc::into_raw(run.handler.clone()) as u64) };
            if matches!(run.rest, Value::Erased) {
                write(2, run.arg.clone());
                write(0, run.pending.clone());
                write(1, Value::Erased);
            } else {
                write(0, run.pending.clone());
                write(1, run.rest.clone());
                write(2, run.arg.clone());
            }
            write(3, y);
            return 2;
        }
        _ => internal(format_args!("resumed a function that isn't a resumption")),
    };
    // SAFETY: the caller's contract.
    unsafe { handler.write(Rc::into_raw(resume.handler.clone()) as u64) };
    write(0, resume.pending.clone());
    match (translate, &*resume.handler) {
        (Some(t), Handler::Translate { reply, .. }) => {
            write(1, resume.rest.clone());
            write(2, reply.clone());
            write(3, t.op.clone());
            write(4, y);
            1
        }
        _ => {
            write(1, resume.rest.clone());
            write(2, y);
            0
        }
    }
}

/// A handler native code holds (its word, given up) on a frame's error
/// exit: kept with the last group of the unwind log, as the machine keeps
/// it in the `Ret` of the frame that just left ([`sw_unwind`]'s mode 3), or
/// dropped now if no frame has left. The log holds values, so it's kept as
/// one: a resumption around it that nothing will run.
///
/// # Safety
/// As [`sw_global`]; `handler` is a handler's word native code owns, and
/// gives up.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_unwind_handler(context: *mut Context, handler: u64) {
    // SAFETY: the caller's contract.
    let (run, handler) = unsafe { (&mut *(*context).run, handler_taken(handler)) };
    match run.held.last_mut() {
        Some(group) => {
            let holder = Resume {
                handler,
                rest: Value::Erased,
                pending: Value::Erased,
            };
            group.push(Value::Fun(new_fun(Fun::Resume(false, holder))));
        }
        None => drop(handler),
    }
}

/// A resumption native code holds (its word, given up: a state-passing
/// handler's, while its clause runs) on a frame's error exit, as
/// [`sw_unwind_handler`] does with a handler: kept as a resumption value
/// with the last group of the unwind log, where the machine keeps it in
/// the callee frame's `Ret::Step`, or dropped now if no frame has left
/// (stage NO3 of docs/proposals/native-only.md).
///
/// # Safety
/// As [`sw_global`]; `resume` is a resumption's word native code owns, and
/// gives up.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_unwind_resume(context: *mut Context, resume: u64) {
    // SAFETY: the caller's contract.
    let (run, resume) = unsafe { (&mut *(*context).run, resume_taken(resume)) };
    match run.held.last_mut() {
        Some(group) => group.push(Value::Fun(resume)),
        None => drop(resume),
    }
}

/// Puts off dropping the function value whose `Rc`'s word is `fun` (given
/// up by native code), for an apply stub resuming a resumption while it
/// holds the function value it was given to drop: the machine's `apply`s
/// are nested in Rust, so the outer one drops its function value only once
/// the inner ones have taken theirs apart and dropped them (stage NO4 of
/// docs/proposals/native-only.md: a resumption whose `rest` is itself a
/// resumption). Compiled code drops these ([`sw_drop_deferred`]) right
/// after the next function value it was given to drop, the innermost.
///
/// # Safety
/// As [`sw_global`]; `fun` is a function value's word native code owns,
/// and gives up.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_defer_fun(context: *mut Context, fun: u64) {
    // SAFETY: the caller's contract.
    unsafe {
        (*(*context).run).deferred.push(fun);
        (*context).deferred += 1;
    }
}

/// Drops the function values [`sw_defer_fun`] put off, the last put off
/// first, as the machine's nested `apply`s return.
///
/// # Safety
/// As [`sw_global`].
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_drop_deferred(context: *mut Context) {
    // SAFETY: the caller's contract.
    let run = unsafe {
        (*context).deferred = 0;
        &mut *(*context).run
    };
    while let Some(fun) = run.deferred.pop() {
        // SAFETY: the word of a function value native code gave up.
        drop(unsafe { from_words(u64::from(TAG_FUN), fun, 0) });
    }
}

/// One cell taken from the cell cache by generated code, from a build with
/// `Options::count_bodies`: the hit is decided inline, so this call is the
/// only place it can be counted.
///
/// # Safety
/// Always safe to call; `unsafe` only for the shared signature of the helpers.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_count_cell_hit() {
    crate::call_counts::hit_event(crate::call_counts::Event::CellCacheHit);
}

/// One entry of the body named `name[..len]`, from a build with
/// `Options::count_bodies`. The name is static data in the executable.
///
/// # Safety
/// `name` points at `len` bytes that live as long as the run.
#[allow(unsafe_code)]
#[cfg_attr(not(test), unsafe(no_mangle))]
pub unsafe extern "C" fn sw_count_body(name: *const u8, len: u64) {
    #[cfg(feature = "call-counts")]
    // SAFETY: the caller's contract.
    crate::call_counts::hit_body(unsafe { std::slice::from_raw_parts(name, len as usize) });
    #[cfg(not(feature = "call-counts"))]
    let _ = (name, len);
}

#[cfg(test)]
mod tests {
    /// The layout probe holds on this target. Small enough for Miri, which
    /// also checks that the probe reads only initialised bytes (`cargo miri
    /// test -p stitchwort-rt --lib native_abi::tests`).
    #[test]
    fn the_layout_probe_passes() {
        super::probe().expect("the layout is as native code expects");
    }

    /// Native code's frame limit is the ceiling when the widest frame fits
    /// it under the cap, and otherwise the most the cap allows: always a
    /// limit [`native_stack`] gives a stack for, one frame fewer fails it,
    /// and the counter fires before the stack check.
    #[test]
    fn the_native_frame_limit_is_the_ceiling_or_what_the_cap_allows() {
        use super::*;
        let ceiling = 16_000_000;
        assert_eq!(native_frame_limit(ceiling, 3_000), ceiling);
        for max_frame in [8, 100, 2_760, 3_400, 4_000, 4_400, 20_000, 1 << 20, 1 << 30] {
            let limit = native_frame_limit(ceiling, max_frame);
            assert!(limit <= ceiling);
            let stack = native_stack(limit as u64, max_frame)
                .unwrap_or_else(|| panic!("{max_frame}: {limit} frames over the cap"));
            assert!(
                counter_fires_first(limit as u64, stack, max_frame),
                "{max_frame}"
            );
            if limit < ceiling {
                assert!(
                    native_stack(limit as u64 + 1, max_frame).is_none(),
                    "{max_frame}: could have had {}",
                    limit + 1
                );
            }
        }
    }
}
