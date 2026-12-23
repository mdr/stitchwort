//! The machine's values (docs/proposals/fast-runtime.md §2.3, §2.4).
//!
//! - Numbers are inline when they fit a machine word (`Nat` in a `u64`,
//!   `Int` in an `i64`), and a `BigUint` or `BigInt` otherwise. Each number
//!   has exactly one form (a number that fits is never big), so equality
//!   is structural.
//! - A constructor without runtime fields (`Nil`, `True`, `None`) is just
//!   its tag: no allocation. One with fields is its tag and one
//!   reference-counted array of them.
//! - Text is a piece of a shared buffer of characters ([`crate::text`]), and
//!   a `Bytes` a piece of a shared buffer of bytes ([`crate::bytes`]).
//! - An `Array` (std/Array/Array.sw) is a reference-counted buffer of its
//!   elements, which a consuming native changes in place when it holds the
//!   only reference ([`crate::prims`]).
//! - Freeing never recurses: dropping the last reference to a long list (or
//!   a long chain of closures) frees it with a work list (`Drop` for
//!   [`Fields`], [`Fun`] and [`Delay`]), or without one along values with
//!   one deep field each (`free_chain`), in the same order either way.

use std::borrow::Cow;
use std::rc::Rc;
use std::sync::OnceLock;

use num_bigint::{BigInt, BigUint};

use crate::text::Text;

/// A runtime value.
///
/// `repr(u8)` fixes the layout native code reads (the tag in the first byte,
/// each variant's fields in order after it; `crate::native_abi`). It's the
/// same three words as without it, now written down.
#[derive(Clone, Debug, Default)]
#[repr(u8)]
pub enum Value {
    /// What stands for an erased value (a proof or a type).
    #[default]
    Erased,
    /// A `Nat` that fits in a `u64`.
    Nat(u64),
    /// A `Nat` that doesn't.
    BigNat(Rc<BigUint>),
    /// An `Int` that fits in an `i64`.
    Int(i64),
    /// An `Int` that doesn't.
    BigInt(Rc<BigInt>),
    Text(Text),
    /// A `Float`: a double, with every NaN the one NaN (D701). Made only by
    /// [`Value::float`].
    Float(f64),
    /// A constructor without runtime fields: its tag.
    Tag(u32),
    /// A constructor with runtime fields (at least one).
    Data(u32, Fields),
    /// A function value.
    Fun(Rc<Fun>),
    /// A partial computation, which only the runner looks inside.
    Delay(Rc<Delay>),
    /// An `Array`: its elements, in order.
    Array(Rc<ArrayItems>),
    /// A `Bytes` (std/Bytes/Bytes.sw): a piece of a shared buffer.
    Bytes(crate::bytes::Bytes),
}

/// A constructor's runtime fields.
#[derive(Debug)]
pub struct Fields(pub Rc<[Value]>);

impl Clone for Fields {
    #[inline(always)]
    fn clone(&self) -> Fields {
        crate::alloc_trace::inc(&self.0);
        Fields(Rc::clone(&self.0))
    }
}

impl std::ops::Deref for Fields {
    type Target = [Value];
    fn deref(&self) -> &[Value] {
        &self.0
    }
}

/// A function value.
///
/// `repr(u8)`, so that native code can read it (stage N3 of
/// docs/proposals/native-compilation.md): the variant is the first byte,
/// in declaration order, and each variant's fields follow as a `repr(C)`
/// struct's would (a `Global`'s index and a `Closure`'s lambda at byte 4, a
/// `Closure`'s [`Captures`] at byte 8). `native_abi::probe_layout` checks
/// it.
#[derive(Debug)]
#[repr(u8)]
pub enum Fun {
    /// A global function, or a native operation, with none of its arguments.
    Global(u32),
    /// A lambda's code with the values it captured.
    Closure { lambda: u32, captures: Captures },
    /// `head` (a `Global` or a `Closure`) with some of its arguments, fewer
    /// than it takes.
    Pap { head: Value, args: PapArgs },
    /// `y => Done y`.
    DoneK,
    /// A resumption of the effect runtime ([`crate::effect`]): if the flag
    /// is set, calling it suspends (gives `Bind (Done y) r`, `r` a copy of
    /// the resumption unflagged); otherwise it runs the rest of the
    /// computation. The flag comes first so that the fields after it fill
    /// the 8 bytes the variant tag leaves, and `Fun` is no bigger than the
    /// resumption's fields plus a word.
    Resume(bool, crate::effect::Resume),
    /// A state-passing handler's function of the state ([`crate::effect`],
    /// stage 4d): given the state, runs the handler's loop.
    StateRun(Rc<crate::effect::StateRun>),
    /// A state-passing handler's `k`, for every use that isn't a tail
    /// resumption: the state's function from where the operation was
    /// (`Done` of it if the handler's carrier is a computation).
    StateK(crate::effect::Resume),
    /// `jump v s`, given to a state-passing handler's clauses: records `v`
    /// and `s` as a [`Fun::Jumped`] for the loop.
    JumpK,
    /// What `jump v s` returns: never applied, only recognised by the loop
    /// it returns to.
    Jumped(Value, Value),
    /// A handler's `k` around partial code (`foldD`,
    /// docs/proposals/partial-handlers.md §5.1): `k y` is the `Delay`
    /// [`Delay::Resumed`], which the runner steps by putting the captured
    /// frames back (`run.rs`).
    DelayK(Rc<crate::run::Capture>),
    /// A `translate` handler's resumption: eager, and also holds the
    /// operation, for the reply.
    TranslateK(Rc<crate::effect::TranslateResume>),
}

// A resumption's fields are inside the `Fun` (R1 of
// docs/proposals/effect-runtime-allocation.md): a bigger `Fun` makes every
// closure and pap bigger too.
const _: () = assert!(std::mem::size_of::<Fun>() <= 64);
// In the browser addresses are 4 bytes, so these two are smaller there.
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Captures>() == 56);
// A pap's head beside its arguments fills the same 56 bytes.
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<PapArgs>() == 32);

/// How many captured values a closure holds in its own allocation; one with
/// more holds them in a boxed slice of their own.
pub const INLINE_CAPTURES: usize = 2;

/// How many arguments a partial application holds in its own allocation,
/// beside its head; one with more holds them in a boxed slice of their own.
pub const INLINE_PAP_ARGS: usize = 1;

/// A closure's captured values. Up to [`INLINE_CAPTURES`] of them are kept
/// inline, in the room [`Fun`]'s larger variants already give every `Fun`,
/// so a closure of that many is one allocation, not two (SW-7420); more are
/// in a boxed slice. Native code reads them at a fixed offset or through
/// the slice's address (see [`Held`]). A lambda's body knows which from the
/// lambda's capture count, the same for every closure of it
/// (`Program::validate`).
pub type Captures = Held<INLINE_CAPTURES>;

/// A partial application's arguments: up to [`INLINE_PAP_ARGS`] inline, so
/// that a pap of that many is one allocation, as for [`Captures`]
/// (SW-7425); more are in a boxed slice. Only the runtime reads them.
pub type PapArgs = Held<INLINE_PAP_ARGS>;

/// Values a `Fun` holds: up to `N` of them inline, more in a boxed slice.
/// `repr(C)`, for native code (`native_abi`): the inline values, or the
/// slice's address and length, come first, then the count.
#[repr(C)]
pub struct Held<const N: usize> {
    at: HeldStore<N>,
    len: usize,
}

#[repr(C)]
union HeldStore<const N: usize> {
    /// While `len <= N`: the first `len` are initialised.
    inline: std::mem::ManuallyDrop<[std::mem::MaybeUninit<Value>; N]>,
    /// While `len > N`: `len` values.
    boxed: std::mem::ManuallyDrop<Box<[Value]>>,
}

#[allow(unsafe_code)]
impl<const N: usize> Held<N> {
    /// No values.
    pub const fn none() -> Held<N> {
        Held {
            at: HeldStore {
                inline: std::mem::ManuallyDrop::new([const { std::mem::MaybeUninit::uninit() }; N]),
            },
            len: 0,
        }
    }

    /// The values `next` gives, `len` of them.
    #[inline]
    fn build(len: usize, mut next: impl FnMut() -> Value) -> Held<N> {
        if len <= N {
            let mut c = Held::none();
            // SAFETY: `c` is inline; slots below `c.len` are initialised,
            // and `len` is raised only after each is written.
            let slots = unsafe { &mut c.at.inline };
            for slot in slots.iter_mut().take(len) {
                slot.write(next());
                c.len += 1;
            }
            c
        } else {
            let boxed: Box<[Value]> = (0..len).map(|_| next()).collect();
            Held {
                at: HeldStore {
                    boxed: std::mem::ManuallyDrop::new(boxed),
                },
                len,
            }
        }
    }

    /// The `n` values at `args`, moved.
    ///
    /// # Safety
    /// `args` points at `n` initialised values the caller gives up.
    #[inline]
    pub unsafe fn read_from(args: *const Value, n: usize) -> Held<N> {
        let mut i = 0;
        Held::build(n, || {
            // SAFETY: the caller's contract; each is read once.
            let v = unsafe { args.add(i).read() };
            i += 1;
            v
        })
    }

    /// The values `values` gives, which says truly how many it has.
    #[inline]
    pub fn from_exact(mut values: impl ExactSizeIterator<Item = Value>) -> Held<N> {
        Held::build(values.len(), || {
            values.next().expect("as many as its length")
        })
    }

    #[inline(always)]
    fn is_inline(&self) -> bool {
        self.len <= N
    }
}

impl<const N: usize> From<Vec<Value>> for Held<N> {
    #[inline]
    fn from(values: Vec<Value>) -> Held<N> {
        let len = values.len();
        if len > N {
            // The vector's buffer becomes the slice: no second allocation
            // and copy (the machine's `Closure` passes a fresh vector).
            return Held {
                at: HeldStore {
                    boxed: std::mem::ManuallyDrop::new(values.into_boxed_slice()),
                },
                len,
            };
        }
        Held::from_exact(values.into_iter())
    }
}

impl<const N: usize> std::ops::Deref for Held<N> {
    type Target = [Value];
    #[inline(always)]
    #[allow(unsafe_code)]
    fn deref(&self) -> &[Value] {
        // SAFETY: by `len`, which part of the union is live; inline, the
        // first `len` values are initialised.
        unsafe {
            if self.is_inline() {
                std::slice::from_raw_parts(self.at.inline.as_ptr().cast::<Value>(), self.len)
            } else {
                &self.at.boxed
            }
        }
    }
}

impl<const N: usize> std::ops::DerefMut for Held<N> {
    #[inline(always)]
    #[allow(unsafe_code)]
    fn deref_mut(&mut self) -> &mut [Value] {
        // SAFETY: as for `deref`.
        unsafe {
            if self.is_inline() {
                std::slice::from_raw_parts_mut(
                    (*self.at.inline).as_mut_ptr().cast::<Value>(),
                    self.len,
                )
            } else {
                &mut self.at.boxed
            }
        }
    }
}

impl<const N: usize> Drop for Held<N> {
    #[inline]
    #[allow(unsafe_code)]
    fn drop(&mut self) {
        // SAFETY: as for `deref`; each live value is dropped once.
        unsafe {
            if self.is_inline() {
                std::ptr::drop_in_place(&mut **self);
            } else {
                std::mem::ManuallyDrop::drop(&mut self.at.boxed);
            }
        }
    }
}

impl<const N: usize> std::fmt::Debug for Held<N> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// A partial computation: one of `Delay`'s constants with its runtime
/// arguments (docs/proposals/partial.md §7.4). Building one runs nothing.
#[derive(Debug)]
pub enum Delay {
    Now(Value),
    Lift(Value),
    Bind(Value, Value),
    /// `mapSig m d`: `m` is `MkSigMap inject reply`.
    Map(Value, Value),
    Pfix(Value, Value),
    /// `foldD done call d`, a handler around partial code
    /// (docs/proposals/partial-handlers.md).
    Fold(Value, Value, Value),
    /// `k y`, for a resumption `k` of a handler around partial code
    /// ([`Fun::DelayK`]): stepping it puts the handler and the captured
    /// frames back on the runner's stack and continues with `y`.
    Resumed(Rc<crate::run::Capture>, Value),
}

impl Value {
    /// A constructor with tag `tag` and these runtime fields: one
    /// allocation.
    pub fn data<const N: usize>(tag: u32, fields: [Value; N]) -> Value {
        if N == 0 {
            Value::Tag(tag)
        } else {
            let fields: Rc<[Value]> = Rc::from(fields);
            // Built by a native: its field types are not known here.
            crate::value_census::stored_cell(0, &fields, false);
            crate::alloc_trace::alloc(tag, &fields);
            Value::Data(tag, Fields(fields))
        }
    }

    /// The same, with the fields in a vector.
    pub fn data_vec(tag: u32, fields: Vec<Value>) -> Value {
        if fields.is_empty() {
            Value::Tag(tag)
        } else {
            let fields: Rc<[Value]> = fields.into();
            // Built by a native: its field types are not known here.
            crate::value_census::stored_cell(0, &fields, false);
            crate::alloc_trace::alloc(tag, &fields);
            Value::Data(tag, Fields(fields))
        }
    }

    /// A text.
    pub fn text(text: Text) -> Value {
        crate::value_census::text(text.buffer_bytes());
        Value::Text(text)
    }

    /// A run of bytes. The census counts it with the texts, whose shape
    /// (a counted buffer, a start and a length) it has.
    pub fn bytes(bytes: crate::bytes::Bytes) -> Value {
        crate::value_census::text(bytes.len());
        Value::Bytes(bytes)
    }

    /// An array of these elements.
    pub fn array(items: Vec<Value>) -> Value {
        crate::value_census::array(items.len());
        Value::Array(Rc::new(ArrayItems(items)))
    }

    /// The constructor's tag, for a constructor.
    #[inline]
    pub fn tag(&self) -> Option<u32> {
        match self {
            Value::Tag(t) | Value::Data(t, _) => Some(*t),
            _ => None,
        }
    }

    /// A `Nat`, in its one form.
    pub fn nat(n: BigUint) -> Value {
        match u64::try_from(&n) {
            Ok(small) => Value::Nat(small),
            Err(_) => {
                crate::value_census::big(n.iter_u64_digits().len());
                Value::BigNat(Rc::new(n))
            }
        }
    }

    /// An `Int`, in its one form.
    pub fn int(n: BigInt) -> Value {
        match i64::try_from(&n) {
            Ok(small) => Value::Int(small),
            Err(_) => {
                crate::value_census::big(n.iter_u64_digits().len());
                Value::BigInt(Rc::new(n))
            }
        }
    }

    /// A `Float`, with a NaN made the one NaN, `0x7FF8000000000000`
    /// (docs/proposals/float.md §3.5, D701): so the bits of every `Float`
    /// value are canonical, and `.bits`, `==` and hashing can use them.
    #[inline]
    pub fn float(x: f64) -> Value {
        Value::Float(if x.is_nan() {
            f64::from_bits(stitchwort_core::float::NAN)
        } else {
            x
        })
    }

    /// A `Float` value's double.
    pub fn to_f64(&self) -> f64 {
        match self {
            Value::Float(x) => *x,
            other => panic!("internal error: expected a `Float`, got {other:?}"),
        }
    }

    /// A `Nat` value as a `BigUint`.
    pub fn to_biguint(&self) -> BigUint {
        match self {
            Value::Nat(n) => BigUint::from(*n),
            Value::BigNat(n) => (**n).clone(),
            other => panic!("internal error: expected a `Nat`, got {other:?}"),
        }
    }

    /// An `Int` value as a `BigInt`.
    pub fn to_bigint(&self) -> BigInt {
        match self {
            Value::Int(n) => BigInt::from(*n),
            Value::BigInt(n) => (**n).clone(),
            other => panic!("internal error: expected an `Int`, got {other:?}"),
        }
    }

    /// A `Nat` value as a `BigUint`, borrowed when it is already one.
    pub fn as_biguint(&self) -> Cow<'_, BigUint> {
        match self {
            Value::Nat(n) => Cow::Owned(BigUint::from(*n)),
            Value::BigNat(n) => Cow::Borrowed(&**n),
            other => panic!("internal error: expected a `Nat`, got {other:?}"),
        }
    }

    /// An `Int` value as a `BigInt`, borrowed when it is already one.
    pub fn as_bigint(&self) -> Cow<'_, BigInt> {
        match self {
            Value::Int(n) => Cow::Owned(BigInt::from(*n)),
            Value::BigInt(n) => Cow::Borrowed(&**n),
            other => panic!("internal error: expected an `Int`, got {other:?}"),
        }
    }

    /// Whether dropping it does anything: it holds a reference.
    #[inline]
    pub fn owns(&self) -> bool {
        !matches!(
            self,
            Value::Erased | Value::Nat(_) | Value::Int(_) | Value::Float(_) | Value::Tag(_)
        )
    }

    /// `count` clones of it. A value that holds no reference is copied as it
    /// stands, and one that does has its count raised once, by `count`.
    #[allow(unsafe_code)]
    pub(crate) fn repeated(&self, count: usize) -> Vec<Value> {
        static LAYOUT: OnceLock<bool> = OnceLock::new();
        let owns = self.owns();
        // Raising a count by more than one goes around `Rc`, which needs the
        // layout native code relies on; an allocation trace counts each clone.
        if owns
            && (crate::alloc_trace::ENABLED
                || !*LAYOUT.get_or_init(|| crate::native_abi::probe_layout().is_ok()))
        {
            return vec![self.clone(); count];
        }
        // Allocate before counting, so a failure leaves the count alone.
        let mut items = Vec::with_capacity(count);
        if owns {
            // SAFETY: the probe checked that an owning value's `Rc` address is
            // at `PAYLOAD_AT` and its strong count at `STRONG_AT` there. The
            // value is borrowed, so the allocation is live, and counts are
            // `Cell`s, which this thread alone holds.
            unsafe {
                let cell = (self as *const Value)
                    .cast::<u8>()
                    .add(crate::native_abi::PAYLOAD_AT as usize)
                    .cast::<*mut u8>()
                    .read();
                let strong = cell
                    .add(crate::native_abi::STRONG_AT as usize)
                    .cast::<usize>();
                // No vector holds enough elements to overflow this.
                let Some(raised) = strong.read().checked_add(count) else {
                    panic!("internal error: a reference count overflowed")
                };
                strong.write(raised);
            }
        }
        for slot in &mut items.spare_capacity_mut()[..count] {
            // SAFETY: a bitwise copy of a value is a clone of it once it has
            // been counted, and a value that owns nothing needs no count.
            slot.write(unsafe { std::ptr::read(self) });
        }
        // SAFETY: the loop wrote the first `count` slots.
        unsafe { items.set_len(count) };
        items
    }

    /// Whether it may own other values that dropping it could free.
    #[inline]
    pub(crate) fn is_deep(&self) -> bool {
        matches!(
            self,
            Value::Data(..) | Value::Fun(_) | Value::Delay(_) | Value::Array(_)
        )
    }

    /// Whether it is deep and has other strong references, so that
    /// dropping it only gives one up.
    #[inline]
    fn is_shared(&self) -> bool {
        match self {
            Value::Data(_, fields) => Rc::strong_count(&fields.0) > 1,
            Value::Fun(f) => Rc::strong_count(f) > 1,
            Value::Delay(d) => Rc::strong_count(d) > 1,
            Value::Array(items) => Rc::strong_count(items) > 1,
            _ => false,
        }
    }

    /// Sets it to [`Value::Erased`], dropping what it was. A value that
    /// owns nothing (an already erased field, a number, a tag) is
    /// overwritten without a call to the drop glue, which is out of line:
    /// emptying the fields `Unpack` has moved out is otherwise a call per
    /// field.
    #[inline(always)]
    pub fn erase(&mut self) {
        match self {
            Value::Erased | Value::Nat(_) | Value::Int(_) | Value::Float(_) | Value::Tag(_) => {
                // Nothing to drop, so forgetting what was there is the same
                // as dropping it.
                std::mem::forget(std::mem::replace(self, Value::Erased));
            }
            _ => *self = Value::Erased,
        }
    }
}

// ------------------------------------------------------------- freeing

/// The values a free has still to walk. Most frees hold a few at a time,
/// so they stay on the stack: a heap vector was an allocation, and often a
/// regrowth, per free that needed one (SW-7407).
pub(crate) type WorkList = smallvec::SmallVec<[Value; 8]>;

/// How many values a fresh [`WorkList`] holds before spilling to the heap.
#[cfg_attr(not(feature = "call-counts"), allow(dead_code))]
pub(crate) fn work_list_inline_capacity() -> usize {
    WorkList::new().inline_size()
}

/// Moves the values `v` owns, if it's their only owner, into `out`, so
/// that dropping `v` frees nothing more than itself.
fn take_children(v: &mut Value, out: &mut WorkList) {
    match v {
        Value::Data(_, fields) => {
            if let Some(slice) = Rc::get_mut(&mut fields.0) {
                take_owned_from(slice, out);
            }
        }
        Value::Fun(f) => {
            if let Some(f) = Rc::get_mut(f) {
                f.take_children(out);
            }
        }
        Value::Delay(d) => {
            if let Some(d) = Rc::get_mut(d) {
                d.take_children(out);
            }
        }
        Value::Array(items) => {
            if let Some(items) = Rc::get_mut(items) {
                take_from(items, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn take_from(values: &mut [Value], out: &mut WorkList) {
    for v in values {
        if v.is_deep() {
            out.push(std::mem::take(v));
        }
    }
}

/// [`take_from`] for the fields of a cell (or the captures of a closure, or
/// the arguments of a pap) about to be freed, except that the first deep
/// field that is [shared](Value::is_shared) stays where it is, to be given
/// up with the cell: that is only a decrement, as long as the cell goes
/// before anything taken out of it is freed (the walks drop a value before
/// its children; `Fields::drop` and `Fun::drop` call [`give_up_shared`]
/// first), since its other references are then all outside the cell. Only
/// one may stay: two fields holding the same value would free it inside the
/// cell's drop, nested, so the second goes to the work list as before.
/// This is what lets a list of shared items (a `List Char`, whose
/// characters are shared cells) take [`free_chain`]'s path, with no work
/// list (SW-7417 for closures and paps).
fn take_owned_from(values: &mut [Value], out: &mut WorkList) {
    let mut kept_shared = false;
    for v in values {
        if v.is_deep() {
            if !kept_shared && v.is_shared() {
                kept_shared = true;
            } else {
                out.push(std::mem::take(v));
            }
        }
    }
}

/// Drops the shared field [`take_owned_from`] or [`owned_fields`] left in
/// a cell, once the rest are taken out: the only deep field left.
fn give_up_shared(values: &mut [Value]) {
    for v in values {
        if v.is_deep() {
            *v = Value::Erased;
        }
    }
}

/// How many of a cell's or closure's fields are deep, as far as
/// [`free_chain`] cares.
enum Deep {
    None,
    One(usize),
    Many,
}

#[inline(always)]
fn deep_fields(values: &[Value]) -> Deep {
    let mut found = Deep::None;
    for (at, v) in values.iter().enumerate() {
        if v.is_deep() {
            if let Deep::One(_) = found {
                return Deep::Many;
            }
            found = Deep::One(at);
        }
    }
    found
}

/// [`deep_fields`], counting only the fields [`take_owned_from`] would
/// take: those of a cell or a closure.
#[inline(always)]
fn owned_fields(values: &[Value]) -> Deep {
    let mut found = Deep::None;
    let mut kept_shared = false;
    for (at, v) in values.iter().enumerate() {
        if v.is_deep() {
            if !kept_shared && v.is_shared() {
                kept_shared = true;
                continue;
            }
            if let Deep::One(_) = found {
                return Deep::Many;
            }
            found = Deep::One(at);
        }
    }
    found
}

/// Frees `v` and what it alone owns, as [`free`] would from a work list of
/// just `v`, in the same order, but with no work list while each value has
/// at most one deep child: a cell or closure with one deep field, or a
/// chain of them, is most frees that walk (SW-6723: 48 to 96% by program).
/// A value with more, or of another kind, goes to [`free`].
#[inline(never)]
fn free_chain(mut v: Value) {
    let mut items = 1u64;
    loop {
        let fields = match &mut v {
            Value::Data(_, fields) => Rc::get_mut(&mut fields.0),
            Value::Fun(f) => match Rc::get_mut(f) {
                Some(Fun::Closure { captures, .. }) => Some(&mut captures[..]),
                Some(_) => break,
                None => None,
            },
            _ => break,
        };
        // A shared value's drop only gives up a reference. So does a cell's
        // or closure's shared field left in place (`take_owned_from`): `v`
        // is dropped before its child is looked at.
        let child = match fields {
            None => None,
            Some(fields) => match owned_fields(fields) {
                Deep::None => None,
                Deep::One(at) => Some(std::mem::take(&mut fields[at])),
                Deep::Many => break,
            },
        };
        // `v` owns nothing deep now, so dropping it frees only itself.
        match child {
            Some(child) => v = child,
            None => {
                drop(v);
                crate::call_counts::hit_walk(items, 1);
                return;
            }
        }
        items += 1;
    }
    crate::call_counts::hit_walk(items - 1, 1);
    // `free` walks `v` itself, so that `take_children` keeps one caller and
    // stays inlined in `free`'s loop (out of line, it cost scan about 1% more
    // instructions, SW-6724).
    let mut pending = WorkList::new();
    pending.push(v);
    free(&mut pending);
}

/// Frees what `pending` holds without recursing: each value's children are
/// moved out before it's dropped. Borrowed, not moved: the list is on the
/// caller's stack.
fn free(pending: &mut WorkList) {
    let (mut items, mut peak) = (0u64, pending.len());
    while let Some(mut v) = pending.pop() {
        items += 1;
        take_children(&mut v, pending);
        peak = peak.max(pending.len());
    }
    crate::call_counts::hit_walk(items, peak);
}

impl Fun {
    /// What a free of this counts as, for the call counts.
    #[inline(always)]
    fn free_kind(&self) -> crate::call_counts::Free {
        use crate::call_counts::Free;
        match self {
            Fun::Closure { .. } => Free::Closure,
            Fun::Pap { .. } => Free::Pap,
            Fun::Resume(..) => Free::Resume,
            Fun::StateK(_) => Free::StateK,
            Fun::Jumped(..) => Free::Jumped,
            _ => Free::OtherFun,
        }
    }

    fn take_children(&mut self, out: &mut WorkList) {
        match self {
            Fun::Global(_) | Fun::DoneK | Fun::JumpK => {}
            Fun::StateRun(run) => {
                if let Some(run) = Rc::get_mut(run) {
                    run.take_children(out);
                }
            }
            Fun::Jumped(v, s) => {
                take_from(std::slice::from_mut(v), out);
                take_from(std::slice::from_mut(s), out);
            }
            Fun::Resume(_, resume) | Fun::StateK(resume) => resume.take_children(out),
            Fun::DelayK(capture) => {
                if let Some(capture) = Rc::get_mut(capture) {
                    capture.take_children(out);
                }
            }
            Fun::TranslateK(resume) => {
                if let Some(resume) = Rc::get_mut(resume) {
                    resume.take_children(out);
                }
            }
            Fun::Closure { captures, .. } => take_owned_from(captures, out),
            // As for a closure, one shared value stays, the head first.
            Fun::Pap { head, args } => {
                if head.is_shared() {
                    take_from(args, out);
                } else {
                    take_from(std::slice::from_mut(head), out);
                    take_owned_from(args, out);
                }
            }
        }
    }

    /// Drops the shared value [`Fun::take_children`] left in a closure or
    /// pap, before what it took out is freed (as [`give_up_shared`]).
    fn give_up_kept(&mut self) {
        match self {
            Fun::Closure { captures, .. } => give_up_shared(captures),
            Fun::Pap { head, args } => {
                give_up_shared(std::slice::from_mut(head));
                give_up_shared(args);
            }
            _ => {}
        }
    }
}

impl Delay {
    fn take_children(&mut self, out: &mut WorkList) {
        match self {
            Delay::Now(a) | Delay::Lift(a) => take_from(std::slice::from_mut(a), out),
            Delay::Bind(a, b) | Delay::Map(a, b) | Delay::Pfix(a, b) => {
                take_from(std::slice::from_mut(a), out);
                take_from(std::slice::from_mut(b), out);
            }
            Delay::Fold(a, b, c) => {
                take_from(std::slice::from_mut(a), out);
                take_from(std::slice::from_mut(b), out);
                take_from(std::slice::from_mut(c), out);
            }
            Delay::Resumed(capture, y) => {
                if let Some(capture) = Rc::get_mut(capture) {
                    capture.take_children(out);
                }
                take_from(std::slice::from_mut(y), out);
            }
        }
    }
}

impl Drop for Fields {
    fn drop(&mut self) {
        let last = Rc::strong_count(&self.0) == 1 && Rc::weak_count(&self.0) == 0;
        crate::alloc_trace::dec(&self.0, last);
        if last {
            crate::value_census::cell_freed(self.0.len());
        }
        if let Some(slice) = Rc::get_mut(&mut self.0) {
            // A cell of scalars (most of them) has nothing to free.
            let deep = slice.iter().any(Value::is_deep);
            crate::call_counts::hit_free(crate::call_counts::Free::cell(slice.len()), deep);
            if deep {
                // A shared field left in place is given up before the
                // fields taken out are freed: freeing them first could
                // drop its other references, and the cell's own drop would
                // then free it, nested (`take_owned_from`).
                match owned_fields(slice) {
                    Deep::None => {}
                    Deep::One(at) => {
                        let child = std::mem::take(&mut slice[at]);
                        give_up_shared(slice);
                        free_chain(child);
                    }
                    Deep::Many => {
                        let mut pending = WorkList::new();
                        take_owned_from(slice, &mut pending);
                        give_up_shared(slice);
                        free(&mut pending);
                    }
                }
            }
        }
    }
}

/// An array's elements. A type of its own so that dropping the last
/// reference to an array frees nested values with a work list, as `Fields`
/// does, instead of recursing once per level of nesting (SW-1892).
///
/// `repr(transparent)`: native code reads the buffer address and length at
/// the `Vec`'s place in the allocation.
#[derive(Debug, Clone, Default)]
#[repr(transparent)]
pub struct ArrayItems(pub Vec<Value>);

impl std::ops::Deref for ArrayItems {
    type Target = Vec<Value>;
    fn deref(&self) -> &Vec<Value> {
        &self.0
    }
}

impl std::ops::DerefMut for ArrayItems {
    fn deref_mut(&mut self) -> &mut Vec<Value> {
        &mut self.0
    }
}

impl Drop for ArrayItems {
    fn drop(&mut self) {
        if let Deep::One(at) = deep_fields(&self.0) {
            free_chain(std::mem::take(&mut self.0[at]));
        } else {
            let mut pending = WorkList::new();
            take_from(&mut self.0, &mut pending);
            free(&mut pending);
        }
    }
}

thread_local! {
    static JUMP_K: Rc<Fun> = crate::value_census::new_fun(Fun::JumpK);
}

/// The `JumpK` every state-passing handler step hands its clause: it carries
/// no data, so one per thread is cloned (a count increment) rather than one
/// allocated per step. Never unique, which nothing relies on for a `Fun`
/// of this kind.
#[inline]
pub fn shared_jump_k() -> Rc<Fun> {
    JUMP_K.with(Rc::clone)
}

impl Drop for Fun {
    fn drop(&mut self) {
        crate::value_census::fun_freed(self);
        // A closure, or a pap once a shared head is given up, frees with no
        // work list when at most one of its values is deep and not shared.
        // Its shared value, if one is left in place, is given up first: its
        // other references are all elsewhere, so that frees nothing
        // (`take_owned_from`).
        let (fields, kind) = match self {
            Fun::Closure { captures, .. } => {
                (Some(&mut captures[..]), crate::call_counts::Free::Closure)
            }
            Fun::Pap { head, args } => {
                if head.is_shared() {
                    drop(std::mem::take(head));
                }
                let fields = if head.is_deep() {
                    None
                } else {
                    Some(&mut args[..])
                };
                (fields, crate::call_counts::Free::Pap)
            }
            _ => (None, crate::call_counts::Free::OtherFun),
        };
        if let Some(fields) = fields {
            match owned_fields(fields) {
                // Its values' own drops free nothing more.
                Deep::None => return crate::call_counts::hit_free(kind, false),
                Deep::One(at) => {
                    crate::call_counts::hit_free(kind, true);
                    let child = std::mem::take(&mut fields[at]);
                    give_up_shared(fields);
                    return free_chain(child);
                }
                Deep::Many => {}
            }
        }
        let mut pending = WorkList::new();
        self.take_children(&mut pending);
        self.give_up_kept();
        crate::call_counts::hit_free(self.free_kind(), !pending.is_empty());
        free(&mut pending);
    }
}

impl Drop for Delay {
    fn drop(&mut self) {
        crate::value_census::delay_freed(self);
        let mut pending = WorkList::new();
        self.take_children(&mut pending);
        crate::call_counts::hit_free(crate::call_counts::Free::Delay, !pending.is_empty());
        free(&mut pending);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_counts_each_copy_once() {
        for count in [0, 1, 1000] {
            assert_eq!(Value::Nat(7).repeated(count).len(), count);
            assert!(
                Value::Tag(2)
                    .repeated(count)
                    .iter()
                    .all(|v| matches!(v, Value::Tag(2)))
            );

            let cell = Value::data(1, [Value::Nat(1), Value::Nat(2)]);
            let Value::Data(_, fields) = &cell else {
                unreachable!("a constructor")
            };
            let items = cell.repeated(count);
            assert_eq!(items.len(), count);
            assert_eq!(Rc::strong_count(&fields.0), count + 1);
            drop(items);
            assert_eq!(Rc::strong_count(&fields.0), 1);

            let shared = Rc::new(ArrayItems(vec![Value::Nat(1)]));
            let items = Value::Array(shared.clone()).repeated(count);
            assert_eq!(Rc::strong_count(&shared), count + 1);
            drop(items);
            assert_eq!(Rc::strong_count(&shared), 1);

            let text = Value::Text(Text::from("abc"));
            let items = text.repeated(count);
            let Value::Text(units) = &text else {
                unreachable!("a text")
            };
            assert_eq!(units.references(), count + 1);
            drop(items);
            assert_eq!(units.references(), 1);
        }
    }

    #[test]
    fn a_value_is_three_words() {
        assert_eq!(std::mem::size_of::<Value>(), 24);
    }

    /// D701: every NaN, of any sign and payload, is stored as the one NaN;
    /// every other double is kept bit for bit, `-0.0` included.
    #[test]
    fn a_float_is_canonical() {
        let bits = |v: Value| v.to_f64().to_bits();
        let nan = stitchwort_core::float::NAN;
        for payload in [
            0x7FF8_0000_0000_0000u64,
            0xFFF8_0000_0000_0000,
            0x7FF0_0000_0000_0001,
            0xFFF0_0000_0000_0001,
            0x7FFF_FFFF_FFFF_FFFF,
            0xFFFF_FFFF_FFFF_FFFF,
        ] {
            assert_eq!(
                bits(Value::float(f64::from_bits(payload))),
                nan,
                "{payload:#x}"
            );
        }
        assert_eq!(bits(Value::float(-f64::NAN)), nan);
        assert_eq!(bits(Value::float(f64::INFINITY - f64::INFINITY)), nan);
        for kept in [
            0u64,
            1 << 63,
            1,
            0x3FF0_0000_0000_0000,
            0xFFF0_0000_0000_0000,
        ] {
            assert_eq!(bits(Value::float(f64::from_bits(kept))), kept, "{kept:#x}");
        }
    }

    #[test]
    fn numbers_have_one_form() {
        assert!(matches!(
            Value::nat(BigUint::from(u64::MAX)),
            Value::Nat(u64::MAX)
        ));
        assert!(matches!(
            Value::nat(BigUint::from(u64::MAX) + 1u32),
            Value::BigNat(_)
        ));
        assert!(matches!(
            Value::int(BigInt::from(i64::MIN)),
            Value::Int(i64::MIN)
        ));
        assert!(matches!(
            Value::int(BigInt::from(i64::MIN) - 1),
            Value::BigInt(_)
        ));
    }

    /// A tree built bottom up, children left to right, is freed in exactly
    /// the reverse order: the root, then each value before its children,
    /// the last child first. That is the work list's order, kept by
    /// `free_chain` and by its hand-over to the work list, and native code's
    /// allocation trace must match it.
    #[cfg(feature = "alloc-trace")]
    #[test]
    fn a_free_takes_the_last_child_first_and_a_cell_before_its_children() {
        let leaf = |tag| Value::data(tag, [Value::Nat(0)]);
        crate::alloc_trace::start();
        // A chain into a fork, then a fork whose first child is a chain.
        let fork = Value::data(2, [leaf(0), leaf(1)]);
        let chain = Value::data(4, [Value::data(3, [fork])]);
        let other = Value::data(8, [Value::data(6, [leaf(5)]), leaf(7)]);
        drop(Value::data(9, [chain, Value::Nat(1), other]));
        let trace = crate::alloc_trace::finish().render();
        let ids = |event: &str| -> Vec<String> {
            trace
                .lines()
                .filter_map(|l| l.strip_prefix(event))
                .map(|rest| rest.split(' ').next().unwrap().to_string())
                .collect()
        };
        let mut allocs = ids("alloc ");
        allocs.reverse();
        assert_eq!(allocs.len(), 10, "{trace}");
        assert_eq!(ids("free "), allocs, "{trace}");
    }

    /// Dropping a long list, or a long chain of closures, doesn't recurse.
    #[test]
    fn a_long_list_is_freed_without_recursing() {
        let mut list = Value::Tag(0);
        for i in 0..2_000_000u64 {
            list = Value::data(1, [Value::Nat(i), list]);
        }
        drop(list);
        let mut f = Value::Fun(Rc::new(Fun::DoneK));
        for _ in 0..2_000_000u64 {
            f = Value::Fun(Rc::new(Fun::Closure {
                lambda: 0,
                captures: vec![f].into(),
            }));
        }
        drop(f);
    }

    /// SW-7420: chains of closures capturing the next one, inline and boxed,
    /// with it once or twice, are freed without recursing too.
    #[test]
    fn closure_chains_are_freed_without_recursing() {
        for width in 1..=INLINE_CAPTURES + 1 {
            for twice in [false, true] {
                let mut f = Value::Fun(Rc::new(Fun::DoneK));
                for i in 0..1_000_000u64 {
                    let mut captures = vec![Value::Nat(i); width];
                    if twice && width > 1 {
                        captures[0] = f.clone();
                    }
                    captures[width - 1] = f;
                    f = Value::Fun(Rc::new(Fun::Closure {
                        lambda: 0,
                        captures: captures.into(),
                    }));
                }
                drop(f);
            }
        }
    }

    /// SW-7425: chains of paps of one shared head, each holding the next
    /// (alone, or with a closure or a cell beside it), are freed without
    /// recursing, and the head is given up once per pap.
    #[test]
    fn pap_chains_are_freed_without_recursing() {
        let head = Value::Fun(Rc::new(Fun::Global(0)));
        for beside in [None, Some(false), Some(true)] {
            let mut f = Value::Fun(Rc::new(Fun::DoneK));
            for i in 0..1_000_000u64 {
                let mut args = vec![f];
                match beside {
                    None => {}
                    Some(false) => args.push(Value::Nat(i)),
                    Some(true) => args.push(Value::data(1, [Value::Nat(i)])),
                }
                f = Value::Fun(Rc::new(Fun::Pap {
                    head: head.clone(),
                    args: args.into(),
                }));
            }
            drop(f);
            let Value::Fun(h) = &head else { unreachable!() };
            assert_eq!(Rc::strong_count(h), 1);
        }
    }

    /// SW-7417: chains of closures and paps that each capture a shared
    /// value beside the next link are freed without recursing, with or
    /// without a reference to that value outside the chain (without one,
    /// the last link frees it), and give it up once per link.
    #[test]
    fn chains_capturing_a_shared_value_are_freed_without_recursing() {
        let pap = |head: Value, args: Vec<Value>| {
            Value::Fun(Rc::new(Fun::Pap {
                head,
                args: args.into(),
            }))
        };
        for kind in 0..4 {
            for outside in [false, true] {
                let shared = Value::data(1, [Value::data(2, [Value::Nat(0)])]);
                let mut f = Value::Fun(Rc::new(Fun::DoneK));
                for i in 0..1_000_000u64 {
                    let next = std::mem::take(&mut f);
                    f = match kind {
                        // The shared value first, then last.
                        0 => Value::Fun(Rc::new(Fun::Closure {
                            lambda: 0,
                            captures: vec![shared.clone(), Value::Nat(i), next].into(),
                        })),
                        1 => Value::Fun(Rc::new(Fun::Closure {
                            lambda: 0,
                            captures: vec![next, shared.clone()].into(),
                        })),
                        // Paps of the shared value and the next link, of a
                        // global's function value (deep, though it owns
                        // nothing) and of a head that owns a cell: each
                        // link takes the work list.
                        2 => pap(
                            Value::Fun(Rc::new(Fun::Global(0))),
                            vec![shared.clone(), next],
                        ),
                        _ => {
                            let head = Value::Fun(Rc::new(Fun::Closure {
                                lambda: 0,
                                captures: vec![Value::data(3, [Value::Nat(i)])].into(),
                            }));
                            pap(head, vec![shared.clone(), next])
                        }
                    };
                }
                let Value::Data(_, fields) = &shared else {
                    unreachable!()
                };
                let watch = fields.0.clone();
                if !outside {
                    drop(shared);
                }
                drop(f);
                assert_eq!(Rc::strong_count(&watch), if outside { 2 } else { 1 });
            }
        }
    }

    /// SW-7417: a closure or pap whose shared value's only other
    /// reference is inside what it takes out gives that value up first;
    /// freed the other way round, each link would free the next nested.
    #[test]
    fn a_kept_value_shared_only_with_what_is_taken_out_is_given_up_first() {
        for kind in 0..4 {
            let mut next = Value::Fun(Rc::new(Fun::DoneK));
            for i in 0..1_000_000u64 {
                let held = Value::data(7, [next.clone()]);
                next = match kind {
                    // One owned capture beside the kept one: `free_chain`.
                    0 => Value::Fun(Rc::new(Fun::Closure {
                        lambda: 0,
                        captures: vec![next, held].into(),
                    })),
                    // Two: the work list (`give_up_kept`).
                    1 => Value::Fun(Rc::new(Fun::Closure {
                        lambda: 0,
                        captures: vec![next, held, Value::data(8, [Value::Nat(i)])].into(),
                    })),
                    // A pap of a deep head (the work list), and of a head
                    // that isn't deep (`owned_fields`).
                    2 => Value::Fun(Rc::new(Fun::Pap {
                        head: Value::Fun(Rc::new(Fun::Global(0))),
                        args: vec![next, held].into(),
                    })),
                    _ => Value::Fun(Rc::new(Fun::Pap {
                        head: Value::Tag(0),
                        args: vec![next, held].into(),
                    })),
                };
            }
            drop(next);
        }
    }

    /// SW-7425: a pap of up to `INLINE_PAP_ARGS` arguments holds them in its
    /// own allocation, beside its head; one of more holds them in a slice of
    /// their own. The machine's and native code's ways of making one both
    /// get there.
    #[test]
    fn few_pap_arguments_are_in_the_pap() {
        let inside = |f: &Rc<Fun>| {
            let Fun::Pap { args, .. } = &**f else {
                unreachable!()
            };
            let start = Rc::as_ptr(f) as usize;
            let at = args.as_ptr() as usize;
            (
                start < at && at < start + std::mem::size_of::<Fun>(),
                args.len(),
            )
        };
        let text = Value::text(Text::from("held"));
        let head = || Value::Fun(Rc::new(Fun::Global(3)));
        for n in 0..=INLINE_PAP_ARGS + 2 {
            let values: Vec<Value> = (0..n).map(|_| text.clone()).collect();
            let made = [
                Rc::new(Fun::Pap {
                    head: head(),
                    args: values.clone().into(),
                }),
                Rc::new(Fun::Pap {
                    head: head(),
                    args: PapArgs::from_exact(values.clone().into_iter()),
                }),
                Rc::new(Fun::Pap {
                    head: head(),
                    args: moved_out(values.clone()),
                }),
            ];
            for f in &made {
                assert_eq!(inside(f), (n <= INLINE_PAP_ARGS, n), "{n}");
                let Fun::Pap { args, head } = &**f else {
                    unreachable!()
                };
                assert!(matches!(head, Value::Fun(g) if matches!(**g, Fun::Global(3))));
                assert!(
                    args.iter()
                        .all(|v| matches!(v, Value::Text(t) if t.to_string() == "held"))
                );
            }
            drop(made);
            drop(values);
        }
        // Every copy given to a pap was dropped with it.
        let Value::Text(t) = &text else {
            unreachable!()
        };
        assert_eq!(t.references(), 1);
    }

    /// The values of `values`, moved out as native code's `sw_pap` moves
    /// its arguments.
    #[allow(unsafe_code)]
    fn moved_out(mut values: Vec<Value>) -> PapArgs {
        let n = values.len();
        // SAFETY: the vector forgets its values once they are read, so each
        // is moved once.
        unsafe {
            let held = PapArgs::read_from(values.as_ptr(), n);
            values.set_len(0);
            held
        }
    }

    /// SW-7420: a closure of up to `INLINE_CAPTURES` values holds them in its
    /// own allocation, so making one is a single allocation; one of more
    /// holds them in a slice of their own.
    #[test]
    fn few_captures_are_in_the_closure() {
        let inside = |f: &Rc<Fun>| {
            let Fun::Closure { captures, .. } = &**f else {
                unreachable!()
            };
            let start = Rc::as_ptr(f) as usize;
            let at = captures.as_ptr() as usize;
            (
                start < at && at < start + std::mem::size_of::<Fun>(),
                captures.len(),
            )
        };
        let text = Value::text(Text::from("captured"));
        for n in 0..=INLINE_CAPTURES + 1 {
            let values: Vec<Value> = (0..n).map(|_| text.clone()).collect();
            let f = Rc::new(Fun::Closure {
                lambda: 0,
                captures: values.into(),
            });
            assert_eq!(inside(&f), (n <= INLINE_CAPTURES, n), "{n}");
            let Fun::Closure { captures, .. } = &*f else {
                unreachable!()
            };
            assert!(
                captures
                    .iter()
                    .all(|v| matches!(v, Value::Text(t) if t.to_string() == "captured"))
            );
        }
    }

    /// SW-7407: a list whose items are one shared cell (as a `List Char`'s
    /// are) is freed along the chain, with each item's reference given up
    /// as its cell is freed, not on a work list after all the cells.
    #[cfg(feature = "alloc-trace")]
    #[test]
    fn a_shared_item_is_given_up_with_its_cell() {
        crate::alloc_trace::start();
        let item = Value::data(7, [Value::Nat(65)]);
        let mut list = Value::Tag(0);
        for _ in 0..3 {
            list = Value::data(1, [item.clone(), list]);
        }
        drop(list);
        let trace = crate::alloc_trace::finish().render();
        let lines: Vec<&str> = trace.lines().collect();
        let item_id = lines[0].split(' ').nth(1).unwrap();
        let first_item_dec = lines
            .iter()
            .position(|l| *l == format!("dec {item_id}"))
            .unwrap();
        let last_free = lines.iter().rposition(|l| l.starts_with("free ")).unwrap();
        assert!(first_item_dec < last_free, "{trace}");
        drop(item);
    }

    /// Only one shared field stays in a cell being freed: a chain of cells
    /// each holding the next value twice would otherwise free the next one
    /// inside the cell's own drop, recursing once per cell.
    #[test]
    fn shared_fields_are_freed_without_recursing() {
        let item = Value::data(7, [Value::Nat(65)]);
        let mut list = Value::Tag(0);
        for _ in 0..2_000_000u64 {
            list = Value::data(1, [item.clone(), list]);
        }
        drop(list);
        let Value::Data(_, fields) = &item else {
            unreachable!()
        };
        assert_eq!(Rc::strong_count(&fields.0), 1);
        let mut twice = Value::Tag(0);
        for _ in 0..2_000_000u64 {
            twice = Value::data(2, [twice.clone(), twice]);
        }
        drop(twice);
    }

    /// SW-1892: an array nested in an array, dropped directly, not through
    /// a cell or closure that would free it with a work list.
    #[test]
    fn a_deep_array_chain_is_freed_without_recursing() {
        let mut chain = Value::array(vec![]);
        for _ in 0..1_000_000u64 {
            chain = Value::array(vec![Value::Nat(0), chain]);
        }
        drop(chain);
    }
}
