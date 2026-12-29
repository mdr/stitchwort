//! The native operations on the machine's values: the kernel's `Nat`
//! natives, the `Int` and `Text` natives as the IR binds them
//! ([`crate::natives`]), and `Delay`'s constants, which build data.
//! `Text.fold`, which calls a function, is the machine's own
//! ([`crate::machine`]).
//!
//! Each computes exactly what the definition it replaces computes: `Nat`
//! subtraction stops at zero; `Int.div` and `Int.mod` are Euclidean (the
//! remainder is never negative), `tdiv`/`tmod` truncate and `fdiv`/`fmod`
//! round down. Every division is total, as its definition is: dividing by
//! zero gives 0 and its remainder is the dividend (`Int.modNat x 0` is
//! `x.toNat`). Small numbers are computed
//! as machine integers, falling back to big ones only when a result
//! doesn't fit.

use crate::cells;
use crate::value_census::new_delay;
use std::cmp::Ordering;
use std::rc::Rc;

use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use stitchwort_core::ResourceError;
use stitchwort_core::native::Native;
use stitchwort_core::partial::Primitive;

use crate::ir::{HoleOp, PrimOp, Shapes};
use crate::natives::{ArrayNative, BytesNative, FloatPrim, IntNative, TextNative};
use crate::text::Text;
use crate::value::{Delay, Fields, Value};

fn bad(op: PrimOp, v: &Value) -> ! {
    panic!("internal error: %{} given {v:?}", op.name())
}

pub fn boolean(s: &Shapes, b: bool) -> Value {
    Value::Tag(if b { s.true_ } else { s.false_ })
}

/// A decision: stored as its test, a `Bool`, since its proofs are erased
/// (`Data::unboxed_field`).
fn decision(s: &Shapes, b: bool) -> Value {
    boolean(s, b)
}

/// `LT`, `EQ` or `GT`.
fn ordering(o: Ordering) -> Value {
    let ctor = match o {
        Ordering::Less => cells::LT,
        Ordering::Equal => cells::EQ,
        Ordering::Greater => cells::GT,
    };
    Value::Tag(ctor.index as u32)
}

fn some(s: &Shapes, v: Value) -> Value {
    cells::some(s, v)
}

thread_local! {
    /// The ASCII characters' cells, made once and shared (a cell is never
    /// changed while shared), for `MkChar`'s tag.
    static ASCII: std::cell::RefCell<(u32, Vec<Value>)> =
        const { std::cell::RefCell::new((u32::MAX, Vec::new())) };
}

pub fn char_value(s: &Shapes, c: char) -> Value {
    let code = u32::from(c);
    if code < 128 {
        return with_ascii(s, |ascii| ascii[code as usize].clone());
    }
    cells::char_cell(s, u64::from(code))
}

/// `f` of the ASCII characters' cells, indexed by code, made first if this
/// thread hasn't made them for these shapes.
fn with_ascii<R>(s: &Shapes, f: impl FnOnce(&[Value]) -> R) -> R {
    ASCII.with(|cache| {
        let mut cache = cache.borrow_mut();
        if cache.0 != s.char_ {
            *cache = (
                s.char_,
                (0..128u64).map(|n| cells::char_cell(s, n)).collect(),
            );
        }
        f(&cache.1)
    })
}

/// A text's characters, as a `List Char`.
pub fn chars(s: &Shapes, text: &Text) -> Value {
    chars_of(s, text.chars())
}

/// A literal's characters, as a `List Char`.
pub fn str_chars(s: &Shapes, text: &str) -> Value {
    chars_of(s, text.chars())
}

/// The thread's ASCII cells are looked up once for the whole text, not once
/// a character: the lookup was about a third of the conversion's cost
/// (SW-7407).
fn chars_of(s: &Shapes, chars: impl DoubleEndedIterator<Item = char>) -> Value {
    let mut chars = chars.rev().peekable();
    if chars.peek().is_none() {
        return Value::Tag(s.nil);
    }
    with_ascii(s, |ascii| {
        let mut list = Value::Tag(s.nil);
        for c in chars {
            let code = u32::from(c);
            let item = match ascii.get(code as usize) {
                Some(cell) => cell.clone(),
                None => cells::char_cell(s, u64::from(code)),
            };
            list = cells::cons(s, item, list);
        }
        list
    })
}

pub(crate) fn list(s: &Shapes, items: Vec<Value>) -> Value {
    let mut list = Value::Tag(s.nil);
    for item in items.into_iter().rev() {
        list = cells::cons(s, item, list);
    }
    list
}

/// A `Char`'s character.
pub fn char_of(v: &Value) -> char {
    if let Value::Data(_, fields) = v
        && let Value::Nat(code) = fields[0]
        && let Some(c) = u32::try_from(code).ok().and_then(char::from_u32)
    {
        return c;
    }
    panic!("internal error: expected a `Char`, got {v:?}")
}

/// The items of a `List`, in order.
pub(crate) fn items<'v>(s: &Shapes, mut l: &'v Value) -> impl Iterator<Item = &'v Value> {
    let cons = s.cons;
    std::iter::from_fn(move || match l {
        Value::Data(t, cell) if *t == cons => {
            let item = &cell[0];
            l = &cell[1];
            Some(item)
        }
        _ => None,
    })
}

pub fn text_of(v: &Value) -> &Text {
    match v {
        Value::Text(t) => t,
        other => panic!("internal error: expected a `Text`, got {other:?}"),
    }
}

// --------------------------------------------------------------- numbers

/// `a == b` on `Nat`s or on `Int`s: each number has one form.
fn num_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Nat(a), Value::Nat(b)) => a == b,
        (Value::Int(a), Value::Int(b)) => a == b,
        (Value::BigNat(a), Value::BigNat(b)) => a == b,
        (Value::BigInt(a), Value::BigInt(b)) => a == b,
        _ => false,
    }
}

fn nat_cmp(a: &Value, b: &Value) -> Ordering {
    match (a, b) {
        (Value::Nat(a), Value::Nat(b)) => a.cmp(b),
        (Value::Nat(_), Value::BigNat(_)) => Ordering::Less,
        (Value::BigNat(_), Value::Nat(_)) => Ordering::Greater,
        (Value::BigNat(a), Value::BigNat(b)) => a.cmp(b),
        _ => panic!("internal error: comparing {a:?} with {b:?} as `Nat`s"),
    }
}

fn int_cmp(a: &Value, b: &Value) -> Ordering {
    match (a, b) {
        (Value::Int(a), Value::Int(b)) => a.cmp(b),
        _ => a.as_bigint().cmp(&b.as_bigint()),
    }
}

fn int_sign(a: &Value) -> Ordering {
    match a {
        Value::Int(a) => a.cmp(&0),
        Value::BigInt(a) => match a.sign() {
            Sign::Minus => Ordering::Less,
            Sign::NoSign => Ordering::Equal,
            Sign::Plus => Ordering::Greater,
        },
        other => panic!("internal error: expected an `Int`, got {other:?}"),
    }
}

fn nat_add(a: &Value, b: &Value) -> Value {
    if let (Value::Nat(x), Value::Nat(y)) = (a, b)
        && let Some(z) = x.checked_add(*y)
    {
        return Value::Nat(z);
    }
    Value::nat(&*a.as_biguint() + &*b.as_biguint())
}

fn nat_sub(a: &Value, b: &Value) -> Value {
    if let (Value::Nat(x), Value::Nat(y)) = (a, b) {
        return Value::Nat(x.saturating_sub(*y));
    }
    let (x, y) = (a.as_biguint(), b.as_biguint());
    if x >= y {
        Value::nat(&*x - &*y)
    } else {
        Value::Nat(0)
    }
}

fn nat_mul(a: &Value, b: &Value) -> Value {
    if let (Value::Nat(x), Value::Nat(y)) = (a, b)
        && let Some(z) = x.checked_mul(*y)
    {
        return Value::Nat(z);
    }
    Value::nat(&*a.as_biguint() * &*b.as_biguint())
}

/// `divFuel fuel n d`: `min fuel (n / d)`, or 0 if `d` is zero.
fn div_fuel(fuel: &Value, n: &Value, d: &Value) -> Value {
    if let (Value::Nat(f), Value::Nat(n), Value::Nat(d)) = (fuel, n, d) {
        return Value::Nat(if *d == 0 { 0 } else { (*f).min(n / d) });
    }
    let (f, n, d) = (fuel.as_biguint(), n.as_biguint(), d.as_biguint());
    Value::nat(if d.bits() == 0 {
        BigUint::ZERO
    } else {
        let q = &*n / &*d;
        if q < *f { q } else { f.into_owned() }
    })
}

fn nat_to_int(n: &Value) -> Value {
    match n {
        Value::Nat(n) => match i64::try_from(*n) {
            Ok(i) => Value::Int(i),
            Err(_) => Value::BigInt(Rc::new(BigInt::from(*n))),
        },
        Value::BigNat(n) => Value::BigInt(Rc::new(BigInt::from((**n).clone()))),
        other => panic!("internal error: expected a `Nat`, got {other:?}"),
    }
}

/// `NegSucc n`: `-n - 1`.
fn neg_succ(n: &Value) -> Value {
    if let Value::Nat(n) = n
        && let Ok(i) = i64::try_from(*n)
    {
        return Value::Int(-i - 1);
    }
    Value::int(-BigInt::from(n.to_biguint()) - 1)
}

/// An `Int` that isn't negative, as a `Nat`.
pub fn int_to_nat(a: &Value) -> Value {
    match a {
        Value::Int(i) => Value::Nat(u64::try_from(*i).expect("not negative")),
        Value::BigInt(i) => Value::nat(i.to_biguint().expect("not negative")),
        other => panic!("internal error: expected an `Int`, got {other:?}"),
    }
}

/// `-a - 1` of a negative `Int`, as a `Nat`.
pub fn int_neg_succ(a: &Value) -> Value {
    match a {
        // `-a - 1` of a negative `i64` always fits.
        Value::Int(i) => Value::Nat(u64::try_from(-(i + 1)).expect("negative")),
        Value::BigInt(i) => {
            let m: BigInt = -&**i - 1;
            Value::nat(m.to_biguint().expect("negative"))
        }
        other => panic!("internal error: expected an `Int`, got {other:?}"),
    }
}

/// `x % d` for an `Int` `x` and a `Nat` `d`, never negative; a zero `d`
/// gives `x` made a `Nat` (so 0 for a negative `x`).
fn int_mod_nat(x: &Value, d: &Value) -> Value {
    let d = d.as_biguint();
    let x = x.as_bigint();
    if d.bits() == 0 {
        return Value::nat(x.to_biguint().unwrap_or_default());
    }
    let (_, r) = div_rem_magnitude(x.magnitude(), &d);
    Value::nat(if x.sign() == Sign::Minus && r.bits() != 0 {
        &*d - r
    } else {
        r
    })
}

fn int_abs_nat(a: &Value) -> Value {
    match a {
        Value::Int(i) => Value::Nat(i.unsigned_abs()),
        other => Value::nat(other.as_bigint().magnitude().clone()),
    }
}

/// A binary `Int` operation: on `i64`s if `small` gives a result, otherwise
/// on `BigInt`s.
fn int2(
    a: &Value,
    b: &Value,
    small: impl FnOnce(i64, i64) -> Option<i64>,
    big: impl FnOnce(&BigInt, &BigInt) -> BigInt,
) -> Value {
    if let (Value::Int(x), Value::Int(y)) = (a, b)
        && let Some(z) = small(*x, *y)
    {
        return Value::Int(z);
    }
    Value::int(big(&a.as_bigint(), &b.as_bigint()))
}

/// Truncating division of `a` by `d`, total: `(0, a)` for a zero `d`.
fn trunc(a: &BigInt, d: &BigInt) -> (BigInt, BigInt) {
    if d.sign() == Sign::NoSign {
        return (BigInt::ZERO, a.clone());
    }
    let (q, r) = div_rem_magnitude(a.magnitude(), d.magnitude());
    let q_sign = if (a.sign() == Sign::Minus) == (d.sign() == Sign::Minus) {
        Sign::Plus
    } else {
        Sign::Minus
    };
    (
        BigInt::from_biguint(q_sign, q),
        BigInt::from_biguint(a.sign(), r),
    )
}

/// The most bits the quotient of [`div_rem_magnitude`]'s fast path may have.
const SMALL_QUOTIENT_BITS: u64 = 62;

/// Quotient and remainder of `a` by a non-zero `d`, in one pass.
///
/// A quotient that fits a machine word (`pidigits` divides numbers of some
/// hundred thousand bits by ones of nearly the same size) is found by
/// dividing the top words and fixing the estimate with a multiply and a
/// subtract. `num-bigint`'s general division is Burnikel-Ziegler for big
/// operands, which costs far more than the linear work this needs.
fn div_rem_magnitude(a: &BigUint, d: &BigUint) -> (BigUint, BigUint) {
    let (la, ld) = (a.bits(), d.bits());
    if la >= ld && la - ld < SMALL_QUOTIENT_BITS && ld >= 64 {
        // `dtop` and `atop` are `d` and `a` with the same low `shift` bits
        // dropped, so `dtop` has exactly 64 bits and `atop` at most 126.
        // Since `atop * 2^shift <= a` and `d < (dtop + 1) * 2^shift`, the
        // estimate `atop / (dtop + 1)` is never above the true quotient, and
        // is below it by at most a few (the quotient is under 2^62 and `dtop`
        // is at least 2^63).
        let shift = (ld - 64) as usize;
        let dtop = u64::try_from(d >> shift).expect("64 bits");
        let atop = u128::try_from(a >> shift).expect("at most 126 bits");
        let mut q = u64::try_from(atop / (u128::from(dtop) + 1)).expect("below 2^62");
        let product = d * q;
        if product <= *a {
            let mut r = a - product;
            while r >= *d {
                r -= d;
                q += 1;
            }
            return (BigUint::from(q), r);
        }
    }
    Integer::div_rem(a, d)
}

/// Euclidean division of `a` by `d`: the remainder is never negative, except
/// for a zero `d`, where it's `a` (and the quotient 0).
fn euclid(a: &BigInt, d: &BigInt) -> (BigInt, BigInt) {
    let (q, r) = trunc(a, d);
    if r.sign() == Sign::Minus && d.sign() != Sign::NoSign {
        if d.sign() == Sign::Plus {
            (q - 1, r + d)
        } else {
            (q + 1, r - d)
        }
    } else {
        (q, r)
    }
}

/// Division of `a` by `d` rounding down, total like [`trunc`].
fn floor(a: &BigInt, d: &BigInt) -> (BigInt, BigInt) {
    let (q, r) = trunc(a, d);
    if d.sign() != Sign::NoSign
        && r.sign() != Sign::NoSign
        && (r.sign() == Sign::Minus) != (d.sign() == Sign::Minus)
    {
        (q - 1, r + d)
    } else {
        (q, r)
    }
}

fn floor_small(a: i64, d: i64) -> Option<(i64, i64)> {
    let (q, r) = (a.checked_div(d)?, a.checked_rem(d)?);
    if r != 0 && (r < 0) != (d < 0) {
        Some((q - 1, r + d))
    } else {
        Some((q, r))
    }
}

/// `Text.toNat`'s digits, and `Text.toInt`'s after an optional `-`.
fn digits(t: &str) -> Option<&str> {
    (!t.is_empty() && t.bytes().all(|b| b.is_ascii_digit())).then_some(t)
}

/// A position or count, as a machine word: a `Nat` beyond one is more than
/// any text's length.
fn position(n: &Value) -> usize {
    match n {
        Value::Nat(n) => usize::try_from(*n).unwrap_or(usize::MAX),
        _ => usize::MAX,
    }
}

fn parse_nat(d: &str) -> Value {
    match d.parse::<u64>() {
        Ok(n) => Value::Nat(n),
        Err(_) => Value::nat(d.parse().expect("digits")),
    }
}

fn nat_to_text(n: &Value) -> Value {
    Value::text(Text::from(match n {
        Value::Nat(n) => n.to_string(),
        other => other.to_biguint().to_string(),
    }))
}

/// Computes native operation `op` (not `Text.fold`) on `args`.
/// The machine words of a number: 1 for one that fits a word.
fn words(v: &Value) -> u64 {
    match v {
        Value::BigNat(n) => n.bits().div_ceil(64),
        Value::BigInt(n) => n.bits().div_ceil(64),
        _ => 1,
    }
}

/// The steps an operation on numbers costs beyond its frame when
/// [`crate::Limits::number_words`] is on: none unless an argument is a big
/// number; then the product of the two operands' words for a
/// multiplication or a division (schoolbook's bound, counted before the
/// work is done, so a huge product is never made), and the sum of the
/// arguments' words for anything else.
pub fn number_cost(op: PrimOp, args: &[&Value]) -> u64 {
    use IntNative as I;
    let numeric = matches!(
        op,
        PrimOp::Nat(_) | PrimOp::Int(_) | PrimOp::NegSucc | PrimOp::IntEqual
    );
    if !numeric
        || !args
            .iter()
            .any(|v| matches!(v, Value::BigNat(_) | Value::BigInt(_)))
    {
        return 0;
    }
    let operands = match op {
        PrimOp::Nat(Native::Mul)
        | PrimOp::Int(
            I::IntMul
            | I::IntDiv
            | I::IntMod
            | I::IntTDiv
            | I::IntTMod
            | I::IntFDiv
            | I::IntFMod
            | I::IntModNat,
        ) => Some((args[0], args[1])),
        // `divFuel fuel n d`.
        PrimOp::Nat(Native::DivFuel) => Some((args[1], args[2])),
        _ => None,
    };
    match operands {
        Some((a, b)) => words(a).saturating_mul(words(b)),
        None => args
            .iter()
            .filter(|v| {
                matches!(
                    v,
                    Value::Nat(_) | Value::BigNat(_) | Value::Int(_) | Value::BigInt(_)
                )
            })
            .map(|v| words(v))
            .fold(0, u64::saturating_add),
    }
}

pub fn eval(s: &Shapes, op: PrimOp, args: &[&Value]) -> Value {
    match op {
        PrimOp::Nat(n) => match n {
            Native::Add => nat_add(args[0], args[1]),
            Native::Sub => nat_sub(args[0], args[1]),
            Native::Mul => nat_mul(args[0], args[1]),
            Native::Leq => boolean(s, nat_cmp(args[0], args[1]) != Ordering::Greater),
            Native::EqNat => boolean(s, num_eq(args[0], args[1])),
            Native::DivFuel => div_fuel(args[0], args[1], args[2]),
        },
        PrimOp::NegSucc => neg_succ(args[0]),
        PrimOp::IntEqual => boolean(s, num_eq(args[0], args[1])),
        PrimOp::TextEqual => boolean(s, text_of(args[0]) == text_of(args[1])),
        PrimOp::Int(i) => int(s, op, i, args),
        PrimOp::Float(f) => float(s, f, args),
        PrimOp::Text(t) => text(s, op, t, args),
        PrimOp::Delay(p) => {
            let a = || args[0].clone();
            let b = || args[1].clone();
            match p {
                Primitive::Now => Value::Delay(new_delay(Delay::Now(a()))),
                Primitive::Lift => Value::Delay(new_delay(Delay::Lift(a()))),
                Primitive::BindD => Value::Delay(new_delay(Delay::Bind(a(), b()))),
                Primitive::MapSig => Value::Delay(new_delay(Delay::Map(a(), b()))),
                Primitive::Pfix => Value::Delay(new_delay(Delay::Pfix(a(), b()))),
                // The type: erased.
                Primitive::Delay => Value::Erased,
                Primitive::FoldD => Value::Delay(new_delay(Delay::Fold(a(), b(), args[2].clone()))),
            }
        }
        PrimOp::Hole(op) => hole(op, args),
        PrimOp::Tick => panic!("internal error: `%tick()` is the machine's and native code's"),
        PrimOp::DirectEntry => crate::direct::handlers::entry(args[0], args[1], args[2]),
        PrimOp::Array(a) if a.consumes() => {
            // Given only a reference, the array is shared: the operation
            // copies it, and the copy is counted. The machine and native
            // code give these operations their array by value
            // ([`eval_owned`]); this is for a caller that has only
            // references.
            eval_owned(s, op, args.iter().map(|v| (*v).clone()), NO_SITE)
        }
        PrimOp::Array(a) => array(s, op, a, args),
        PrimOp::Bytes(b) => bytes(s, op, b, args),
        PrimOp::Effect(op) => {
            unreachable!("the machine runs the effect runtime's {op:?} on its frames")
        }
    }
}

/// A `Float` operation (docs/proposals/float.md §3.3): IEEE 754 doubles,
/// every result made canonical by [`Value::float`], so that bits, `==` and
/// the NaN agree with the kernel's model.
fn float(s: &Shapes, f: FloatPrim, args: &[&Value]) -> Value {
    use stitchwort_core::float::{
        canonical_bits, int_to_f64, js_round, js_to_string, nat_to_f64, to_int, total_order,
    };
    let x = |i: usize| args[i].to_f64();
    match f {
        FloatPrim::Add => Value::float(x(0) + x(1)),
        FloatPrim::Sub => Value::float(x(0) - x(1)),
        FloatPrim::Mul => Value::float(x(0) * x(1)),
        FloatPrim::Div => Value::float(x(0) / x(1)),
        FloatPrim::Rem => Value::float(x(0) % x(1)),
        FloatPrim::Floor => Value::float(x(0).floor()),
        FloatPrim::Ceil => Value::float(x(0).ceil()),
        FloatPrim::Trunc => Value::float(x(0).trunc()),
        FloatPrim::Round => Value::float(js_round(x(0))),
        FloatPrim::Sqrt => Value::float(x(0).sqrt()),
        FloatPrim::OfInt => Value::float(match args[0] {
            Value::Int(n) => int_to_f64(&BigInt::from(*n)),
            Value::BigInt(n) => int_to_f64(n),
            other => bad(PrimOp::Float(f), other),
        }),
        FloatPrim::OfNat => Value::float(nat_to_f64(&args[0].to_biguint())),
        FloatPrim::ToText => Value::text(Text::from(js_to_string(x(0)))),
        FloatPrim::IsFinite => boolean(s, x(0).is_finite()),
        FloatPrim::IeeeLt => boolean(s, x(0) < x(1)),
        FloatPrim::IeeeLe => boolean(s, x(0) <= x(1)),
        FloatPrim::ToInt => match to_int(canonical_bits(x(0))) {
            None => Value::Tag(s.none),
            Some(n) => some(s, Value::int(n)),
        },
        FloatPrim::Compare => ordering(total_order(canonical_bits(x(0)), canonical_bits(x(1)))),
        FloatPrim::Leq => boolean(
            s,
            total_order(canonical_bits(x(0)), canonical_bits(x(1))).is_le(),
        ),
        FloatPrim::Less => boolean(
            s,
            total_order(canonical_bits(x(0)), canonical_bits(x(1))).is_lt(),
        ),
        // Rust's `-NaN` has the sign bit set: the NaN stays the NaN.
        FloatPrim::Neg => Value::float(-x(0)),
        FloatPrim::Abs => Value::float(x(0).abs()),
        FloatPrim::IsNaN => boolean(s, x(0).is_nan()),
        FloatPrim::DecEq => decision(s, canonical_bits(x(0)) == canonical_bits(x(1))),
        FloatPrim::IeeeEq => boolean(s, x(0) == x(1)),
        FloatPrim::FromBits => {
            let bits = match args[0] {
                Value::Nat(n) => *n,
                other => bad(PrimOp::Float(f), other),
            };
            Value::float(f64::from_bits(bits))
        }
        FloatPrim::Bits => Value::Nat(canonical_bits(x(0))),
    }
}

fn int(s: &Shapes, op: PrimOp, i: IntNative, args: &[&Value]) -> Value {
    use IntNative::*;
    let a = args[0];
    match i {
        NatToInt => nat_to_int(a),
        IntNeg => match a {
            Value::Int(x) if *x != i64::MIN => Value::Int(-x),
            _ => Value::int(-&*a.as_bigint()),
        },
        IntAdd => int2(a, args[1], i64::checked_add, |x, y| x + y),
        IntSub => int2(a, args[1], i64::checked_sub, |x, y| x - y),
        IntMul => int2(a, args[1], i64::checked_mul, |x, y| x * y),
        IntDiv => int2(a, args[1], i64::checked_div_euclid, |x, y| euclid(x, y).0),
        IntMod => int2(a, args[1], i64::checked_rem_euclid, |x, y| euclid(x, y).1),
        IntTDiv => int2(a, args[1], i64::checked_div, |x, y| trunc(x, y).0),
        IntTMod => int2(a, args[1], i64::checked_rem, |x, y| trunc(x, y).1),
        IntFDiv => int2(
            a,
            args[1],
            |x, y| Some(floor_small(x, y)?.0),
            |x, y| floor(x, y).0,
        ),
        IntFMod => int2(
            a,
            args[1],
            |x, y| Some(floor_small(x, y)?.1),
            |x, y| floor(x, y).1,
        ),
        IntModNat => {
            if let (Value::Int(x), Value::Nat(d)) = (a, args[1])
                && let Ok(d) = i64::try_from(*d)
                && let Some(r) = x.checked_rem_euclid(d)
            {
                return Value::Nat(u64::try_from(r).expect("not negative"));
            }
            int_mod_nat(a, args[1])
        }
        DecEqInt => decision(s, num_eq(a, args[1])),
        IntLeq => boolean(s, int_cmp(a, args[1]) != Ordering::Greater),
        IntLess => boolean(s, int_cmp(a, args[1]) == Ordering::Less),
        IntCompare => ordering(int_cmp(a, args[1])),
        IntNatAbs => int_abs_nat(a),
        IntAbs => match a {
            Value::Int(x) if *x != i64::MIN => Value::Int(x.abs()),
            _ => Value::int(BigInt::from(a.as_bigint().magnitude().clone())),
        },
        IntToNat => {
            if int_sign(a) == Ordering::Less {
                Value::Nat(0)
            } else {
                int_to_nat(a)
            }
        }
        IntToNatChecked => {
            if int_sign(a) == Ordering::Less {
                Value::Tag(s.none)
            } else {
                some(s, int_to_nat(a))
            }
        }
        IntSign => Value::Int(match int_sign(a) {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        }),
        IntToText => Value::text(Text::from(match a {
            Value::Int(x) => x.to_string(),
            Value::BigInt(x) => x.to_string(),
            other => bad(op, other),
        })),
        TextToInt => {
            let t = text_of(a).to_str();
            let (negative, rest) = match t.strip_prefix('-') {
                Some(rest) => (true, rest),
                None => (false, &t[..]),
            };
            match digits(rest) {
                None => Value::Tag(s.none),
                Some(d) => {
                    let n = parse_nat(d);
                    let n = nat_to_int(&n);
                    some(
                        s,
                        if negative {
                            int(s, op, IntNeg, &[&n])
                        } else {
                            n
                        },
                    )
                }
            }
        }
    }
}

fn text(s: &Shapes, op: PrimOp, t: TextNative, args: &[&Value]) -> Value {
    use TextNative::*;
    match t {
        TextToList => chars(s, text_of(args[0])),
        TextFromList => {
            let out: Vec<char> = items(s, args[0]).map(char_of).collect();
            Value::text(Text::from_chars(&out))
        }
        TextAppend => {
            let (a, b) = (text_of(args[0]), text_of(args[1]));
            if a.is_empty() {
                return args[1].clone();
            }
            if b.is_empty() {
                return args[0].clone();
            }
            Value::text(Text::join([a, b].into_iter(), None))
        }
        TextLength => Value::Nat(text_of(args[0]).len() as u64),
        TextIsEmpty => boolean(s, text_of(args[0]).is_empty()),
        DecEqText => decision(s, text_of(args[0]) == text_of(args[1])),
        TextCompare => ordering(text_of(args[0]).cmp(text_of(args[1]))),
        TextUncons => {
            let t = text_of(args[0]);
            match t.get(0) {
                None => Value::Tag(s.none),
                Some(c) => some(s, cells::pair(s, char_value(s, c), Value::text(t.skip(1)))),
            }
        }
        TextTrim => {
            let t = text_of(args[0]);
            let space = |c: char| c.is_whitespace();
            let start = t.chars().position(|c| !space(c)).unwrap_or(t.len());
            let end = t.len() - t.chars().rev().position(|c| !space(c)).unwrap_or(0);
            let end = end.max(start);
            if start == 0 && end == t.len() {
                args[0].clone()
            } else {
                Value::text(t.slice(start, end))
            }
        }
        // The first `n` characters (scalar values), or the whole text.
        // `Text.take text n`.
        TextTake => {
            let t = text_of(args[0]);
            let n = position(args[1]);
            if n >= t.len() {
                args[0].clone()
            } else {
                Value::text(t.prefix(n))
            }
        }
        // `Text.repeat text n`: one allocation of the final size. An empty
        // text, or a count of 0, gives the empty text without allocating.
        TextRepeat => {
            let t = text_of(args[0]);
            let n = position(args[1]);
            if n == 1 {
                args[0].clone()
            } else {
                Value::text(t.repeat(n))
            }
        }
        // The text after its first `n` characters, or the empty text.
        TextDrop => {
            let t = text_of(args[0]);
            match position(args[1]) {
                0 => args[0].clone(),
                n => Value::text(t.skip(n)),
            }
        }
        // `Text.contains text needle`. UTF-8 is self-synchronising: a match
        // of a needle's bytes starts and ends between characters, so byte
        // search finds exactly the character matches. The empty needle
        // occurs in every text.
        TextContains => {
            let (t, needle) = (text_of(args[0]), text_of(args[1]));
            let found = if needle.len() > t.len() {
                false
            } else {
                t.to_str().contains(&*needle.to_str())
            };
            boolean(s, found)
        }
        // `Text.splitList text separator`: the pieces between separators, each a
        // piece of the text's buffer.
        TextSplit => {
            let sep = char_of(args[1]);
            let t = text_of(args[0]);
            let mut parts = Vec::new();
            let mut start = 0;
            for (i, c) in t.chars().enumerate() {
                if c == sep {
                    parts.push(Value::text(t.slice(start, i)));
                    start = i + 1;
                }
            }
            parts.push(Value::text(t.slice(start, t.len())));
            list(s, parts)
        }
        // `Text.join texts separator`.
        TextJoin => joined_texts(s, args[0], Some(&Text::from_chars(&[char_of(args[1])]))),
        // `Text.joinWith texts separator`.
        TextJoinWith => joined_texts(s, args[0], Some(text_of(args[1]))),
        NatToText => nat_to_text(args[0]),
        TextToNat => match digits(&text_of(args[0]).to_str()) {
            None => Value::Tag(s.none),
            Some(d) => some(s, parse_nat(d)),
        },
        // `Text.get text index`.
        TextGet => match text_of(args[0]).get(position(args[1])) {
            Some(c) => some(s, char_value(s, c)),
            None => Value::Tag(s.none),
        },
        // `Text.getOr text index fallback`.
        TextGetOr => match text_of(args[0]).get(position(args[1])) {
            Some(c) => char_value(s, c),
            None => args[2].clone(),
        },
        // `Text.getLt text index`: the erased proof says the index is in
        // range.
        TextGetLt => match text_of(args[0]).get(position(args[1])) {
            Some(c) => char_value(s, c),
            None => panic!("internal error: `Text.getLt` out of range, against its proof"),
        },
        // `Text.slice text from to`, which is `(text.drop from).take (to -
        // from)`: the start stops at the end, and the length at what is
        // left.
        TextSlice => {
            let t = text_of(args[0]);
            let (from, to) = (position(args[1]), position(args[2]));
            let start = from.min(t.len());
            let end = start + to.saturating_sub(from).min(t.len() - start);
            Value::text(t.slice(start, end))
        }
        // `Text.concat texts`, which is `Text.joinWith texts ""`.
        TextConcat => joined_texts(s, args[0], None),
        TextFold => bad(op, args[0]),
    }
}

/// The texts of the list `texts`, with `separator` between each two.
fn joined_texts(s: &Shapes, texts: &Value, separator: Option<&Text>) -> Value {
    let parts: smallvec::SmallVec<[&Text; 8]> = items(s, texts).map(text_of).collect();
    Value::text(Text::join(parts.iter().copied(), separator))
}

// ----------------------------------------------------------------- bytes

/// A `Bytes`'s piece of its buffer.
pub fn bytes_of(v: &Value) -> &crate::bytes::Bytes {
    match v {
        Value::Bytes(b) => b,
        other => panic!("internal error: expected a `Bytes`, got {other:?}"),
    }
}

/// A `Byte`: its number, which is under 256 ([`bytes_build_cost`] refused
/// the list otherwise).
fn byte_of(op: PrimOp, v: &Value) -> u8 {
    match v {
        Value::Nat(n) if *n < 256 => *n as u8,
        other => bad(op, other),
    }
}

/// Why a `Bytes` native can't build its result ([`bytes_build_cost`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BytesRefused {
    /// The result, of this many bytes, would be longer than a `Bytes` can
    /// hold ([`crate::bytes::MAX_LEN`]): the run is out of resources,
    /// whatever its step limit.
    TooLong(u64),
    /// A `Byte` in the list isn't a number under 256. Its record's proof
    /// says it is, so that proof relies on an open goal (`?`) whose
    /// statement is false: the run stops as it does at any place only such
    /// a proof reaches (D3820), where the reference evaluator, which has no
    /// buffer to fill, goes on with the number.
    UnprovedByte,
}

/// The steps a native that builds a `Bytes` (`Bytes.append`,
/// `Bytes.concat`, `Text.utf8`, and the constructor) is charged beyond its
/// own, as [`text_build_cost`] charges the text builders: with `by_size` a
/// step per eight bytes of a result joined from pieces. Or why it can't
/// build it. Asked before the buffer is made, so [`bytes`] is only run on
/// arguments this accepts.
pub fn bytes_build_cost(
    s: &Shapes,
    op: PrimOp,
    args: &[&Value],
    by_size: bool,
) -> Result<u64, BytesRefused> {
    let PrimOp::Bytes(b) = op else { return Ok(0) };
    let too_long = |len: u64| len > crate::bytes::MAX_LEN as u64;
    let len = match b {
        BytesNative::FromList => {
            let mut len = 0u64;
            for item in items(s, args[0]) {
                if !matches!(item, Value::Nat(n) if *n < 256) {
                    return Err(BytesRefused::UnprovedByte);
                }
                len += 1;
            }
            // Making the list was charged a step a cell.
            return if too_long(len) {
                Err(BytesRefused::TooLong(len))
            } else {
                Ok(0)
            };
        }
        BytesNative::Append => bytes_of(args[0]).len() as u64 + bytes_of(args[1]).len() as u64,
        BytesNative::Concat => items(s, args[0])
            .map(|piece| bytes_of(piece).len() as u64)
            .fold(0, u64::saturating_add),
        BytesNative::Utf8 => text_of(args[0]).utf8_len() as u64,
        _ => return Ok(0),
    };
    if too_long(len) {
        Err(BytesRefused::TooLong(len))
    } else if by_size {
        Ok(len.div_ceil(8))
    } else {
        Ok(0)
    }
}

/// A `Bytes` native: what the definition it replaces computes on the list
/// of bytes (std/Bytes/Bytes.sw).
fn bytes(s: &Shapes, op: PrimOp, b: BytesNative, args: &[&Value]) -> Value {
    use crate::bytes::Bytes;
    match b {
        BytesNative::FromList => {
            let buffer: Vec<u8> = items(s, args[0]).map(|v| byte_of(op, v)).collect();
            Value::bytes(Bytes::whole(buffer))
        }
        BytesNative::ToList => list(
            s,
            bytes_of(args[0])
                .as_slice()
                .iter()
                .map(|b| Value::Nat(u64::from(*b)))
                .collect(),
        ),
        BytesNative::Length => Value::Nat(bytes_of(args[0]).len() as u64),
        BytesNative::Get => match bytes_of(args[0]).get(position(args[1])) {
            Some(b) => some(s, Value::Nat(u64::from(b))),
            None => Value::Tag(s.none),
        },
        // The first `count` bytes, or all of them.
        BytesNative::Take => {
            let b = bytes_of(args[0]);
            let n = position(args[1]);
            if n >= b.len() {
                args[0].clone()
            } else {
                Value::bytes(b.prefix(n))
            }
        }
        // The bytes after the first `count`, or none.
        BytesNative::Drop => match position(args[1]) {
            0 => args[0].clone(),
            n => Value::bytes(bytes_of(args[0]).skip(n)),
        },
        // `Bytes.slice bytes from to`, which is `(bytes.drop from).take (to
        // - from)`: the start stops at the end, and the length at what is
        // left.
        BytesNative::Slice => {
            let b = bytes_of(args[0]);
            let (from, to) = (position(args[1]), position(args[2]));
            let start = from.min(b.len());
            let end = start + to.saturating_sub(from).min(b.len() - start);
            Value::bytes(b.slice(start, end))
        }
        BytesNative::Uncons => {
            let b = bytes_of(args[0]);
            match b.get(0) {
                None => Value::Tag(s.none),
                Some(first) => some(
                    s,
                    cells::pair(s, Value::Nat(u64::from(first)), Value::bytes(b.skip(1))),
                ),
            }
        }
        BytesNative::Append => {
            let (a, b) = (bytes_of(args[0]), bytes_of(args[1]));
            if a.is_empty() {
                return args[1].clone();
            }
            if b.is_empty() {
                return args[0].clone();
            }
            Value::bytes(Bytes::concat([a, b].into_iter()))
        }
        BytesNative::Concat => {
            let pieces: smallvec::SmallVec<[&Bytes; 8]> = items(s, args[0]).map(bytes_of).collect();
            Value::bytes(Bytes::concat(pieces.iter().copied()))
        }
        BytesNative::StartsWith => boolean(
            s,
            bytes_of(args[0])
                .as_slice()
                .starts_with(bytes_of(args[1]).as_slice()),
        ),
        BytesNative::Find => {
            match bytes_of(args[0]).find(position(args[1]), bytes_of(args[2]).as_slice()) {
                Some(at) => some(s, Value::Nat(at as u64)),
                None => Value::Tag(s.none),
            }
        }
        BytesNative::DecEq => decision(s, bytes_of(args[0]) == bytes_of(args[1])),
        // `Text.utf8 text`: an ASCII buffer's bytes are its UTF-8 already.
        BytesNative::Utf8 => Value::bytes(Bytes::from(text_of(args[0]).to_str().as_bytes())),
        // `Bytes.toText bytes`: Rust's check is the strict one the
        // definition makes (RFC 3629: shortest forms only, no surrogates,
        // nothing above U+10FFFF).
        BytesNative::ToText => match std::str::from_utf8(bytes_of(args[0]).as_slice()) {
            Ok(text) => some(s, Value::text(Text::from(text))),
            Err(_) => Value::Tag(s.none),
        },
        // `Bytes.toTextLossy bytes`: one U+FFFD for each maximal ill-formed
        // part, the rule of the Unicode Standard (chapter 3, D93b). Rust
        // documents no more than that such a part is at most three bytes; that
        // the two agree on every input is checked, by `bytes/agree.sw` and in
        // docs/reviews/SW-7724-lossy.md.
        BytesNative::ToTextLossy => Value::text(Text::from(&*String::from_utf8_lossy(
            bytes_of(args[0]).as_slice(),
        ))),
        BytesNative::Sha256 => Value::bytes(Bytes::from(
            &crate::crypto::sha256(bytes_of(args[0]).as_slice())[..],
        )),
        BytesNative::HmacSha256 => Value::bytes(Bytes::from(
            &crate::crypto::hmac_sha256(bytes_of(args[0]).as_slice(), bytes_of(args[1]).as_slice())
                [..],
        )),
        BytesNative::Pbkdf2HmacSha256 => Value::bytes(Bytes::from(
            &crate::crypto::pbkdf2_hmac_sha256(
                bytes_of(args[0]).as_slice(),
                bytes_of(args[1]).as_slice(),
                crate::crypto::iterations(args[2]),
            )[..],
        )),
        BytesNative::Xor => Value::bytes(Bytes::whole(crate::crypto::xor(
            bytes_of(args[0]).as_slice(),
            bytes_of(args[1]).as_slice(),
        ))),
        BytesNative::SameBytes => boolean(
            s,
            crate::crypto::same_bytes(bytes_of(args[0]).as_slice(), bytes_of(args[1]).as_slice()),
        ),
    }
}

// ---------------------------------------------------------------- arrays

/// Copies made by a consuming array native whose array was shared. A copy is
/// always right, but it is O(n) where an unshared array's change is O(1), so
/// a run that makes many large ones says so at its end ([`array_copy_note`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ArrayCopies {
    pub count: u64,
    /// The elements all the copies copied.
    pub elements: u64,
    /// Copies of at least [`LARGE_COPY`] elements.
    pub large: u64,
    /// The most elements one copy copied.
    pub largest: u64,
}

/// A copy this long counts as large (`ArrayCopies::large`).
pub const LARGE_COPY: u64 = 1_000;

/// How many copies a run makes before its end says so (with
/// [`NOTED_ELEMENTS`]).
pub const NOTED_COPIES: u64 = 10;

/// How many elements all a run's copies copy before its end says so: ten
/// copies of [`LARGE_COPY`] elements, the least the note was once given
/// for. Many copies of a few elements cost less than this.
pub const NOTED_ELEMENTS: u64 = 10_000;

/// The site of a copy made where the caller doesn't know its code: native
/// code's frames aren't tracked.
pub const NO_SITE: u32 = u32::MAX;

/// What one site (the code of the definition whose `set`, `push` or `pop`
/// copied) or one native copied: how many copies, and how many elements.
pub type SiteCopies = (u64, u64);

thread_local! {
    static ARRAY_COPIES: std::cell::Cell<ArrayCopies> =
        const { std::cell::Cell::new(ArrayCopies { count: 0, elements: 0, large: 0, largest: 0 }) };
    /// Only written on a copy, so a run that copies nothing never touches it.
    static COPY_SITES: std::cell::RefCell<std::collections::BTreeMap<u32, SiteCopies>> =
        const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
    /// The same copies by the native that made them (`Array.set`, ...), also
    /// only written on a copy.
    static COPY_NATIVES: std::cell::RefCell<std::collections::BTreeMap<&'static str, SiteCopies>> =
        const { std::cell::RefCell::new(std::collections::BTreeMap::new()) };
}

/// The copies counted by native, the one that copied the most elements first.
pub fn array_copy_natives() -> Vec<(&'static str, SiteCopies)> {
    let mut natives: Vec<_> =
        COPY_NATIVES.with(|s| s.borrow().iter().map(|(k, v)| (*k, *v)).collect());
    natives.sort_by_key(|&(native, (_, elements))| (std::cmp::Reverse(elements), native));
    natives
}

/// The copies counted on this thread since [`reset_array_copies`].
pub fn array_copies() -> ArrayCopies {
    ARRAY_COPIES.with(std::cell::Cell::get)
}

/// The copies counted by site, the one that copied the most elements first.
pub fn array_copy_sites() -> Vec<(u32, SiteCopies)> {
    let mut sites: Vec<_> = COPY_SITES.with(|s| s.borrow().iter().map(|(k, v)| (*k, *v)).collect());
    sites.sort_by_key(|&(site, (_, elements))| (std::cmp::Reverse(elements), site));
    sites
}

/// `sites` ([`array_copy_sites`]) by what `name` calls each, the one that
/// copied the most elements first: an optimiser's copies of a function have
/// one name, and are one entry.
pub(crate) fn copies_by_name(
    sites: &[(u32, SiteCopies)],
    name: impl Fn(u32) -> Option<String>,
) -> Vec<(String, SiteCopies)> {
    let mut named: Vec<(String, SiteCopies)> = Vec::new();
    for &(site, (count, elements)) in sites {
        let who = name(site).unwrap_or_else(|| "somewhere that isn't tracked".to_string());
        match named.iter_mut().find(|(n, _)| *n == who) {
            Some((_, total)) => *total = (total.0 + count, total.1 + elements),
            None => named.push((who, (count, elements))),
        }
    }
    named.sort_by_key(|&(_, (_, elements))| std::cmp::Reverse(elements));
    named
}

/// Starts the count again, as a run (or a test) starts.
pub fn reset_array_copies() {
    ARRAY_COPIES.with(|c| c.set(ArrayCopies::default()));
    COPY_SITES.with(|s| s.borrow_mut().clear());
    COPY_NATIVES.with(|s| s.borrow_mut().clear());
}

/// What a run that copied this much should be told, if anything: enough
/// copies that they may well be most of its time. `sites` are the copying
/// definitions ([`array_copy_sites`]), `name` says what to call each, and
/// `natives` the natives that copied ([`array_copy_natives`]); the three of
/// each that copied the most are named.
pub fn array_copy_note(
    copies: ArrayCopies,
    sites: &[(u32, SiteCopies)],
    natives: &[(&'static str, SiteCopies)],
    name: impl Fn(u32) -> Option<String>,
) -> Option<String> {
    if copies.count < NOTED_COPIES || copies.elements < NOTED_ELEMENTS {
        return None;
    }
    let mut note = format!(
        "note: an array was copied {} times ({} elements in all, the largest {}) because \
         something else still held it",
        copies.count, copies.elements, copies.largest
    );
    let named: Vec<String> = copies_by_name(sites, name)
        .into_iter()
        .take(3)
        .map(|(who, (count, elements))| format!("{who} ({count} copies, {elements} elements)"))
        .collect();
    if !named.is_empty() {
        note.push_str("; copied in ");
        note.push_str(&named.join(", "));
    }
    if !natives.is_empty() {
        let named: Vec<String> = natives
            .iter()
            .take(3)
            .map(|&(native, (count, elements))| {
                format!("`{native}` ({count} copies, {elements} elements)")
            })
            .collect();
        note.push_str("; by native ");
        note.push_str(&named.join(", "));
    }
    note.push_str(
        ". `set`, `push` and `pop` change an array in place only when nothing else holds it, \
         so keep one version in use and pass it on (docs/proposals/arrays.md §6.1)",
    );
    Some(note)
}

fn array_of(op: PrimOp, v: &Value) -> &Rc<crate::value::ArrayItems> {
    match v {
        Value::Array(items) => items,
        other => bad(op, other),
    }
}

/// An index that fits a `usize`; a big number is past the end of any array.
fn index_of(op: PrimOp, v: &Value) -> Option<usize> {
    match v {
        Value::Nat(i) => usize::try_from(*i).ok(),
        Value::BigNat(_) => None,
        other => bad(op, other),
    }
}

/// The buffer to change: the array's own if this is its only reference,
/// otherwise a counted copy, charged to `site` and to the `native` asking.
fn unshared<'a>(
    items: &'a mut Rc<crate::value::ArrayItems>,
    site: u32,
    native: &'static str,
) -> &'a mut Vec<Value> {
    if Rc::get_mut(items).is_none() {
        let len = items.len() as u64;
        crate::value_census::array(items.len());
        // An empty array (`Array.empty`, a constant every use shares) costs
        // nothing to copy.
        if len != 0 {
            ARRAY_COPIES.with(|c| {
                let mut n = c.get();
                n.count += 1;
                n.elements += len;
                n.large += u64::from(len >= LARGE_COPY);
                n.largest = n.largest.max(len);
                c.set(n);
            });
            COPY_SITES.with(|s| {
                let mut sites = s.borrow_mut();
                let at = sites.entry(site).or_default();
                at.0 += 1;
                at.1 += len;
            });
            COPY_NATIVES.with(|s| {
                let mut natives = s.borrow_mut();
                let at = natives.entry(native).or_default();
                at.0 += 1;
                at.1 += len;
            });
        }
        *items = Rc::new((**items).clone());
    }
    Rc::get_mut(items).expect("a new buffer is unique")
}

/// Why a native can't build a text: it would be longer than a text can hold
/// ([`crate::text::MAX_LEN`]). Its characters, where they fit a `u64`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TextTooLong(pub Option<u64>);

impl From<TextTooLong> for ResourceError {
    fn from(TextTooLong(characters): TextTooLong) -> ResourceError {
        ResourceError::TextTooLong(characters)
    }
}

/// The steps `Text.repeat text count` is charged: a step per byte made (an
/// empty text, whose definition still counts to `count`, a step per copy,
/// and more than any limit for a count too big for a `u64`). An error for a
/// result longer than a text can hold ([`crate::text::MAX_LEN`]). Asked
/// before the text is built, so a huge result ends the run rather than
/// asking for the memory, and is never cut short.
pub fn text_repeat_cost(text: &Value, count: &Value) -> Result<u64, TextTooLong> {
    let text = text_of(text);
    let count = match count {
        Value::Nat(n) => Some(*n),
        _ => None,
    };
    if text.is_empty() {
        return Ok(count.unwrap_or(u64::MAX));
    }
    match count.and_then(|n| Some((n, n.checked_mul(text.len() as u64)?))) {
        Some((n, len)) => {
            text_length_cost(len, false)?;
            Ok(n.saturating_mul(text.utf8_len() as u64))
        }
        None => Err(TextTooLong(None)),
    }
}

/// The steps a text-building native ([`TextNative::joins`]: `++`,
/// `Text.join`, `Text.joinWith`, `Text.concat`) is charged beyond its own:
/// with `by_size` ([`crate::Limits::number_words`], on only in the
/// counterexample search) a step per eight characters of the result, as a
/// big number's words are (SW-1897: forty doublings of a text ask for a
/// terabyte, and a search that tries them mustn't). An error for a result
/// longer than a text can hold ([`crate::text::MAX_LEN`]). Asked before the
/// text is built, as [`text_repeat_cost`] is, so the run ends with a
/// resource error rather than a panic after the allocation.
pub fn text_build_cost(
    s: &Shapes,
    op: PrimOp,
    args: &[&Value],
    by_size: bool,
) -> Result<u64, TextTooLong> {
    let PrimOp::Text(t) = op else { return Ok(0) };
    let separator = match t {
        TextNative::TextAppend => {
            return append_cost(text_of(args[0]), text_of(args[1]), by_size);
        }
        TextNative::TextJoin => 1,
        TextNative::TextJoinWith => text_of(args[1]).len() as u64,
        TextNative::TextConcat => 0,
        _ => return Ok(0),
    };
    let lengths = items(s, args[0]).map(|part| text_of(part).len() as u64);
    joined_cost(lengths, separator, by_size)
}

/// [`text_build_cost`] for `a ++ b`.
fn append_cost(a: &Text, b: &Text, by_size: bool) -> Result<u64, TextTooLong> {
    text_length_cost(a.len() as u64 + b.len() as u64, by_size)
}

/// [`text_build_cost`] for texts of these lengths joined, with a separator
/// of `separator` characters between each two.
fn joined_cost(
    lengths: impl Iterator<Item = u64>,
    separator: u64,
    by_size: bool,
) -> Result<u64, TextTooLong> {
    let (mut count, mut total) = (0u64, 0u64);
    for len in lengths {
        count += 1;
        total = total.saturating_add(len);
    }
    let separators = count.saturating_sub(1).saturating_mul(separator);
    text_length_cost(total.saturating_add(separators), by_size)
}

/// An error for a text of `len` characters too long to hold; else with
/// `by_size` one step per eight characters, else none.
pub fn text_length_cost(len: u64, by_size: bool) -> Result<u64, TextTooLong> {
    if len > crate::text::MAX_LEN as u64 {
        // The largest `u64` is a sum or product that didn't fit one.
        Err(TextTooLong(Some(len).filter(|&len| len != u64::MAX)))
    } else if by_size {
        Ok(len.div_ceil(8))
    } else {
        Ok(0)
    }
}

/// The steps `Array.replicate count _` is charged: its definition's loop
/// takes one a element, and a count too big for a `u64` more than any limit.
pub fn replicate_cost(count: &Value) -> u64 {
    match count {
        Value::Nat(n) => *n,
        _ => u64::MAX,
    }
}

/// Why a run that may take `limit` steps in all is out of them at an
/// `Array.replicate` charged `cost` ([`replicate_cost`]): the array's length,
/// if its making alone takes more, whatever ran before.
pub fn replicate_refused(cost: u64, limit: u64) -> ResourceError {
    if cost > limit {
        ResourceError::ArrayTooLong(Some(cost).filter(|&elements| elements != u64::MAX))
    } else {
        ResourceError::Work
    }
}

/// The array operations that only read their array.
fn array(s: &Shapes, op: PrimOp, a: ArrayNative, args: &[&Value]) -> Value {
    match a {
        ArrayNative::FromList => Value::array(items(s, args[0]).cloned().collect()),
        ArrayNative::ToList => list(s, array_of(op, args[0]).0.clone()),
        ArrayNative::Size => Value::Nat(array_of(op, args[0]).len() as u64),
        ArrayNative::Get => {
            match index_of(op, args[1]).and_then(|i| array_of(op, args[0]).get(i)) {
                Some(x) => some(s, x.clone()),
                None => Value::Tag(s.none),
            }
        }
        ArrayNative::GetOr => {
            match index_of(op, args[1]).and_then(|i| array_of(op, args[0]).get(i)) {
                Some(x) => x.clone(),
                None => args[2].clone(),
            }
        }
        // The erased proof says the index is in range.
        ArrayNative::GetLt => {
            match index_of(op, args[1]).and_then(|i| array_of(op, args[0]).get(i)) {
                Some(x) => x.clone(),
                None => panic!("internal error: `Array.getLt` out of range, against its proof"),
            }
        }
        ArrayNative::Replicate => {
            let Some(count) = index_of(op, args[0]) else {
                panic!("internal error: `Array.replicate` of more elements than memory holds")
            };
            Value::array(args[1].repeated(count))
        }
        ArrayNative::Inside => {
            let inside = index_of(op, args[1]).is_some_and(|i| i < array_of(op, args[0]).len());
            boolean(s, inside)
        }
        ArrayNative::Copy => Value::array(array_of(op, args[0]).0.clone()),
        ArrayNative::Set | ArrayNative::Push | ArrayNative::Pop => {
            unreachable!("a consuming array native is run by `eval_owned`")
        }
    }
}

/// A native operation given its arguments by value: an array native that
/// [consumes](ArrayNative::consumes) its array changes it in place when it
/// was the array's last reference. Every other operation is [`eval`]'s.
pub fn eval_owned(
    s: &Shapes,
    op: PrimOp,
    args: impl IntoIterator<Item = Value>,
    site: u32,
) -> Value {
    let mut args = args.into_iter();
    let PrimOp::Array(a) = op else {
        let args: smallvec::SmallVec<[Value; 4]> = args.collect();
        let refs: smallvec::SmallVec<[&Value; 4]> = args.iter().collect();
        return eval(s, op, &refs);
    };
    if !a.consumes() {
        let args: smallvec::SmallVec<[Value; 4]> = args.collect();
        let refs: smallvec::SmallVec<[&Value; 4]> = args.iter().collect();
        return array(s, op, a, &refs);
    }
    let mut items = match args.next() {
        Some(Value::Array(items)) => items,
        Some(other) => bad(op, &other),
        None => panic!("internal error: %{} given no array", op.name()),
    };
    let mut arg = || args.next().expect("the operation's arguments");
    match a {
        ArrayNative::Set => {
            let index = arg();
            let value = arg();
            // Past the end the array is unchanged, so it isn't copied.
            if let Some(i) = index_of(op, &index).filter(|i| *i < items.len()) {
                unshared(&mut items, site, "Array.set")[i] = value;
            }
            Value::Array(items)
        }
        ArrayNative::Push => {
            let value = arg();
            unshared(&mut items, site, "Array.push").push(value);
            crate::value_census::array_push();
            Value::Array(items)
        }
        ArrayNative::Pop => {
            if items.is_empty() {
                return Value::Tag(s.none);
            }
            let last = unshared(&mut items, site, "Array.pop")
                .pop()
                .expect("not empty");
            some(s, cells::pair(s, Value::Array(items), last))
        }
        _ => unreachable!("only the consuming natives get here"),
    }
}

/// A `Nat` against a number switch's small and big arms: the target.
pub fn num_switch(table: &crate::shared::NumTable, v: &Value) -> u32 {
    match v {
        Value::Nat(n) => table
            .small
            .iter()
            .find(|(k, _)| k == n)
            .map_or(table.default, |(_, t)| *t),
        Value::BigNat(n) => table
            .big
            .iter()
            .find(|(k, _)| k == &**n)
            .map_or(table.default, |(_, t)| *t),
        other => panic!("internal error: a number switch on {other:?}"),
    }
}

/// The operations on the cells of a loop that builds its result a cell at
/// a time ([`crate::trmc`]).
fn hole(op: HoleOp, args: &[&Value]) -> Value {
    match op {
        HoleOp::New => Value::data(0, [Value::Erased]),
        HoleOp::Take => match args[0] {
            Value::Data(_, fields) => fields[0].clone(),
            other => bad(PrimOp::Hole(op), other),
        },
        HoleOp::Fill => {
            fill_hole(args[0], args[1], args[2].clone());
            Value::Erased
        }
    }
}

/// `HoleFill cell index value`: puts `value` in the field of `cell` that a
/// loop made a hole (`Value::Erased`).
#[inline]
pub(crate) fn fill_hole(cell: &Value, index: &Value, value: Value) {
    let (Value::Data(_, fields), Value::Nat(i)) = (cell, index) else {
        bad(PrimOp::Hole(HoleOp::Fill), cell)
    };
    fill(fields, *i as usize, value);
}

#[allow(unsafe_code)]
#[inline]
fn fill(fields: &Fields, i: usize, value: Value) {
    assert!(i < fields.len(), "a hole outside its cell");
    let hole = Rc::as_ptr(&fields.0)
        .cast::<Value>()
        .cast_mut()
        .wrapping_add(i);
    // SAFETY: this is the rule of `Rc::get_mut_unchecked`: other `Rc`s to the
    // allocation may exist, but none may be dereferenced or have an active
    // borrow for the duration of the write. Here the cell is reachable only
    // from the loop that made it (its previous cell, the loop's registers
    // and the registers of the call it is passed to), and that loop is the
    // only code running, so no reference into the field is live during the
    // write. The pointer comes from `Rc::as_ptr`, which is derived from the
    // allocation's raw pointer without going through `Deref`, so it keeps
    // write provenance. The hole holds `Erased`, which owns nothing, so
    // overwriting it without dropping it leaks nothing. Miri accepts this
    // under Stacked and Tree Borrows (`hole_tests`).
    unsafe {
        assert!(matches!(*hole, Value::Erased));
        std::ptr::write(hole, value);
    }
}

#[cfg(test)]
mod hole_tests {
    use super::*;

    /// The loop's pattern: a cell linked into its predecessor is then filled
    /// through the loop's own handle, while the list's head is borrowed.
    /// Small enough for Miri (`cargo miri test -p stitchwort-rt --lib
    /// hole_tests`, also with `MIRIFLAGS=-Zmiri-tree-borrows`).
    #[test]
    fn a_cell_filled_after_it_is_linked_is_an_ordinary_list() {
        let first = Value::data(1, [Value::Nat(1), Value::Erased]);
        let mut last = first.clone();
        for n in 2..5 {
            let cell = Value::data(1, [Value::Nat(n), Value::Erased]);
            fill_hole(&last, &Value::Nat(1), cell.clone());
            let _view: &Value = &first;
            last = cell;
        }
        fill_hole(&last, &Value::Nat(1), Value::Tag(0));
        let mut seen = vec![];
        let mut at = &first;
        while let Value::Data(_, fields) = at {
            let Value::Nat(n) = fields[0] else { panic!() };
            seen.push(n);
            at = &fields[1];
        }
        assert_eq!(seen, [1, 2, 3, 4]);
    }
}

#[cfg(test)]
mod division_tests {
    use super::*;

    /// xorshift64*: a fixed seed keeps failures reproducible.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        }

        /// A number of exactly `bits` bits (none for 0), random below the top bit.
        fn bits(&mut self, bits: u64) -> BigUint {
            if bits == 0 {
                return BigUint::ZERO;
            }
            let words = bits.div_ceil(64);
            let mut n = BigUint::ZERO;
            for _ in 0..words {
                n = (n << 64u32) | BigUint::from(self.next());
            }
            let extra = words * 64 - bits;
            (n >> extra) | (BigUint::from(1u8) << (bits - 1))
        }

        fn signed(&mut self, magnitude: BigUint) -> BigInt {
            let sign = if self.next() & 1 == 0 {
                Sign::Plus
            } else {
                Sign::Minus
            };
            BigInt::from_biguint(sign, magnitude)
        }
    }

    /// All three divisions of `a` by `d` against `num-bigint`'s own operators
    /// and floor division.
    fn check(a: &BigInt, d: &BigInt) {
        let want_trunc = (a / d, a % d);
        assert_eq!(trunc(a, d), want_trunc, "trunc {a} / {d}");
        let (fq, fr) = a.div_mod_floor(d);
        assert_eq!(floor(a, d), (fq, fr), "floor {a} / {d}");
        let (q, r) = euclid(a, d);
        assert_eq!(&q * d + &r, *a, "euclid {a} / {d}");
        assert!(
            r.sign() != Sign::Minus && r.magnitude() < d.magnitude(),
            "euclid {a} / {d}"
        );
    }

    #[test]
    fn division_by_zero_is_total() {
        let a = BigInt::from(-7);
        assert_eq!(trunc(&a, &BigInt::ZERO), (BigInt::ZERO, a.clone()));
        assert_eq!(euclid(&a, &BigInt::ZERO), (BigInt::ZERO, a.clone()));
        assert_eq!(floor(&a, &BigInt::ZERO), (BigInt::ZERO, a));
    }

    #[test]
    fn random_operands_of_every_size_divide_like_num_bigint() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let sizes = [
            1, 2, 31, 63, 64, 65, 100, 127, 128, 129, 200, 500, 1_000, 3_000, 10_000,
        ];
        for &da in &sizes {
            for &dd in &sizes {
                for _ in 0..6 {
                    let a = rng.bits(da);
                    let d = rng.bits(dd);
                    let (a, d) = (rng.signed(a), rng.signed(d));
                    check(&a, &d);
                }
            }
        }
    }

    #[test]
    fn small_quotients_near_the_fast_path_limit_are_right() {
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        for ld in [64, 65, 127, 128, 129, 1_000, 10_000] {
            // Quotients of 0, 1, 2, and around 2^61 and 2^62, 2^63.
            for gap in [0, 1, 2, 3, 30, 58, 59, 60, 61, 62, 63, 64] {
                for _ in 0..8 {
                    let d = rng.bits(ld);
                    let a = rng.bits(ld + gap);
                    let (a, d) = (rng.signed(a), rng.signed(d));
                    check(&a, &d);
                }
            }
        }
    }

    #[test]
    fn exact_multiples_and_their_neighbours_divide_exactly() {
        let mut rng = Rng(0xA076_1D64_78BD_642F);
        let words = [
            0u64,
            1,
            2,
            u64::MAX,
            u64::MAX - 1,
            1 << 62,
            (1 << 62) - 1,
            1 << 63,
            (1 << 63) - 1,
            (1 << 63) + 1,
        ];
        for ld in [64u64, 100, 192, 5_000] {
            // `d` with a top word of exactly 2^63 (top bit only) or all ones.
            let top_only = BigUint::from(1u8) << (ld - 1);
            let all_ones = (BigUint::from(1u8) << ld) - 1u8;
            for d in [
                top_only.clone(),
                top_only + 1u8,
                all_ones.clone(),
                rng.bits(ld),
                all_ones,
            ] {
                for &q in &words {
                    let multiple = &d * q;
                    for a in [
                        multiple.clone(),
                        &multiple + 1u8,
                        &multiple + &d - 1u8,
                        &multiple + &d,
                    ] {
                        for (sa, sd) in [(1, 1), (1, -1), (-1, 1), (-1, -1)] {
                            let a = BigInt::from(a.clone()) * sa;
                            let d = BigInt::from(d.clone()) * sd;
                            check(&a, &d);
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod borrowed_operand_tests {
    use super::*;

    fn big(n: &BigInt) -> Value {
        Value::BigInt(Rc::new(n.clone()))
    }

    /// Big and negative operands, the same value as both operands, and zero
    /// and small divisors agree with `BigInt`'s own arithmetic, and the
    /// operands are left as they were.
    #[test]
    fn int_operations_on_shared_big_operands() {
        let huge = BigInt::from(1u8) << 300u32;
        let values = [
            &huge + 7,
            -(&huge) - 3,
            BigInt::from(1u8) << 130u32,
            BigInt::from(-5),
            BigInt::ZERO,
        ];
        for a in &values {
            for b in &values {
                let (va, vb) = (big(a), big(b));
                let held = (va.clone(), vb.clone());
                let add = int2(&va, &vb, i64::checked_add, |x, y| x + y);
                assert_eq!(*add.as_bigint(), a + b);
                let mul = int2(&va, &vb, i64::checked_mul, |x, y| x * y);
                assert_eq!(*mul.as_bigint(), a * b);
                let md = int2(&va, &vb, i64::checked_rem_euclid, |x, y| euclid(x, y).1);
                let want = if b.sign() == Sign::NoSign {
                    a.clone()
                } else {
                    a.mod_floor(&b.magnitude().clone().into())
                };
                assert_eq!(*md.as_bigint(), want);
                assert_eq!(int_cmp(&va, &vb), a.cmp(b));
                assert_eq!(*held.0.as_bigint(), *a);
                assert_eq!(*held.1.as_bigint(), *b);
                if b.sign() != Sign::Minus {
                    let n = Value::nat(b.to_biguint().unwrap());
                    let want = if b.sign() == Sign::NoSign {
                        a.to_biguint().unwrap_or_default()
                    } else {
                        a.mod_floor(b).to_biguint().unwrap()
                    };
                    assert_eq!(*int_mod_nat(&va, &n).as_biguint(), want);
                }
            }
        }
    }

    #[test]
    fn nat_operations_on_shared_big_operands() {
        let a = Value::nat(BigUint::from(1u8) << 200u32);
        let b = Value::nat((BigUint::from(1u8) << 100u32) + 1u8);
        let sum = nat_add(&a, &a);
        assert_eq!(*sum.as_biguint(), BigUint::from(1u8) << 201u32);
        assert_eq!(*nat_sub(&b, &a).as_biguint(), BigUint::ZERO);
        assert_eq!(
            *nat_sub(&a, &b).as_biguint(),
            (BigUint::from(1u8) << 200u32) - (BigUint::from(1u8) << 100u32) - 1u8
        );
        let q = div_fuel(&Value::Nat(9), &a, &b);
        assert_eq!(*q.as_biguint(), BigUint::from(9u8));
        let q = div_fuel(&a, &a, &Value::Nat(0));
        assert_eq!(*q.as_biguint(), BigUint::ZERO);
        assert_eq!(nat_cmp(&a, &b), Ordering::Greater);
        assert_eq!(*a.as_biguint(), BigUint::from(1u8) << 200u32);
    }
}

#[cfg(test)]
mod text_chars_tests {
    use super::*;

    fn shapes() -> Shapes {
        Shapes {
            false_: 0,
            true_: 0,
            none: 0,
            some: 0,
            nil: 3,
            cons: 4,
            pair: 5,
            char_: 6,
            unit: 0,
            done: 0,
            call: 0,
            bind_node: 0,
            row_empty: 0,
            left: 0,
            right: 0,
            recur: 0,
            sig_map: 0,
            print: 0,
            read_line: 0,
            read_all: 0,
            console: 0,
            keys_mode: 0,
            read_bytes: 0,
            write: 0,
            random_seed: 0,
            args: 0,
            print_error: 0,
            host: 0,
            wire_absent: 0,
            wire_number: 0,
            wire_words: 0,
            wire_items: 0,
            wire_bytes: 0,
            bytes_buffered: 0,
            console_record: 0,
            stop: 0,
        }
    }

    #[test]
    fn empty_text_converts_to_the_empty_list() {
        let s = shapes();
        assert!(matches!(chars(&s, &Text::empty()), Value::Tag(t) if t == s.nil));
        assert!(matches!(str_chars(&s, ""), Value::Tag(t) if t == s.nil));
    }
}

#[cfg(test)]
mod text_length_tests {
    use super::*;

    fn too_long(characters: u64) -> Result<u64, TextTooLong> {
        Err(TextTooLong(Some(characters)))
    }

    #[test]
    fn text_length_cost_refuses_one_past_the_most_a_text_holds() {
        assert_eq!(text_length_cost(u64::from(u32::MAX), false), Ok(0));
        assert_eq!(text_length_cost(1 << 32, false), too_long(1 << 32));
    }

    #[test]
    fn text_repeat_cost_says_how_long_the_text_would_be() {
        let cost = |text: &str, count| text_repeat_cost(&Value::Text(text.into()), &count);
        assert_eq!(cost("\u{e9}b", Value::Nat(5)), Ok(15));
        assert_eq!(
            cost("ab", Value::Nat(3_000_000_000)),
            too_long(6_000_000_000)
        );
        // A length past a `u64` is left out.
        let unknown = Err(TextTooLong(None));
        assert_eq!(cost("ab", Value::Nat(u64::MAX)), unknown);
        let big = || Value::nat(num_bigint::BigUint::from(u64::MAX) + 1u32);
        assert_eq!(cost("ab", big()), unknown);
        // An empty text stays empty, a step a copy.
        assert_eq!(cost("", Value::Nat(7)), Ok(7));
        assert_eq!(cost("", big()), Ok(u64::MAX));
    }

    #[test]
    fn append_cost_refuses_a_result_over_the_limit() {
        let half = Text::claiming_len(1 << 31);
        let under = Text::claiming_len((1 << 31) - 1);
        assert_eq!(append_cost(&half, &under, false), Ok(0));
        assert_eq!(append_cost(&half, &half, false), too_long(1 << 32));
    }

    #[test]
    fn joined_cost_counts_separators() {
        let lens = || [1u64 << 31, (1 << 31) - 2].into_iter();
        assert_eq!(joined_cost(lens(), 0, false), Ok(0));
        // One separator reaches the limit exactly, two pass it.
        assert_eq!(joined_cost(lens(), 1, false), Ok(0));
        assert_eq!(joined_cost(lens(), 2, false), too_long(1 << 32));
        assert_eq!(
            joined_cost([1u64 << 31, (1 << 31) - 1].into_iter(), 1, false),
            too_long(1 << 32)
        );
        assert_eq!(
            joined_cost([u64::MAX, u64::MAX].into_iter(), 0, false),
            Err(TextTooLong(None))
        );
        // The separators alone: too many characters for a `u64`, and none
        // for one text or no text.
        let empties = |count| std::iter::repeat_n(0u64, count);
        assert_eq!(
            joined_cost(empties(3), u64::MAX / 2 + 1, false),
            Err(TextTooLong(None))
        );
        assert_eq!(joined_cost(empties(1), u64::MAX, false), Ok(0));
        assert_eq!(joined_cost(empties(0), u64::MAX, false), Ok(0));
        assert_eq!(joined_cost(empties(3), 5, true), Ok(2));
    }

    #[test]
    fn text_building_is_charged_by_size_when_asked() {
        let a = Text::claiming_len(1 << 20);
        assert_eq!(append_cost(&a, &a, false), Ok(0));
        assert_eq!(append_cost(&a, &a, true), Ok(1 << 18));
        let half = Text::claiming_len(1 << 31);
        assert_eq!(append_cost(&half, &half, true), too_long(1 << 32));
        assert_eq!(joined_cost([9u64].into_iter(), 0, true), Ok(2));
    }
}
