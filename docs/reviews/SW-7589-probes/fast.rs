use crate::ntt::{Op, cyc};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{One, Zero};
pub static mut MULT: usize = 1000;
pub static mut DIVT: usize = 1200; // limbs
fn limbs(a: &BigUint) -> usize {
    a.bits().div_ceil(64) as usize
}
fn from(v: &[u64]) -> BigUint {
    let b = unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u32, v.len() * 2) };
    BigUint::from_slice(b)
}
pub fn mul(a: &BigUint, b: &BigUint) -> BigUint {
    let (a, b) = if a.bits() <= b.bits() { (a, b) } else { (b, a) };
    let (la, lb) = (limbs(a), limbs(b));
    if la < unsafe { MULT } {
        return a * b;
    }
    let x: Vec<u64> = a.iter_u64_digits().collect();
    if std::ptr::eq(a, b) {
        return from(&crate::ntt::mul(&x, &x));
    }
    let y: Vec<u64> = b.iter_u64_digits().collect();
    if lb > 3 * la {
        let mut r = BigUint::zero();
        for (i, c) in y.chunks(2 * la).enumerate().rev() {
            let c = from(c);
            let _ = i;
            r = (r << (128 * la)) + mul(a, &c)
        }
        return r;
    }
    from(&crate::ntt::mul(&x, &y))
}
fn vec(a: &BigUint) -> Vec<u64> {
    a.iter_u64_digits().collect()
}
/// x*y by the transform, or num-bigint's when small.
fn mulop(x: &BigUint, y: &mut Op, yv: &BigUint) -> BigUint {
    if limbs(x).min(y.v.len()) < unsafe { MULT } / 2 {
        return mul(x, yv);
    }
    let l = limbs(x) + y.v.len();
    from(&cyc(&vec(x), Some(y), l).0)
}
/// a - x*y, known to be below 2^bits in size: (negative, size).
fn submul(a: &BigUint, x: &BigUint, y: &mut Op, yv: &BigUint, bits: u64) -> (bool, BigUint) {
    let need = (bits / 64 + 2) as usize;
    let need = need.max(y.v.len()).max(limbs(x));
    if limbs(x) < unsafe { MULT } / 2 || need >= limbs(x) + y.v.len() {
        let p = mulop(x, y, yv);
        return if &p <= a {
            (false, a - p)
        } else {
            (true, p - a)
        };
    }
    let (p, n) = cyc(&vec(x), Some(y), need);
    let p = from(&p);
    let m = (BigUint::one() << (64 * n)) - 1u32;
    let mut f = BigUint::zero();
    let av = vec(a);
    for c in av.chunks(n) {
        f += from(c)
    } // a mod m, up to a multiple
    let mut r = f + &m - p;
    while r >= m {
        r -= &m
    }
    if r.bits() > bits + 1 {
        (true, m - r)
    } else {
        (false, r)
    }
}
/// 2^(2n)/d, to within a few units, for d of exactly n bits.
fn recip(d: &BigUint, n: u64) -> BigUint {
    if n <= 64 * unsafe { DIVT } as u64 {
        return (BigUint::one() << (2 * n)) / d;
    }
    let h = n / 2 + 32;
    let i = recip(&(d >> (n - h)), h);
    let mut io = Op::new(vec(&i));
    let (neg, e) = submul(&(BigUint::one() << (n + h)), d, &mut io, &i, n + 8);
    let c = mulop(&(e >> (n - h)), &mut io, &i) >> (3 * h - n);
    let x = &i << (n - h);
    if neg { x - c } else { x + c }
}
pub fn div_rem(u: &BigUint, d: &BigUint) -> (BigUint, BigUint) {
    let (lu, ld) = (u.bits(), d.bits());
    if lu < ld {
        return (BigUint::zero(), u.clone());
    }
    let t = 64 * unsafe { DIVT } as u64;
    let qb = lu - ld + 1;
    if ld < t || qb < t {
        return u.div_rem(d);
    }
    let parts = if qb >= ld {
        2 * qb.div_ceil(ld)
    } else if qb * 2 > ld {
        2
    } else {
        1
    };
    let k = qb.div_ceil(parts);
    let g = (k + 64).min(ld);
    let i = recip(&(d >> (ld - g)), g);
    let (mut io, mut dop) = (Op::new(vec(&i)), Op::new(vec(d)));
    let mut q = BigUint::zero();
    let mut r = u >> (k * parts);
    let mask = (BigUint::one() << k) - 1u32;
    for j in (0..parts).rev() {
        r = (r << k) + ((u >> (j * k)) & &mask); // below d*2^k
        let mut c = mulop(&(&r >> (ld - 1)), &mut io, &i) >> (g + 1);
        let (neg, p) = submul(&r, &c, &mut dop, d, ld + 8);
        if neg {
            let mut o = p;
            c -= 1u32;
            while &o > d {
                o -= d;
                c -= 1u32
            }
            r = d - o
        } else {
            r = p
        }
        while &r >= d {
            r -= d;
            c += 1u32
        }
        q = (q << k) + c
    }
    (q, r)
}
/// Recursive division (Burnikel-Ziegler) with this file's multiplication: u < d*2^m.
pub fn bz(u: &BigUint, d: &BigUint) -> (BigUint, BigUint) {
    let (lu, ld) = (u.bits(), d.bits());
    if u < d {
        return (BigUint::zero(), u.clone());
    }
    let qb = lu - ld + 1;
    let t = 64 * unsafe { DIVT } as u64;
    if qb < t || ld < t {
        return u.div_rem(d);
    }
    if qb > ld {
        let k = qb / 2;
        let (q1, r1) = bz(&(u >> k), d);
        let (q0, r) = bz(&((r1 << k) + (u % (BigUint::one() << k))), d);
        return ((q1 << k) + q0, r);
    }
    if ld > qb + 64 && ld - qb > 64 {
        // drop low divisor bits not needed: q of top parts, then correct
        let s = ld - qb;
        let dh = d >> s;
        let (mut q, rh) = bz(&(u >> s), &dh);
        let dl = d % (BigUint::one() << s);
        let mut r = (rh << s) + (u % (BigUint::one() << s));
        let p = mul(&q, &dl);
        while r < p {
            r += d;
            q -= 1u32
        }
        return (q, r - p);
    }
    let k = qb / 2;
    let (q1, r1) = bz(&(u >> k), d);
    let (q0, r) = bz(&((r1 << k) + (u % (BigUint::one() << k))), d);
    ((q1 << k) + q0, r)
}
