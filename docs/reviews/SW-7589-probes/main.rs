mod fast;
mod ntt;
use dashu_int::UBig;
use malachite_nz::natural::Natural;
use num_bigint::BigUint;
use num_integer::Integer;
use std::ffi::{c_char, c_int, c_long, c_void};
use std::hint::black_box as bb;
#[repr(C)]
pub struct Mpz {
    a: c_int,
    s: c_int,
    d: *mut u64,
}
#[link(name = "gmp")]
extern "C" {
    fn __gmpz_init(z: *mut Mpz);
    fn __gmpz_clear(z: *mut Mpz);
    fn __gmpz_import(
        z: *mut Mpz,
        n: usize,
        o: c_int,
        s: usize,
        e: c_int,
        nails: usize,
        p: *const c_void,
    );
    fn __gmpz_mul(r: *mut Mpz, a: *const Mpz, b: *const Mpz);
    fn __gmpz_tdiv_qr(q: *mut Mpz, r: *mut Mpz, a: *const Mpz, b: *const Mpz);
    fn __gmpz_get_str(b: *mut c_char, base: c_int, z: *const Mpz) -> *mut c_char;
    fn __gmpz_set_str(z: *mut Mpz, s: *const c_char, base: c_int) -> c_int;
}
extern "C" {
    fn proc_pid_rusage(pid: c_int, f: c_int, b: *mut u64) -> c_int;
    fn getpid() -> c_int;
}
fn count() -> (u64, u64) {
    let mut b = [0u64; 64];
    unsafe {
        proc_pid_rusage(getpid(), 4, b.as_mut_ptr());
    }
    (b[2 + 29], b[2 + 30])
} // V4: after 16-byte uuid
fn g(v: &[u64]) -> Mpz {
    let mut z = Mpz {
        a: 0,
        s: 0,
        d: std::ptr::null_mut(),
    };
    unsafe {
        __gmpz_init(&mut z);
        __gmpz_import(&mut z, v.len(), -1, 8, 0, 0, v.as_ptr() as _);
    }
    z
}
fn b(v: &[u64]) -> BigUint {
    BigUint::from_slice(unsafe {
        std::slice::from_raw_parts(v.as_ptr() as *const u32, v.len() * 2)
    })
}
trait N: Clone + std::fmt::Display {
    fn of(n: u64) -> Self;
    fn m(&self, o: &Self) -> Self;
    fn dr(&self, o: &Self) -> (Self, Self);
    fn sb(&self, o: &Self) -> Self;
    fn lt(&self, o: &Self) -> bool;
}
#[derive(Clone)]
struct Nu(BigUint);
#[derive(Clone)]
struct Fm(BigUint);
#[derive(Clone)]
struct Fa(BigUint);
#[derive(Clone)]
struct Da(UBig);
#[derive(Clone)]
struct Ma(Natural);
macro_rules! im {
    ($t:ident,$of:expr,$m:expr,$d:expr) => {
        impl std::fmt::Display for $t {
            fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                self.0.fmt(f)
            }
        }
        impl N for $t {
            fn of(n: u64) -> Self {
                $t($of(n))
            }
            fn m(&self, o: &Self) -> Self {
                $t($m(&self.0, &o.0))
            }
            fn dr(&self, o: &Self) -> (Self, Self) {
                let (q, r) = $d(&self.0, &o.0);
                ($t(q), $t(r))
            }
            fn sb(&self, o: &Self) -> Self {
                $t(&self.0 - &o.0)
            }
            fn lt(&self, o: &Self) -> bool {
                self.0 < o.0
            }
        }
    };
}
im!(
    Nu,
    BigUint::from,
    |a: &BigUint, b: &BigUint| a * b,
    |a: &BigUint, b: &BigUint| a.div_rem(b)
);
im!(Fm, BigUint::from, fast::mul, |a: &BigUint, b: &BigUint| a
    .div_rem(b));
im!(Fa, BigUint::from, fast::mul, fast::div_rem);
im!(
    Da,
    UBig::from,
    |a: &UBig, b: &UBig| a * b,
    |a: &UBig, b: &UBig| {
        use dashu_int::ops::DivRem;
        a.div_rem(b)
    }
);
im!(
    Ma,
    Natural::from,
    |a: &Natural, b: &Natural| a * b,
    |a: &Natural, b: &Natural| {
        use malachite_base::num::arithmetic::traits::DivMod;
        a.div_mod(b)
    }
);
fn prod<T: N>(lo: u64, c: u64) -> T {
    if c == 0 {
        T::of(1)
    } else if c == 1 {
        T::of(lo)
    } else {
        let h = c / 2;
        prod::<T>(lo, h).m(&prod(lo + h, c - h))
    }
}
fn dsum<T: N>(pl: &[T], n: &T, share: bool) -> u64 {
    match pl.split_last() {
        None => n.to_string().bytes().map(|b| (b - 48) as u64).sum(),
        Some((p, s)) => {
            let (q, r) = if share {
                n.dr(p)
            } else {
                let q = n.dr(p).0;
                let q2 = n.dr(p).0;
                (q, n.sb(&q2.m(p)))
            };
            dsum(s, &q, share) + dsum(s, &r, share)
        }
    }
}
fn fact<T: N>(name: &str, n: u64) {
    let c0 = count();
    let f: T = prod(1, n);
    let c1 = count();
    let mut pl: Vec<T> = vec![];
    let mut p = T::of(1000000000000000000);
    while !f.lt(&p) {
        let q = p.m(&p);
        pl.push(p);
        p = q
    }
    let c2 = count();
    let a = dsum(&pl, &f, false);
    let c3 = count();
    let b = dsum(&pl, &f, true);
    let c4 = count();
    assert!(a == b);
    println!(
        "{name:10} {a} Minstr/Mcycles product {}/{} squares {}/{} digits {}/{} digits-shared {}/{}",
        (c1.0 - c0.0) / 1000000,
        (c1.1 - c0.1) / 1000000,
        (c2.0 - c1.0) / 1000000,
        (c2.1 - c1.1) / 1000000,
        (c3.0 - c2.0) / 1000000,
        (c3.1 - c2.1) / 1000000,
        (c4.0 - c3.0) / 1000000,
        (c4.1 - c3.1) / 1000000
    )
}
fn levels<T: N>(name: &str, n: u64) {
    let mut v: Vec<T> = (1..=n).map(T::of).collect();
    print!("{name} product, Minstr by level, smallest first:");
    while v.len() > 1 {
        let c = count();
        v = v
            .chunks(2)
            .map(|c| {
                if c.len() == 2 {
                    c[0].m(&c[1])
                } else {
                    c[0].clone()
                }
            })
            .collect();
        print!(" {}", (count().0 - c.0) / 1000000)
    }
    println!();
    let f = v.pop().unwrap();
    let mut pl: Vec<T> = vec![];
    let mut p = T::of(1000000000000000000);
    while !f.lt(&p) {
        let q = p.m(&p);
        pl.push(p);
        p = q
    }
    let mut v = vec![f];
    println!("{name} digits, by level: divisor digits, Minstr for / and % separately");
    while let Some(p) = pl.pop() {
        let c = count();
        let q: Vec<T> = v.iter().map(|x| x.dr(&p).0).collect();
        let d = count();
        let r: Vec<T> = v.iter().map(|x| x.sb(&x.dr(&p).0.m(&p))).collect();
        let e = count();
        print!(
            " {}:{}+{}",
            18usize << pl.len(),
            (d.0 - c.0) / 1000000,
            (e.0 - d.0) / 1000000
        );
        v = q.into_iter().zip(r).flat_map(|(a, b)| [a, b]).collect()
    }
    println!()
}
struct Rng(u64);
impl Rng {
    fn n(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn v(&mut self, n: usize) -> Vec<u64> {
        let mut v: Vec<u64> = (0..n).map(|_| self.n()).collect();
        v[n - 1] |= 1 << 60;
        v[n - 1] &= !(1 << 63);
        v
    }
}
fn time(name: &str, mut f: impl FnMut()) {
    // repeats to at least 20M instructions
    f();
    let mut reps = 1u64;
    loop {
        let s = count();
        for _ in 0..reps {
            f()
        }
        let e = count();
        let (i, c) = (e.0 - s.0, e.1 - s.1);
        if i > 30_000_000 {
            println!("{name:34} {:>14} instr {:>13} cycles", i / reps, c / reps);
            return;
        }
        reps = reps * (40_000_000 / (i + 1) + 1).max(2)
    }
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let mut r = Rng(7589);
    unsafe {
        if let Ok(v) = std::env::var("MULT") {
            fast::MULT = v.parse().unwrap()
        }
        if let Ok(v) = std::env::var("DIVT") {
            fast::DIVT = v.parse().unwrap()
        }
    }
    match a[1].as_str() {
        "levels" => {
            let n = a[2].parse().unwrap();
            levels::<Nu>("num", n);
            levels::<Fa>("ntt+newton", n);
            levels::<Ma>("malachite", n)
        }
        "fact" => {
            let n = a[2].parse().unwrap();
            fact::<Nu>("num", n);
            fact::<Fm>("ntt-mul", n);
            fact::<Fa>("ntt+newton", n);
            fact::<Da>("dashu", n);
            fact::<Ma>("malachite", n);
        }
        "test" => {
            let max: usize = a[2].parse().unwrap();
            unsafe {
                fast::MULT = 20;
                fast::DIVT = 20
            }
            for i in 0..a[3].parse().unwrap() {
                let (n, m) = (1 + (r.n() as usize % max), 1 + (r.n() as usize % max));
                let (mut x, mut y) = (r.v(n), r.v(m));
                if i % 5 == 0 {
                    for w in &mut x {
                        if r.n() % 3 > 0 {
                            *w = if r.n() % 2 == 0 { 0 } else { !0 }
                        }
                    }
                    for w in &mut y {
                        if r.n() % 3 > 0 {
                            *w = !0
                        }
                    }
                }
                let (x, y) = (b(&x), b(&y) + 1u32);
                let p = &x * &y;
                assert!(fast::mul(&x, &y) == p, "mul {n} {m}");
                assert!(fast::mul(&x, &x) == &x * &x);
                let u = &p + &x % &y;
                let e = u.div_rem(&y);
                assert!(fast::div_rem(&u, &y) == e, "div {n} {m}");
                assert!(fast::bz(&u, &y) == e, "bz");
                let e = x.div_rem(&y);
                assert!(fast::div_rem(&x, &y) == e);
                assert!(fast::bz(&x, &y) == e);
                let u = &p - 1u32;
                let e = u.div_rem(&y);
                assert!(fast::div_rem(&u, &y) == e);
                assert!(fast::bz(&u, &y) == e);
            }
            println!("ok")
        }
        "bench" => {
            for bits in a[2].split(',') {
                let n = bits.parse::<usize>().unwrap() / 64;
                let (x, y, u) = (r.v(n), r.v(n), r.v(2 * n));
                println!("-- {n} limbs");
                let (nx, ny, nu) = (b(&x), b(&y), b(&u));
                let (gx, gy, gu) = (g(&x), g(&y), g(&u));
                let (mut z, mut w) = (g(&[1]), g(&[1]));
                let (dx, dy, du) = (
                    UBig::from_words(&x),
                    UBig::from_words(&y),
                    UBig::from_words(&u),
                );
                let (mx, my, mu) = (
                    Natural::from_limbs_asc(&x),
                    Natural::from_limbs_asc(&y),
                    Natural::from_limbs_asc(&u),
                );
                for op in a[3].split(',') {
                    match op {
                        "mul" => {
                            time("mul num", || {
                                bb(&nx * &ny);
                            });
                            if n >= 100 {
                                time("mul ntt", || {
                                    bb(b(&ntt::mul(&x, &y)));
                                });
                            }
                            time("mul dashu", || {
                                bb(&dx * &dy);
                            });
                            time("mul malachite", || {
                                bb(&mx * &my);
                            });
                            time("mul gmp", || unsafe { __gmpz_mul(&mut z, &gx, &gy) });
                        }
                        "sqr" => {
                            time("sqr num", || {
                                bb(&nx * &nx);
                            });
                            if n >= 100 {
                                time("sqr ntt", || {
                                    bb(b(&ntt::mul(&x, &x)));
                                });
                            }
                            time("sqr dashu", || {
                                bb(dx.sqr());
                            });
                            time("sqr malachite", || {
                                bb(&mx * &mx);
                            });
                            time("sqr gmp", || unsafe { __gmpz_mul(&mut z, &gx, &gx) });
                        }
                        "div" => {
                            time("div num", || {
                                bb(nu.div_rem(&ny));
                            });
                            if n >= 1000 {
                                time("div newton", || {
                                    bb(fast::div_rem(&nu, &ny));
                                });
                                time("div bz+ntt", || {
                                    bb(fast::bz(&nu, &ny));
                                });
                            }
                            use dashu_int::ops::DivRem;
                            time("div dashu", || {
                                bb((&du).div_rem(&dy));
                            });
                            use malachite_base::num::arithmetic::traits::DivMod;
                            time("div malachite", || {
                                bb((&mu).div_mod(&my));
                            });
                            time("div gmp", || unsafe {
                                __gmpz_tdiv_qr(&mut z, &mut w, &gu, &gy)
                            });
                        }
                        "str" => {
                            time("str num", || {
                                bb(nx.to_string());
                            });
                            time("str dashu", || {
                                bb(dx.to_string());
                            });
                            time("str malachite", || {
                                bb(mx.to_string());
                            });
                            time("str gmp", || unsafe {
                                let mut s = vec![0u8; n * 20 + 8];
                                __gmpz_get_str(s.as_mut_ptr() as _, 10, &gx);
                                bb(s);
                            });
                        }
                        "parse" => {
                            let s = nx.to_string();
                            let c = std::ffi::CString::new(s.clone()).unwrap();
                            time("parse num", || {
                                bb(s.parse::<BigUint>().unwrap());
                            });
                            time("parse dashu", || {
                                bb(UBig::from_str_radix(&s, 10).unwrap());
                            });
                            time("parse malachite", || {
                                bb(s.parse::<Natural>().unwrap());
                            });
                            time("parse gmp", || unsafe {
                                __gmpz_set_str(&mut z, c.as_ptr(), 10);
                            });
                        }
                        _ => panic!(),
                    }
                }
                unsafe {
                    for q in [gx, gy, gu, z, w] {
                        let mut q = q;
                        __gmpz_clear(&mut q)
                    }
                }
            }
        }
        _ => panic!(),
    }
    let _: c_long = 0;
}
