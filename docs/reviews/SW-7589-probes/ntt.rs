// Multiplication of 64-bit limbs by three number-theoretic transforms.
pub const P: [u64; 3] = [
    4611615649683210241,
    4611549678985543681,
    4611546380450660353,
];
const R: [u64; 3] = [
    2078229662968026664,
    2421449183837234006,
    2378438837277494673,
]; // order 3*2^40
#[inline(always)]
fn mulm(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % p as u128) as u64
}
fn powm(mut b: u64, mut e: u64, p: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mulm(r, b, p)
        }
        b = mulm(b, b, p);
        e >>= 1
    }
    r
}
/// floor(w*2^64/p) for w < p, without a division: p is a little under 2^62.
#[inline(always)]
fn shq(w: u64, p: u64, v: u64) -> u64 {
    let q = (w << 2).wrapping_add(((w as u128 * v as u128) >> 62) as u64);
    let r = 0u64.wrapping_sub(q.wrapping_mul(p));
    if r >= p { q + 1 } else { q }
}
fn vinv(p: u64) -> u64 {
    ((1u128 << 126) / p as u128 - (1u128 << 64)) as u64
}
fn sh(w: u64, p: u64) -> u64 {
    (((w as u128) << 64) / p as u128) as u64
}
/// a*w mod p in [0,2p) for any a.
#[inline(always)]
fn ms(a: u64, w: (u64, u64), p: u64) -> u64 {
    let q = ((a as u128 * w.1 as u128) >> 64) as u64;
    a.wrapping_mul(w.0).wrapping_sub(q.wrapping_mul(p))
}
#[inline(always)]
fn red(a: u64, m: u64) -> u64 {
    let b = a.wrapping_sub(m);
    if a >= m { b } else { a }
}
/// Block roots, in bit-reversed order: the same table for every length.
fn roots(n: usize, k: usize, inv: bool) -> Vec<(u64, u64)> {
    let p = P[k];
    let vi = vinv(p);
    let mut i4 = powm(R[k], 3u64 << 38, p);
    if inv {
        i4 = powm(i4, p - 2, p)
    }
    let mut v: Vec<(u64, u64)> = Vec::with_capacity(n);
    v.push((1, sh(1, p)));
    // root for index with top bit j: exp = 1/4 >> j ... theta(i) = bitrev fraction /2
    let mut len = 1;
    let mut e = 3u64 << 38;
    while len < n {
        let mut w = powm(R[k], e, p);
        if inv {
            w = powm(w, p - 2, p)
        }
        let ws = sh(w, p);
        for i in 0..len {
            if len + i >= n {
                break;
            }
            let x = red(ms(v[i].0, (w, ws), p), p);
            v.push((x, shq(x, p, vi)))
        }
        len *= 2;
        e /= 2
    }
    let _ = i4;
    v
}
fn fwd(a: &mut [u64], rt: &[(u64, u64)], p: u64) {
    // in [0,2p) out [0,4p)
    let n = a.len();
    let (p2, mut t, mut m) = (2 * p, n / 2, 1);
    while m < n {
        for i in 0..m {
            let w = rt[i];
            let (x, y) = a[2 * i * t..2 * (i + 1) * t].split_at_mut(t);
            for (u, v) in x.iter_mut().zip(y) {
                let s = red(*u, p2);
                let d = ms(*v, w, p);
                *u = s + d;
                *v = s + p2 - d
            }
        }
        m *= 2;
        t /= 2
    }
}
fn inv(a: &mut [u64], rt: &[(u64, u64)], p: u64) {
    // in [0,2p) out [0,2p)
    let n = a.len();
    let (p2, mut t, mut m) = (2 * p, 1, n / 2);
    while m >= 1 {
        for i in 0..m {
            let w = rt[i];
            let (x, y) = a[2 * i * t..2 * (i + 1) * t].split_at_mut(t);
            for (u, v) in x.iter_mut().zip(y) {
                let (s, d) = (*u + *v, *u + p2 - *v);
                *u = red(s, p2);
                *v = ms(d, w, p)
            }
        }
        m /= 2;
        t *= 2
    }
}
// cache-friendly: split top levels then recurse on blocks is left out; blocks run depth first below 2^12
fn size(l: usize) -> (usize, bool) {
    let n = l.next_power_of_two();
    if l <= n / 4 * 3 && n >= 16 {
        (n / 4, true)
    } else {
        (n, false)
    }
}
struct Plan {
    k: usize,
    m: usize,
    three: bool,
    f: Vec<(u64, u64)>,
    i: Vec<(u64, u64)>,
    tw: Vec<(u64, u64)>,
    itw: Vec<(u64, u64)>,
    w3: u64,
}
impl Plan {
    fn new(k: usize, m: usize, three: bool) -> Plan {
        let p = P[k];
        let vi = vinv(p);
        let (mut tw, mut itw) = (vec![], vec![]);
        if three {
            let w = powm(R[k], (1u64 << 40) / m as u64, p);
            let iw = powm(w, p - 2, p); // order 3m
            for (v, w) in [(&mut tw, w), (&mut itw, iw)] {
                let ws = sh(w, p);
                let mut c = 1;
                for _ in 0..m {
                    v.push((c, shq(c, p, vi)));
                    c = red(ms(c, (w, ws), p), p)
                }
            }
        }
        Plan {
            k,
            m,
            three,
            f: roots(m / 2, k, false),
            i: roots(m / 2, k, true),
            tw,
            itw,
            w3: powm(R[k], 1 << 40, p),
        }
    }
    fn forward(&self, x: &[u64]) -> Vec<u64> {
        let p = P[self.k];
        let n = if self.three { 3 * self.m } else { self.m };
        let mut a: Vec<u64> = Vec::with_capacity(n);
        a.extend(x.iter().map(|&v| {
            let mut v = v;
            let p2 = 2 * p;
            v = red(red(v, p2), p2);
            v
        }));
        a.resize(n, 0);
        if self.three {
            let m = self.m;
            let w = (self.w3, sh(self.w3, p));
            let p2 = 2 * p;
            let (a0, r) = a.split_at_mut(m);
            let (a1, a2) = r.split_at_mut(m);
            for j in 0..m {
                let (x, y, z) = (a0[j], a1[j], a2[j]);
                let s = red(y + z, p2);
                let d = ms(y + p2 - z, w, p); // w(y-z)
                // x+wy+w2z = x - z + w(y-z); x+w2y+wz = x - y - w(y-z)
                a0[j] = red(x + s, p2);
                let u = red(red(x + p2 - z, p2) + d, p2);
                let v = red(red(x + p2 - y, p2) + p2 - d, p2);
                a1[j] = ms(u, self.tw[j], p);
                let t = ms(v, self.tw[j], p);
                a2[j] = ms(t, self.tw[j], p)
            }
            for c in a.chunks_mut(m) {
                fwd(c, &self.f, p)
            }
        } else {
            fwd(&mut a, &self.f, p)
        }
        a
    }
    fn inverse(&self, a: &mut [u64]) {
        let p = P[self.k];
        let p2 = 2 * p;
        let n = a.len();
        let ni = powm(n as u64, p - 2, p);
        let nis = (ni, sh(ni, p));
        if self.three {
            let m = self.m;
            for c in a.chunks_mut(m) {
                inv(c, &self.i, p)
            }
            let w = (self.w3, sh(self.w3, p));
            let (a0, r) = a.split_at_mut(m);
            let (a1, a2) = r.split_at_mut(m);
            for j in 0..m {
                let x = a0[j];
                let y = ms(a1[j], self.itw[j], p);
                let z = ms(ms(a2[j], self.itw[j], p), self.itw[j], p);
                // inverse: x + w^-1 y + w^-2 z = x + w2 y + w z
                let d = ms(y + p2 - z, w, p);
                let s = red(y + z, p2);
                let v0 = red(x + s, p2);
                let v1 = red(red(x + p2 - y, p2) + p2 - d, p2);
                let v2 = red(red(x + p2 - z, p2) + d, p2);
                a0[j] = red(ms(v0, nis, p), p);
                a1[j] = red(ms(v1, nis, p), p);
                a2[j] = red(ms(v2, nis, p), p)
            }
        } else {
            inv(a, &self.i, p);
            for x in a.iter_mut() {
                *x = red(ms(*x, nis, p), p)
            }
        }
    }
}
#[inline(always)]
fn mont(a: u64, b: u64, p: u64, ni: u64) -> u64 {
    // a*b/2^64 mod p, [0,2p) when a,b<4p
    let t = a as u128 * b as u128;
    let q = (t as u64).wrapping_mul(ni);
    let h = ((q as u128 * p as u128) >> 64) as u64;
    ((t >> 64) as u64).wrapping_sub(h).wrapping_add(p)
}
/// An operand used several times: its transforms at one length are kept.
pub struct Op {
    pub v: Vec<u64>,
    at: usize,
    t: Vec<Vec<u64>>,
}
impl Op {
    pub fn new(v: Vec<u64>) -> Op {
        Op {
            v,
            at: 0,
            t: vec![],
        }
    }
}
pub fn mul(x: &[u64], y: &[u64]) -> Vec<u64> {
    let sq = x.as_ptr() == y.as_ptr() && x.len() == y.len();
    let l = x.len() + y.len();
    if sq {
        cyc(x, None, l).0
    } else {
        let mut y = Op::new(y.to_vec());
        cyc(x, Some(&mut y), l).0
    }
}
/// x*y (or x*x) modulo 2^(64N) - 1 for some N >= l, and N.  The full product when l covers it.
pub fn cyc(x: &[u64], mut y: Option<&mut Op>, l: usize) -> (Vec<u64>, usize) {
    let (m, three) = size(l);
    let nn = if three { 3 * m } else { m };
    let keep = if let Some(y) = &y {
        let full = x.len() + y.v.len() <= l;
        if full { l } else { nn }
    } else {
        l
    };
    if let Some(y) = &mut y {
        if y.at != nn {
            y.at = nn;
            y.t.clear()
        }
    }
    let mut rs: Vec<Vec<u64>> = vec![];
    for k in 0..3 {
        let p = P[k];
        let pl = Plan::new(k, m, three);
        let mut a = pl.forward(x);
        let mut ni = 1u64;
        for _ in 0..6 {
            ni = ni.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(ni)))
        }
        let r2 = ((1u128 << 64) % p as u128) as u64;
        let r2s = (r2, sh(r2, p));
        if let Some(y) = &mut y {
            if y.t.len() <= k {
                let mut b = pl.forward(&y.v);
                for v in b.iter_mut() {
                    *v = red(*v, 2 * p)
                }
                y.t.push(b)
            }
            for (u, v) in a.iter_mut().zip(&y.t[k]) {
                *u = red(mont(red(*u, 2 * p), *v, p, ni), 2 * p)
            }
        } else {
            for u in a.iter_mut() {
                let v = red(*u, 2 * p);
                *u = red(mont(v, v, p, ni), 2 * p)
            }
        }
        pl.inverse(&mut a);
        for u in a.iter_mut() {
            *u = red(ms(*u, r2s, p), p)
        }
        rs.push(a)
    }
    let (p0, p1, p2) = (P[0], P[1], P[2]);
    let i01 = powm(p0 % p1, p1 - 2, p1);
    let i01 = (i01, sh(i01, p1));
    let p01 = p0 as u128 * p1 as u128;
    let i012 = powm((p01 % p2 as u128) as u64, p2 - 2, p2);
    let i012 = (i012, sh(i012, p2));
    let p0m2 = (p0 % p2, sh(p0 % p2, p2));
    let (pl, ph) = (p01 as u64, (p01 >> 64) as u64);
    let mut out = Vec::with_capacity(keep);
    let (mut c0, mut c1) = (0u64, 0u64);
    for j in 0..keep {
        let (a, b, c) = (rs[0][j], rs[1][j], rs[2][j]);
        let t = red(ms(b + 2 * p1 - a, i01, p1), p1);
        let v = red(a, p2);
        let w = ms(t, p0m2, p2);
        let u = red(ms(c + 3 * p2 - v - red(w, p2), i012, p2), p2);
        let s = a as u128 + t as u128 * p0 as u128;
        let q0 = u as u128 * pl as u128;
        let q1 = u as u128 * ph as u128;
        let lo = s as u64 as u128 + q0 as u64 as u128 + c0 as u128;
        let mi = (s >> 64) + (q0 >> 64) + (q1 as u64) as u128 + c1 as u128 + (lo >> 64);
        out.push(lo as u64);
        c0 = mi as u64;
        c1 = (q1 >> 64) as u64 + (mi >> 64) as u64
    }
    let mut c = c0 as u128 + ((c1 as u128) << 64);
    let mut j = 0;
    while c != 0 {
        let s = out[j] as u128 + c as u64 as u128;
        out[j] = s as u64;
        c = (c >> 64) + (s >> 64);
        j = (j + 1) % keep
    }
    (out, nn)
}
