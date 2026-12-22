-- SW-7444: the goal of a case on an indexed family holds `tower 6 3 % 7`
-- (3^(16^6) multiplied out, then its remainder). Both arms check, so the
-- kernel sees `pick` and its two equations, and computes the number 11
-- times (docs/proposals/kernel-kept-calls.md, section 2). With `tower 5 5`
-- the check takes about 2 s; with `tower 6 3`, about 50 s.

namespace Probe

type V (a: Type): Nat → Type = | N: V a 0 | C (x: a) (xs: V a n): V a (Succ n)

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (k: Nat) = | MkBig (n: Nat)

def base (k: Nat): Big k := MkBig 0

def pick (m: Nat) (v: V Nat m): Big ((tower 6 3) % 7) := match v with
  | N => base ((tower 6 3) % 7)
  | C x xs => base ((tower 6 3) % 7)
