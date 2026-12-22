-- SW-7440: `b`'s type holds `tower 7 3` (3^(16^7)); entering each arm of the
-- case on `v` read the context back unfolded and multiplied it out.

namespace Probe

type V (a: Type): Nat → Type =
  | N: V a 0
  | C (x: a) (xs: V a n): V a (Succ n)

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (k: Nat) = | MkBig (n: Nat)

def size (m: Nat) (b: Big ((tower 7 3) % 7)) (v: V Nat m): Nat := match v with
  | N => 0
  | C x xs => 1
