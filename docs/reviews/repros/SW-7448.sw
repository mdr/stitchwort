-- SW-7448: `b`'s type is `Big (0 + tower 7 3 % 7)`, and `use` wants
-- `Big (tower 7 3 % 7)`; unifying the two, and the kernel's conversion,
-- forced the sum and so multiplied out 3^(16^7).

namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (k: Nat) = | MkBig (n: Nat)

def use (b: Big ((tower 7 3) % 7)): Nat := 0

def g (b: Big (0 + (tower 7 3) % 7)): Nat := use b

def h (b: Big ((tower 7 3) % 7 + 0)): Nat := use b
