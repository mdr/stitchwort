-- expect-error: E-TYPE-MISMATCH
-- `0 + x` and `x + 0` are compared as `x` without computing it (SW-7448),
-- which must not make `x` equal to anything it wasn't: here a different
-- call, the same function of another argument, and an opaque call that
-- can't be seen into.

def twice: Nat → Nat
  | 0 => 0
  | Succ n => Succ (Succ (twice n))

opaque def sealed (n: Nat): Nat := Succ n

type Big (k: Nat) = | MkBig (n: Nat)

def otherArgument (n: Nat) (b: Big (twice n + 0)): Big (0 + twice (Succ n)) := b

def otherVariable (n m: Nat) (b: Big (0 + twice n)): Big (twice m + 0) := b

def behindOpaque (n: Nat) (b: Big (0 + twice (sealed n))): Big (twice (Succ n)) := b
