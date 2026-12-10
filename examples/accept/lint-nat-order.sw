-- expect-warning: L-NAT-ORDER
-- A condition written `Nat.leq a b = True` reads `a ≤ b`, and `Nat.leq a b =
-- False` reads `b < a`: the lint `nat-order` (a hint, with no fix, since a
-- condition on `a ≤ b` is decided by another instance than the `Bool`
-- equation's, so the terms differ). It looks at an `if`'s condition, named or
-- not, and a match guard.
import Std (Nat)

def atMost (a b: Nat): Nat := if Nat.leq a b = True then 1 else 0

def above (a b: Nat): Nat := if Nat.leq a b = False then 1 else 0

def named (a b: Nat): Nat := if h: Nat.leq a b = True then 1 else 0

def guarded (a b: Nat): Nat := match a with
  | 0 if Nat.leq a b = True => 1
  | _ => 0
