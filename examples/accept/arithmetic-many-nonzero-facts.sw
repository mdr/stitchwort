-- `arithmetic` uses as many `≠` facts as the goal needs when each is one
-- step: for a `Nat`, `x ≠ 0` has a case `x < 0` that is contradicted at
-- once, so seven of them are a chain of seven steps, not seven levels of
-- branching (it stopped at six, and showed a model with `x6 = 0`).

import Std (Bool, Nat)

theorem seven ∀ (x0: Nat)
    (h0: x0 ≠ 0) (x1: Nat)
    (h1: x1 ≠ 0) (x2: Nat)
    (h2: x2 ≠ 0) (x3: Nat)
    (h3: x3 ≠ 0) (x4: Nat)
    (h4: x4 ≠ 0) (x5: Nat)
    (h5: x5 ≠ 0) (x6: Nat)
    (h6: x6 ≠ 0):
    7 ≤ x0 + x1 + x2 + x3 + x4 + x5 + x6 :=
  arithmetic

-- The same with a bound on each side of every `≠`: `a ≤ b` and `a ≠ b` are
-- `a < b`.
theorem strict ∀ (a0 b0: Nat)
    (l0: a0 ≤ b0)
    (n0: a0 ≠ b0) (a1 b1: Nat)
    (l1: a1 ≤ b1)
    (n1: a1 ≠ b1) (a2 b2: Nat)
    (l2: a2 ≤ b2)
    (n2: a2 ≠ b2) (a3 b3: Nat)
    (l3: a3 ≤ b3)
    (n3: a3 ≠ b3) (a4 b4: Nat)
    (l4: a4 ≤ b4)
    (n4: a4 ≠ b4) (a5 b5: Nat)
    (l5: a5 ≤ b5)
    (n5: a5 ≠ b5) (a6 b6: Nat)
    (l6: a6 ≤ b6)
    (n6: a6 ≠ b6) (a7 b7: Nat)
    (l7: a7 ≤ b7)
    (n7: a7 ≠ b7):
    a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + 8 ≤ b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 :=
  arithmetic

def bonus (lit: Bool): Nat := match lit with
  | True => 1
  | False => 0

-- As the `t` of a `cases`, where a failure tells `cases` to split further,
-- the chain is left to its last try.
theorem inCases ∀ (lit: Bool) (x0: Nat)
    (h0: x0 ≠ 0) (x1: Nat)
    (h1: x1 ≠ 0) (x2: Nat)
    (h2: x2 ≠ 0) (x3: Nat)
    (h3: x3 ≠ 0) (x4: Nat)
    (h4: x4 ≠ 0) (x5: Nat)
    (h5: x5 ≠ 0) (x6: Nat)
    (h6: x6 ≠ 0):
    7 ≤ x0 + x1 + x2 + x3 + x4 + x5 + x6 + bonus lit :=
  cases lit then arithmetic
