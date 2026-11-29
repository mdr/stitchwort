-- expect-error: E-NOT-A-TYPE
-- `d.contains` is missing its argument, after three full conjuncts and
-- under many binders: the error is the same as in a short statement, and
-- as quick (fuzz 0x26112643 #3455, SW-4931: each binder doubled the time).

import Std (Bool, List, Nat)

theorem t ∀ (x: Nat) (a: List Nat)
    (ma: x ∈ a) (b: List Nat)
    (mb: x ∈ b) (c: List Nat)
    (mc: x ∈ c) (d: List Nat)
    (md: x ∈ d) (h: List Nat)
    (mh: x ∈ h):
    a.contains x ∧ b.contains x ∧ c.contains x ∧ d.contains ∧ h.contains x :=
  Both ma (Both mb (Both mc (Both md mh)))
