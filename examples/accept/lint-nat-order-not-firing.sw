-- None of these is a condition `Nat.leq a b = True` or `= False` that `a ≤ b`
-- or `b < a` writes shorter: one already written so, a `Bool` test, a
-- statement (where `Nat.leq a b = True` is a proposition, not a condition), a
-- condition with more to it, and a user's own `Nat.leq`.
import Std (Nat, Bool)

def written (a b: Nat): Nat := if a ≤ b then 1 else 0

def plain (a b: Nat): Nat := if Nat.leq a b then 1 else 0

def either (a b: Nat): Nat := if Nat.leq a b = True ∧ Nat.leq b a = True then 1 else 0

theorem statement ∀ (a b: Nat) (h: Nat.leq a b = True): a ≤ b := h

def leq (a b: Nat): Bool := a == b

def same (a b: Nat): Nat := if leq a b = True then 1 else 0
