-- A step by computation after a `≤` step needs no type of its own.
import Std (Nat)

theorem plusZero ∀ (a b: Nat) (h: a ≤ b): a ≤ 0 + b := calc a
  _ ≤ b := h
  _ = 0 + b := byComputing

theorem noProofWritten ∀ (a b: Nat) (h: a < b): a < 0 + b := calc a
  _ < b := h
  _ = 0 + b
