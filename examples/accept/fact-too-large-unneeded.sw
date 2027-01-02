-- A fact in scope that is too large to compute, and that the proof doesn't
-- need: it is left out, where each of these was out of resources (SW-9465).
import Std (Bool, List, Nat)

def spin: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => spin rounds (n + 1)

theorem byArithmetic ∀ (k n: Nat) (h: spin 3000000000 k = 3) (small: n < 5): n < 6 := arithmetic

theorem byByFacts ∀ (k n: Nat) (h: spin 3000000000 k = 3) (small: n < 5): n < 5 := byFacts

def byGet (xs: List Nat) (k n: Nat) (h: spin 3000000000 k = 3) (long: 5 < xs.length): Nat := xs.getLt 3

theorem besideInAnd ∀ (k n: Nat) (p: spin 3000000000 k = 3 ∧ n = 1): n = 1 := cases
