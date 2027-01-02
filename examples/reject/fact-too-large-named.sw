-- expect-error: E-ARITHMETIC
-- A fact too large to compute is left out, and where the proof then fails the
-- error names it (SW-9465).
import Std (Nat)

def spin: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => spin rounds (n + 1)

theorem tooSmall ∀ (k n: Nat) (h: spin 3000000000 k = 3) (small: n < 5): n < 4 := arithmetic
