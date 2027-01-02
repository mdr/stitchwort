-- expect-error: E-RESOURCE
-- A fact that `arithmetic` is told to use isn't left out for being too large to
-- compute, as one in scope is (SW-9465, accept/fact-too-large-unneeded.sw).
import Std (Nat)

def spin: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => spin rounds (n + 1)

theorem listed ∀ (k n: Nat) (h: spin 3000000000 k = 3) (small: n < 5): n < 6 := arithmetic [h]
