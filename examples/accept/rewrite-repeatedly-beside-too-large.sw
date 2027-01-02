-- A goal too large to compute is searched as it is written: that it couldn't be
-- computed is no reason for `rewrite repeatedly` to stop (SW-9456).
import Std (Nat)

-- Counts `rounds` down, one by one.
def spin: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => spin rounds (n + 1)

theorem besideTooLarge ∀ (k n m: Nat) (p: n = m) (q: m = 2): (n + 1, spin 3000000000 k) = (3, spin 3000000000 k) :=
  rewrite repeatedly [p, q]
