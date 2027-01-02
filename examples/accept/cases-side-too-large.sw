-- `cases` asks of each side of an `∨` whether it is known already, and a side
-- too large to compute is taken not to be. The steps that takes aren't all that
-- `cases` has: it goes on, and splits what the goal needs (SW-9456).
import Std (Bool, Nat)

-- Counts `rounds` down, one by one.
def spin: (rounds: Nat) → (n: Nat) → Nat
  | Zero, n => n
  | Succ rounds, n => spin rounds (n + 1)

theorem besideTooLarge ∀ (k: Nat) (b: Bool) (p: b = True ∧ (spin 3000000000 k = 3 ∨ k = 1)): (if b then 1 else 2) = 1 :=
  cases
