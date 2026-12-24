-- expect-error: E-ARITHMETIC
-- Looking for a counterexample means making a `Slow 30000000`, whose proof
-- field takes 30,000,000 steps to check. The search has a small allowance of
-- steps for making its inputs, so the error comes without a counterexample
-- (SW-7876), and what follows is still checked: `alsoWrong` has one.
import Std (Nat, Bool)

def slow: Nat → Bool
  | 0 => True
  | Succ k => slow k

type Slow (n: Nat) = { x: Nat, ok: slow n = True }

theorem wrong ∀ (q: Nat) (s: Slow 30000000): q ≤ 5 := arithmetic

theorem alsoWrong ∀ (q: Nat): q ≤ 5 := arithmetic
