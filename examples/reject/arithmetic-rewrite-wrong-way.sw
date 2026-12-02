-- expect-error: E-ARITHMETIC
-- `rewrite same` turns `next` into `c`, so the goal sums `[c, ..rest]`
-- where the fact says `[next, ..rest]`. The note that the two differ names
-- the equation in scope that relates them, `same: next = c`, and which way
-- each rewrite turns: here `rewrite <- same` was meant. (The head case of
-- `c ∈ [next, ..rest]` gives an equation this way round.)

import Std (List)

theorem wrongWay ∀ (c next: Nat) (rest: List Nat)
    (same: next = c)
    (small: [next, ..rest].sum ≤ 10):
    [c, ..rest].sum + next ≤ 10 + next :=
  rewrite same then arithmetic [small]
