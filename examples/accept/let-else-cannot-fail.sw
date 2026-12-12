-- expect-warning: W-REDUNDANT
-- A `let … else` whose pattern matches every value can never take its
-- `else`, which warns (docs/proposals/early-exit.md §6).
import Std (Nat)

def total (pair: (Nat, Nat)): Nat :=
  let (a, b) := pair else 0
  a + b

test "total" := total (2, 3) == 5
