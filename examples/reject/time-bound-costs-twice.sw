-- expect-error: E-COST-BOUND
-- A cost is stated once: either bounded, `compare costs ≤ c`, or fixed,
-- `compareTime := a b => c`.
import Std (Cost, List, Nat, Ord, Set)
import Std.Cost (O)

def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctBound ∀ (c: Nat):
    distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compare costs ≤ c, compareTime := a b => c :=
  ?
