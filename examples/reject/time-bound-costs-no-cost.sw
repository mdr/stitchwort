-- expect-error: E-COST-BOUND
-- `x costs ≤ e` is about the function's cost parameter `xTime`.
-- `distinct` never calls a `hash`, so `distinct.time` has no `hashTime`;
-- the note lists the costs it does have.
import Std (Cost, List, Nat, Ord, Set)
import Std.Cost (O)

def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctBound ∀ (c: Nat): distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, hash costs ≤ c := ?
