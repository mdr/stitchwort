-- expect-error: E-UNKNOWN-NAME
-- The number after `costs ≤` is a literal or a parameter of the theorem:
-- here `c` is neither. Write `theorem distinctBound ∀ (c: Nat): …`.
import Std (Cost, List, Nat, Ord, Set)
import Std.Cost (O)

def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctBound: distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compare costs ≤ c := ?
