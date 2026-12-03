-- expect-error: E-PARSE
-- After `costs` comes `≤` and a number: a cost is bounded from above,
-- never fixed with `:=` or `=`.
import Std (Cost, List, Nat, Ord, Set)
import Std.Cost (O)

def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctBound ∀ (c: Nat): distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compare costs = c := ?
