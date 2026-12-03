-- expect-error: E-COST-BOUND
-- A bound takes the bounded function's leading implicit and `auto`
-- parameters as its own. An `auto` parameter after an explicit one can't
-- be taken that way: its type may mention the argument before it. Declare
-- it first, `def distinct [auto ord: Ord k] (xs: List k)`.
import Std (Cost, List, Nat, Ord, Set)
import Std.Cost (O)

def distinct (xs: List k) [auto ord: Ord k]: Nat := xs.toSet.size

theorem distinctBound ∀ (c: Nat): distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compareTime := a b => c := ?
