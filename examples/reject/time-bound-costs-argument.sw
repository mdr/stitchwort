-- expect-error: E-UNKNOWN-NAME
-- The number after `costs ≤` is one bound for every call, read outside
-- the function's arguments: it can't mention `xs`. A cost that depends on
-- the arguments is stated with the function's `…AtMost` lemma.
import Std (Cost, List, Nat, Ord, Set)
import Std.Cost (O)

def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctBound: distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compare costs ≤ xs.length := ?
