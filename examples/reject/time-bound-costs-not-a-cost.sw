-- expect-error: E-COST-BOUND
-- `label costs ≤ 3` is about the parameter `labelTime`, which must be a
-- cost: a function to `Nat`. This one gives a `Text`.
import Std (Cost, List, Nat, Text)
import Std.Cost (O)

def stamps (xs: List Nat) (labelTime: Nat → Text): Nat := xs.length

theorem stampsBound: stamps ∈ O (n) where n := xs.length, label costs ≤ 3 := ?
