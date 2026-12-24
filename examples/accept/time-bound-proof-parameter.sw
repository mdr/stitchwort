-- A bound on a function with a proof among its leading `auto` parameters:
-- the statement takes `[auto pos: 0 < n]` as its own, as it takes `[n: Nat]`.
import Std (Cost, List, Nat)
import Std.Cost (O)

def pad [n: Nat] [auto pos: 0 < n] (xs: List Nat): Nat := n

theorem padTime ∀ [n: Nat] [auto pos: 0 < n] (xs: List Nat): pad.time xs ≤ 9 := byComputing

theorem padBound: pad.time ∈ O 1 := Cost.mono _ _ _ (Cost.const _ 9) (xs => padTime xs)
