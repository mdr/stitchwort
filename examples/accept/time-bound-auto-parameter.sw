-- A bound on a function with a leading `auto` parameter is stated for
-- every instance: the statement takes the function's `[auto ord: Ord k]`
-- as its own, as it takes `[k: Type]`. The comparison's cost is a
-- parameter of the time function, fixed here to a constant `c`.
import Std (Cost, List, Nat, Ord, Set)
import Std.Cost (O)

def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctTime ∀ [auto ord: Ord k] (xs: List k) (c: Nat):
    distinct.time xs (a b => c) ≤ Set.fromList.time xs (a b => c) + 9 :=
  arithmetic

theorem distinctBound ∀ (c: Nat): distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compareTime := a b => c :=
  Cost.mono _ _ _ (Cost.add _ _ _ (Set.fromListTimeBound c (a b => c) (a b => Nat.leRefl c)) (Cost.const _ 9)) (xs =>
    distinctTime xs c)

-- The same statement with the parameters and the functions written out.
theorem distinctBoundLong ∀ (c: Nat) [k: Type] [auto ord: Ord k]:
    Cost.O ((xs: List k) => xs.length * Nat.log2 xs.length) ((xs: List k) => distinct.time xs (a b => c)) :=
  distinctBound c

-- At one key type, the instance is found as for any `auto` parameter.
theorem distinctNatBound: Cost.O ((xs: List Nat) => xs.length * Nat.log2 xs.length) (xs =>
      distinct.time xs (a b => 3)) :=
  distinctBound 3
