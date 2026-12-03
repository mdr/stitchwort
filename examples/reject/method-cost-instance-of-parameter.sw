-- expect-error: E-NO-TIME
-- A list's comparison costs what its items' do, and here their order is a
-- parameter, so the cost isn't known.
import Std (List, Nat, Ord)

theorem cheap ∀ [auto ord: Ord k] (xs ys: List k): Ord.compare.cost xs ys ≤ 3 := arithmetic
