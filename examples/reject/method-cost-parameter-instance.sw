-- expect-error: E-NO-TIME
-- `Ord.compare.cost` needs a known instance: where the order is a
-- parameter, what a comparison costs is a parameter too (`compareTime`).
import Std (Nat, Ord)

theorem cheap ∀ [auto ord: Ord k] (a b: k): Ord.compare.cost a b ≤ 3 := arithmetic
