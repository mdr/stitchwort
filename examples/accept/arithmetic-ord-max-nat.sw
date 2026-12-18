-- `arithmetic` reads `Nat.max` but not `Ord.max`, which `List.maximum` and
-- `NonEmptyList.maximum` fold with. `Ord.maxNat` and `NonEmptyList.maximumNat`
-- turn them into `Nat.max` first (SW-2001, SW-7177).
import Std (Ord, NonEmptyList)

-- A bound on `Ord.max` of two numbers.
theorem maxBelowSum ∀ (a b: Nat): Ord.max a b ≤ a + b := rewrite Ord.maxNat a b then arithmetic

-- The maximum of a two-element list is at most the sum of its elements.
theorem pairMaximumBelowSum ∀ (xs: NonEmptyList Nat) (b: Nat) (tail: xs.tail = [b]): xs.maximum ≤ xs.head + b :=
  rewrite NonEmptyList.maximumNat xs, tail then arithmetic
