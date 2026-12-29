-- `arithmetic` knows what `x.toNat` is for an `Int`: `x`, or 0 where `x` is
-- negative (SW-8172).
import Std (Int, Nat)

theorem small ∀ (x: Int) (positive: 0 ≤ x) (h: x < 5): x.toNat < 5 := arithmetic

theorem back ∀ (x: Int) (positive: 0 ≤ x): x.toNat.toInt = x := arithmetic

theorem negative ∀ (x: Int) (h: x < 0): x.toNat = 0 := arithmetic

theorem apart ∀ (x y: Int) (h: x < y) (positive: 0 < y): x.toNat < y.toNat := arithmetic
