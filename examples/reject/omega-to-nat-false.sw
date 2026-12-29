-- expect-error: E-ARITHMETIC
-- `x.toNat` is `x` only for an `x` that isn't negative.
import Std (Int, Nat)

theorem back ∀ (x: Int): x.toNat.toInt = x := arithmetic
