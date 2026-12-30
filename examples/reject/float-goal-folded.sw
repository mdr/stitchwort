-- expect-error: E-REFL
-- Arithmetic on an unknown float is stuck, and a goal and the error's first
-- line show it as written: the calls, not the bits that define them.
import Std (Float)

theorem goal ∀ (x y: Float) (n: Nat) (h: x / y = Float.ofNat n): x.floor = x.floor + 0.0 := ?

theorem quotient ∀ (x: Float): x / 1.0 = x := byComputing

theorem floorTwice ∀ (x: Float): x.floor.floor = x.floor := byComputing

theorem wholeNumber ∀ (n: Nat): (Float.ofNat n).floor = Float.ofNat n := byComputing
