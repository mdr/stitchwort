-- expect-error: E-ARITHMETIC
-- A product is computed by its first factor, here to a hundred thousand `y`s
-- added one at a time: read once, not again for each sum in them, and shown
-- as a product (SW-9194).
namespace ArithmeticSumTimes

import Std (Nat)

theorem wrong ∀ (x y: Nat): (x + 100000) * y ≤ (y + 100000) * y := arithmetic
