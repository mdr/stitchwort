-- `(x + 20000) * y` computes to twenty thousand `y`s added to `x * y`, which
-- `arithmetic` reads once: counting them again for each sum in them took over
-- a minute (SW-9194).
namespace ArithmeticSumTimes

import Std (Nat)

theorem grows ∀ (x y: Nat): (x + 20000) * y ≤ (x + 20001) * y := arithmetic
