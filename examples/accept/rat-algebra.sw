-- `algebra` at `Rat`, through `Rat.instCommutativeRing`: `+`, `*`, `-` and
-- prefix `-` on rationals are the ring's operations, so polynomial identities
-- and steps of elimination are proved as at `Int`.

import Std (Rat, CommutativeRing)

theorem differenceOfSquares ∀ (x y: Rat): (x + y) * (x - y) = x * x - y * y := algebra

-- Scaling a row of a linear system: a row `a * x + b * y = 0` times `a`.
theorem scaledRow ∀ (a b x y: Rat) (row: a * x + b * y = Add.zero): a * a * x + a * b * y = Add.zero :=
  algebra [a * row]

-- Subtracting one row from another: the `x` terms cancel.
theorem eliminateX ∀ (a b c d e f x y: Rat)
    (first: a * x + b * y = c)
    (second: a * x + d * y = e):
    (b - d) * y = c - e :=
  algebra [first, -second]

test "a half squared, less a third squared" :=
  (Rat.fraction 1 2 + Rat.fraction 1 3) * (Rat.fraction 1 2 - Rat.fraction 1 3) == Rat.fraction 5 36
