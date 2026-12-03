-- expect-error: E-ARITHMETIC
-- Two calls stuck on the same `match` that would compute to different
-- things (the branches' times swapped) stay two atoms, so a fact about one
-- says nothing about the other (SW-5780).

import Std (Bool, Nat)

theorem swapped ∀ (cond: Bool) (trueTime falseTime: Unit → Nat)
    (most: Bool.ifThenElse.time [a := Bool] cond (_ => True) (_ => False) trueTime falseTime ≤ 3):
    Bool.ifThenElse.time [a := Bool] cond (_ => True) (_ => False) falseTime trueTime ≤ 4 :=
  arithmetic
