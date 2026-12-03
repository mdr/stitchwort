-- `arithmetic` takes two calls stuck on the same `match` as one atom when
-- what they'd compute to is the same, whatever arguments that ignores, as
-- the kernel does: an `if`'s time doesn't depend on the branches' values,
-- only on their times (SW-5780).

import Std (Bool, Nat)

theorem sameTimeWhateverTheBranches ∀ (cond: Bool) (trueTime falseTime: Unit → Nat):
    Bool.ifThenElse.time [a := Bool] cond (_ => True) (_ => False) trueTime falseTime
      = Bool.ifThenElse.time [a := Nat] cond (_ => 1) (_ => 2) trueTime falseTime :=
  arithmetic

theorem aFactAboutOneBoundsTheOther ∀ (cond: Bool) (trueTime falseTime: Unit → Nat)
    (most: Bool.ifThenElse.time [a := Bool] cond (_ => True) (_ => False) trueTime falseTime ≤ 3):
    Bool.ifThenElse.time [a := Bool] cond (_ => False) (_ => False) trueTime falseTime ≤ 4 :=
  arithmetic
