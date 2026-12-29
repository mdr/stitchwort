-- Times and dates in one number: a division in two steps is one by the product,
-- and minutes come back out of a count of minutes (SW-8172).
import Std (Int, Nat)

theorem inTwoSteps ∀ (x: Nat): x / 60000000 = x / 1000000 / 60 := arithmetic

theorem inTwoStepsInt ∀ (x: Int): x / 60000000 = x / 1000000 / 60 := arithmetic

theorem minuteOf ∀ (hour minute: Nat) (h: minute < 60): (hour * 60 + minute) % 60 = minute := arithmetic

theorem hourOf ∀ (hour minute: Nat) (h: minute < 60): (hour * 60 + minute) / 60 = hour := arithmetic
