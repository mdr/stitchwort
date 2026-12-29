-- expect-error: E-ARITHMETIC
-- A minute that may be 60 doesn't come back out.
import Std (Nat)

theorem minuteOf ∀ (hour minute: Nat) (h: minute ≤ 60): (hour * 60 + minute) % 60 = minute := arithmetic
