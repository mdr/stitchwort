-- expect-error: E-ARITHMETIC
-- 401 is not a multiple of 4, so adding it changes the remainder.
import Std (Nat)

theorem notACycle ∀ (year: Nat): (year + 401) % 4 = year % 4 := arithmetic
