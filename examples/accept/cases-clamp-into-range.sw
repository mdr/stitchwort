-- `cases then arithmetic` on a value kept in a range of any size: in a case the
-- membership is computed, one equation for each number, and `arithmetic` reads
-- that as the range's bounds (SW-8752).
import Std (Int, List, Nat)

def clamp (low high n: Int): Int :=
  if n < low then low
  else if high < n then high
  else n

theorem written ∀ (n: Int):
    (if n < 1 then 1
     else if 1000 < n then 1000
     else n) ∈ 1 ..= 1000 :=
  cases then arithmetic
theorem clamped ∀ (n: Int): clamp 1 1000 n ∈ 1 ..= 1000 := cases then arithmetic
theorem belowZero ∀ (n: Int): clamp (-500) 500 n ∈ -500 ..= 500 := cases then arithmetic
theorem ofNat ∀ (n: Nat): (if n < 1000 then n else 999) ∈ 0 ..< 1000 := cases then arithmetic
