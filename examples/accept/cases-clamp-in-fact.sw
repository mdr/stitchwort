-- `cases then arithmetic` reads a clamp in a hypothesis that it is in a range
-- of any size, as it does one in the goal (SW-8772).
import Std (Int, List)

def clamp (low high n: Int): Int :=
  if n < low then low
  else if high < n then high
  else n

theorem written ∀ (n: Int) (h: (if 1000 < n then 1000 else n) ∈ 1 ..< 100): n < 100 := cases then arithmetic
theorem called ∀ (n: Int) (h: clamp 1 1000 n ∈ 2 ..< 100): n < 100 := cases then arithmetic
