-- `cases then arithmetic` reads a clamp in a hypothesis that it is in a long
-- range, as it does one in the goal (SW-8772).
import Std (Int, List)

def clamp (low high n: Int): Int :=
  if n < low then low
  else if high < n then high
  else n

theorem called ∀ (n: Int) (h: clamp 1 1000 n ∈ 2 ..< 100): n < 100 := cases then arithmetic
