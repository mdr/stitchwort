-- expect-error: E-ARITHMETIC
-- A clamp whose one end is outside the range is told at once, with the case
-- and the value: not `E-CASES-BUDGET` after 20,000,000 steps, spent on asking
-- of each number of the range whether it is the value (SW-8772).
import Std (Int, List)

theorem highEnd ∀ (n: Int):
    (if n < 1 then 1
     else if 1000 < n then 1001
     else n) ∈ 1 ..= 1000 :=
  cases then arithmetic

theorem lowEnd ∀ (n: Int):
    (if n < 1 then 0
     else if 1000 < n then 1000
     else n) ∈ 1 ..= 1000 :=
  cases then arithmetic

theorem noLowEnd ∀ (n: Int): (if 1000 < n then 1000 else n) ∈ 1 ..= 1000 := cases then arithmetic
