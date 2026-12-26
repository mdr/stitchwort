-- expect-error: E-ARITHMETIC
-- Without `h: six < 63` the goal is false only for 63 and above, and that is
-- the value shown: never one that a side of the goal allows, such as 26 for
-- `26 ≤ six ∧ six < 52` (SW-8588).
theorem whichLetter ∀ (six: Nat): six < 26 ∨ (26 ≤ six ∧ six < 52) ∨ (52 ≤ six ∧ six < 62) ∨ six = 62 := arithmetic
