namespace Probe

import Std (Nat)

def share (total people: Nat): Nat := total / people

-- Reads "the shares never come to more than the total". Also true with nobody
-- to share with: `total / 0 = 0`.
theorem sharesFit ∀ (total people: Nat): share total people * people ≤ total := Nat.divMulLe total people

-- Reads "the remainder is smaller than the divisor"? No: this needs `0 < d`, and is refused without it.
theorem remainderSmall ∀ (n d: Nat) (pos: d ≠ 0): n % d < d := Nat.modLt n d

-- Reads "an average lies between the smallest and largest". With no readings it is 0.
def average (xs: List Nat): Nat := xs.sum / xs.length

theorem averageOfNone: average [] = 0 := byComputing
