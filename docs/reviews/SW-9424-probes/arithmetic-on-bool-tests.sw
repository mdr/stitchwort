import Std (Nat)

-- Refused as "unsupported structure"; `cases` proves it.
theorem flipped ∀ (a b c: Nat) (h: c < a): False = (a <= c && c < b) := arithmetic
theorem accepted ∀ (a b c: Nat) (h: c < a): (a <= c && c < b) = False := arithmetic

theorem twoTests ∀ (a b m: Nat): (a - 9 <= m && m < b - 9) = (a <= m + 9 && m + 9 < b) := arithmetic
theorem byCases ∀ (a b m: Nat): (a - 9 <= m && m < b - 9) = (a <= m + 9 && m + 9 < b) := cases
