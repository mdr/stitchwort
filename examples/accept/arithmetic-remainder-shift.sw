-- `arithmetic` proves that adding a multiple of the divisor keeps a remainder
-- and moves the quotient by that many. On `Nat`, `x % 4` is the subtraction
-- `x - (x / 4) * 4`, which the search has to know doesn't stop at 0 before it
-- can compare two of them.
import Std (Int, Nat)

theorem calendarCycle ∀ (year: Nat): (year + 400) % 4 = year % 4 := arithmetic

theorem quotientMoves ∀ (year: Nat): (year + 400) / 4 = year / 4 + 100 := arithmetic

theorem onTheLeft ∀ (year: Nat): year % 100 = (400 + year) % 100 := arithmetic

-- The multiple may have an unknown factor, on either side of the `*`.
theorem unknownFactor ∀ (n k: Nat): (n + k * 4) % 4 = n % 4 := arithmetic

theorem unknownFactorFirst ∀ (n k: Nat): (7 * k + n) % 7 = n % 7 := arithmetic

theorem severalMultiples ∀ (n j k: Nat): (j * 4 + n + 8 + k * 12) % 4 = n % 4 := arithmetic

theorem fromAFact ∀ (year: Nat) (leap: year % 4 = 0): (year + 400) % 4 = 0 := arithmetic

-- Subtraction on `Nat` needs to know that it doesn't stop at 0.
theorem subtracted ∀ (n: Nat) (big: 400 ≤ n): (n - 400) % 4 = n % 4 := arithmetic

-- On `Int` a remainder is never negative, whatever the divisor's sign.
theorem intSum ∀ (n k: Int): (n + k * 4 - 8) % 4 = n % 4 := arithmetic

theorem intSubtracted ∀ (n: Int): (n - 400) % (-4) = n % (-4) := arithmetic

theorem intQuotient ∀ (n k: Int): (n - 4 * k) / 4 = n / 4 - k := arithmetic
