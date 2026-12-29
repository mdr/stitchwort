-- `arithmetic` and products of two unknowns with a number in a factor:
-- `q * (256 * p)` is 256 times `q * p`, wherever the number is written
-- (SW-9129).
import Std (Int, Nat)

theorem numberInside ∀ (p q r: Nat) (is: q * (256 * p) = r): 256 * (q * p) = r := arithmetic

theorem numberLast ∀ (p q r: Nat) (is: q * (p * 256) = r): p * q * 256 = r := arithmetic

theorem numberFirst ∀ (p q r: Nat) (is: 256 * p * q = r): q * p ≤ r := arithmetic

theorem numberInTheMiddle ∀ (p q r: Nat) (is: p * 5000 * q = r): q * p * 5000 = r := arithmetic

theorem twoNumbers ∀ (p q r: Nat) (is: (2 * q) * (3 * p) = r): r = 6 * (q * p) := arithmetic

theorem numbersInside ∀ (p q r: Nat) (is: q * (2 * (p * 3)) = r): r = 6 * (q * p) := arithmetic

theorem ofInts ∀ (p q r: Int) (is: q * (-3 * p) = r): 3 * (q * p) + r = 0 := arithmetic

-- Dividing by 256 and then by `p` is dividing by `256 * p`.
theorem twoDivisions ∀ (n rest p q r b: Nat)
    (outer: n = rest * 256 + b)
    (inner: rest = q * p + r):
    n = q * (256 * p) + (r * 256 + b) :=
  arithmetic

theorem remainderToo ∀ (n p: Nat): n = n / 256 / p * (256 * p) + (n / 256 % p * 256 + n % 256) := arithmetic

theorem ofAProduct ∀ (p q r s: Nat) (is: q * (2 * (p * s)) = r): 2 * (q * (p * s)) = r := arithmetic

theorem ofACall ∀ (width q r: Nat) (is: q * (256 * Nat.pow 256 width) = r): 256 * (q * Nat.pow 256 width) = r :=
  arithmetic
