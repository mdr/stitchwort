-- SW-9135: a number of any size times a variable or a call is read as written,
-- not computed to that many copies.

import Std (List, Nat)

theorem swapped ∀ (xs: List Nat) (r: Nat) (is: 1000000 * xs.length = r): xs.length * 1000000 = r := arithmetic

theorem inProduct ∀ (xs: List Nat) (q r: Nat) (is: q * (1000000 * xs.length) = r): 1000000 * (q * xs.length) = r :=
  arithmetic

theorem listed ∀ (xs: List Nat) (r: Nat) (is: r = r → 2000000 * xs.length ≤ 4000000): xs.length ≤ 2 :=
  arithmetic [is byComputing]

theorem variable ∀ (x: Nat) (h: 2000 * x ≤ 4000): x ≤ 2 := arithmetic
