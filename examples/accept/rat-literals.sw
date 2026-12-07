-- Numerals, decimals and `/` where a `Rat` is expected
-- (docs/proposals/rat-literals.md §3-§5): a whole numeral is that number, a
-- decimal is that fraction exactly (read from its digits, never through a
-- double), and `/` is exact division. With nothing saying the type, a
-- numeral is still a `Nat` and a decimal a `Float`.

import Std (Rat, Set, Float)

-- Whole and negative numerals, in arithmetic and comparisons.
def next (x: Rat): Rat := x + 1

def line (x: Rat): Rat := 2 * x - 3

def isNegative (x: Rat): Bool := x < 0

test "a numeral at Rat" := next 2 == Rat.ofNat 3
test "a negative numeral" := line (-1) == -5 ∧ isNegative (-2) ∧ !isNegative 0
test "a list of Rats" := ([1, -2, 3]: List Rat) == [Rat.ofNat 1, Rat.neg (Rat.ofNat 2), Rat.ofNat 3]

-- `/` on `Rat` is exact.
def half: Rat := 1 / 2

test "a half" := half == Rat.fraction 1 2
test "1 / 2 + 1 / 3 is 5 / 6" := (1 / 2 + 1 / 3: Rat) == 5 / 6
test "dividing every element" := ([1, 2, 3]: List Rat).map (x => x / 3) == [1 / 3, 2 / 3, 1]
test "7 / 2 at Rat is 3.5" := (7 / 2: Rat) == 3.5
test "7 / 2 at Nat still rounds down" := 7 / 2 == 3
test "dividing by zero gives zero" := (5 / 0: Rat) == 0

-- Decimals at `Rat` are exact.
test "0.1 + 0.2 == 0.3 at Rat" := (0.1 + 0.2: Rat) == 0.3
test "three quarters" := (0.75: Rat) == Rat.fraction 3 4
test "minus three quarters" := (-0.75: Rat) == Rat.fraction (-3) 4 ∧ (-0.75: Rat).num == -3
test "an exponent" := (1e-3: Rat).den == 1000 ∧ (1.5e2: Rat) == 150
test "trailing zeros" := (2.50: Rat) == 5 / 2 ∧ (2.0: Rat) == 2 ∧ (0.00: Rat) == 0
test "forty digits survive" :=
  (0.1234567890123456789012345678901234567890: Rat)
    == Rat.fraction 123456789012345678901234567890123456789 1000000000000000000000000000000000000000

-- A decimal next to a `Rat` operand is a `Rat`.
def plusHalf (r: Rat): Rat := r + 0.5

test "r + 0.5" := plusHalf 1 == 1.5

def belowAQuarter (r: Rat): Bool := r < 0.25

test "r < 0.25" := belowAQuarter 0.2 ∧ !belowAQuarter 0.25

theorem tenths: (0.1 + 0.2: Rat) = 0.3 := byComputing

-- With nothing saying its type, a decimal is still a `Float`.
test "a let with no type is a Float" := (let tenth := 0.1; (tenth: Float) == 0.1)
test "0.1 + 0.2 isn't 0.3 at Float" := !(0.1 + 0.2 == 0.3)

-- `Rat`s by value in a `Set`.
test "a Set of Rats" := ([0.5, 1 / 2, 2 / 4, 0.25]: List Rat).toSet.size == 2

-- Ring identities with numerals.
theorem square ∀ (x: Rat): (x + 1) * (x + 1) = x * x + 2 * x + 1 := algebra
