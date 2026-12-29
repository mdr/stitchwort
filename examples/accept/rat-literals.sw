-- expect-warning: L-LITERAL-DIVISION
-- Numerals, decimals and `/` where a `Rat` is expected
-- (docs/proposals/rat-literals.md §3-§5): a whole numeral is that number, a
-- decimal is that fraction exactly (read from its digits, never through a
-- double), and `/` is exact division. With nothing saying the type, a
-- numeral is a `Nat` and a decimal a `Rat` (D4004).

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

-- A `Rat` whose decimal form ends prints as that decimal, in full, and reads
-- back as the same `Rat` (D4005); a whole number prints as itself, any other
-- as `n/d`.
test "a sum shows as a decimal" := "${(0.1 + 0.2: Rat)}" == "0.3"
test "decimals show in full" :=
  "${(2.5: Rat)}" == "2.5" ∧ "${(-0.75: Rat)}" == "-0.75" ∧ "${(0.125: Rat)}" == "0.125" ∧ "${(2.50: Rat)}" == "2.5"
test "a quotient shows as a decimal or a fraction" :=
  "${(1 / 8: Rat)}" == "0.125" ∧ "${(1 / 3: Rat)}" == "1/3" ∧ "${(-1 / 3: Rat)}" == "-1/3" ∧ "${(10 / 2: Rat)}" == "5"
test "what shows as a decimal reads back as the same Rat" :=
  ([0.3, 2.5, -0.75, 0.125, 0.05, -0.01, 1.001, 0.0009765625, 5, 0]: List Rat).map Rat.toText
    == ["0.3", "2.5", "-0.75", "0.125", "0.05", "-0.01", "1.001", "0.0009765625", "5", "0"]

-- A decimal next to a `Rat` operand is a `Rat`.
def plusHalf (r: Rat): Rat := r + 0.5

test "r + 0.5" := plusHalf 1 == 1.5

def belowAQuarter (r: Rat): Bool := r < 0.25

test "r < 0.25" := belowAQuarter 0.2 ∧ !belowAQuarter 0.25

theorem tenths: (0.1 + 0.2: Rat) = 0.3 := byComputing

-- A decimal waits for its type: a later use decides it, and with nothing
-- saying, it is a `Rat`. Anything `Float` in sight makes it a `Float`.
test "a let used as a Float is a Float" := (let tenth := 0.1; (tenth: Float) == 0.1)
test "0.1 + 0.2 is 0.3 with nothing said" := 0.1 + 0.2 == 0.3
test "0.1 + 0.2 isn't 0.3 at Float" := !((0.1 + 0.2: Float) == 0.3)
test "a let with no type is a Rat" := (let tenth := 0.1; tenth + 0.2 == 0.3)
test "an exponent is a Rat too" := 1e-3 == 0.001 ∧ (1e-3).den == 1000
test "a Float function's argument is a Float" := Float.sqrt 4.0 * 0.5 == 1.0
test "a let passed to a Float function is a Float" := (let h := 0.25; Float.sqrt h) == 0.5

theorem tenthsUnsaid: 0.1 + 0.2 = 0.3 := byComputing

def addHalf (r: Rat): Rat :=
  let h := 0.5
  r + h

def addHalfFloat (x: Float): Float :=
  let h := 0.5
  x + h

test "let-bound decimals follow their use" := addHalf 1 == 1.5 ∧ addHalfFloat 1.0 == 1.5

-- A numeral and a decimal waiting on one type: the decimal's default wins.
test "a numeral and a decimal default together" := (let a := 1; let b := 0.5; a + b) == 1.5
test "a negative decimal next to a Rat" := (let r: Rat := 2; r * -0.5) == -1

-- A method on a decimal, and on a `let`-bound one, is `Rat`'s.
test "methods on decimals" := (2.5).den == 2 ∧ (let x := 2.5; x.num) == 5

-- `Rat`s by value in a `Set`.
test "a Set of Rats" := ([0.5, 1 / 2, 2 / 4, 0.25]: List Rat).toSet.size == 2

-- Ring identities with numerals.
theorem square ∀ (x: Rat): (x + 1) * (x + 1) = x * x + 2 * x + 1 := algebra

-- Whole parts, absolute value and sign, written with decimals.
test "floor and ceil of a decimal" :=
  (2.5).floor == 2 ∧ (-2.5).floor == -3 ∧ (2.5).ceil == 3 ∧ (-2.5).ceil == -2 ∧ (2.0).floor == 2
test "trunc of a decimal" := (2.5).trunc == 2 ∧ (-2.5).trunc == -2
test "round of a decimal, a half going up" :=
  (2.5).round == 3 ∧ (-2.5).round == -2 ∧ (2.4).round == 2 ∧ (-2.6).round == -3 ∧ (0.5).round == 1
test "round agrees with Float.round on the same numbers" :=
  ([2.5, -2.5, 0.4, -0.5, 1.5, -1.5, 3.7, -3.7]: List Float).all (d =>
    (Float.toRat d).map Rat.round == Float.toInt (Float.round d))
test "abs and sign of a decimal" :=
  (-2.5).abs == 2.5 ∧ (2.5).abs == 2.5 ∧ (-0.75).abs == 0.75 ∧ (-2.5).sign == -1 ∧ (0.0).sign == 0 ∧ (0.1).sign == 1

-- Reading and writing a `Rat` as text.
test "ofText" := Rat.ofText "0.75" == Some 0.75 ∧ Rat.ofText "-0.75" == Some (-0.75) ∧ Rat.ofText "3/4" == Some 0.75
test "ofText reads back toText" := [0.75, -0.75, 1 / 3, 5, 0.0009765625].all (x => Rat.ofText x.toText == Some x)
test "toDecimalText" :=
  (1 / 3: Rat).toDecimalText 4 == "0.3333" ∧ (2.5: Rat).toDecimalText 0 == "3" ∧ (0.125: Rat).toDecimalText 2 == "0.13"

-- Between `Rat` and `Float`: a double is its exact value, with no rounding.
test "Float.toRat 0.1 is not 1/10" :=
  Float.toRat (0.1: Float) == Some (Rat.fraction 3602879701896397 36028797018963968)
    ∧ Float.toRat (0.1: Float) != Some (1 / 10)
    ∧ Float.toRat (0.5: Float) == Some (1 / 2)
test "Float.toRat has no value for the NaN or an infinity" :=
  Float.toRat Float.nan == None ∧ Float.toRat Float.infinity == None
test "Rat.toFloat rounds to the nearest double" :=
  Rat.toFloat (1 / 10) == (0.1: Float) ∧ Rat.toFloat 0.5 == (0.5: Float) ∧ Rat.toFloat (1 / 3) == (1.0 / 3.0: Float)
