--| Whole parts of a `Rat`, and its absolute value and sign: `Rat.floor`, `Rat.ceil`,
--| `Rat.trunc` and `Rat.round` give an `Int` (as `Float.floor` and the others give a
--| whole `Float`), by one `Int` division of the numerator by the positive denominator.

-- Whole parts

--| The largest whole number at most `x`: `Rat.floor 5/2` is `2`, `Rat.floor (-5/2)` is `-3`.
--| An `Int` division by a positive divisor rounds down, so this is `x.num / x.den`.
def Rat.floor (x: Rat): Int := x.num / x.den.toInt

--| The smallest whole number at least `x`: `Rat.ceil 5/2` is `3`, `Rat.ceil (-5/2)` is `-2`. It is
--| `-floor (-x)`.
def Rat.ceil (x: Rat): Int := 0 - (0 - x.num) / x.den.toInt

--| `x` with its fraction dropped, towards zero: `Rat.trunc 5/2` is `2`, `Rat.trunc (-5/2)` is `-2`.
def Rat.trunc (x: Rat): Int := Int.tdiv x.num x.den.toInt

--| The whole number nearest `x`, a tie going up towards +infinity as `Float.round` (JS's
--| `Math.round`) does: `Rat.round 5/2` is `3`, `Rat.round (-5/2)` is `-2`, `Rat.round 7/3` is `2`.
--| It is `floor (x + 1/2)`, computed as `(2 * num + den) / (2 * den)`.
def Rat.round (x: Rat): Int := (2 * x.num + x.den.toInt) / (2 * x.den.toInt)

--| `x` without its sign: `Rat.abs (-3/4)` is `3/4`.
def Rat.abs (x: Rat): Rat := {
  num = x.num.abs,
  den = x.den,
  denPos = x.denPos,
  reduced = rewrite Int.absNatAbs x.num, Int.natAbsToInt x.num.natAbs then x.reduced
}

--| The sign of `x` as an `Int`, as `Int.sign`: `-1`, `0` or `1`.
def Rat.sign (x: Rat): Int := x.num.sign

-- What the whole parts say

--| Dividing `n` by a positive `d` rounds down: `n / d` times `d` is at most `n`, and `n` is
--| less than one more times `d`.
--|
--| Proof idea: `d * (n / d) + n % d = n` with `0 ≤ n % d < d`.
theorem Rat.divBounds ∀ (n: Int) (d: Nat)
    (positive: 0 < d):
    n / d.toInt * d.toInt ≤ n ∧ n < (n / d.toInt + 1) * d.toInt :=
  let nonzero: d.toInt ≠ 0 := arithmetic
  let split := Int.divAddMod n d.toInt
  let low := Int.modNonneg n d.toInt [ok := nonzero]
  let high := Int.modLtAbs n d.toInt [ok := nonzero]
  let first: n / d.toInt * d.toInt = d.toInt * (n / d.toInt) := algebra
  let second: (n / d.toInt + 1) * d.toInt = d.toInt * (n / d.toInt) + d.toInt := algebra
  Both (arithmetic) (arithmetic)

--| `x.floor` times the denominator is at most the numerator.
theorem Rat.floorMulLe ∀ (x: Rat): x.floor * x.den.toInt ≤ x.num := And.left (Rat.divBounds x.num x.den x.denPos)

--| The numerator is less than the denominator times one more than `x.floor`.
theorem Rat.numLtFloorSucc ∀ (x: Rat): x.num < (x.floor + 1) * x.den.toInt :=
  And.right (Rat.divBounds x.num x.den x.denPos)

--| `x.floor` is at most `x`: `Rat.ofInt x.floor ≤ x`.
theorem Rat.floorLe ∀ (x: Rat): Rat.ofInt x.floor ≤ x :=
  Int.compareOfLe (x.floor * x.den.toInt) (x.num * 1) (arithmetic [Rat.floorMulLe x])

--| `x` is less than one more than `x.floor`: `x < Rat.ofInt (x.floor + 1)`.
theorem Rat.ltFloorSucc ∀ (x: Rat): x < Rat.ofInt (x.floor + 1) :=
  Int.compareOfLess (x.num * 1) ((x.floor + 1) * x.den.toInt) (arithmetic [Rat.numLtFloorSucc x])

--| `x` is at most `x.ceil`, and one less than `x.ceil` is below `x`, each as numerators over the
--| denominator.
theorem Rat.ceilMul ∀ (x: Rat): x.num ≤ x.ceil * x.den.toInt ∧ (x.ceil - 1) * x.den.toInt < x.num :=
  let bounds := Rat.divBounds (0 - x.num) x.den x.denPos
  let first: (0 - (0 - x.num) / x.den.toInt) * x.den.toInt = 0 - (0 - x.num) / x.den.toInt * x.den.toInt := algebra
  let second: (0 - (0 - x.num) / x.den.toInt - 1) * x.den.toInt = 0 - ((0 - x.num) / x.den.toInt + 1) * x.den.toInt :=
    algebra
  Both (arithmetic [And.left bounds]) (arithmetic [And.right bounds])

--| `x` is at most `x.ceil`: `x ≤ Rat.ofInt x.ceil`.
theorem Rat.leCeil ∀ (x: Rat): x ≤ Rat.ofInt x.ceil :=
  Int.compareOfLe (x.num * 1) (x.ceil * x.den.toInt) (arithmetic [And.left (Rat.ceilMul x)])

--| One less than `x.ceil` is below `x`: `Rat.ofInt (x.ceil - 1) < x`.
theorem Rat.ceilPredLt ∀ (x: Rat): Rat.ofInt (x.ceil - 1) < x :=
  Int.compareOfLess ((x.ceil - 1) * x.den.toInt) (x.num * 1) (arithmetic [And.right (Rat.ceilMul x)])

--| `|x|` is not negative: `0 ≤ Rat.abs x`.
theorem Rat.absNonneg ∀ (x: Rat): Rat.zero ≤ Rat.abs x :=
  Int.compareOfLe (0 * x.den.toInt) (x.num.abs * 1) (arithmetic [Int.absNonneg x.num])

--| `|-x|` is `|x|`.
theorem Rat.absNeg ∀ (x: Rat): Rat.abs (Rat.neg x) = Rat.abs x :=
  Rat.ext
    (Rat.abs (Rat.neg x))
    (Rat.abs x)
    (calc (0 - x.num).abs
      _ = (0 - x.num).natAbs.toInt := Int.absNatAbs (0 - x.num)
      _ = x.num.natAbs.toInt := Eq.cong Nat.toInt (Int.natAbsNegate x.num)
      _ = x.num.abs := (Int.absNatAbs x.num).flipped)
    byComputing

test "rat: floor, ceil, trunc and round" :=
  Rat.floor (Rat.fraction 5 2) == 2
    ∧ Rat.floor (Rat.fraction (-5) 2) == -3
    ∧ Rat.ceil (Rat.fraction 5 2) == 3
    ∧ Rat.ceil (Rat.fraction (-5) 2) == -2
    ∧ Rat.trunc (Rat.fraction 5 2) == 2
    ∧ Rat.trunc (Rat.fraction (-5) 2) == -2
    ∧ Rat.round (Rat.fraction 5 2) == 3
    ∧ Rat.round (Rat.fraction (-5) 2) == -2
    ∧ Rat.round (Rat.fraction 7 3) == 2
    ∧ Rat.round (Rat.fraction (-7) 3) == -2
test "rat: whole numbers stay put" :=
  Rat.floor (Rat.ofInt (-4)) == -4
    ∧ Rat.ceil (Rat.ofInt (-4)) == -4
    ∧ Rat.trunc (Rat.ofInt (-4)) == -4
    ∧ Rat.round (Rat.ofInt (-4)) == -4
    ∧ Rat.floor Rat.zero == 0
    ∧ Rat.round Rat.zero == 0
test "rat: round matches Float.round on halves" :=
  Rat.round (Rat.fraction (-1) 2) == 0 ∧ Rat.round (Rat.fraction 1 2) == 1 ∧ Rat.round (Rat.fraction (-3) 2) == -1
test "rat: abs and sign" :=
  Rat.abs (Rat.fraction (-3) 4) == Rat.fraction 3 4
    ∧ Rat.abs (Rat.fraction 3 4) == Rat.fraction 3 4
    ∧ Rat.abs Rat.zero == Rat.zero
    ∧ Rat.sign (Rat.fraction (-3) 4) == -1
    ∧ Rat.sign Rat.zero == 0
    ∧ Rat.sign (Rat.fraction 3 4) == 1
