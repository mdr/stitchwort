--| Between `Rat` and `Float`: every finite double is a rational ([`Float.toRat`]), and a rational
--| is rounded to the nearest double ([`Rat.toFloat`]). They are here, not in std/Float or
--| std/Rat/Rat.sw, because `Rat` needs `Float` for decimal literals, so `Float` can't use `Rat`.

--| The exact value of the double `x`, `None` for the NaN and the two infinities. Every finite
--| double is a whole number of units of 2^-1074, so it is a rational with a power of two for
--| its denominator, and nothing is rounded: `Float.toRat 0.1` is `3602879701896397/36028797018963968`
--| (the double nearest 0.1 is a little above it, not 1/10), and `Float.toRat 0.5` is `1/2`.
--| Both zeros give `0`. [`Rat.toFloat`] goes back.
def Float.toRat (x: Float): Option Rat :=
  if Float.isFinite x then
    let scale := Float.Model.pow2 1074
    if positive: 0 < scale then Some (Rat.fraction (Float.Model.units x.bits) scale [positive := positive]) else None
  else None

--| The double nearest `x`, a tie going to the one with an even last bit, as every arithmetic
--| operation on doubles rounds (`Float.Model.roundRatio`): `Rat.toFloat (1/2)` is `0.5`,
--| `Rat.toFloat (1/10)` is the double `0.1`, which is not 1/10 (`Float.toRat` of it is
--| `3602879701896397/36028797018963968`). A value past the largest double gives an infinity and
--| one too small to tell from 0 gives a zero, with `x`'s sign. So for a double `y` that isn't the
--| NaN or infinite, `Float.toRat y` gives `Some x` with `Rat.toFloat x` the same double.
def Rat.toFloat (x: Rat): Float := Float.ofBits (Float.Model.roundRatio x.num x.den (scale := 0) (zeroSign := False))

test "convert: a double is its exact value" :=
  Float.toRat (Float.div (Float.ofInt 1) (Float.ofInt 2)) == Some (Rat.fraction 1 2)
    ∧ Float.toRat (Float.ofInt (-3)) == Some (Rat.ofInt (-3))
    ∧ Float.toRat (Float.ofInt 0) == Some Rat.zero
    ∧ Float.toRat (Float.ofInt 1000000) == Some (Rat.ofInt 1000000)
test "convert: 0.1 as a double is not 1/10" :=
  Float.toRat (Float.div (Float.ofInt 1) (Float.ofInt 10)) == Some (Rat.fraction 3602879701896397 36028797018963968)
test "convert: the NaN and the infinities have no value" :=
  Float.toRat Float.nan == None ∧ Float.toRat Float.infinity == None ∧ Float.toRat (Float.neg Float.infinity) == None
test "convert: a rational to the nearest double" :=
  Rat.toFloat (Rat.fraction 1 2) == Float.div (Float.ofInt 1) (Float.ofInt 2)
    ∧ Rat.toFloat (Rat.fraction 1 10) == Float.div (Float.ofInt 1) (Float.ofInt 10)
    ∧ Rat.toFloat (Rat.fraction (-7) 3) == Float.div (Float.ofInt (-7)) (Float.ofInt 3)
    ∧ Rat.toFloat (Rat.ofInt 12345) == Float.ofInt 12345
    ∧ Rat.toFloat Rat.zero == Float.ofInt 0
test "convert: a double goes to a Rat and back" :=
  [
    Float.div (Float.ofInt 1) (Float.ofInt 10),
    Float.div (Float.ofInt (-22)) (Float.ofInt 7),
    Float.ofInt 123456789,
    Float.div (Float.ofInt 1) (Float.ofInt 3),
    Float.sqrt (Float.ofInt 2)
  ].all
    (y =>
      match Float.toRat y with
        | Some r => Rat.toFloat r == y
        | None => False)
test "convert: out of range" :=
  Rat.toFloat (Rat.ofInt (Nat.pow 10 400).toInt) == Float.infinity
    ∧ Rat.toFloat (Rat.fraction 1 (Nat.pow 10 400)) == Float.ofInt 0
