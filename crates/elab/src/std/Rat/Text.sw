--| Reading a `Rat` from text, and writing one to a fixed number of decimal places.

--| The non-negative number a text spells, as `3/4`, `0.75` or `5`: digits, or digits `/`
--| digits with a positive denominator, or digits `.` digits. Nothing else is read: no sign, no
--| spaces, no `.5` or `5.`, no `1/2/3`, no `1/0`, no `1.5/2`.
def Rat.ofUnsignedText (text: Text): Option Rat := match Text.splitList text '/' with
  | [top, bottom] =>
    match Text.toNat top, Text.toNat bottom with
      | Some n, Some d => if positive: 0 < d then Some (Rat.fraction n.toInt d [positive := positive]) else None
      | _, _ => None
  | [_] =>
    match Text.splitList text '.' with
      | [whole, fraction] =>
        match Text.toNat whole, Text.toNat fraction with
          | Some w, Some f =>
            let scale := Nat.pow 10 fraction.length
            if positive: 0 < scale then Some (Rat.fraction (w * scale + f).toInt scale [positive := positive]) else None
          | _, _ => None
      | [_] => Option.map (Text.toNat text) Rat.ofNat
      | _ => None
  | _ => None

--| The number a text spells, if it spells one: `Rat.ofText "3/4"`, `"0.75"` and `"-2"` are
--| `Some 3/4`, `Some 3/4` and `Some (-2)`. A fraction `n/d` has a positive `d`
--| (`"1/0"` is `None`) and a decimal has digits on both sides of the point, so `"1/2"`,
--| `"-0.75"` and `"1/1024"` are read and `".5"`, `"5."`, `"1e3"`, `" 1"` and `""` are
--| `None`. One leading `-` is allowed and a `+` isn't, as in `Text.toInt`. It reads back what
--| [`Rat.toText`] writes: `Rat.ofText (Rat.toText x) = Some x`.
def Rat.ofText (text: Text): Option Rat := match Text.toList text with
  | [] => None
  | [char, ..chars] =>
    if Nat.equal (Char.toNat char) 45 then Option.map (Rat.ofUnsignedText (MkText chars)) Rat.neg
    else Rat.ofUnsignedText text

--| `x` as a decimal with exactly `places` digits after the point, rounded to the nearest, a tie
--| going up towards +infinity as [`Rat.round`] does: `Rat.toDecimalText (1/3) 4` is `"0.3333"`,
--| `(2/3)` to 2 places is `"0.67"`, `(1/8)` to 2 places is `"0.13"` and `(-1/8)` to 2 places is
--| `"-0.12"`. A value that ends sooner is padded with zeros (`0.5` to 3 places is `"0.500"`),
--| and 0 places gives a whole number with no point. A negative value that rounds to zero gives
--| `"0.00"`, not `"-0.00"`. Unlike [`Rat.toText`], this rounds, so it doesn't read back as `x`.
def Rat.toDecimalText (x: Rat) (places: Nat): Text :=
  let scale := Nat.pow 10 places
  let scaled: Int := (2 * x.num * scale.toInt + x.den.toInt) / (2 * x.den.toInt)
  let magnitude := scaled.natAbs
  let sign := if scaled < 0 then "-" else ""
  let whole := Nat.toText (magnitude / scale)
  if Nat.equal places 0 then "${sign}${whole}"
  else "${sign}${whole}.${Text.padLeft (Nat.toText (magnitude % scale)) places '0'}"

test "rat: ofText reads fractions, decimals and whole numbers" :=
  Rat.ofText "3/4" == Some (Rat.fraction 3 4)
    ∧ Rat.ofText "-2" == Some (Rat.ofInt (-2))
    ∧ Rat.ofText "0.75" == Some (Rat.fraction 3 4)
    ∧ Rat.ofText "-0.75" == Some (Rat.fraction (-3) 4)
    ∧ Rat.ofText "1/1024" == Some (Rat.fraction 1 1024)
    ∧ Rat.ofText "6/4" == Some (Rat.fraction 3 2)
    ∧ Rat.ofText "-1/3" == Some (Rat.fraction (-1) 3)
    ∧ Rat.ofText "0.05" == Some (Rat.fraction 1 20)
    ∧ Rat.ofText "2.50" == Some (Rat.fraction 5 2)
    ∧ Rat.ofText "007" == Some (Rat.ofInt 7)
    ∧ Rat.ofText "-0" == Some Rat.zero
test "rat: ofText refuses what isn't a number" :=
  Rat.ofText "" == None
    ∧ Rat.ofText "-" == None
    ∧ Rat.ofText "+1" == None
    ∧ Rat.ofText "1/0" == None
    ∧ Rat.ofText ".5" == None
    ∧ Rat.ofText "5." == None
    ∧ Rat.ofText "1/2/3" == None
    ∧ Rat.ofText "1.5/2" == None
    ∧ Rat.ofText "1/-2" == None
    ∧ Rat.ofText "--1" == None
    ∧ Rat.ofText " 1" == None
    ∧ Rat.ofText "1e3" == None
    ∧ Rat.ofText "1.2.3" == None
-- The compiler's printer for goals and hovers (`rat_text` in `crates/core/src/pretty.rs`)
-- has this table too (`rat_text_agrees_with_std` in `crates/core/tests/it/pretty.rs`).
test "rat: toText of a spread of values" :=
  Rat.toText Rat.zero == "0"
    ∧ Rat.toText (Rat.ofInt 5) == "5"
    ∧ Rat.toText (Rat.ofInt (-7)) == "-7"
    ∧ Rat.toText (Rat.fraction 3 4) == "0.75"
    ∧ Rat.toText (Rat.fraction (-3) 4) == "-0.75"
    ∧ Rat.toText (Rat.fraction 1 2) == "0.5"
    ∧ Rat.toText (Rat.fraction (-1) 2) == "-0.5"
    ∧ Rat.toText (Rat.fraction 5 2) == "2.5"
    ∧ Rat.toText (Rat.fraction 1 1024) == "0.0009765625"
    ∧ Rat.toText (Rat.fraction 1 20) == "0.05"
    ∧ Rat.toText (Rat.fraction 1001 1000) == "1.001"
    ∧ Rat.toText (Rat.fraction 1 3) == "1/3"
    ∧ Rat.toText (Rat.fraction (-1) 3) == "-1/3"
    ∧ Rat.toText (Rat.fraction 22 7) == "22/7"
test "rat: ofText reads back toText" :=
  [
    Rat.zero,
    Rat.one,
    Rat.ofInt (-7),
    Rat.ofInt 1000000,
    Rat.fraction 1 2,
    Rat.fraction (-1) 2,
    Rat.fraction 3 4,
    Rat.fraction (-3) 4,
    Rat.fraction 1 3,
    Rat.fraction (-1) 3,
    Rat.fraction 22 7,
    Rat.fraction (-355) 113,
    Rat.fraction 1 20,
    Rat.fraction (-1) 100,
    Rat.fraction 1001 1000,
    Rat.fraction 1 1024,
    Rat.fraction (-1) 1024,
    Rat.fraction 123456789 1000,
    Rat.fraction 1 1000000007
  ].all
    (x => Rat.ofText (Rat.toText x) == Some x)
test "rat: toDecimalText rounds to the places" :=
  Rat.toDecimalText (Rat.fraction 1 3) 4 == "0.3333"
    ∧ Rat.toDecimalText (Rat.fraction 2 3) 2 == "0.67"
    ∧ Rat.toDecimalText (Rat.fraction (-2) 3) 2 == "-0.67"
    ∧ Rat.toDecimalText (Rat.fraction 1 2) 3 == "0.500"
    ∧ Rat.toDecimalText (Rat.ofInt 5) 2 == "5.00"
    ∧ Rat.toDecimalText (Rat.fraction 22 7) 5 == "3.14286"
    ∧ Rat.toDecimalText (Rat.fraction 1 20) 1 == "0.1"
    ∧ Rat.toDecimalText (Rat.fraction 1 200) 2 == "0.01"
test "rat: toDecimalText ties go up" :=
  Rat.toDecimalText (Rat.fraction 1 8) 2 == "0.13"
    ∧ Rat.toDecimalText (Rat.fraction (-1) 8) 2 == "-0.12"
    ∧ Rat.toDecimalText (Rat.fraction 5 2) 0 == "3"
    ∧ Rat.toDecimalText (Rat.fraction (-5) 2) 0 == "-2"
test "rat: toDecimalText at no places and near zero" :=
  Rat.toDecimalText (Rat.fraction 7 3) 0 == "2"
    ∧ Rat.toDecimalText (Rat.fraction (-1) 1000) 2 == "0.00"
    ∧ Rat.toDecimalText (Rat.fraction 999 1000) 2 == "1.00"
    ∧ Rat.toDecimalText (Rat.fraction (-1999) 1000) 2 == "-2.00"
