-- A number with places after its point reads back with the same digits and places.
namespace Sheet.Decimals
import Sheet (..)
import Sheet.Names (digitsBack)
import Sheet.Read (decimal)
import Std (Char, List, Nat, Option, Parse, Text)

theorem valueOfJoined ∀ (whole places: List Char):
    Parse.digitsValue (whole ++ places)
      = Parse.digitsValue whole * Nat.pow 10 places.length + Parse.digitsValue places :=
  let worth := (char: Char) => char.digitValue.getOrElse 0
  let split := Nat.fromDigitsAppend (whole.map worth) (places.map worth)
  rewrite <- List.mapAppend, List.lengthMap at split then split

theorem zeros ∀ (count: Nat) (digits: List Char):
    Parse.digitsValue (List.replicate count '0' ++ digits) = Parse.digitsValue digits :=
  match count with
    | Zero => byComputing
    | Succ more =>
      let first := valueOfJoined ['0'] (List.replicate more '0' ++ digits)
      first.trans (rewrite zeros more digits then arithmetic [(byComputing: Parse.digitsValue ['0'] = 0)])

theorem zerosAreDigits ∀ (count: Nat): (List.replicate count '0').all Parse.isDigit = True := match count with
  | Zero => byComputing
  | Succ more => rewrite zerosAreDigits more

theorem padded ∀ (number width: Nat)
    (some: 1 ≤ width)
    (fits: number < Nat.pow 10 width):
    (number.toText.padLeft width '0').toList.length = width
      ∧ (number.toText.padLeft width '0').toList.all Parse.isDigit = True
      ∧ Parse.digitsValue (number.toText.padLeft width '0').toList = number :=
  let (value, all) := digitsBack number
  let short: number.toText.toList.length ≤ width :=
    arithmetic [Nat.toTextLength number, Nat.digitsLengthLe number width some fits]
  let text: (number.toText.padLeft width '0').toList
    = List.replicate (width - number.toText.toList.length) '0' ++ number.toText.toList :=
    byComputing
  rewrite text then
    (
      (rewrite List.lengthAppend, List.lengthReplicate then arithmetic),
      List.allAppendTrue _ _ Parse.isDigit (zerosAreDigits _) all,
      (rewrite zeros then value)
    )

theorem valueRead ∀ (chars: List Char)
    (some: chars ≠ [])
    (all: chars.all Parse.isDigit = True):
    (Text.fromList chars).toNat = Some (Parse.digitsValue chars) :=
  (Text.toNatDigits chars).trans
    (match chars with
      | [] => (some byComputing).impossible
      | [_, .._] => rewrite all)

theorem pointReads ∀ (number: Decimal)
    (some: number.places ≠ 0) (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (stops: (blanks ++ rest).takeWhile Parse.isDigit = [])
    (clean: rest.takeWhile Parse.isSpace = []):
    Parse.Runs decimal ("${number}".toList ++ blanks) rest number :=
  let scale := Nat.pow 10 number.places
  let positive: 0 < scale := Nat.powSuccPos 9 number.places
  let whole := (number.digits / scale).toText.toList
  let places := ((number.digits % scale).toText.padLeft number.places '0').toList
  let (length, digits, value) :=
    padded (number.digits % scale) number.places arithmetic (Nat.modLess number.digits scale arithmetic)
  let (wholeValue, wholeDigits) := digitsBack (number.digits / scale)
  let text: "${number}".toList = whole ++ ['.'] ++ places := rewrite (arithmetic: (number.places == 0) = False)
  let made: Decimal :=
    { digits = (Text.fromList whole ++ Text.fromList places).toNat.getOrElse 0, places = (Text.fromList places).length }
  let same: made = number :=
    let joined: Text.fromList whole ++ Text.fromList places = Text.fromList (whole ++ places) := byComputing
    let notNone: whole ++ places ≠ [] := none =>
      let sizes: (whole ++ places).length = 0 := rewrite none
      rewrite List.lengthAppend, length at sizes then some arithmetic
    let read := valueRead (whole ++ places) notNone (List.allAppendTrue _ _ Parse.isDigit wholeDigits digits)
    let back: (Text.fromList whole ++ Text.fromList places).toNat.getOrElse 0 = number.digits :=
      rewrite joined, read, valueOfJoined whole places, wholeValue, value, length then
        (Nat.divModEq number.digits scale).flipped
    rewrite back, (length: (Text.fromList places).length = number.places)
  let runs: Parse.Runs decimal ((whole ++ ['.'] ++ places) ++ blanks) rest made :=
    Parse.runsBind
      (() => Parse.takeWhile1 "a number" Parse.isDigit) _
      whole
      (['.'] ++ places ++ blanks) _
      rest
      (Text.fromList whole)
      made
      (rewrite List.appendAssoc)
      (Parse.runsTakeWhile1 _ _ whole _ (Nat.toTextNotEmpty _) wholeDigits byComputing)
      (Parse.runsBind
        (() => Parse.optional (() => (Parse.char '.'; Parse.takeWhile1 "a digit" Parse.isDigit))) _
        (['.'] ++ places)
        blanks _
        rest
        (Some (Text.fromList places))
        made
        byComputing
        (Parse.runsOptional _ _ _ _
          (Parse.runsBind
            (() => Parse.char '.') _
            ['.']
            places _ _
            ()
            (Text.fromList places)
            byComputing
            (Parse.runsChar '.' _)
            (Parse.runsTakeWhile1 _ _ places _
              (none => (rewrite none at length then some length.flipped))
              digits
              stops)))
        (Parse.runsBind Parse.spaces _ blanks [] _ rest () made
          (rewrite List.appendNil)
          (Parse.runsSpaces blanks rest spaces clean)
          (Parse.runsPure made rest)))
  rewrite text then rewrite same at runs then runs
