-- A parser of a number and blanks, and the proof that it reads them. The
-- last step is wrong: the value is off by one. How long until it's said?
import Std (Char, List, Nat, Parse, Text)

type Place = { row: Nat, name: Text }

def place(): {Parse Char} Place :=
  let name := Parse.takeWhile1 "a name" .isAsciiUppercase
  let row := Parse.nat()
  Parse.spaces()
  { row = row - 1, name }

theorem placeReads ∀ (wanted: Place) (name digits blanks rest: List Char)
    (upper: name.all .isAsciiUppercase = True)
    (some: name ≠ [])
    (numeric: digits.all Parse.isDigit = True)
    (digitsSome: digits ≠ [])
    (spaces: blanks.all Parse.isSpace = True)
    (stopsName: (digits ++ blanks ++ rest).takeWhile .isAsciiUppercase = [])
    (stops: (blanks ++ rest).takeWhile Parse.isDigit = [])
    (clean: rest.takeWhile Parse.isSpace = [])
    (result: ({ row = Parse.digitsValue digits, name = Text.fromList name }: Place) = wanted):
    Parse.Runs place (name ++ digits ++ blanks) rest wanted :=
  Parse.runsBind
    (() => Parse.takeWhile1 "a name" .isAsciiUppercase) _
    name
    (digits ++ blanks) _
    rest
    (Text.fromList name)
    wanted
    byComputing
    (Parse.runsTakeWhile1 "a name" .isAsciiUppercase name _ some upper (rewrite List.appendAssoc then stopsName))
    (Parse.runsBind Parse.nat _ digits blanks _ rest
      (Parse.digitsValue digits)
      wanted
      byComputing
      (Parse.runsNat digits (blanks ++ rest) digitsSome numeric stops)
      (Parse.runsBind Parse.spaces _ blanks [] _ rest () wanted
        (rewrite List.appendNil)
        (Parse.runsSpaces blanks rest spaces clean)
        (rewrite result.flipped then Parse.runsPure _ rest)))
