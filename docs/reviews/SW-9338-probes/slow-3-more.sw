-- As slow-rewrite-all.sw with 3 more steps before. The last step rewrites `wanted` by what it equals, and `wanted` is also in
-- `digits`, so the step is wrong. It is right with `result` turned round in a
-- lemma of its own (see `fast-rewrite-all.sw`). How long until it's said?
import Std (Char, List, Nat, Parse, Text)

type Place = { row: Nat, column: Nat }

def place(): {Parse Char} Place :=
  Parse.spaces()
  Parse.spaces()
  Parse.spaces()
  let row := Parse.nat()
  Parse.ensure (row > 0) "rows are counted from 1"
  Parse.spaces()
  { row = row - 1, column = 0 }

theorem placeReads ∀ (wanted: Place) (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (stops: (blanks ++ rest).takeWhile Parse.isDigit = [])
    (clean: rest.takeWhile Parse.isSpace = [])
    (all: (wanted.row + 1).toText.toList.all Parse.isDigit = True)
    (ensured: ∀ (rest: List Char) => Parse.Runs
      (() => Parse.ensure (Parse.digitsValue (wanted.row + 1).toText.toList > 0) "rows are counted from 1")
      []
      rest
      ())
    (noSpace: ((wanted.row + 1).toText.toList ++ blanks ++ rest).takeWhile Parse.isSpace = [])
    (result: ({ row = Parse.digitsValue (wanted.row + 1).toText.toList - 1, column = 0 }: Place) = wanted):
    Parse.Runs place ((wanted.row + 1).toText.toList ++ blanks) rest wanted :=
  let digits := (wanted.row + 1).toText.toList
  Parse.runsBind Parse.spaces _ []
    (digits ++ blanks) _
    rest
    ()
    wanted
    byComputing
    (Parse.runsSpaces [] _ byComputing (rewrite List.appendAssoc then noSpace))
    (Parse.runsBind Parse.spaces _ []
      (digits ++ blanks) _
      rest
      ()
      wanted
      byComputing
      (Parse.runsSpaces [] _ byComputing (rewrite List.appendAssoc then noSpace))
      (Parse.runsBind Parse.spaces _ []
        (digits ++ blanks) _
        rest
        ()
        wanted
        byComputing
        (Parse.runsSpaces [] _ byComputing (rewrite List.appendAssoc then noSpace))
        (Parse.runsBind Parse.nat _ digits blanks _ rest
          (Parse.digitsValue digits)
          wanted
          byComputing
          (Parse.runsNat digits (blanks ++ rest) (Nat.toTextNotEmpty _) all stops)
          (Parse.runsBind
            (() => Parse.ensure (Parse.digitsValue digits > 0) "rows are counted from 1") _
            []
            blanks _
            rest
            ()
            wanted
            byComputing
            (ensured _)
            (Parse.runsBind Parse.spaces _ blanks [] _ rest () wanted
              (rewrite List.appendNil)
              (Parse.runsSpaces blanks rest spaces clean)
              (rewrite result.flipped then Parse.runsPure _ rest))))))
