-- What is proved about the names of cells: a printed one reads back.
namespace Sheet.Names
import Sheet (..)
import Sheet.Read (cell, columnOf)
import Std (Char, Eq, List, Nat, Option, Parse, Text)

theorem runsMark ∀ (next: Parse.Mark Char → {Parse Char} a) (read rest: List Char) (value: a)
    (runs: ∀ (mark: Parse.Mark Char) => Parse.Runs (() => next mark) read rest value):
    Parse.Runs (() => next (Parse.mark())) read rest value :=
  state restIs leftIs => runs state.at state restIs leftIs

theorem declinesMark ∀ (next: Parse.Mark Char → {Parse Char} a) (input: List Char)
    (declines: ∀ (mark: Parse.Mark Char) => Parse.Declines (() => next mark) input):
    Parse.Declines (() => next (Parse.mark())) input :=
  state restIs leftIs => declines state.at state restIs leftIs

theorem runsEnsure ∀ (at: Parse.Mark Char) (ok: Bool) (message: Text) (rest: List Char)
    (holds: ok = True):
    Parse.Runs (() => Parse.ensureAt at ok message) [] rest () :=
  rewrite holds then Parse.runsPure () rest

theorem runsAs ∀ [value wanted: a] (parser: () → {Parse Char} a) (read rest: List Char)
    (runs: Parse.Runs parser read rest value)
    (same: value = wanted):
    Parse.Runs parser read rest wanted :=
  rewrite same.flipped then runs

def letter (place: Nat): Char := letters.getOr place 'A'

theorem letterValue ∀ (place: Nat)
    (small: place < 26):
    (letter place).toNat = 65 + place ∧ (letter place).isAsciiUppercase = True :=
  match place with
    | 0 |
        1 |
        2 |
        3 |
        4 |
        5 |
        6 |
        7 |
        8 |
        9 |
        10 |
        11 |
        12 |
        13 |
        14 |
        15 |
        16 |
        17 |
        18 |
        19 |
        20 |
        21 |
        22 |
        23 |
        24 |
        25 => (byComputing, byComputing)
    | _ => arithmetic

def value (letters: List Char): Nat := letters.foldLeft 0 (column letter => column * 26 + (letter.toNat - 64))

theorem nameReads ∀ (column: Nat):
    value (columnName column).toList = column + 1
      ∧ (columnName column).toList.all .isAsciiUppercase = True
      ∧ (columnName column).toList ≠ []
    decreasing column
:=
  rewrite columnName.unfold then
    let (number, upper) := letterValue (column % 26) arithmetic
    match small: column < 26 with
      | True => (arithmetic, (rewrite upper), cases)
      | False =>
        let (before, all, some) := nameReads (column / 26 - 1) [decreasing := arithmetic]
        let chars := (columnName (column / 26 - 1)).toList
        let last := letter (column % 26)
        (
          (rewrite (List.foldLeftAppend chars 0 [last] (column letter => column * 26 + (letter.toNat - 64)): value
                (chars ++ [last])
                = value chars * 26 + (last.toNat - 64)) then
            (arithmetic: value chars * 26 + (last.toNat - 64) = column + 1)),
          List.allAppendTrue chars [last] .isAsciiUppercase all (rewrite upper),
          empty =>
            let sizes := Eq.cong List.length empty
            rewrite List.lengthAppend at sizes then arithmetic
        )

theorem digitNotUpper ∀ (char: Char) (digit: char.isAsciiDigit = True): char.isAsciiUppercase = False := match char with
  | '0' | '1' | '2' | '3' | '4' | '5' | '6' | '7' | '8' | '9' => byComputing
  | _ => arithmetic

theorem digitsBack ∀ (number: Nat):
    Parse.digitsValue number.toText.toList = number ∧ number.toText.toList.all Parse.isDigit = True :=
  let all: number.toText.toList.all Parse.isDigit = True := Nat.toTextAllDigits number
  let read: number.toText.toNat = Some (Parse.digitsValue number.toText.toList) :=
    (Text.toNatDigits number.toText.toList).trans
      (match digits: number.toText.toList with
        | [] => (Nat.toTextNotEmpty number digits).impossible
        | [_, .._] => rewrite all)
  (Option.someInjective (read.flipped.trans (Text.toNatToText number)), all)

theorem noLetterInDigits ∀ (number: Nat) (more: List Char):
    (number.toText.toList ++ more).takeWhile .isAsciiUppercase = [] :=
  let all := Nat.toTextAllDigits number
  match digits: number.toText.toList with
    | [] => (Nat.toTextNotEmpty number digits).impossible
    | [first, ..others] =>
      let digit: first.isAsciiDigit = True := all.left
      rewrite digitNotUpper first digit

theorem digitNotLower ∀ (char: Char) (digit: char.isAsciiDigit = True): char.isAsciiLowercase = False := match char with
  | '0' | '1' | '2' | '3' | '4' | '5' | '6' | '7' | '8' | '9' => byComputing
  | _ => arithmetic

--| A capital letter isn't a digit, and isn't one of these.
theorem capital ∀ (char: Char)
    (upper: char.isAsciiUppercase = True):
    Parse.isDigit char = False ∧ Parse.isSpace char = False ∧ (char == '"') = False ∧ (char == '-') = False :=
  let notDigit: Parse.isDigit char = False := match digit: char.isAsciiDigit with
    | False => byComputing
    | True =>
      match upper.flipped.trans (digitNotUpper char digit) with
        | ()
  match char with
    | ' ' | '\t' | '"' | '-' => (match upper with | ())
    | _ => (notDigit, arithmetic, arithmetic, arithmetic)

theorem cellReads ∀ (wanted: Cell) (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (stops: (blanks ++ rest).takeWhile Parse.isDigit = [])
    (clean: rest.takeWhile Parse.isSpace = []):
    Parse.Runs cell ("${wanted}".toList ++ blanks) rest wanted :=
  let name := (columnName wanted.column).toList
  let digits := (wanted.row + 1).toText.toList
  let (worth, upper, some) := nameReads wanted.column
  let (number, all) := digitsBack (wanted.row + 1)
  let found: Cell := { row = Parse.digitsValue digits - 1, column = columnOf (Text.fromList name) }
  let runs: Parse.Runs cell ((name ++ digits) ++ blanks) rest found :=
    Parse.runsBind
      (() => Parse.takeWhile1 "a cell" .isAsciiUppercase) _
      name
      (digits ++ blanks) _
      rest
      (Text.fromList name)
      found
      (rewrite List.appendAssoc)
      (Parse.runsTakeWhile1 "a cell" .isAsciiUppercase name _ some upper
        (rewrite List.appendAssoc then noLetterInDigits (wanted.row + 1) (blanks ++ rest)))
      (runsMark _ _ rest found (start =>
        Parse.runsBind Parse.nat _ digits blanks _ rest
          (Parse.digitsValue digits)
          found
          byComputing
          (Parse.runsNat digits (blanks ++ rest) (Nat.toTextNotEmpty _) all stops)
          (Parse.runsBind
            (() => Parse.ensureAt start (Parse.digitsValue digits > 0) "rows are counted from 1") _
            []
            blanks _
            rest
            ()
            found
            byComputing
            (runsEnsure start _ _ _ (arithmetic))
            (Parse.runsBind Parse.spaces _ blanks [] _ rest () found
              (rewrite List.appendNil)
              (Parse.runsSpaces blanks rest spaces clean)
              (Parse.runsPure found rest)))))
  runsAs cell _ rest runs
    (rewrite number then
      Eq.cong (column => { wanted | column }) (arithmetic: columnOf (Text.fromList name) = wanted.column))
