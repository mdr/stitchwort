-- Reading a sheet: a cell a line, every mistake with its line and column.
namespace Sheet.Read
import Sheet (..)
import Std (Char, Fail, List, Map, Nat, NonEmptyList, Option, Parse, Text)

def symbol (text: Text): {Parse Char} () :=
  Parse.text text
  Parse.spaces()

def decimal(): {Parse Char} Decimal :=
  let whole := Parse.takeWhile1 "a number" Parse.isDigit
  let fraction := Parse.optional (() =>
    Parse.char '.'
    Parse.takeWhile1 "a digit" Parse.isDigit)
  let places := fraction.getOrElse ""
  Parse.spaces()
  { digits = (whole ++ places).toNat.getOrElse 0, places = places.length }

def columnOf (name: Text): Nat := name.toList.foldLeft 0 (column letter => column * 26 + (letter.toNat - 64)) - 1

def cell(): {Parse Char} Cell :=
  let column := Parse.takeWhile1 "a cell" .isAsciiUppercase
  let start := Parse.mark()
  let row := Parse.nat()
  Parse.ensureAt start (row > 0) "rows are counted from 1"
  Parse.spaces()
  { row = row - 1, column = columnOf column }

def words(): {Parse Char} Text :=
  Parse.char '"'
  let parts := Parse.sepBy1 (() => Parse.takeWhile (!= '"')) (() => Parse.text "\"\"")
  Parse.char '"'
  Parse.spaces()
  parts.toList.joinWith "\""

def range(): {Parse Char} Range :=
  let start := Parse.mark()
  let first := cell()
  symbol ":"
  let last := cell()
  Parse.ensureAt start
    (first.row <= last.row && first.column <= last.column)
    "a range goes from its top left to its bottom right"
  { first, last }

def call (formula: () → {Parse Char} Formula): {Parse Char} Formula :=
  let start := Parse.mark()
  let name := Parse.takeWhile1 "a function" .isAsciiLowercase
  Parse.spaces()
  let summary := [Sum, Min, Max].find (.name == name)
  Parse.ensureAt start (name == "if" || name == "round" || summary.isSome) "there is no function called '${name}'"
  symbol "("
  let result := match summary with
    | Some summary => Summarise summary range()
    | None if name == "round" =>
      let inner := formula()
      symbol ","
      Round inner formula()
    | None =>
      let condition := formula()
      symbol ","
      let yes := formula()
      symbol ","
      If condition yes formula()
  symbol ")"
  result

def operator (choices: NonEmptyList Operator): {Parse Char} (Formula → Formula → Formula) :=
  let found := Parse.pickBy choices .symbol
  Parse.spaces()
  Binary found

--| What never needs brackets; `formula` reads what is inside some.
def atom (formula: () → {Parse Char} Formula): {Parse Char} Formula := Parse.oneOf [
  () => Number decimal(),
  () => Words words(),
  () => Ref cell(),
  () => call formula,
  () =>
    symbol "("
    let inner := formula()
    symbol ")"
    inner
]

def signed (formula: () → {Parse Char} Formula): {Parse Char} Formula := Parse.recursive (signed =>
  Parse.oneOf [
    () =>
      symbol "-"
      Negate signed(),
    () => atom formula
  ])

def product (formula: () → {Parse Char} Formula): {Parse Char} Formula :=
  Parse.chainLeft (() => signed formula) (() => operator [Times, DividedBy])

def sum (formula: () → {Parse Char} Formula): {Parse Char} Formula :=
  Parse.chainLeft (() => product formula) (() => operator [Plus, Minus])

def comparison (formula: () → {Parse Char} Formula): {Parse Char} Formula :=
  let left := sum formula
  match Parse.optional (() => operator [AtMost, Differs, AtLeast, Below, Above, Equals]) with
    | Some join => join left (sum formula)
    | None => left

def formula(): {Parse Char} Formula := Parse.recursive comparison

--| A line of the file: `B2 = A1 / 3`, or `B2 : 2 = A1 / 3` to show two places.
type Assignment = { target: Cell, places: Option Nat, formula: Formula }

def assignment(): {Parse Char} Assignment :=
  Parse.spaces()
  let target := cell()
  let places := Parse.optional (() =>
    symbol ":"
    Parse.nat())
  Parse.spaces()
  symbol "="
  { target, places, formula = formula() }

--| A formula on its own, as `sheet set` takes it: `= 3`.
def newFormula(): {Parse Char} Formula :=
  Parse.spaces()
  symbol "="
  formula()

--| The sheet so far, the line each cell was given on, and the mistakes, newest first.
type Reading = { sheet: Sheet, givenOn: Map Cell Nat, mistakes: List Text }

def Reading.addLine (reading: Reading) (number: Nat) (line: Text): Reading :=
  def mistaken (message: Text): Reading := { reading | mistakes = ["line ${number}, ${message}", ..reading.mistakes] }
  if line.trim == "" || line.trim.startsWith "--" then reading
  else
    match Fail.toResult (() => Parse.line line assignment) with
      | Err message => mistaken message
      | Ok { target, places, formula } =>
        match reading.givenOn.get target with
          | Some earlier => mistaken "column 1: ${target} is already given on line ${earlier}"
          | None => { reading |
            sheet = {
              formulas = reading.sheet.formulas.insert target formula,
              formats = match places with
                | Some count => reading.sheet.formats.insert target count
                | None => reading.sheet.formats
            },
            givenOn = reading.givenOn.insert target number
          }

--| The sheet a text describes, or all its mistakes in the order of the lines.
def readSheet (text: Text): Result Sheet (List Text) :=
  let blank: Reading := { sheet = { formulas = Map.empty, formats = Map.empty }, givenOn = Map.empty, mistakes = [] }
  let reading := text.lines.withIndex.foldLeft blank (reading (index, line) => reading.addLine (index + 1) line)
  if reading.mistakes.isEmpty then Ok reading.sheet else Err reading.mistakes.reverse
