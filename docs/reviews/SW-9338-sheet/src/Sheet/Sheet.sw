-- The model: cells, formulas, and what a formula gives.
namespace Sheet
import Std (List, Map, Nat, Rat, Result, Text)

--| A place on the sheet, both counted from 0: `B3` is column 1, row 2.
type Cell = { row: Nat, column: Nat }

--| A number as it was written: its `digits`, the last `places` of them after
--| the point, so `12.50` is 1250 with 2 places.
type Decimal = { digits: Nat, places: Nat }

type Operator =
  | Plus
  | Minus
  | Times
  | DividedBy
  | Equals
  | Differs
  | Below
  | AtMost
  | Above
  | AtLeast

type Summary = | Sum | Min | Max

--| A block of cells, `A1:B9`, from its top left to its bottom right.
type Range = { first: Cell, last: Cell }

type Formula =
  | Number (value: Decimal)
  | Words (text: Text)
  | Ref (cell: Cell)
  | Negate (inner: Formula)
  | Binary (operator: Operator) (left: Formula) (right: Formula)
  | If (condition: Formula) (yes: Formula) (no: Formula)
  | Summarise (summary: Summary) (range: Range)
  | Round (inner: Formula) (places: Formula)

--| `formats` is how many places after the point a cell shows, where it says.
type Sheet = { formulas: Map Cell Formula, formats: Map Cell Nat }

--| The sheet with `formula` in `cell`, whatever was there.
def Sheet.put (sheet: Sheet) (cell: Cell) (formula: Formula): Sheet :=
  { sheet | formulas = sheet.formulas.insert cell formula }

--| What a cell holds once it is worked out. `Blank` is a cell nobody filled
--| in: 0 in a sum, and left out of a `sum`, `min` or `max`.
type Value =
  | Blank
  | Amount (number: Rat)
  | Phrase (text: Text)
  | Truth (holds: Bool)

type Problem =
  | DividedByZero
  | NotANumber
  | NotATest
  | NothingToCompare
  | Circular

type Outcome = Result Value Problem

def Decimal.value (decimal: Decimal): Rat := decimal.digits.toRat / (Nat.pow 10 decimal.places).toRat

def Range.cells (range: Range): List Cell :=
  [for row in range.first.row ..= range.last.row, column in range.first.column ..= range.last.column => { row, column }]

--| The cells a formula names, blank ones too.
def Formula.uses: Formula → List Cell
  | Number _ | Words _ => []
  | Ref cell => [cell]
  | Negate inner => inner.uses
  | Binary _ left right => left.uses ++ right.uses
  | If condition yes no => condition.uses ++ yes.uses ++ no.uses
  | Summarise _ range => range.cells
  | Round inner places => inner.uses ++ places.uses

def Value.number: Value → Result Rat Problem
  | Blank => Ok 0
  | Amount number => Ok number
  | Phrase _ | Truth _ => Err NotANumber

def Value.test: Value → Result Bool Problem
  | Truth holds => Ok holds
  | _ => Err NotATest

--| Two texts compare as in a dictionary, anything else as numbers.
def Value.compare (left right: Value): Result Ordering Problem := match left, right with
  | Phrase a, Phrase b => Ok (Ord.compare a b)
  | _, _ =>
    let a <- left.number
    let b <- right.number
    Ok (Ord.compare a b)

def Operator.apply (operator: Operator) (left right: Value): Outcome :=
  def numbers (work: Rat → Rat → Outcome): Outcome :=
    let a <- left.number
    let b <- right.number
    work a b
  def comparison (holds: Ordering → Bool): Outcome := (left.compare right).map (holds >> Truth)
  match operator with
    | Plus => numbers (a b => Ok (Amount (a + b)))
    | Minus => numbers (a b => Ok (Amount (a - b)))
    | Times => numbers (a b => Ok (Amount (a * b)))
    | DividedBy => numbers (a b => if b == 0 then Err DividedByZero else Ok (Amount (a / b)))
    | Equals => comparison (== Equal)
    | Differs => comparison (!= Equal)
    | Below => comparison (== Less)
    | AtMost => comparison (!= Greater)
    | Above => comparison (== Greater)
    | AtLeast => comparison (!= Less)

def Summary.of (summary: Summary) (values: List Value): Outcome :=
  let numbers <- Result.traverse (values.filter (!= Blank)) Value.number
  match summary with
    | Sum => Ok (Amount numbers.sum)
    | Min => numbers.minimum.map Amount |> .toResult NothingToCompare
    | Max => numbers.maximum.map Amount |> .toResult NothingToCompare

--| The nearest number with at most `places` places after the point.
def rounded (number: Rat) (places: Nat): Rat :=
  let scale := (Nat.pow 10 places).toRat
  (number * scale).round.toRat / scale

--| A value that can be a number of places: whole, and not below 0.
def Value.places (value: Value): Result Nat Problem :=
  let number <- value.number
  if number.den == 1 && number.num >= 0 then Ok number.num.natAbs else Err NotANumber

--| What a formula gives when `read` says what each cell holds.
def Formula.value (formula: Formula) (read: Cell → Outcome): Outcome := match formula with
  | Number decimal => Ok (Amount decimal.value)
  | Words text => Ok (Phrase text)
  | Ref cell => read cell
  | Negate inner =>
    let value <- inner.value read
    let number <- value.number
    Ok (Amount (-number))
  | Binary operator left right =>
    let a <- left.value read
    let b <- right.value read
    operator.apply a b
  | If condition yes no =>
    let value <- condition.value read
    let holds <- value.test
    if holds then yes.value read else no.value read
  | Summarise summary range =>
    let values <- Result.traverse range.cells read
    summary.of values
  | Round inner places =>
    let value <- inner.value read
    let number <- value.number
    let width <- places.value read
    let count <- width.places
    Ok (Amount (rounded number count))
