-- Cells, formulas and values as text.
namespace Sheet
import Std (Nat, Rat, Show, Text)

def letters: Text := "ABCDEFGHIJKLMNOPQRSTUVWXYZ"

--| The name of a column: A to Z, then AA, AB and so on.
def columnName (column: Nat): Text
    decreasing column
:=
  let letter := (letters.getOr (column % 26) 'A').toText
  if column < 26 then letter else columnName (column / 26 - 1) ++ letter

instance Cell.instShow: Show Cell := Show.fromText (cell => "${columnName cell.column}${cell.row + 1}")

instance Range.instShow: Show Range := Show.fromText (range => "${range.first}:${range.last}")

instance Decimal.instShow: Show Decimal := Show.fromText (decimal =>
  let scale := Nat.pow 10 decimal.places
  if decimal.places == 0 then "${decimal.digits}"
  else "${decimal.digits / scale}.${(decimal.digits % scale).toText.padLeft decimal.places '0'}")

def Operator.symbol: Operator → Text
  | Plus => "+"
  | Minus => "-"
  | Times => "*"
  | DividedBy => "/"
  | Equals => "="
  | Differs => "<>"
  | Below => "<"
  | AtMost => "<="
  | Above => ">"
  | AtLeast => ">="

def Summary.name: Summary → Text
  | Sum => "sum"
  | Min => "min"
  | Max => "max"

--| How tightly a formula holds together: 0 for a comparison, 1 for a sum, 2
--| for a product, 3 for what never needs brackets.
def Operator.level: Operator → Nat
  | Plus | Minus => 1
  | Times | DividedBy => 2
  | _ => 0

def quoted (text: Text): Text := "\"${text.replace "\"" "\"\""}\""

--| A formula as text, in brackets if it holds together less tightly than `level`.
def Formula.textAt (formula: Formula) (level: Nat): Text := match formula with
  | Number decimal => "${decimal}"
  | Words text => quoted text
  | Ref cell => "${cell}"
  | Negate inner => "-" ++ inner.textAt 3
  | Binary operator left right =>
    let own := operator.level
    let leftLevel := if own == 0 then 1 else own
    let text := "${left.textAt leftLevel} ${operator.symbol} ${right.textAt (own + 1)}"
    if own < level then "(${text})" else text
  | If condition yes no => "if(${condition.textAt 0}, ${yes.textAt 0}, ${no.textAt 0})"
  | Summarise summary range => "${summary.name}(${range})"
  | Round inner places => "round(${inner.textAt 0}, ${places.textAt 0})"

instance Formula.instShow: Show Formula := Show.fromText (.textAt 0)

def Problem.code: Problem → Text
  | DividedByZero => "#DIV/0"
  | NotANumber => "#NUMBER"
  | NotATest => "#TEST"
  | NothingToCompare => "#EMPTY"
  | Circular => "#CIRCLE"

def Outcome.text: Outcome → Text
  | Ok Blank => ""
  | Ok (Amount number) => "${number}"
  | Ok (Phrase text) => text
  | Ok (Truth holds) => if holds then "TRUE" else "FALSE"
  | Err problem => problem.code

--| A number with exactly `places` places after the point.
def fixed (number: Rat) (places: Nat): Text :=
  let digits := (number * (Nat.pow 10 places).toRat).round
  let size: Decimal := { digits = digits.natAbs, places }
  if digits < 0 then "-${size}" else "${size}"

--| The outcome of `cell` in the format the sheet gives it.
def Sheet.shown (sheet: Sheet) (cell: Cell) (outcome: Outcome): Text := match outcome, sheet.formats.get cell with
  | Ok (Amount number), Some places => fixed number places
  | _, _ => outcome.text
