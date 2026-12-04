namespace Aoc.Year2026.Day04
import Std (Array, Bool, Char, Fail, Finite, IO, List, Nat, NonEmptyList, Text)

def main(): {IO, Fail} () :=
  let barcodes := IO.readAll() |> parseBarcodes
  IO.print "Part 1: ${solvePart1 barcodes}"
  IO.print "Part 2: ${solvePart2 barcodes}"

type Color = | Red | Orange | Yellow | Green | Blue | Violet

type Stripe = | Seen (color: Color) | Unreadable

type Barcode = NonEmptyList Stripe

def parseBarcodes (input: Text): {Fail} NonEmptyList Barcode := match input.lines.map Barcode.parse |> .nonEmpty with
  | Some barcodes => barcodes
  | None => Fail.fail "there are no barcodes"

def Barcode.parse (line: Text): {Fail} Barcode := match line.chars.map Stripe.fromLetter |> .nonEmpty with
  | Some barcode => barcode
  | None => Fail.fail "a barcode has at least one stripe"

--| The barcodes one after another, as one barcode.
def Barcode.join (barcodes: NonEmptyList Barcode): Barcode :=
  { head = barcodes.head.head, tail = barcodes.head.tail ++ barcodes.tail.flatMap .toList }

def Stripe.fromLetter: Char → {Fail} Stripe
  | 'r' => Seen Red
  | 'o' => Seen Orange
  | 'y' => Seen Yellow
  | 'g' => Seen Green
  | 'b' => Seen Blue
  | 'v' => Seen Violet
  | '?' => Unreadable
  | letter => Fail.fail "a barcode is colour letters (roygbv) or '?', not '${letter}'"

type Requirement = | AnyColor | Exactly (color: Color) | Clash

def Requirement.merge: Requirement → Requirement → Requirement
  | AnyColor, other => other
  | other, AnyColor => other
  | Exactly color, Exactly color => Exactly color
  | _, _ => Clash

def Stripe.requirement: Stripe → Requirement
  | Seen color => Exactly color
  | Unreadable => AnyColor

def printableIn (requirements: NonEmptyList Requirement) (length: Nat): Bool :=
  def mergeFrom (instructions: Array Requirement) (index: Nat): (stripes: List Requirement) → Bool
    | [] => True
    | [stripe, ..stripes] =>
      let column := index % length
      match (instructions.getOr column AnyColor).merge stripe with
        | Clash => False
        | merged => mergeFrom (instructions.set column merged) (index + 1) stripes
  mergeFrom (Array.replicate length AnyColor) 0 requirements.toList

--| Each instruction paints one colour, so the search starts at the number of colours the barcode
--| shows.
def Barcode.fewestInstructions (barcode: Barcode): Nat :=
  let requirements := barcode.map .requirement
  (barcode.fewestPossible ..< barcode.length).find (printableIn requirements) |> .getOrElse barcode.length

--| The colours the barcode shows.
def Barcode.colors (barcode: Barcode): List Color := Finite.all.filter barcode.shows

def Barcode.shows (barcode: Barcode) (color: Color): Bool := barcode.any (.shows color)

def Stripe.shows (stripe: Stripe) (color: Color): Bool := stripe == Seen color

--| No fewer instructions could print the barcode: at least one, and one for each colour it shows.
def Barcode.fewestPossible (barcode: Barcode): Nat := Nat.max 1 barcode.colors.length

def solvePart1: (barcodes: NonEmptyList Barcode) → Nat := .sumBy .fewestInstructions

def solvePart2 (barcodes: NonEmptyList Barcode): Nat := Barcode.join barcodes |> .fewestInstructions
