namespace Aoc.Year2026.Day04
import Std (Array, Bool, Char, Fail, IO, List, Nat, Text)

def main(): {IO, Fail} () :=
  let barcodes := IO.readAll() |> parseBarcodes
  IO.print "Part 1: ${solvePart1 barcodes}"
  IO.print "Part 2: ${solvePart2 barcodes}"

type Color = | Red | Orange | Yellow | Green | Blue | Violet

type Stripe = | Seen (color: Color) | Unreadable

type Barcode = List Stripe

def parseBarcodes (input: Text): {Fail} List Barcode := input.lines.map (.chars.map Stripe.fromLetter)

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
  | Exactly first, Exactly second => if first == second then Exactly first else Clash
  | _, _ => Clash

def Stripe.requirement: Stripe → Requirement
  | Seen color => Exactly color
  | Unreadable => AnyColor

def Requirement.repeatsEvery (requirements: List Requirement) (length: Nat): Bool :=
  def mergeFrom (instructions: Array Requirement) (index: Nat): (stripes: List Requirement) → Bool
    | [] => True
    | [stripe, ..stripes] =>
      let column := index % length
      match (instructions.getOr column AnyColor).merge stripe with
        | Clash => False
        | merged => mergeFrom (instructions.set column merged) (index + 1) stripes
  mergeFrom (Array.replicate length AnyColor) 0 requirements

def Barcode.fewestInstructions (barcode: Barcode): Nat :=
  let requirements := barcode.map .requirement
  (1 ..= barcode.length).find (Requirement.repeatsEvery requirements) |> .getOrElse 0 -- only an empty barcode finds no length

def solvePart1 (barcodes: List Barcode): Nat := barcodes.sumBy .fewestInstructions

def solvePart2 (barcodes: List Barcode): Nat := Barcode.fewestInstructions barcodes.concat
