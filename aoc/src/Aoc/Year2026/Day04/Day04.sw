namespace Aoc.Year2026.Day04
import Std (Bool, Char, Fail, IO, List, Nat, Text)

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

def Barcode.column (barcode: Barcode) (length start: Nat): List Stripe :=
  [for (index, stripe) in barcode.withIndex, if index % length == start => stripe]

def Barcode.repeatsEvery (barcode: Barcode) (length: Nat): Bool := (0 ..< length).all (start =>
  (barcode.column length start).filterMap (match some | Seen color => color) |> .unique.length <= 1)

def Barcode.fewestInstructions (barcode: Barcode): Nat :=
  (1 ..= barcode.length).find barcode.repeatsEvery |> .getOrElse 0 -- only an empty barcode finds no length

def solvePart1 (barcodes: List Barcode): Nat := barcodes.sumBy .fewestInstructions

def solvePart2 (barcodes: List Barcode): Nat := Barcode.fewestInstructions barcodes.concat
