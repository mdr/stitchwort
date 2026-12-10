namespace Aoc.Year2026.Day08
import Std (Char, Fail, IO, List, Nat, Parse, Text)

def main(): {IO, Fail} () :=
  let parameters := Parameters.parse IO.readAll()
  IO.print "Part 1: ${solvePart1 parameters}"
  IO.print "Part 2: ${solvePart2 parameters}"

type Seed = { letters: List Char, long: 2 ≤ letters.length }

type Parameters = { seed: Seed, first: Nat, length: Nat }

def Parameters.parse (input: Text): {Fail} Parameters :=
  let (seed, start, length) := Parse.all input (() =>
    Parse.text "Seed: "
    let seed := Parse.takeWhile1 "a letter" Char.isAsciiLetter
    Parse.newline()
    Parse.text "Password start: "
    let start := Parse.nat()
    Parse.newline()
    Parse.text "Password length: "
    (seed, start, Parse.nat()))
  Fail.ensure (start >= 1) "the password starts at letter 1 or later"
  let letters := seed.toList
  if long: 2 ≤ letters.length then { seed = { letters, long }, first = start - 1, length }
  else Fail.fail "the seed needs at least two letters"

def partsBefore (offset: Nat): Nat := (Nat.sqrt (8 * offset + 1) - 1) / 2

theorem partsBeforeFit ∀ (offset: Nat): partsBefore offset * partsBefore offset + partsBefore offset ≤ 2 * offset :=
  Nat.triangleRootLe offset

def sourceOf (seedLength position: Nat): Nat :=
  let offset := position - seedLength
  let before := partsBefore offset
  2 * before - (offset - before * (before + 1) / 2)

theorem sourceBelow ∀ (seedLength position: Nat)
    (long: 2 ≤ seedLength)
    [auto outside: ¬(position < seedLength)]:
    sourceOf seedLength position < position :=
  let offset := position - seedLength
  let before := partsBefore offset
  let fit := partsBeforeFit offset
  let three := Nat.threeMulLeSquareAddTwo before
  let below: 2 * before - (offset - before * (before + 1) / 2) < position := arithmetic [fit, three, long, outside]
  below

def Seed.letterAt (seed: Seed) (position: Nat): Char
    decreasing position
:=
  if position < seed.letters.length then seed.letters.getLt position
  else
    seed.letterAt
      (sourceOf seed.letters.length position)
      [decreasing := sourceBelow seed.letters.length position seed.long]

def Parameters.farPassword (parameters: Parameters): Text :=
  parameters.first ..< parameters.first + parameters.length |> .map parameters.seed.letterAt |> Text.fromList

def solvePart1 (parameters: Parameters): Text := parameters.farPassword

def solvePart2 (parameters: Parameters): Text := { parameters | first = parameters.first + 100000000000000 }.farPassword
