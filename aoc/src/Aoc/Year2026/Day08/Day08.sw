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

theorem halfRootFits ∀ (offset root parts: Nat)
    (below: root * root ≤ 8 * offset + 1)
    (halved: parts * 2 ≤ root - 1):
    parts * parts + parts ≤ 2 * offset :=
  if some: 1 ≤ root then
    let squared := Nat.squareMono (2 * parts + 1) root (arithmetic [halved, some])
    let expanded: (2 * parts + 1) * (2 * parts + 1) = 4 * (parts * parts) + 4 * parts + 1 := algebra []
    arithmetic [squared, expanded, below]
  else
    let none: parts = 0 := arithmetic [halved, some]
    rewrite none then arithmetic []

theorem partsBeforeFit ∀ (offset: Nat): partsBefore offset * partsBefore offset + partsBefore offset ≤ 2 * offset :=
  halfRootFits offset
    (Nat.sqrt (8 * offset + 1))
    (partsBefore offset)
    (Nat.sqrtSquareLe (8 * offset + 1))
    (Nat.divMulLe (Nat.sqrt (8 * offset + 1) - 1) 2)

theorem threeBelowSquare ∀ (k: Nat): 3 * k ≤ k * k + 2 :=
  if big: 3 ≤ k then arithmetic [Nat.leMulRight 3 k k big]
  else if two: 2 ≤ k then arithmetic [Nat.leMulRight 2 k k two, big]
  else if one: 1 ≤ k then arithmetic [Nat.leMulRight 1 k k one, two]
  else arithmetic [one]

def sourceOf (seedLength position: Nat): Nat :=
  let offset := position - seedLength
  let before := partsBefore offset
  2 * before - (offset - before * (before + 1) / 2)

theorem sourceBelow ∀ (seedLength position: Nat)
    (long: 2 ≤ seedLength)
    (outside: seedLength ≤ position):
    sourceOf seedLength position < position :=
  let offset := position - seedLength
  let before := partsBefore offset
  let fit := partsBeforeFit offset
  let three := threeBelowSquare before
  let below: 2 * before - (offset - before * (before + 1) / 2) < position := arithmetic [fit, three, long, outside]
  below

def Seed.letterAt (seed: Seed) (position: Nat): Char
    decreasing position
:=
  if inside: position < seed.letters.length then seed.letters.getLt position
  else
    let below := sourceBelow seed.letters.length position seed.long (arithmetic [inside])
    seed.letterAt (sourceOf seed.letters.length position)

def Parameters.farPassword (parameters: Parameters): Text :=
  parameters.first ..< parameters.first + parameters.length |> .map parameters.seed.letterAt |> Text.fromList

def solvePart1 (parameters: Parameters): Text := parameters.farPassword

def solvePart2 (parameters: Parameters): Text := { parameters | first = parameters.first + 100000000000000 }.farPassword
