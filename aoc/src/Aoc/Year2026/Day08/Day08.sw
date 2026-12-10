namespace Aoc.Year2026.Day08
import Std (Char, Fail, IO, List, Nat, Parse, Text)

def main(): {IO, Fail} () :=
  let input := IO.readAll()
  IO.print "Part 1: ${solvePart1 input}"
  IO.print "Part 2: ${solvePart2 input}"

type Parameters = { seed: Text, start: Nat, length: Nat }

def Parameters.parse (input: Text): {Fail} Parameters := Parse.all input (() =>
  Parse.text "Seed: "
  let seed := Parse.takeWhile1 "a letter" Char.isAsciiLetter
  Parse.newline()
  Parse.text "Password start: "
  let start := Parse.nat()
  Parse.newline()
  Parse.text "Password length: "
  { seed, start, length = Parse.nat() })

def Parameters.end (parameters: Parameters): Nat := parameters.start + parameters.length - 1

type Extension = { letters: List Char, step: Nat }

def Extension.start (seed: List Char): Extension := { letters = seed, step = 1 }

def Extension.copied (extension: Extension): List Char :=
  extension.letters.drop (extension.step - 1) |> .take extension.step |> .reverse

def Extension.next (extension: Extension): Extension :=
  { letters = extension.letters ++ extension.copied, step = extension.step + 1 }

theorem Extension.copiesSome ∀ (extension: Extension)
    (started: 1 ≤ extension.step)
    (within: extension.step ≤ extension.letters.length):
    1 ≤ extension.copied.length :=
  let rest := extension.letters.drop (extension.step - 1)
  let dropped: extension.step - 1 + rest.length = extension.letters.length :=
    List.lengthDrop extension.letters (extension.step - 1) (arithmetic [within])
  rewrite List.lengthReverse then
    if fits: extension.step ≤ rest.length then rewrite List.lengthTake rest extension.step fits then started
    else rewrite List.takeAll rest extension.step (arithmetic [fits]) then arithmetic [dropped, within, started]

theorem Extension.nextGrows ∀ (extension: Extension)
    (started: 1 ≤ extension.step)
    (within: extension.step ≤ extension.letters.length):
    extension.letters.length + 1 ≤ extension.next.letters.length :=
  let copies := Extension.copiesSome extension started within
  rewrite List.lengthAppend then arithmetic [copies]

def Extension.reaching (extension: Extension) (required: Nat)
    (started: 1 ≤ extension.step)
    (within: extension.step ≤ extension.letters.length):
    Extension
    decreasing required - extension.letters.length
:=
  if short: extension.letters.length < required then
    let grows := Extension.nextGrows extension started within
    extension.next.reaching required (arithmetic [started]) (arithmetic [grows, within])
  else extension

def Parameters.password (parameters: Parameters): {Fail} Text :=
  Fail.ensure (parameters.start >= 1) "the password starts at letter 1 or later"
  match parameters.seed.toList with
    | [] => Fail.fail "the seed has no letters"
    | [first, ..rest] =>
      let extended := (Extension.start [first, ..rest]).reaching parameters.end byComputing (arithmetic [])
      extended.letters.drop (parameters.start - 1) |> .take parameters.length |> Text.fromList

def solvePart1 (input: Text): {Fail} Text := Parameters.parse input |> .password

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

def letterAt (seed: List Char) (long: 2 ≤ seed.length) (position: Nat): Char
    decreasing position
:=
  if inside: position < seed.length then seed.getLt position
  else
    let below := sourceBelow seed.length position long (arithmetic [inside])
    letterAt seed long (sourceOf seed.length position)

def Parameters.farPassword (parameters: Parameters): {Fail} Text :=
  Fail.ensure (parameters.start >= 1) "the password starts at letter 1 or later"
  let first := parameters.start - 1
  let positions := first ..< first + parameters.length
  match parameters.seed.toList with
    | [] => Fail.fail "the seed has no letters"
    | [only] => positions.map (_ => only) |> Text.fromList
    | [one, two, ..rest] => positions.map (letterAt [one, two, ..rest] (arithmetic [])) |> Text.fromList

def solvePart2 (input: Text): {Fail} Text :=
  let parameters := Parameters.parse input
  { parameters | start = parameters.start + 100000000000000 }.farPassword
