namespace Aoc.Year2026.Day08
import Std (Char, Fail, IO, List, Nat, Parse, Text)

def main(): {IO, Fail} () :=
  let input := IO.readAll()
  IO.print "Part 1: ${solvePart1 input}"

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
