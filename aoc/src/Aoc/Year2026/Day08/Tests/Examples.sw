namespace Aoc.Year2026.Day08.Tests
import Aoc.Year2026.Day08 (..)
import Std (Char, Fail, List, Nat, Result, Text)

def example: Text := "Seed: abcde\nPassword start: 60\nPassword length: 8\n"

def lettersAfter (seed: Text) (steps: Nat): Text :=
  Text.fromList (Nat.iterate steps Extension.next (Extension.start seed.toList)).letters

test "the example's first step copies its first letter" := lettersAfter "abcde" 1 == "abcdea"

test "the example's second step copies two letters reversed" := lettersAfter "abcde" 2 == "abcdeacb"

test "the example after eleven steps" :=
  lettersAfter "abcde" 11 == "abcdeacbedccaedebcaecdebcaaccdebcdeaccdebbedeaccdeacbedeaccdceacbedeacc"

test "the example's password" := Fail.toResult (() => solvePart1 example) == Ok "dceacbed"

test "a short seed copies what it can" := lettersAfter "a" 2 == "aaa"

test "an empty seed fails" :=
  Fail.toResult (() => solvePart1 "Seed: \nPassword start: 1\nPassword length: 1\n") |> .isOk |> not

def agreesWithSteps (seed: List Char) (long: 2 ≤ seed.length): Bool :=
  let letters := (Nat.iterate 50 Extension.next (Extension.start seed)).letters
  letters.withIndex.all (match | (position, letter) => letterAt seed long position == letter)

test "letters traced back match the step-by-step string from abcde" :=
  agreesWithSteps ['a', 'b', 'c', 'd', 'e'] byComputing

test "letters traced back match the step-by-step string from the shortest full seed" :=
  agreesWithSteps ['a', 'b'] byComputing

test "letters traced back match the step-by-step string from a longer seed" :=
  agreesWithSteps ['p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x'] byComputing

test "the example's far password" := Fail.toResult (() => solvePart2 example) == Ok "edebcaac"

test "a one-letter seed's far password is that letter" :=
  Fail.toResult (() => solvePart2 "Seed: q\nPassword start: 5\nPassword length: 3\n") == Ok "qqq"
