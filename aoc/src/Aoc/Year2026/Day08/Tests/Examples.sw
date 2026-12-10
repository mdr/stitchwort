namespace Aoc.Year2026.Day08.Tests
import Aoc.Year2026.Day08 (..)
import Std (Fail, Nat, Result, Text)

def example: Text := "Seed: abcde\nPassword start: 60\nPassword length: 8\n"

def lettersAfter (seed: Text) (steps: Nat): Text :=
  Text.fromList (Nat.iterate steps Extension.next (Extension.start seed.toList)).letters

test "the example's first step copies its first letter" := lettersAfter "abcde" 1 == "abcdea"

test "the example's second step copies two letters reversed" := lettersAfter "abcde" 2 == "abcdeacb"

test "the example after eleven steps" :=
  lettersAfter "abcde" 11 == "abcdeacbedccaedebcaecdebcaaccdebcdeaccdebbedeaccdeacbedeaccdceacbedeacc"

def parsed (input: Text): Result Parameters Text := Fail.toResult (() => Parameters.parse input)

test "the example's password" := parsed example |> .map solvePart1 == Ok "dceacbed"

test "a short seed copies what it can" := lettersAfter "a" 2 == "aaa"

test "an empty seed fails" := parsed "Seed: \nPassword start: 1\nPassword length: 1\n" |> .isOk |> not

def agreesWithSteps (seed: Seed): Bool :=
  let letters := (Nat.iterate 50 Extension.next (Extension.start seed.letters)).letters
  letters.withIndex.all (match | (position, letter) => seed.letterAt position == letter)

test "letters traced back match the step-by-step string from abcde" :=
  agreesWithSteps { letters = ['a', 'b', 'c', 'd', 'e'], long = byComputing }

test "letters traced back match the step-by-step string from the shortest full seed" :=
  agreesWithSteps { letters = ['a', 'b'], long = byComputing }

test "letters traced back match the step-by-step string from a longer seed" :=
  agreesWithSteps { letters = ['p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x'], long = byComputing }

test "the example's far password" := parsed example |> .map solvePart2 == Ok "edebcaac"

test "a one-letter seed fails" :=
  parsed "Seed: q\nPassword start: 5\nPassword length: 3\n" |> .map solvePart2
    == Err "the seed needs at least two letters"

test "a password start of 0 fails" :=
  parsed "Seed: ab\nPassword start: 0\nPassword length: 3\n" |> .map solvePart2
    == Err "the password starts at letter 1 or later"
