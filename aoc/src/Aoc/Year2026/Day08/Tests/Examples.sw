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

test "the example's password" := Fail.toResult (() => solvePart1 example) == Ok "dceacbed"

test "a short seed copies what it can" := lettersAfter "a" 2 == "aaa"

test "an empty seed fails" :=
  Fail.toResult (() => solvePart1 "Seed: \nPassword start: 1\nPassword length: 1\n") |> .isOk |> not
