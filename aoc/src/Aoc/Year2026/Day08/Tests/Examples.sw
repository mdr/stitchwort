namespace Aoc.Year2026.Day08.Tests
import Aoc.Year2026.Day08 (..)
import Std (Fail, Nat, Result, Text)

def example: Text := """
  Seed: abcde
  Password start: 60
  Password length: 8
  """

def abcde: Seed := { letters = ['a', 'b', 'c', 'd', 'e'], long = byComputing }

def lettersBefore (seed: Seed) (count: Nat): Text := 0 ..< count |> .map seed.letterAt |> Text.fromList

test "the example's first step copies its first letter" := lettersBefore abcde 6 == "abcdea"

test "the example's second step copies two letters reversed" := lettersBefore abcde 8 == "abcdeacb"

test "the example after eleven steps" :=
  lettersBefore abcde 71 == "abcdeacbedccaedebcaecdebcaaccdebcdeaccdebbedeaccdeacbedeaccdceacbedeacc"

def parsed (input: Text): Result Parameters Text := Fail.toResult (() => Parameters.parse input)

test "the example's password" := parsed example |> .map solvePart1 == Ok "dceacbed"

test "an empty seed fails" := parsed "Seed: \nPassword start: 1\nPassword length: 1\n" |> .isOk |> not

test "the example's far password" := parsed example |> .map solvePart2 == Ok "edebcaac"

test "a one-letter seed fails" :=
  parsed "Seed: q\nPassword start: 5\nPassword length: 3\n" |> .map solvePart2
    == Err "the seed needs at least two letters"

test "a password start of 0 fails" :=
  parsed "Seed: ab\nPassword start: 0\nPassword length: 3\n" |> .map solvePart2
    == Err "the password starts at letter 1 or later"
