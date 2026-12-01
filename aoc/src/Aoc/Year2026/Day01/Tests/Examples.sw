--| Day 1's tests: the examples from the puzzle.

namespace Aoc.Year2026.Day01.Tests
import Aoc.Year2026.Day01 (..)
import Std (Fail, Result, Text)

--| The worked example: the three most common IDs are 76, 57 and 43, whose
--| product is 186276.
def example: Text := "57\n57\n55\n57\n76\n78\n57\n45\n43\n78\n43\n76\n43\n78\n57\n45\n57\n76\n43\n43\n76\n"

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => parseIds input |> solvePart1)

test "part 1, the example" := trySolve1 example == Ok 186276

test "a tie between third and fourth place fails" := !(trySolve1 "1\n1\n2\n2\n3\n4\n").isOk

test "a tie inside the top three is fine" := trySolve1 "1\n1\n2\n2\n3\n3\n4\n" == Ok 6

test "fewer than three different IDs fails" := !(trySolve1 "1\n2\n").isOk

def trySolve2 (input: Text): Result Nat Text := Fail.toResult (() => parseIds input |> solvePart2)

test "part 2, the example" := trySolve2 example == Ok 193050

test "part 2: a tie between third and fourth from the bottom fails" := !(trySolve2 "1\n2\n3\n4\n5\n5\n").isOk

def tryGroups1 (input: Text): Result Nat Text := Fail.toResult (() => parseIds input |> solvePart1ByGroups)
def tryGroups2 (input: Text): Result Nat Text := Fail.toResult (() => parseIds input |> solvePart2ByGroups)

test "groups, part 1, the example" := tryGroups1 example == Ok 186276
test "groups, part 2, the example" := tryGroups2 example == Ok 193050
test "groups: a tie between third and fourth place fails" := !(tryGroups1 "1\n1\n2\n2\n3\n4\n").isOk
test "groups: a tie inside the top three is fine" := tryGroups1 "1\n1\n2\n2\n3\n3\n4\n" == Ok 6
test "groups: fewer than three different IDs fails" := !(tryGroups1 "1\n2\n").isOk
test "groups, part 2: a tie between third and fourth from the bottom fails" := !(tryGroups2 "1\n2\n3\n4\n5\n5\n").isOk
