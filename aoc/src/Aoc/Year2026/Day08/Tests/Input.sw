namespace Aoc.Year2026.Day08.Tests
import Aoc.Year2026.Day08 (..)
import Std (Fail, Result, Text)

def input: Text := include "../../../../../inputs/2026/day08.txt"

test "real input, part 1" := Fail.toResult (() => Parameters.parse input) |> .map solvePart1 == Ok "vvbgdvckbqrdkvcq"

test "real input, part 2" := Fail.toResult (() => Parameters.parse input) |> .map solvePart2 == Ok "cqrkdgbvdgbvcqqb"
