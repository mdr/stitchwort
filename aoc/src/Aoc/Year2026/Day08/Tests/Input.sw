namespace Aoc.Year2026.Day08.Tests
import Aoc.Year2026.Day08 (..)
import Std (Fail, Result, Text)

def input: Text := include "../../../../../inputs/2026/day08.txt"

test "real input, part 1" := Fail.toResult (() => solvePart1 input) == Ok "vvbgdvckbqrdkvcq"

test "real input, part 2" := Fail.toResult (() => solvePart2 input) == Ok "cqrkdgbvdgbvcqqb"
