--| Day 6's specification (Spec/Spec.sw) on the puzzle's example.

namespace Aoc.Year2025.Day06.Tests
import Aoc.Year2025.Day06 (..)
import Aoc.Year2025.Day06.Spec (..)
import Std (Option)

test "spec on the example" := (part1Spec example, part2Spec example) == (4277556, 3263827)
test "spec problem columns" :=
  isProblem example (lo := 0) (hi := 3)
    ∧ isProblem example (lo := 12) (hi := 15)
    ∧ not (isProblem example (lo := 0) (hi := 2))
    ∧ not (isProblem example (lo := 1) (hi := 3))
test "spec numbers" :=
  (
    rowNumbers example (lo := 4) (hi := 7),
    columnNumbers example (lo := 4) (hi := 7),
    operatorOf example (lo := 4) (hi := 7)
  )
    == ([328, 64, 98], [8, 248, 369], Some Add)
