--| Day 7's specification (Spec/Spec.sw) on the puzzle's example and small manifolds.

namespace Aoc.Year2025.Day07.Tests
import Aoc.Year2025.Day07 (..)
import Aoc.Year2025.Day07.Spec (..)

test "spec on the example" :=
  let manifold := parseManifold example
  (part1Spec manifold, part2Spec manifold) == (21, 40)
test "spec at the edges" :=
  let left := parseManifold ["S.", "^.", ".."]
  let right := parseManifold [".S", ".^", ".^"]
  ((part1Spec left, part2Spec left), (part1Spec right, part2Spec right)) == ((1, 2), (1, 2))
test "spec timelines" :=
  let manifold := parseManifold ["..S..", "..^..", ".^.^.", "..^.."]
  timelines manifold |> .map (.map (hit => (hit.row, hit.column, hit.turn == Left)))
    == [
      [(0, 2, True), (1, 1, True)],
      [(0, 2, True), (1, 1, False), (2, 2, True)],
      [(0, 2, True), (1, 1, False), (2, 2, False)],
      [(0, 2, False), (1, 3, True), (2, 2, True)],
      [(0, 2, False), (1, 3, True), (2, 2, False)],
      [(0, 2, False), (1, 3, False)]
    ]
