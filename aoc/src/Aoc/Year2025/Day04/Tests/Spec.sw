--| Day 4's specification (Spec/Spec.sw) on the puzzle's example and small grids.

namespace Aoc.Year2025.Day04.Tests
import Aoc.Year2025.Day04 (..)
import Aoc.Year2025.Day04.Spec (..)
import Std (Fail)

test "spec on the example" :=
  let grid := (parseGrid example).orFail
  part1Spec grid == 13
test "spec cells" :=
  let grid := (parseGrid example).orFail
  (grid.cells 0 2, grid.cells 0 0, grid.cells 10 2, grid.neighbours grid.cells 0 2) == (Roll, Floor, Floor, 3)
test "adjacent" :=
  adjacent (r := 3) (c := 4) (r2 := 2) (c2 := 5)
    ∧ adjacent (r := 0) (c := 0) (r2 := 1) (c2 := 1)
    ∧ not (adjacent (r := 3) (c := 4) (r2 := 3) (c2 := 4))
    ∧ not (adjacent (r := 3) (c := 4) (r2 := 5) (c2 := 4))
test "part 2 spec on a plus" :=
  let grid := (parseGrid [".@.", "@@@", ".@."]).orFail
  (part1Spec grid, grid.rollCount (grid.rounds 1 grid.cells), part2Spec grid) == (4, 1, 5)
