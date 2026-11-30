--| Day 4's specification (Spec/Spec.sw) on the puzzle's example and small grids.

namespace Aoc.Year2025.Day04.Tests
import Aoc.Year2025.Day04 (..)
import Aoc.Year2025.Day04.Spec (..)
import Std (Result, Vec)

def exampleGrid: Grid := Result.getOrElse (parseGrid example) ({ height = 0, width = 0, rows = VNil }: Grid)

def plusGrid: Grid := Result.getOrElse (parseGrid [".@.", "@@@", ".@."]) ({ height = 0, width = 0, rows = VNil }: Grid)

test "spec on the example" := part1Spec exampleGrid == 13
test "spec cells" :=
  (exampleGrid.cells 0 2, exampleGrid.cells 0 0, exampleGrid.cells 10 2, exampleGrid.neighbours exampleGrid.cells 0 2)
    == (Roll, Floor, Floor, 3)
test "adjacent" :=
  adjacent (r := 3) (c := 4) (r2 := 2) (c2 := 5)
    ∧ adjacent (r := 0) (c := 0) (r2 := 1) (c2 := 1)
    ∧ not (adjacent (r := 3) (c := 4) (r2 := 3) (c2 := 4))
    ∧ not (adjacent (r := 3) (c := 4) (r2 := 5) (c2 := 4))
test "part 2 spec on a plus" :=
  (part1Spec plusGrid, plusGrid.rollCount (plusGrid.rounds 1 plusGrid.cells), part2Spec plusGrid) == (4, 1, 5)
