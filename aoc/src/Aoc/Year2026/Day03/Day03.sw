--| Advent of Code 2026, day 3: Foggy Forest. The input is a map of the
--| trees, one row per line: `#` a tree, `.` ground.
--|
--|   $ stitchwort run Aoc.Year2026.Day03.main < inputs/2026/day03.txt
--|
--| The tests are in `Aoc.Year2026.Day03.Tests` (Tests/).

namespace Aoc.Year2026.Day03
import Aoc.Common (Position, parseGrid)
import Std (Fail, IO, List, Map, NonEmptyList, Option, Parse, Set, Text)
import Std.Parse (char)

def main(): {IO, Fail} () :=
  let forest := IO.readAll() |> parseForest
  IO.print "Part 1: ${solvePart1 forest}"

type Spot = | Tree | Ground

--| Where the trees are, and the same trees by row, left to right, to find
--| the trees right of one quickly.
type Forest = { trees: Set Position, rows: Map Nat (NonEmptyList Position) }

def spot(): {Parse Char} Spot := Parse.oneOf [() => (char '#'; Tree), () => (char '.'; Ground)]

--| The puzzle input: one row of spots per line, every row as long as the
--| first.
def parseForest (input: Text): {Fail} Forest :=
  let trees := parseGrid input spot |> .positionsWhere (== Tree)
  { trees = trees.toSet, rows = trees.groupBy .row }

def Forest.hasTree (forest: Forest) (at: Position): Bool := at ∈ forest.trees

--| The trees further right in a tree's row.
def Forest.findTreesToRightOf (forest: Forest) (tree: Position): List Position := match forest.rows.get tree.row with
  | Some row => row.toList.filter (.column > tree.column)
  | None => []

--| Each tree further right in the row is a top right corner that sets the
--| side, so the bottom two corners are where they must be.
def Forest.countSquaresWithTopLeft (forest: Forest) (topLeft: Position): Nat :=
  def completesSquare (topRight: Position): Bool :=
    let side := topRight.column - topLeft.column
    let bottomLeft := topLeft.below side
    let bottomRight := topRight.below side
    forest.hasTree bottomLeft && forest.hasTree bottomRight
  forest.findTreesToRightOf topLeft |> .count completesSquare

--| Part 1: the squares with a tree at each corner, each counted once, from
--| its top left corner.
def solvePart1 (forest: Forest): Nat := forest.trees.toList.sumBy forest.countSquaresWithTopLeft
