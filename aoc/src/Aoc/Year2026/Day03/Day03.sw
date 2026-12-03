namespace Aoc.Year2026.Day03
import Aoc.Common (Position, parseGridWith)
import Std (Fail, IO, List, Map, NonEmptyList, Option, Set, Text)

def main(): {IO, Fail} () :=
  let forest := IO.readAll() |> parseForest
  IO.print "Part 1: ${solvePart1 forest}"

type Spot = | Tree | Ground

type Forest = {
  trees: Set Position,
  --| The same trees by row, to find those right of a tree quickly.
  rows: Map Nat (NonEmptyList Position)
}

def parseForest (input: Text): {Fail} Forest :=
  let trees := input |> parseGridWith [('#', Tree), ('.', Ground)] |> .positionsWhere (== Tree)
  { trees = trees.toSet, rows = trees.groupBy .row }

def Forest.hasTree (forest: Forest) (at: Position): Bool := at ∈ forest.trees

def Forest.findTreesToRightOf (forest: Forest) (tree: Position): List Position := match forest.rows.get tree.row with
  | Some row => row.toList.filter (.column > tree.column)
  | None => []

def Forest.countSquaresWithTopLeft (forest: Forest) (topLeft: Position): Nat :=
  def completesSquare (topRight: Position): Bool :=
    let side := topRight.column - topLeft.column
    let bottomLeft := topLeft.below side
    let bottomRight := topRight.below side
    forest.hasTree bottomLeft && forest.hasTree bottomRight
  forest.findTreesToRightOf topLeft |> .count completesSquare

def solvePart1 (forest: Forest): Nat := forest.trees.sumBy forest.countSquaresWithTopLeft
