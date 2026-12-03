namespace Aoc.Year2026.Day03
import Aoc.Common (Coords, YDown, parseGridWith)
import Std (Fail, IO, Int, List, Map, NonEmptyList, Option, Set, Text)

def main(): {IO, Fail} () :=
  let forest := IO.readAll() |> parseForest
  IO.print "Part 1: ${solvePart1 forest}"
  IO.print "Part 2: ${solvePart2 forest}"

type Spot = | Tree | Ground

type Location = Coords YDown

type Forest = {
  trees: Set Location,
  treesIndexedByRow: Map Int (NonEmptyList Location)
}

def parseForest (input: Text): {Fail} Forest :=
  let trees := input |> parseGridWith [('#', Tree), ('.', Ground)] |> .positionsWhere (== Tree) |> .map .toCoords
  { trees = trees.toSet, treesIndexedByRow = trees.groupBy .y }

def Forest.hasTree (forest: Forest) (at: Location): Bool := at ∈ forest.trees

def Forest.findTreesToRightOf (forest: Forest) (tree: Location): List Location :=
  match forest.treesIndexedByRow.get tree.y with
    | Some row => row.toList.filter (.x > tree.x)
    | None => []

def Forest.findTreesRightAndBelow (forest: Forest) (tree: Location): List Location :=
  forest.treesIndexedByRow.toList
    |> .filter (((y, _)) => y >= tree.y)
    |> .flatMap (((_, row)) => row.toList.filter (.x > tree.x))

--| The top edge turned a quarter clockwise is the way down to the bottom
--| corners.
def Forest.completesSquare (forest: Forest) (topLeft topRight: Location): Bool :=
  let down := topRight.minus topLeft |> .turnRight
  let bottomLeft := topLeft.plus down
  let bottomRight := topRight.plus down
  forest.hasTree bottomLeft && forest.hasTree bottomRight

def Forest.countSquares (forest: Forest) (findTopRights: Location → List Location): Nat :=
  forest.trees.sumBy (topLeft => findTopRights topLeft |> .count (forest.completesSquare topLeft))

def solvePart1 (forest: Forest): Nat := forest.countSquares forest.findTreesToRightOf

def solvePart2 (forest: Forest): Nat := forest.countSquares forest.findTreesRightAndBelow
