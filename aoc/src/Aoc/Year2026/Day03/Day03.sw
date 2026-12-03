namespace Aoc.Year2026.Day03
import Aoc.Common (Coords, YDown, parseGridWith)
import Std (Bool, Fail, IO, List, Set, Text)

def main(): {IO, Fail} () :=
  let forest := IO.readAll() |> parseForest
  IO.print "Part 1: ${solvePart1 forest}"
  IO.print "Part 2: ${solvePart2 forest}"

type Spot = | Tree | Ground

type Location = Coords YDown

type Forest = { trees: Set Location, treesInReadingOrder: List Location }

def parseForest (input: Text): {Fail} Forest :=
  let trees := input |> parseGridWith [('#', Tree), ('.', Ground)] |> .positionsWhere (== Tree) |> .map .toCoords
  { trees = trees.toSet, treesInReadingOrder = trees }

def Forest.hasTree (forest: Forest) (at: Location): Bool := at ∈ forest.trees

def Forest.completesSquare (forest: Forest) (topLeft topRight: Location): Bool :=
  let down := topRight.minus topLeft |> .turnRight
  let bottomLeft := topLeft.plus down
  let bottomRight := topRight.plus down
  forest.hasTree bottomLeft && forest.hasTree bottomRight

def Forest.countSquares (forest: Forest) (canBeTopRight: Location → Location → Bool): Nat :=
  forest.treesInReadingOrder.pairs.count (((topLeft, topRightCandidate)) =>
    canBeTopRight topLeft topRightCandidate && forest.completesSquare topLeft topRightCandidate)

def solvePart1 (forest: Forest): Nat :=
  forest.countSquares (topLeft topRightCandidate => topRightCandidate.y == topLeft.y)

def solvePart2 (forest: Forest): Nat :=
  forest.countSquares (topLeft topRightCandidate => topRightCandidate.x > topLeft.x)
