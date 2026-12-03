namespace Aoc.Year2026.Day03
import Aoc.Common (Coords, YDown, parseGridWith)
import Std (Bool, Fail, IO, List, Set, Text)

def main(): {IO, Fail} () :=
  let trees := IO.readAll() |> parseTrees
  IO.print "Part 1: ${solvePart1 trees}"
  IO.print "Part 2: ${solvePart2 trees}"

type Spot = | Tree | Ground

type Location = Coords YDown

def parseTrees (input: Text): {Fail} List Location :=
  input |> parseGridWith [('#', Tree), ('.', Ground)] |> .positionsWhere (== Tree) |> .map .toCoords

type Forest = { trees: Set Location, treesInReadingOrder: List Location }

def Forest.fromTrees (trees: List Location): Forest := { trees = trees.toSet, treesInReadingOrder = trees }

def Forest.hasTree (forest: Forest) (at: Location): Bool := at ∈ forest.trees

def Forest.completesSquare (forest: Forest) (topLeft topRight: Location): Bool :=
  let down := topRight.minus topLeft |> .turnRight
  let bottomLeft := topLeft + down
  let bottomRight := topRight + down
  forest.hasTree bottomLeft && forest.hasTree bottomRight

def Forest.countSquares (forest: Forest) (canBeTopRight: Location → Location → Bool): Nat :=
  forest.treesInReadingOrder.pairs.count (((topLeft, topRightCandidate)) =>
    canBeTopRight topLeft topRightCandidate && forest.completesSquare topLeft topRightCandidate)

def solvePart1 (trees: List Location): Nat :=
  Forest.fromTrees trees |> .countSquares (topLeft topRightCandidate => topRightCandidate.y == topLeft.y)

def solvePart2 (trees: List Location): Nat :=
  Forest.fromTrees trees |> .countSquares (topLeft topRightCandidate => topRightCandidate.x > topLeft.x)
