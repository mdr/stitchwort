namespace Aoc.Year2026.Day03.Tests
import Aoc.Year2026.Day03 (..)
import Std (Fail, Result, Text)

def oneCorners: Text := """
  #...#
  .....
  .....
  .....
  #...#
  """

def oneOffset: Text := """
  .#..#
  .....
  .....
  .#..#
  .....
  """

def oneSmall: Text := """
  .....
  .....
  .##..
  .##..
  .....
  """

def oneAmongMany: Text := """
  #.###
  .##.#
  ##.##
  .#.#.
  .##.#
  """

def twoNested: Text := """
  #..#
  .##.
  .##.
  #..#
  """

def twoSharingCorner: Text := """
  #...#
  .....
  ..#.#
  .....
  #.#.#
  """

def twoApart: Text := """
  #...#..
  .......
  ..#...#
  .......
  #...#..
  .......
  ..#...#
  """

def twoSmall: Text := """
  .##..
  .##.#
  .....
  #.##.
  ..##.
  """

def fiveLattice: Text := """
  #.#.#
  .....
  #.#.#
  .....
  #.#.#
  """

def thirtyFull: Text := """
  #####
  #####
  #####
  #####
  #####
  """

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => parseTrees input |> solvePart1)

test "one square at the corners" := trySolve1 oneCorners == Ok 1
test "one square off to one side" := trySolve1 oneOffset == Ok 1
test "one small square" := trySolve1 oneSmall == Ok 1
test "one square among many trees" := trySolve1 oneAmongMany == Ok 1
test "two nested squares" := trySolve1 twoNested == Ok 2
test "two squares sharing a corner" := trySolve1 twoSharingCorner == Ok 2
test "two squares apart" := trySolve1 twoApart == Ok 2
test "two small squares" := trySolve1 twoSmall == Ok 2
test "five squares on a lattice" := trySolve1 fiveLattice == Ok 5
test "thirty squares in a full map" := trySolve1 thirtyFull == Ok 30
test "a spot that isn't a tree or ground fails" := !(trySolve1 "#x\n").isOk

def tilted: Text := """
  .#...
  ....#
  .....
  #....
  ...#.
  """

def diamond: Text := """
  ..#..
  .....
  #...#
  .....
  ..#..
  """

def tiltedWide: Text := """
  ....#..
  .......
  #......
  .......
  ......#
  .......
  ..#....
  """

def latticeOfNine: Text := """
  #..#..#
  .......
  .......
  #..#..#
  .......
  .......
  #..#..#
  """

def tiltedLattice: Text := """
  ..#....
  ....#..
  .#....#
  ...#...
  #....#.
  ..#....
  ....#..
  """

def fullSeven: Text := """
  #######
  #######
  #######
  #######
  #######
  #######
  #######
  """

def trySolve2 (input: Text): Result Nat Text := Fail.toResult (() => parseTrees input |> solvePart2)

test "part 2, a square at the corners" := trySolve2 oneCorners == Ok 1
test "part 2, a tilted square" := trySolve2 tilted == Ok 1
test "part 2, a diamond" := trySolve2 diamond == Ok 1
test "part 2, a wide tilted square" := trySolve2 tiltedWide == Ok 1
test "part 2, a lattice of nine" := trySolve2 latticeOfNine == Ok 6
test "part 2, a tilted lattice" := trySolve2 tiltedLattice == Ok 6
test "part 2, among many trees" := trySolve2 oneAmongMany == Ok 5
test "part 2, a full seven by seven" := trySolve2 fullSeven == Ok 196

def rectangle: Text := """
  #..#
  ....
  #..#
  """

def rhombus: Text := """
  ..#..
  #...#
  ..#..
  """

def threeCorners: Text := """
  #..#
  ....
  ....
  #...
  """

def noTrees: Text := """
  ....
  ....
  """

test "a rectangle isn't a square" := trySolve1 rectangle == Ok 0 && trySolve2 rectangle == Ok 0
test "a rhombus isn't a square" := trySolve2 rhombus == Ok 0
test "three corners aren't a square" := trySolve1 threeCorners == Ok 0 && trySolve2 threeCorners == Ok 0
test "part 1 doesn't count a tilted square" := trySolve1 tilted == Ok 0 && trySolve1 diamond == Ok 0
test "no trees, no squares" := trySolve1 noTrees == Ok 0 && trySolve2 noTrees == Ok 0
