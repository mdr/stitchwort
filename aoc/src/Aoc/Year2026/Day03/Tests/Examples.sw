--| Day 3's tests: the examples from the puzzle.

namespace Aoc.Year2026.Day03.Tests
import Aoc.Year2026.Day03 (..)
import Std (Fail, Result, Text)

--| Maps with one square each.
def oneCorners: Text := "#...#\n.....\n.....\n.....\n#...#\n"
def oneOffset: Text := ".#..#\n.....\n.....\n.#..#\n.....\n"
def oneSmall: Text := ".....\n.....\n.##..\n.##..\n.....\n"
def oneAmongMany: Text := "#.###\n.##.#\n##.##\n.#.#.\n.##.#\n"

--| Maps with two squares each.
def twoNested: Text := "#..#\n.##.\n.##.\n#..#\n"
def twoSharingCorner: Text := "#...#\n.....\n..#.#\n.....\n#.#.#\n"
def twoApart: Text := "#...#..\n.......\n..#...#\n.......\n#...#..\n.......\n..#...#\n"
def twoSmall: Text := ".##..\n.##.#\n.....\n#.##.\n..##.\n"

--| Five squares: four small and one large.
def fiveLattice: Text := "#.#.#\n.....\n#.#.#\n.....\n#.#.#\n"

--| Thirty squares: every tree.
def thirtyFull: Text := "#####\n#####\n#####\n#####\n#####\n"

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => parseForest input |> solvePart1)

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
