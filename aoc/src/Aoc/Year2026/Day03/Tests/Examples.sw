namespace Aoc.Year2026.Day03.Tests
import Aoc.Year2026.Day03 (..)
import Std (Fail, Result, Text)

def oneCorners: Text := "#...#\n.....\n.....\n.....\n#...#\n"
def oneOffset: Text := ".#..#\n.....\n.....\n.#..#\n.....\n"
def oneSmall: Text := ".....\n.....\n.##..\n.##..\n.....\n"
def oneAmongMany: Text := "#.###\n.##.#\n##.##\n.#.#.\n.##.#\n"

def twoNested: Text := "#..#\n.##.\n.##.\n#..#\n"
def twoSharingCorner: Text := "#...#\n.....\n..#.#\n.....\n#.#.#\n"
def twoApart: Text := "#...#..\n.......\n..#...#\n.......\n#...#..\n.......\n..#...#\n"
def twoSmall: Text := ".##..\n.##.#\n.....\n#.##.\n..##.\n"

def fiveLattice: Text := "#.#.#\n.....\n#.#.#\n.....\n#.#.#\n"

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

-- Part 2's examples, with how many squares each holds at any rotation:
-- oneCorners 1, tilted 1, diamond 1, tiltedWide 1, latticeOfNine 6,
-- tiltedLattice 6, oneAmongMany 5, fullSeven 196.
def tilted: Text := ".#...\n....#\n.....\n#....\n...#.\n"
def diamond: Text := "..#..\n.....\n#...#\n.....\n..#..\n"
def tiltedWide: Text := "....#..\n.......\n#......\n.......\n......#\n.......\n..#....\n"
def latticeOfNine: Text := "#..#..#\n.......\n.......\n#..#..#\n.......\n.......\n#..#..#\n"
def tiltedLattice: Text := "..#....\n....#..\n.#....#\n...#...\n#....#.\n..#....\n....#..\n"
def fullSeven: Text := "#######\n#######\n#######\n#######\n#######\n#######\n#######\n"
