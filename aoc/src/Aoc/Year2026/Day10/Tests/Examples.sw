namespace Aoc.Year2026.Day10.Tests
import Aoc.Year2026.Day10 (..)
import Aoc.Common (Direction)
import Std (Char, Fail, NonEmptyList, Nat, Option, Result, Text)
import Std.InfiniteGraph.Search (Found)

def example: Text := """
  ###################
  #@#...#@....#@....#
  #.#.#.#.###.#.#####
  #...#.#.#.#.#.#...#
  #.#####.#.#.#.#.#.#
  #....S#...#S#...#S#
  ###################

  #########################
  #@..#.#@....#@..#.#@....#
  #.###.#.#####.#.#.#####.#
  #.....#.#...#.#.#.#.#...#
  #####.#.#.###.###.#.#.###
  #....S#....S#....S#....S#
  #########################

  #########################
  #@..#...#@....#.#@......#
  #.#.#.#.#.#####.#.#.#####
  #.#...#.#.#.....#.#.....#
  #.#######.#.###.#.#####.#
  #...#...#.#...#.#.#...#.#
  #.#.#.###.###.#.#.###.#.#
  #.#....S#.....#S#...#..S#
  #########################
  """

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => parseRegions input |> solvePart1)

def fewestPerRegion (input: Text): Result (NonEmptyList Nat) Text :=
  Fail.toResult (() => parseRegions input |> .map (.fewestInstructions))

test "the example's regions" := fewestPerRegion example == Ok [28, 36, 48]

test "part 1, example" := trySolve1 example == Ok 48384

def twoShelters: Text := """
  ######
  #S.@S#
  ######
  """

def noShelter: Text := """
  ####
  #@.#
  ####
  """

test "a robot that can reach two shelters takes the nearer" := trySolve1 twoShelters == Ok 1

test "a robot with no shelter fails" :=
  trySolve1 noShelter == Err "the robot at { row = 1, column = 1 } can reach no shelter"

def shelteredAfter (input instructions: Text): Result (NonEmptyList Bool) Text :=
  def direction (instruction: Char): Direction := match instruction with
    | 'U' => Up
    | 'D' => Down
    | 'L' => Left
    | _ => Right
  Fail.toResult (() =>
    parseRegions input
      |> .map (region =>
        instructions.toList.foldLeft region.robots (robots instruction =>
          region.moveAllRobots robots (direction instruction))
          |> region.allSheltered))

test "the first region's example instructions shelter every robot" :=
  shelteredAfter example "RRRRDLLLLDDDDRRUURRDD" |> .map (.head) == Ok True

test "the second region's example instructions shelter every robot" :=
  shelteredAfter example "DDRRRRDDLLDRDRRR" |> .map (.toList.get 1) == Ok (Some True)

test "the third region's example instructions shelter every robot" :=
  shelteredAfter example "RRRLDLLDDDDRRDDRRRRUULLLUURRRRDDDD" |> .map (.toList.get 2) == Ok (Some True)

test "the example's robots start far from sheltered" :=
  Fail.toResult (() =>
    parseRegions example
      |> .map (region => region.fewestStillNeeded region.calculateShortestDistancesToShelter region.robots))
    == Ok [12, 12, 24]

test "one instruction short of the first region's sequence leaves a robot out" :=
  shelteredAfter example "RRRRDLLLLDDDDRRUURRD" |> .map (.head) == Ok False

def trySolve2 (input: Text): Result Nat Text := Fail.toResult (() => parseRegions input |> solvePart2)

test "part 2, the example's regions" :=
  Fail.toResult (() => parseRegions example |> .map (.fewestSharedInstructions)) == Ok [Found 21, Found 16, Found 34]

test "part 2, example" := trySolve2 example == Ok 11424

test "part 2, a robot with no shelter fails" := trySolve2 noShelter == Err "no instructions shelter every robot"

def noRobots: Text := """
  ####
  #.S#
  ####
  """

test "a region with no robots fails" := trySolve1 noRobots == Err "a region has no robots"

def twoRobots: Text := """
  #####
  #@@S#
  #####
  """

test "two robots that can meet fail" :=
  trySolve1 twoRobots == Err "the robot at { row = 1, column = 1 } can reach another robot"
