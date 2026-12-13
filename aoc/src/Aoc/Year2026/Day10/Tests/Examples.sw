namespace Aoc.Year2026.Day10.Tests
import Aoc.Year2026.Day10 (..)
import Std (Fail, NonEmptyList, Nat, Result, Text)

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
  #####
  #S@S#
  #####
  """

def twoRobots: Text := """
  #####
  #@@S#
  #####
  """

def noShelter: Text := """
  ####
  #@.#
  ####
  """

test "a robot that can reach two shelters fails" :=
  trySolve1 twoShelters == Err "the robot on line 2, column 3 can reach more than one shelter"

test "two robots that can meet fail" :=
  trySolve1 twoRobots == Err "the robot on line 2, column 2 can reach another robot"

test "a robot with no shelter fails" := trySolve1 noShelter == Err "the robot on line 2, column 2 can reach no shelter"
