namespace Aoc.Year2026.Day10.Tests
import Aoc.Year2026.Day10 (..)
import Aoc.Common (Direction, Grid)
import Std (Char, Fail, NonEmptyList, Nat, Option, Result, Text)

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
  shelteredAfter example "DDRRRRDDLLDRDRRR" |> .map (.get 1) == Ok (Some True)

test "the third region's example instructions shelter every robot" :=
  shelteredAfter example "RRRLDLLDDDDRRDDRRRRUULLLUURRRRDDDD" |> .map (.get 2) == Ok (Some True)

test "the example's robots start far from sheltered" :=
  Fail.toResult (() =>
    parseRegions example
      |> .map (region => region.fewestStillNeeded region.calculateShortestDistancesToShelter region.robots))
    == Ok [12, 12, 24]

test "one instruction short of the first region's sequence leaves a robot out" :=
  shelteredAfter example "RRRRDLLLLDDDDRRUURRD" |> .map (.head) == Ok False

def trySolve2 (input: Text): Result Nat Text := Fail.toResult (() => parseRegions input |> solvePart2)

test "part 2, the example's regions" :=
  Fail.toResult (() => parseRegions example |> .map (.fewestSharedInstructions)) == Ok [Some 21, Some 16, Some 34]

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

--| A grid whose second row runs past the first's width, which the parser
--| refuses, but a `Grid` can hold.
def raggedTiles: Grid Tile := {
  rows = [[Crystal], [Robot, Shelter]],
  height = 2,
  width = 1,
  heightIs = byComputing,
  widthIs = byComputing,
  nonEmpty = byComputing
}

def raggedRobots: RobotPositions := [{ row = 1, column = 0 }]

def raggedRegion: Region := {
  tiles = raggedTiles,
  robots = raggedRobots,
  onRobotTiles = robotsOnRobotTiles raggedTiles raggedRobots [read := byComputing],
  ownTiles = robotsOwnTiles raggedTiles raggedRobots [read := byComputing],
  apart = robotsApart
    (raggedTiles.graph (.isOpen))
    raggedRobots
    (robot => raggedRobots.any (other => other != robot && other ∈ (raggedTiles.graph (.isOpen)).reachable [robot]))
    (_ => byComputing)
    [found := byComputing]
}

test "part 2, a robot moves onto a tile past the first row's width, as the spec allows" :=
  raggedRegion.fewestSharedInstructions == Some 1
