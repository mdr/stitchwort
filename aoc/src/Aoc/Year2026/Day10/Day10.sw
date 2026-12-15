namespace Aoc.Year2026.Day10
import Std (Bool, Fail, Graph, InfiniteGraph, IO, List, Map, Nat, NonEmptyList, Option, Text)
import Aoc.Common (Direction, Grid, Position, directions, parseGridWith)

def main(): {IO, Fail} () :=
  let regions := IO.readAll() |> parseRegions
  IO.print "Part 1: ${solvePart1 regions}"
  IO.print "Part 2: ${solvePart2 regions}"

type Tile = | Crystal | Path | Robot | Shelter

def Tile.isOpen (tile: Tile): Bool := tile != Crystal

type RobotPositions = NonEmptyList Position

type Region = {
  tiles: Grid Tile,
  robots: RobotPositions,
  onRobotTiles: ∀ (robot ∈ robots) => tiles.at robot = Some Robot,
  ownTiles: robots.toList.Distinct,
  apart: ∀ (robot other ∈ robots) => robot ≠ other → ¬(Grid.graph tiles Tile.isOpen).Reachable [robot] other
}

def parseRegions (input: Text): {Fail} NonEmptyList Region :=
  def parseRegion (section: Text): {Fail} Region :=
    let tiles := section |> parseGridWith [('#', Crystal), ('.', Path), ('@', Robot), ('S', Shelter)]
    let robots := tiles.positionsWhere (== Robot) |> .nonEmpty |> .orFail "a region has no robots"
    let graph := tiles.graph (.isOpen)
    def reachesAnother (robot: Position): Bool :=
      let reached := graph.reachable [robot]
      robots.any (other => other != robot && other ∈ reached)
    match robots.find reachesAnother with
      | Some robot => Fail.fail "the robot at ${robot} can reach another robot"
      | None => {
        tiles,
        robots,
        onRobotTiles = robotsOnRobotTiles tiles robots,
        ownTiles = robotsOwnTiles tiles robots,
        apart = robotsApart graph robots reachesAnother (_ => byComputing)
      }
  input.splitOn "\n\n" |> .map parseRegion

def Region.shelters (region: Region): List Position := region.tiles.positionsWhere (== Shelter)

def Region.graph (region: Region): Graph Position := region.tiles.graph (.isOpen)

def Region.fewestInstructions (region: Region): {Fail} Nat :=
  let graph := region.graph
  def shortestPathLengthToShelter (robot: Position): {Fail} Nat :=
    let distances := graph.breadthFirst [robot]
    region.shelters.filterMap distances.get |> .minimum |> .orFail "the robot at ${robot} can reach no shelter"
  region.robots.sumBy shortestPathLengthToShelter

def solvePart1 (regions: NonEmptyList Region): {Fail} Nat := regions.productBy .fewestInstructions

def Region.isOpen (region: Region) (position: Position): Bool := region.tiles.at position |> .any (.isOpen)

def Region.move (region: Region) (direction: Direction) (robot: Position): Position :=
  robot.step direction |> .filter region.isOpen |> .getOrElse robot

def Region.moveAllRobots (region: Region) (robots: RobotPositions) (direction: Direction): RobotPositions :=
  robots.map (region.move direction)

def Region.instructionGraph (region: Region): InfiniteGraph RobotPositions :=
  def RobotPositions.neighbours (robots: RobotPositions): List RobotPositions :=
    directions.map (region.moveAllRobots robots)
  InfiniteGraph.fromNeighbours (.neighbours)

def Region.allSheltered (region: Region) (robots: RobotPositions): Bool :=
  robots.all (robot => region.tiles.at robot == Some Shelter)

def Region.calculateShortestDistancesToShelter (region: Region): Map Position Nat :=
  region.graph.breadthFirst region.shelters

def Region.fewestStillNeeded (region: Region) (shortestDistancesToShelter: Map Position Nat) (robots: RobotPositions):
    Nat :=
  robots.maximumOf (robot => shortestDistancesToShelter.getOr robot (fallback := 0))

def Region.fewestSharedInstructions (region: Region): Option Nat :=
  let shortestDistancesToShelter := region.calculateShortestDistancesToShelter
  let maxPossibleStatesBound := (region.tiles.positionsWhere (.isOpen)).length.pow region.robots.length
  region.instructionGraph.aStarBounded
    (sources := [region.robots])
    (heuristic := region.fewestStillNeeded shortestDistancesToShelter)
    (goal := region.allSheltered)
    (vertices := maxPossibleStatesBound)
    (consistent := fewestStillNeededConsistent region)
    (bounded := robotStatesBounded region)

def solvePart2 (regions: NonEmptyList Region): {Fail} Nat :=
  regions.productBy (.fewestSharedInstructions.orFail "no instructions shelter every robot")
