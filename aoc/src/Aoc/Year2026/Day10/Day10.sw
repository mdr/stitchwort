namespace Aoc.Year2026.Day10
import Std (Bool, DecEq, Eq, Fail, Graph, InfiniteGraph, IO, List, Map, Nat, NonEmptyList, Option, Result, Text)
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
  apart: ∀ (robot ∈ robots) (other ∈ robots) => robot ≠ other → ¬(Grid.graph tiles Tile.isOpen).Reachable [robot] other
}

def parseRegions (input: Text): {Fail} NonEmptyList Region :=
  def parseRegion (section: Text): {Fail} Region :=
    let tiles := section |> parseGridWith [('#', Crystal), ('.', Path), ('@', Robot), ('S', Shelter)]
    let robots := tiles.positionsWhere (== Robot) |> .nonEmpty |> .orFail "a region has no robots"
    match Region.ifApart tiles robots with
      | Err robot => Fail.fail "the robot at ${robot} can reach another robot"
      | Ok region => region
  input.splitOn "\n\n" |> .map parseRegion

def Region.ifApart (tiles: Grid Tile) (robots: RobotPositions): Result Region Position :=
  let graph := tiles.graph (.isOpen)
  def reachesAnother (robot: Position): Bool :=
    let reached := graph.reachable [robot]
    robots.any (other => other != robot && other ∈ reached)
  match found: robots.toList.find reachesAnother with
    | Some robot => Err robot
    | None => Ok { tiles, robots, apart = robotsApart graph robots reachesAnother (_ => byComputing) found }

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
  region.tiles.step robot direction |> .filter region.isOpen |> .getOrElse robot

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

def Region.fewestSharedInstructions (region: Region): InfiniteGraph.Search Nat :=
  let shortestDistancesToShelter := region.calculateShortestDistancesToShelter
  let maxPossibleStatesBound := (region.tiles.positionsWhere (.isOpen)).length.pow region.robots.length
  region.instructionGraph.aStar
    (sources := [region.robots])
    (heuristic := region.fewestStillNeeded shortestDistancesToShelter)
    (goal := region.allSheltered)
    (expansions := maxPossibleStatesBound)

def solvePart2 (regions: NonEmptyList Region): {Fail} Nat :=
  regions.productBy
    (.fewestSharedInstructions.orFail
      (unreachable := "no instructions shelter every robot")
      (gaveUp := "the search gave up before its bound on the region's states"))

theorem findNoneFalse ∀ (p: a → Bool) (xs: List a) (none: xs.find p = None): ∀ (x ∈ xs) => p x = False := match xs with
  | [] => x member => member.impossible
  | [y, ..ys] =>
    match c: p y with
      | False => x member =>
        match member with
          | Inl same => rewrite <- same then c
          | Inr later => findNoneFalse p ys none x later

theorem robotsApart ∀ (graph: Graph Position) (robots: RobotPositions) (reachesAnother: Position → Bool)
    (means: ∀ (robot: Position) => reachesAnother robot
      = robots.any (other => other != robot && other ∈ graph.reachable [robot]))
    (found: robots.toList.find reachesAnother = None):
    ∀ (robot ∈ robots) (other ∈ robots) => robot ≠ other → ¬graph.Reachable [robot] other :=
  robot atRobot other atOther different reaches =>
    let reached := graph.reachable [robot]
    let alone: robots.any (other => other != robot && other ∈ reached) = False :=
      rewrite <- means robot then
        findNoneFalse reachesAnother robots.toList found robot ((NonEmptyList.memToList robot robots).forward atRobot)
    let notOther :=
      (NonEmptyList.anyReadsFalse robots (other => other != robot && other ∈ reached)).forward alone other atOther
    match (Bool.andReadsFalse (other != robot) (other ∈ reached)).forward notOther with
      | Inl same => different (DecEq.neFalse other robot same).flipped
      | Inr missing =>
        Bool.trueNotFalse (Eq.trans ((Graph.reachableIff graph [robot] other).backward reaches).flipped missing)
