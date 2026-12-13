namespace Aoc.Year2026.Day10
import Std (Bool, DecEq, Eq, Exists, Fail, Graph, InfiniteGraph, IO, List, Map, Nat, NonEmptyList, Option, Result, Text)
import Aoc.Common (Direction, Grid, Position, directions, parseGridWith)
import Aoc.Common.Proofs (cellPositionsDistinct, keptCell, memGridPositionsWhere)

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
    match Region.of tiles with
      | Err NoRobots => Fail.fail "a region has no robots"
      | Err (RobotReachesAnother robot) => Fail.fail "the robot at ${robot} can reach another robot"
      | Ok region => region
  input.splitOn "\n\n" |> .map parseRegion

--| Why tiles aren't a region.
type RegionProblem = | NoRobots | RobotReachesAnother (robot: Position)

--| The region of the tiles: its robots are those on Robot tiles, each on its
--| own.
def Region.of (tiles: Grid Tile): Result Region RegionProblem :=
  match found: (tiles.positionsWhere (== Robot)).nonEmpty with
    | None => Err NoRobots
    | Some robots =>
      let listed := List.toListOfNonEmpty (tiles.positionsWhere (== Robot)) robots found
      Region.ifApart tiles robots (robotsOnRobotTiles tiles robots listed) (robotsOwnTiles tiles robots listed)
        |> .mapError RobotReachesAnother

def Region.ifApart (tiles: Grid Tile) (robots: RobotPositions)
    (onRobotTiles: ∀ (robot ∈ robots) => tiles.at robot = Some Robot) (ownTiles: robots.toList.Distinct):
    Result Region Position :=
  let graph := tiles.graph (.isOpen)
  def reachesAnother (robot: Position): Bool :=
    let reached := graph.reachable [robot]
    robots.any (other => other != robot && other ∈ reached)
  match found: robots.toList.find reachesAnother with
    | Some robot => Err robot
    | None =>
      Ok {
        tiles,
        robots,
        onRobotTiles,
        ownTiles,
        apart = robotsApart graph robots reachesAnother (_ => byComputing) found
      }

def Region.shelters (region: Region): List Position := region.tiles.positionsWhere (== Shelter)

def Region.graph (region: Region): Graph Position := region.tiles.graph (.isOpen)

def Region.fewestInstructions (region: Region): {Fail} Nat :=
  let graph := region.graph
  region.robots.sumBy (robot =>
    shortestPathLengthToShelter graph region.shelters robot |> .orFail "the robot at ${robot} can reach no shelter")

--| The fewest steps from `robot` to any of the `shelters`; none if it can
--| reach none of them.
def shortestPathLengthToShelter (graph: Graph Position) (shelters: List Position) (robot: Position): Option Nat :=
  let distances := graph.breadthFirst [robot]
  shelters.filterMap distances.get |> .minimum

def solvePart1 (regions: NonEmptyList Region): {Fail} Nat := regions.productBy .fewestInstructions

def Region.isOpen (region: Region) (position: Position): Bool := region.tiles.at position |> .any (.isOpen)

def Region.move (region: Region) (direction: Direction) (robot: Position): Position :=
  robot.step direction |> .filter region.isOpen |> .getOrElse robot

def Region.moveAllRobots (region: Region) (robots: RobotPositions) (direction: Direction): RobotPositions :=
  robots.map (region.move direction)

--| Where the robots go for each instruction that can be sent.
def Region.afterEachInstruction (region: Region) (robots: RobotPositions): List RobotPositions :=
  directions.map (region.moveAllRobots robots)

def Region.instructionGraph (region: Region): InfiniteGraph RobotPositions :=
  InfiniteGraph.fromNeighbours region.afterEachInstruction

def Region.allSheltered (region: Region) (robots: RobotPositions): Bool :=
  robots.all (robot => region.tiles.at robot == Some Shelter)

def Region.calculateShortestDistancesToShelter (region: Region): Map Position Nat :=
  region.graph.breadthFirst region.shelters

def Region.fewestStillNeeded (region: Region) (shortestDistancesToShelter: Map Position Nat) (robots: RobotPositions):
    Nat :=
  robots.maximumOf (robot => shortestDistancesToShelter.getOr robot (fallback := 0))

--| How many states the robots can be in: each robot on any open tile.
def Region.maxPossibleStatesBound (region: Region): Nat :=
  (region.tiles.positionsWhere (.isOpen)).length.pow region.robots.length

def Region.fewestSharedInstructions (region: Region): Option Nat :=
  let shortestDistancesToShelter := region.calculateShortestDistancesToShelter
  region.instructionGraph.aStarBounded
    (sources := [region.robots])
    (heuristic := region.fewestStillNeeded shortestDistancesToShelter)
    (goal := region.allSheltered)
    (vertices := region.maxPossibleStatesBound)
    (consistent := fewestStillNeededConsistent region)
    (bounded := robotStatesBounded region)

def solvePart2 (regions: NonEmptyList Region): {Fail} Nat :=
  regions.productBy (.fewestSharedInstructions.orFail "no instructions shelter every robot")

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
    ∀ (robot other ∈ robots) => robot ≠ other → ¬graph.Reachable [robot] other :=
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

--| The robots read from the Robot tiles are on Robot tiles...
theorem robotsOnRobotTiles ∀ (tiles: Grid Tile) (robots: RobotPositions)
    (listed: robots.toList = tiles.positionsWhere (== Robot)):
    ∀ (robot ∈ robots) => tiles.at robot = Some Robot :=
  robot member =>
    let inList: robot ∈ tiles.positionsWhere (== Robot) :=
      rewrite <- listed then (NonEmptyList.memToList robot robots).forward member
    Exists.elim ((memGridPositionsWhere tiles (== Robot) robot).forward inList) (tile both =>
      rewrite both.left, DecEq.sound both.right)

--| ...and no two are on the same tile.
theorem robotsOwnTiles ∀ (tiles: Grid Tile) (robots: RobotPositions)
    (listed: robots.toList = tiles.positionsWhere (== Robot)):
    robots.toList.Distinct :=
  let kept :=
    List.distinctMapFilterMap
      (match some | (here, tile) if tile == Robot => here)
      Pair.fst
      (position => position)
      (cell position made => (keptCell (== Robot) cell.fst cell.snd position made).left.flipped)
      tiles.cells
      (cellPositionsDistinct tiles.rows)
  let positions: (tiles.positionsWhere (== Robot)).Distinct :=
    rewrite <- List.mapId (tiles.positionsWhere (== Robot)) then kept
  rewrite <- listed at positions then positions
