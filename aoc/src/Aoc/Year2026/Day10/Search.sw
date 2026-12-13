--| What part 2's search needs proved: its heuristic, the fewest steps still
--| needed by the robot furthest from a shelter, never drops by more than one
--| an instruction (`fewestStillNeededConsistent`), and the robots can be in
--| no more states than `maxPossibleStatesBound` (`robotStatesBounded`).

namespace Aoc.Year2026.Day10
import Std (Bool, DecEq, Eq, Exists, Graph, InfiniteGraph, List, Map, Nat, NonEmptyList, Option)
import Aoc.Common (Direction, Position, adjacent, directions)
import Aoc.Common.Proofs (
  adjacentSymmetric,
  gridGraphUnit,
  gridOpen,
  gridPathWalk,
  gridWalkPath,
  isPathEnd,
  memGridPositionsWhere,
  stepAdjacent
)

--| The shortest distances are the fewest steps from some shelter.
theorem shelterDistancesShortest ∀ (region: Region):
    Graph.Shortest region.graph
      (region.shelters.map (shelter => (shelter, 0)))
      region.calculateShortestDistancesToShelter :=
  Graph.breadthFirstShortest region.graph region.shelters (gridGraphUnit region.tiles Tile.isOpen)

--| A shelter's tile is open.
theorem shelterOpen ∀ (region: Region) (shelter: Position)
    (listed: shelter ∈ region.shelters):
    gridOpen region.tiles Tile.isOpen shelter = True :=
  Exists.elim ((memGridPositionsWhere region.tiles (== Shelter) shelter).forward listed) (tile both =>
    rewrite both.left, DecEq.sound both.right)

--| A tile some shelter reaches is open.
theorem reachedOpen ∀ (region: Region) (position: Position)
    (cost: Nat) (reached: region.graph.Reached (region.shelters.map (shelter => (shelter, 0))) position cost):
    gridOpen region.tiles Tile.isOpen position = True :=
  let (Witness source (Witness start (Witness path (Both member (Both walked _))))) := reached
  let (Witness shelter (Both listed same)) :=
    List.memMapElim (shelter => (shelter, 0)) (source, start) region.shelters member
  let fromShelter: shelter = source := Eq.cong Pair.fst same
  let (Both route _) := gridWalkPath region.tiles Tile.isOpen source path position walked
  isPathEnd
    (gridOpen region.tiles Tile.isOpen)
    source
    (path.map Pair.fst)
    position
    (rewrite <- fromShelter then shelterOpen region shelter listed)
    route

--| A step between open tiles lowers the distance to a shelter by at most
--| one. Proof idea: a tile with a distance is reached from a shelter, so
--| the open tile next to it is too; the walk there, then back, bounds the
--| first tile's distance by the second's plus one.
theorem distanceDropsByOne ∀ (region: Region) (from next: Position)
    (near: adjacent from next = True)
    (open: gridOpen region.tiles Tile.isOpen next = True):
    region.calculateShortestDistancesToShelter.getOr from 0
      ≤ 1 + region.calculateShortestDistancesToShelter.getOr next 0 :=
  let distances := region.calculateShortestDistancesToShelter
  let (Both found least) := shelterDistancesShortest region
  match atFrom: distances.get from with
    | None =>
      let fromIs: distances.getOr from 0 = 0 := rewrite <- Map.getOrElseGet distances from 0, atFrom
      arithmetic
    | Some cost =>
      let fromIs: distances.getOr from 0 = cost := rewrite <- Map.getOrElseGet distances from 0, atFrom
      let reached := found from cost atFrom
      let (Witness source (Witness start (Witness path (Both member (Both walked _))))) := reached
      let (Witness step (Both stepWalked _)) :=
        gridPathWalk region.tiles Tile.isOpen from [next] next (Both near (Both open (DecEq.refl next)))
      let (Witness nextCost (Both atNext _)) :=
        least source start member
          (path ++ step)
          next
          (Graph.walkAppend region.graph step next source path from walked stepWalked)
      let nextIs: distances.getOr next 0 = nextCost := rewrite <- Map.getOrElseGet distances next 0, atNext
      let (Witness source2 (Witness start2 (Witness path2 (Both member2 (Both walked2 costIs2))))) :=
        found next nextCost atNext
      let (Witness back (Both backWalked backCost)) :=
        gridPathWalk region.tiles Tile.isOpen next
          [from]
          from
          (Both
            (rewrite adjacentSymmetric next from then near)
            (Both (reachedOpen region from cost reached) (DecEq.refl from)))
      let (Witness fromCost (Both atFromAgain fromLe)) :=
        least source2 start2 member2
          (path2 ++ back)
          from
          (Graph.walkAppend region.graph back from source2 path2 next walked2 backWalked)
      let same: fromCost = cost := Option.someInjective (Eq.trans atFromAgain.flipped atFrom)
      let joined := Graph.costAppend path2 back
      arithmetic

--| A robot's move lowers its distance to a shelter by at most one.
theorem moveDistance ∀ (region: Region) (direction: Direction) (robot: Position):
    region.calculateShortestDistancesToShelter.getOr robot 0
      ≤ 1 + region.calculateShortestDistancesToShelter.getOr (region.move direction robot) 0 :=
  match stepped: robot.step direction with
    | None => arithmetic
    | Some next =>
      match open: region.isOpen next with
        | False => arithmetic
        | True => distanceDropsByOne region robot next (stepAdjacent robot direction next stepped) open

--| A robot on a shelter is no steps from one.
theorem shelteredDistance ∀ (region: Region) (robot: Position)
    (sheltered: (region.tiles.at robot == Some Shelter) = True):
    region.calculateShortestDistancesToShelter.getOr robot 0 = 0 :=
  let distances := region.calculateShortestDistancesToShelter
  let listed :=
    (memGridPositionsWhere region.tiles (== Shelter) robot).backward
      (Witness Shelter (Both (DecEq.sound sheltered) byComputing))
  let (Witness found (Both atRobot le)) :=
    (shelterDistancesShortest region).right robot 0
      (List.memMap region.shelters robot listed (shelter => (shelter, 0)))
      []
      robot
      byComputing
  rewrite <- Map.getOrElseGet distances robot 0, atRobot then arithmetic

--| The fewest instructions still needed drop by at most one an
--| instruction, and are none once every robot is sheltered, so A* finds the
--| fewest. Proof idea: the robot furthest from a shelter moves at most one
--| step closer (`moveDistance`), and a sheltered robot is no steps from one.
theorem fewestStillNeededConsistent ∀ (region: Region):
    region.instructionGraph.Consistent
      (region.fewestStillNeeded region.calculateShortestDistancesToShelter)
      region.allSheltered :=
  let distance := (robot: Position) => region.calculateShortestDistancesToShelter.getOr robot 0
  Both
    (robots next weight edge =>
      let (Both member _) :=
        (InfiniteGraph.walkFromNeighbours (directions.map ∘ region.moveAllRobots) robots next weight).forward edge
      let (Witness direction (Both _ moved)) := List.memMapElim (region.moveAllRobots robots) next directions member
      let (furthest, isMember, attained) := NonEmptyList.maximumOfAttained robots distance
      let drop := moveDistance region direction furthest
      let after :=
        NonEmptyList.maximumOfGe next distance
          (region.move direction furthest)
          (rewrite <- moved then NonEmptyList.mapMem robots (region.move direction) furthest isMember)
      arithmetic)
    (robots sheltered =>
      let (furthest, isMember, attained) := NonEmptyList.maximumOfAttained robots distance
      let zero :=
        shelteredDistance region furthest
          ((NonEmptyList.allReads robots (robot => region.tiles.at robot == Some Shelter)).forward sheltered furthest
              isMember)
      arithmetic)

--| Each robot on an open tile, as many robots as the region has.
def Region.PossibleState (region: Region) (robots: List Position): Prop :=
  robots.length = region.robots.length ∧ robots ⊆ region.tiles.positionsWhere (.isOpen)

--| Bounds on lists carry over to the non-empty lists they are.
theorem atMostNonEmpty ∀ (holds: List a → Prop) (count: Nat)
    (few: List.AtMost holds count):
    List.AtMost ((xs: NonEmptyList a) => holds xs.toList) count :=
  items distinct each =>
    let mapped :=
      few
        (items.map NonEmptyList.toList)
        (List.distinctMap items distinct NonEmptyList.toList NonEmptyList.toListInjective)
        (list member =>
          let (Witness xs (Both inItems same)) := List.memMapElim NonEmptyList.toList list items member
          rewrite <- same then each xs inItems)
    rewrite <- List.lengthMap items NonEmptyList.toList then mapped

--| An open tile is listed among them.
theorem openListed ∀ (region: Region) (position: Position)
    (open: region.isOpen position = True):
    position ∈ region.tiles.positionsWhere (.isOpen) :=
  match at: region.tiles.at position with
    | Some tile =>
      (memGridPositionsWhere region.tiles (.isOpen) position).backward (Witness tile (Both byComputing open))

--| A robot moves onto an open tile, or stays where it is.
theorem moveListed ∀ (region: Region) (direction: Direction) (robot: Position)
    (listed: robot ∈ region.tiles.positionsWhere (.isOpen)):
    region.move direction robot ∈ region.tiles.positionsWhere (.isOpen) :=
  match stepped: robot.step direction with
    | None => listed
    | Some next =>
      match open: region.isOpen next with
        | False => listed
        | True => openListed region next open

--| The robots can be in at most `maxPossibleStatesBound` states, the open
--| tiles' count to the power of the robots': each on an open tile, so a
--| list of that many open tiles (`List.atMostLists`).
theorem robotStatesBounded ∀ (region: Region):
    region.instructionGraph.Bounded
      [region.robots]
      ((region.tiles.positionsWhere (.isOpen)).length.pow region.robots.length) :=
  let openTiles := region.tiles.positionsWhere (.isOpen)
  let maxPossibleStatesBound := openTiles.length.pow region.robots.length
  InfiniteGraph.boundedOfInvariant region.instructionGraph
    [region.robots]
    (robots => region.PossibleState robots.toList)
    maxPossibleStatesBound
    (source member =>
      match member with
        | Inr none => none.impossible
        | Inl same =>
          rewrite <- same then
            Both byComputing (robot isRobot =>
              let onRobot := region.onRobotTiles robot ((NonEmptyList.memToList robot region.robots).backward isRobot)
              openListed region robot (rewrite onRobot)))
    (robots possible next weight edge =>
      let (Both member _) :=
        (InfiniteGraph.walkFromNeighbours (directions.map ∘ region.moveAllRobots) robots next weight).forward edge
      let (Witness direction (Both _ moved)) := List.memMapElim (region.moveAllRobots robots) next directions member
      let listedIs: next.toList = robots.toList.map (region.move direction) :=
        rewrite <- moved then NonEmptyList.mapToList robots (region.move direction)
      rewrite listedIs then
        Both (rewrite List.lengthMap robots.toList (region.move direction) then possible.left) (robot isMember =>
          let (Witness from (Both wasMember same)) :=
            List.memMapElim (region.move direction) robot robots.toList isMember
          rewrite <- same then moveListed region direction from (possible.right from wasMember)))
    (atMostNonEmpty _ maxPossibleStatesBound
      (List.atMostLists (robot => robot ∈ openTiles) openTiles.length region.robots.length (List.atMostMem openTiles)))
