--| What `fewestInstructions`'s `shortestPathLengthToShelter` finds for a
--| robot: the fewest steps of any path through tiles a robot may occupy to
--| a shelter, or none when no such path reaches a shelter.

namespace Aoc.Year2026.Day10.Proofs
import Aoc.Year2026.Day10 (..)
import Aoc.Year2026.Day10.Spec (canOccupy)
import Aoc.Common (Position, isPath)
import Aoc.Common.Proofs (gridGraphUnit, gridPathWalk, gridWalkPath, memGridPositionsWhere)
import Std (DecEq, Eq, Exists, Graph, List, Nat, Option, Void)

--| What `fewestInstructions`'s `shortestPathLengthToShelter` reads before
--| `orFail`: the least of the shelters' distances from the robot, or none.
def nearestShelterSteps (region: Region) (robot: Position): Option Nat :=
  let distances := region.graph.breadthFirst [robot]
  region.shelters.filterMap distances.get |> .minimum

--| Steps from `from` to `to` through tiles a robot may occupy.
def IsRoute (region: Region) (from: Position) (steps: List Position) (to: Position): Prop :=
  isPath (canOccupy region) from steps to = True

--| A shelter of the region.
def IsShelter (region: Region) (position: Position): Prop := region.tiles.at position = Some Shelter

--| A shelter is one of the region's shelters...
theorem shelterListed ∀ (region: Region) (position: Position)
    (shelter: IsShelter region position):
    position ∈ region.shelters :=
  (memGridPositionsWhere region.tiles (== Shelter) position).backward (Witness Shelter (Both shelter byComputing))

--| ...and each of those is a shelter.
theorem listedShelter ∀ (region: Region) (position: Position)
    (listed: position ∈ region.shelters):
    IsShelter region position :=
  Exists.elim ((memGridPositionsWhere region.tiles (== Shelter) position).forward listed) (tile both =>
    rewrite both.left, DecEq.sound both.right)

--| Breadth-first search over the region's graph finds the fewest steps.
theorem regionShortest ∀ (region: Region) (robot: Position):
    Graph.Shortest region.graph [(robot, 0)] (region.graph.breadthFirst [robot]) :=
  Graph.breadthFirstShortest region.graph [robot] (gridGraphUnit region.tiles Tile.isOpen)

--| A route's steps are a walk of the region's graph, as long.
theorem routeWalk ∀ (region: Region) (from: Position) (steps: List Position) (to: Position)
    (route: IsRoute region from steps to):
    ∃ (walk: List (Position, Nat)) => region.graph.Walk from walk to ∧ Graph.cost walk = steps.length :=
  gridPathWalk region.tiles Tile.isOpen from steps to route

--| A walk of the region's graph is a route, as long.
theorem walkRoute ∀ (region: Region) (from: Position) (walk: List (Position, Nat))
    (to: Position) (walked: region.graph.Walk from walk to):
    IsRoute region from (walk.map Pair.fst) to ∧ Graph.cost walk = (walk.map Pair.fst).length :=
  let (Both route cost) := gridWalkPath region.tiles Tile.isOpen from walk to walked
  Both route (rewrite List.lengthMap walk Pair.fst then cost)

--| A route to a shelter is no shorter than what breadth-first search found
--| there.
theorem routeBound ∀ (region: Region) (robot: Position) (steps: List Position) (shelter: Position)
    (route: IsRoute region robot steps shelter):
    ∃ (found: Nat) => (region.graph.breadthFirst [robot]).get shelter = Some found ∧ found ≤ steps.length :=
  let (Witness walk (Both walked cost)) := routeWalk region robot steps shelter route
  let (Witness found (Both got le)) := (regionShortest region robot).right robot 0 (Inl byComputing) walk shelter walked
  Witness found (Both got (arithmetic))

--| When a robot's count is found, a route of that many steps takes it to a
--| shelter... Proof idea: the count is the least distance search found to a
--| shelter, and each distance found is a walk's from the robot, which is a
--| route.
theorem nearestRoute ∀ (region: Region) (robot: Position) (fewest: Nat)
    (found: nearestShelterSteps region robot = Some fewest):
    ∃ (steps: List Position) (shelter: Position) => IsRoute region robot steps shelter
      ∧ IsShelter region shelter
      ∧ steps.length = fewest :=
  let distances := region.graph.breadthFirst [robot]
  let (Both member least) := List.minimumSome (region.shelters.filterMap distances.get) fewest found
  let (Witness shelter (Both listed got)) := (List.memFilterMap distances.get fewest region.shelters).forward member
  let (Witness source (Witness start (Witness walk (Both isSource (Both walked cost))))) :=
    (regionShortest region robot).left shelter fewest got
  match isSource with
    | Inr none => none.impossible
    | Inl same =>
      let fromRobot: robot = source := Eq.cong Pair.fst same
      let startZero: 0 = start := Eq.cong Pair.snd same
      let (Both route length) := walkRoute region source walk shelter walked
      Witness
        (walk.map Pair.fst)
        (Witness shelter
          (Both (rewrite fromRobot then route) (Both (listedShelter region shelter listed) (arithmetic))))

--| ...and no route to a shelter is shorter.
theorem nearestLeast ∀ (region: Region) (robot: Position) (fewest: Nat)
    (found: nearestShelterSteps region robot = Some fewest)
    (steps: List Position) (shelter: Position)
    (route: IsRoute region robot steps shelter)
    (isShelter: IsShelter region shelter):
    fewest ≤ steps.length :=
  let distances := region.graph.breadthFirst [robot]
  let (Witness at (Both got le)) := routeBound region robot steps shelter route
  let member :=
    List.memFilterMapIntro distances.get shelter at region.shelters (shelterListed region shelter isShelter) got
  let least := (List.minimumSome (region.shelters.filterMap distances.get) fewest found).right at member
  arithmetic

--| When none is found, no route takes the robot to a shelter.
theorem nearestNone ∀ (region: Region) (robot: Position)
    (found: nearestShelterSteps region robot = None)
    (steps: List Position) (shelter: Position)
    (route: IsRoute region robot steps shelter)
    (isShelter: IsShelter region shelter):
    Void :=
  let distances := region.graph.breadthFirst [robot]
  let (Witness at (Both got le)) := routeBound region robot steps shelter route
  List.minimumNone
    (region.shelters.filterMap distances.get)
    found
    at
    (List.memFilterMapIntro distances.get shelter at region.shelters (shelterListed region shelter isShelter) got)
