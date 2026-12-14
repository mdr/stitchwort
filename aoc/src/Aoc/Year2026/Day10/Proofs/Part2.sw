--| Part 2: the instruction graph's walks from the robots' starting tiles are
--| the instruction lists of the spec. Each robot stays in reach of where it
--| started (`InReach`), so no robot ever steps onto another's tile: that one
--| would be in reach of both, which `apart` rules out (`apartRoutes`). So
--| moving every robot where it is open (`moveAllRobots`) is the spec's
--| `moveAll` (`moveAgrees`), and a walk of A*'s graph is the spec's
--| instructions, as many (`walkInstructions`, `instructionsWalk`). For a
--| region, `fewestSharedInstructionsSound` and
--| `fewestSharedInstructionsNone`; for the answer, `part2Sound` and
--| `part2Fails`.

namespace Aoc.Year2026.Day10.Proofs
import Aoc.Year2026.Day10 (..)
import Aoc.Year2026.Day10.Spec (
  IsFewestSharedInstructions,
  Part2,
  SheltersAll,
  afterAll,
  allInShelters,
  canOccupy,
  moveAll
)
import Aoc.Common (Direction, Position, directions)
import Aoc.Common.Proofs (isPathAppend, memDirections, stepAdjacent, stepNotSelf)
import Std (
  Bool,
  Decidable,
  DecEq,
  Eq,
  Exists,
  Fail,
  Graph,
  InfiniteGraph,
  List,
  Nat,
  NonEmptyList,
  Option,
  Result,
  Text
)

--| Each robot is in reach of the tile it started on.
def InReach (region: Region) (positions: List Position): Prop :=
  List.All2 (Reaches region) region.robots.toList positions

--| The robots start in reach of where they start.
theorem startInReach ∀ (region: Region): InReach region region.robots.toList :=
  List.all2Refl (Reaches region) (robot => Witness [] (DecEq.refl robot)) region.robots.toList

--| Lists related pairwise, the second through `f`, are related to the
--| second mapped by `f`.
theorem all2MapRight ∀ (f: b → c) (r: a → c → Prop) (xs: List a) (ys: List b)
    (all: List.All2 (x y => r x (f y)) xs ys):
    List.All2 r xs (ys.map f) :=
  match xs, ys with
    | [], [] => Trivial
    | [x, ..xs], [y, ..ys] => Both all.left (all2MapRight f r xs ys all.right)

--| Moving every robot moves each.
theorem moveAllToList ∀ (region: Region) (robots: RobotPositions) (direction: Direction):
    (region.moveAllRobots robots direction).toList = robots.toList.map (region.move direction) :=
  NonEmptyList.mapToList robots (region.move direction)

--| Open tiles are those a robot may occupy.
theorem isOpenCanOccupy ∀ (region: Region) (position: Position): region.isOpen position = canOccupy region position :=
  match at: region.tiles.at position with
    | None => byComputing
    | Some tile => byComputing

--| Every robot sheltered is every robot in a shelter.
theorem allShelteredToList ∀ (region: Region) (robots: RobotPositions):
    region.allSheltered robots = allInShelters region robots.toList :=
  byComputing

--| A route, then one step onto a tile a robot may occupy.
theorem reachesStep ∀ (region: Region) (start from: Position) (direction: Direction) (next: Position)
    (reaches: Reaches region start from)
    (stepped: from.step direction = Some next)
    (open: canOccupy region next = True):
    Reaches region start next :=
  let (Witness steps route) := reaches
  Witness
    (steps ++ [next])
    (isPathAppend
      (canOccupy region)
      [next]
      next
      start
      steps
      from
      route
      (Both (stepAdjacent from direction next stepped) (Both open (DecEq.refl next))))

--| A robot's move keeps it in reach of where it started.
theorem moveReaches ∀ (region: Region) (direction: Direction) (start robot: Position)
    (reaches: Reaches region start robot):
    Reaches region start (region.move direction robot) :=
  match stepped: robot.step direction with
    | None => reaches
    | Some next =>
      match open: region.isOpen next with
        | False => reaches
        | True => reachesStep region start robot direction next reaches stepped open

--| Moving every robot keeps each in reach of where it started.
theorem movedInReach ∀ (region: Region) (robots: RobotPositions) (direction: Direction)
    (inReach: InReach region robots.toList):
    InReach region (region.moveAllRobots robots direction).toList :=
  all2MapRight
    (region.move direction)
    (Reaches region)
    region.robots.toList
    robots.toList
    (List.all2Weaken (start robot reaches => moveReaches region direction start robot reaches) _ _ inReach)

--| A robot in reach of where it started moves as the spec says: a tile it
--| steps onto holds no robot, as that one would be in reach of two robots'
--| starting tiles (`apartRoutes`), or be the robot itself.
theorem moveFree ∀ (region: Region) (positions: List Position) (direction: Direction) (robot: Position)
    (inReach: InReach region positions)
    (member: robot ∈ positions):
    region.move direction robot
      = (robot.step direction |> .filter (next => canOccupy region next && next ∉ positions) |> .getOrElse robot) :=
  match stepped: robot.step direction with
    | None => byComputing
    | Some next =>
      match open: canOccupy region next with
        | False => rewrite isOpenCanOccupy region next, open
        | True =>
          let free: next ∉ positions := taken =>
            let (Witness index atIndex) := List.getOfMem positions robot member
            let (Witness other atOther) := List.getOfMem positions next taken
            let (Witness start (Both started reaches)) :=
              List.all2GetRight (Reaches region) region.robots.toList positions inReach index robot atIndex
            let (Witness otherStart (Both otherStarted otherReaches)) :=
              List.all2GetRight (Reaches region) region.robots.toList positions inReach other next atOther
            match DecEq.split index other with
              | Inl same =>
                let stays: robot = next := Option.someInjective (Eq.trans atIndex.flipped (rewrite same then atOther))
                stepNotSelf robot direction (rewrite <- stays at stepped then stepped)
              | Inr differ =>
                apartRoutes region index other start otherStart next started otherStarted differ
                  (reachesStep region start robot direction next reaches stepped open)
                  otherReaches
          rewrite isOpenCanOccupy region next, open, Decidable.notComplete (List.decMem next positions) free

--| Moving every robot is the spec's `moveAll`.
theorem moveAgrees ∀ (region: Region) (robots: RobotPositions) (direction: Direction)
    (inReach: InReach region robots.toList):
    (region.moveAllRobots robots direction).toList = moveAll region robots.toList direction :=
  rewrite moveAllToList region robots direction then
    List.mapCongMem robots.toList (region.move direction) _ (robot member =>
      moveFree region robots.toList direction robot inReach member)

--| Following one instruction, then the rest.
theorem afterAllCons ∀ (region: Region) (positions: List Position) (direction: Direction) (more: List Direction):
    afterAll region positions [direction, ..more] = afterAll region (moveAll region positions direction) more :=
  byComputing

--| A walk of the instruction graph is instructions that end where it ends,
--| one for each edge.
theorem walkInstructions ∀ (region: Region) (robots: RobotPositions)
    (path: List (RobotPositions, Nat)) (finish: RobotPositions)
    (inReach: InReach region robots.toList) (walked: region.instructionGraph.Walk robots path finish):
    ∃ (instructions: List Direction) => afterAll region robots.toList instructions = finish.toList
      ∧ instructions.length = Graph.cost path :=
  match path, walked with
    | [], walked => Witness [] (Both (rewrite walked) byComputing)
    | [(next, weight), ..rest], (Both edge later) =>
      let (Both member isOne) :=
        (InfiniteGraph.walkFromNeighbours (directions.map ∘ region.moveAllRobots) robots next weight).forward edge
      let (Witness direction (Both _ moved)) := List.memMapElim (region.moveAllRobots robots) next directions member
      let nextInReach: InReach region next.toList := rewrite <- moved then movedInReach region robots direction inReach
      let (Witness more (Both ran length)) := walkInstructions region next rest finish nextInReach later
      let agrees: moveAll region robots.toList direction = next.toList :=
        rewrite <- moved then (moveAgrees region robots direction inReach).flipped
      Witness
        [direction, ..more]
        (Both
          (rewrite afterAllCons region robots.toList direction more, agrees then ran)
          (rewrite Graph.costCons next weight rest, isOne then arithmetic))

--| Instructions are a walk of the instruction graph, ending where they do,
--| an edge for each.
theorem instructionsWalk ∀ (region: Region) (instructions: List Direction) (robots: RobotPositions)
    (inReach: InReach region robots.toList):
    ∃ (path: List (RobotPositions, Nat)) (finish: RobotPositions) => region.instructionGraph.Walk robots path finish
      ∧ finish.toList = afterAll region robots.toList instructions
      ∧ Graph.cost path = instructions.length :=
  match instructions with
    | [] => Witness [] (Witness robots (Both byComputing (Both byComputing byComputing)))
    | [direction, ..more] =>
      let next := region.moveAllRobots robots direction
      let edge: (next, 1) ∈ region.instructionGraph.edges robots :=
        (InfiniteGraph.walkFromNeighbours (directions.map ∘ region.moveAllRobots) robots next 1).backward
          (Both (List.memMap directions direction (memDirections direction) (region.moveAllRobots robots)) byComputing)
      let (Witness path (Witness finish (Both walked (Both ends cost)))) :=
        instructionsWalk region more next (movedInReach region robots direction inReach)
      let agrees := moveAgrees region robots direction inReach
      Witness
        [(next, 1), ..path]
        (Witness finish
          (Both
            (Both edge walked)
            (Both
              (rewrite afterAllCons region robots.toList direction more, <- agrees then ends)
              (rewrite Graph.costCons next 1 path, cost then arithmetic))))

--| A* with the consistent heuristic and the bound on the robots' states:
--| what `fewestSharedInstructions` runs.
theorem fewestSharedInstructionsLeast ∀ (region: Region) (fewest: Nat)
    (found: region.fewestSharedInstructions = Some fewest):
    region.instructionGraph.LeastCost [region.robots] region.allSheltered fewest :=
  (InfiniteGraph.aStarBoundedSpec region.instructionGraph
        [region.robots]
        (region.fewestStillNeeded region.calculateShortestDistancesToShelter)
        region.allSheltered
        ((region.tiles.positionsWhere (.isOpen)).length.pow region.robots.length)
        (fewestStillNeededConsistent region)
        (robotStatesBounded region)
        fewest).forward found

--| When a region's count is found, it is the fewest instructions that
--| shelter every robot at once. Proof idea: A* found the least cost of a
--| walk to a state with every robot sheltered, and walks are instructions,
--| as many (`walkInstructions`, `instructionsWalk`).
theorem fewestSharedInstructionsSound ∀ (region: Region) (fewest: Nat)
    (found: region.fewestSharedInstructions = Some fewest):
    IsFewestSharedInstructions region fewest :=
  let (Both reaches below) := fewestSharedInstructionsLeast region fewest found
  let (Witness source (Witness path (Witness finish (Both member (Both walked (Both atGoal cost)))))) := reaches
  let fromRobots: source = region.robots := match member with
    | Inl same => same.flipped
    | Inr none => none.impossible
  let (Witness instructions (Both ran length)) :=
    walkInstructions region region.robots path finish (startInReach region) (rewrite fromRobots at walked then walked)
  Both (Witness instructions (Both (rewrite ran then atGoal) (rewrite length, cost))) (others shelters =>
    let (Witness path2 (Witness finish2 (Both walked2 (Both ends cost2)))) :=
      instructionsWalk region others region.robots (startInReach region)
    let le :=
      below region.robots path2 finish2
        (Inl byComputing)
        walked2
        (rewrite allShelteredToList region finish2, ends then shelters)
    rewrite <- cost2 then le)

--| When a region has no count, no instructions shelter every robot at once:
--| they would be a walk to a state A* found unreachable.
theorem fewestSharedInstructionsNone ∀ (region: Region)
    (none: region.fewestSharedInstructions = None):
    ¬∃ (instructions: List Direction) => SheltersAll region instructions :=
  (Witness instructions shelters) =>
    let (Witness path (Witness finish (Both walked (Both ends _)))) :=
      instructionsWalk region instructions region.robots (startInReach region)
    let notGoal :=
      InfiniteGraph.aStarBoundedNone region.instructionGraph
        [region.robots]
        (region.fewestStillNeeded region.calculateShortestDistancesToShelter)
        region.allSheltered
        ((region.tiles.positionsWhere (.isOpen)).length.pow region.robots.length)
        (fewestStillNeededConsistent region)
        (robotStatesBounded region)
        none
        finish
        (region.robots, path, Inl byComputing, walked)
    Bool.falseNotTrue (Eq.trans notGoal.flipped (rewrite allShelteredToList region finish, ends then shelters))

--| A region's count, or why there is none.
def sharedCount (region: Region): {Fail} Nat :=
  region.fewestSharedInstructions.orFail "no instructions shelter every robot"

--| A region's count, when it has one, is what the search found...
theorem sharedCountFound ∀ (region: Region) (count: Nat)
    (found: Fail.toResult (() => sharedCount region) = Ok count):
    region.fewestSharedInstructions = Some count :=
  let read: Option.toResult region.fewestSharedInstructions "no instructions shelter every robot" = Ok count :=
    Eq.trans (Fail.toResultNeed "no instructions shelter every robot" region.fewestSharedInstructions).flipped found
  match e: region.fewestSharedInstructions with | Some other => rewrite Result.okInjective read

--| ...and a region without one found none.
theorem sharedCountMissing ∀ (region: Region) (message: Text)
    (failed: Fail.toResult (() => sharedCount region) = Err message):
    region.fewestSharedInstructions = None :=
  let read: Option.toResult region.fewestSharedInstructions "no instructions shelter every robot" = Err message :=
    Eq.trans (Fail.toResultNeed "no instructions shelter every robot" region.fewestSharedInstructions).flipped failed
  match e: region.fewestSharedInstructions with | None => byComputing

--| When part 2 finds an answer, it is the product of each region's fewest
--| instructions that shelter every robot at once.
theorem part2Sound ∀ (regions: NonEmptyList Region) (answer: Nat)
    (found: Fail.toResult (() => solvePart2 regions) = Ok answer):
    Part2 regions answer :=
  let steps := Eq.trans (NonEmptyList.productByToResult sharedCount regions).flipped found
  match traversed: Result.traverse regions.toList (region => Fail.toResult (() => sharedCount region)) with
    | Ok counts =>
      let each :=
        Result.traverseAll2 _ IsFewestSharedInstructions
          (region count got => fewestSharedInstructionsSound region count (sharedCountFound region count got))
          regions.toList
          counts
          traversed
      Witness counts
        (Both
          (List.all2Length _ regions.toList counts each).flipped
          (Both
            (List.all2Zip IsFewestSharedInstructions regions.toList counts each)
            (Result.okInjective steps).flipped))

--| When part 2 fails, some region has no instructions that shelter every
--| robot at once.
theorem part2Fails ∀ (regions: NonEmptyList Region) (message: Text)
    (failed: Fail.toResult (() => solvePart2 regions) = Err message):
    ∃ (region ∈ regions) => ¬∃ (instructions: List Direction) => SheltersAll region instructions :=
  let steps := Eq.trans (NonEmptyList.productByToResult sharedCount regions).flipped failed
  match traversed: Result.traverse regions.toList (region => Fail.toResult (() => sharedCount region)) with
    | Err error =>
      let (region, member, Witness other regionFailed) := Result.traverseErr _ regions.toList error traversed
      (
        region,
        (NonEmptyList.memToList region regions).backward member,
        fewestSharedInstructionsNone region (sharedCountMissing region other regionFailed)
      )
