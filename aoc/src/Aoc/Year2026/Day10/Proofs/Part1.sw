--| Part 1: each robot's count is the fewest steps of a route to a shelter
--| (Nearest.sw). Instructions to one robot trace a route for it (`trail`),
--| so any instructions that shelter every robot number at least the sum
--| (`sumAtMost`). The robots can't reach each other (`apart`), so no robot
--| ever stands on another's route, before or after that one has moved, and
--| each can follow its own route in turn (`followAll`), which takes the sum.
--| For a region, `fewestInstructionsSound` and `fewestInstructionsFails`;
--| for the answer, `part1Sound` and `part1Fails`.

namespace Aoc.Year2026.Day10.Proofs
import Aoc.Year2026.Day10 (..)
import Aoc.Year2026.Day10.Spec (IsFewestInstructions, Part1, Shelters, afterEach, allInShelters, canOccupy)
import Aoc.Common (Direction, Position)
import Aoc.Common.Proofs (isPathAppend, isPathPrefix, isPathReverse)
import Std (Bool, DecEq, Eq, Exists, Fail, List, Nat, NonEmptyList, Option, Result, Text, Void)

--| Some route takes a robot from `from` to `to`.
def Reaches (region: Region) (from to: Position): Prop := ∃ (steps: List Position) => IsRoute region from steps to

--| What `fewestInstructions` sums: each robot's count.
def RobotCounts (region: Region) (counts: List Nat): Prop :=
  List.All2
    (robot count => shortestPathLengthToShelter region.graph region.shelters robot = Some count)
    region.robots.toList
    counts

--| A robot starts on a tile it may occupy.
theorem robotOpen ∀ (region: Region) (index: Nat) (robot: Position)
    (found: region.robots.toList.get index = Some robot):
    canOccupy region robot = True :=
  let member :=
    (NonEmptyList.memToList robot region.robots).backward (List.memOfGet region.robots.toList index robot found)
  rewrite region.onRobotTiles robot member

--| No tile is reached by two robots. Proof idea: walking back from the tile
--| to the second robot, whose own tile is open, joins the first robot's
--| route to it, so the first would reach the second, which `apart` rules
--| out (the robots being on different tiles, `ownTiles`).
theorem apartRoutes ∀ (region: Region) (index other: Nat) (robot otherRobot tile: Position)
    (atIndex: region.robots.toList.get index = Some robot)
    (atOther: region.robots.toList.get other = Some otherRobot)
    (differ: index ≠ other)
    (reaches: Reaches region robot tile)
    (otherReaches: Reaches region otherRobot tile):
    Void :=
  let robots := region.robots.toList
  let distinctRobots: robot ≠ otherRobot := same =>
    differ (List.distinctGetInjective robots region.ownTiles index other robot atIndex (rewrite same then atOther))
  let (Witness steps route) := reaches
  let (Witness otherSteps otherRoute) := otherReaches
  let (Witness back (Both backRoute backLength)) :=
    isPathReverse (canOccupy region) otherRobot otherSteps tile (robotOpen region other otherRobot atOther) otherRoute
  let joined := isPathAppend (canOccupy region) back otherRobot robot steps tile route backRoute
  let (Witness walk (Both walked cost)) := routeWalk region robot (steps ++ back) otherRobot joined
  region.apart robot
    ((NonEmptyList.memToList robot region.robots).backward (List.memOfGet robots index robot atIndex))
    otherRobot
    ((NonEmptyList.memToList otherRobot region.robots).backward (List.memOfGet robots other otherRobot atOther))
    distinctRobots
    (Witness robot (Witness walk (Both (Inl byComputing) walked)))

--| Every robot is on a shelter.
theorem allShelteredOf ∀ (region: Region) (positions: List Position)
    (sheltered: ∀ (index: Nat) (tile: Position) => positions.get index = Some tile → IsShelter region tile):
    allInShelters region positions = True :=
  (List.allIff positions (position => region.tiles.at position == Some Shelter)).backward
    (List.allOfMem _ positions (tile member =>
      let (Witness index got) := List.getOfMem positions tile member
      rewrite sheltered index tile got then DecEq.refl (Some Shelter)))

--| The robots at `indices`, still where they started, each with a route to
--| a shelter, follow their routes in turn, robots elsewhere being on
--| shelters already; every robot is in reach of where it started. That
--| shelters every robot, in as many instructions as the routes have steps.
--| Proof idea: no other robot is on a robot's route, as it would reach a
--| tile that robot reaches (`apartRoutes`), so `followRoute` moves it to
--| its shelter, which keeps the conditions for the rest.
theorem followAll ∀ (region: Region) (stepsOf: Nat → Nat) (indices: List Nat)
    (positions: List Position) (distinct: indices.Distinct)
    (routes: ∀ (index ∈ indices) => ∃ (start: Position) (steps: List Position) (shelter: Position) =>
      region.robots.toList.get index = Some start
        ∧ IsRoute region start steps shelter
        ∧ IsShelter region shelter
        ∧ steps.length = stepsOf index)
    (waiting: ∀ (index ∈ indices) => positions.get index = region.robots.toList.get index)
    (sheltered: ∀ (index: Nat) (tile: Position) => positions.get index = Some tile
      → index ∉ indices
      → IsShelter region tile)
    (inReach: ∀ (index: Nat) (tile: Position) => positions.get index = Some tile
      → ∃ (start: Position) => region.robots.toList.get index = Some start ∧ Reaches region start tile):
    ∃ (instructions: List (Nat, Direction)) (final: List Position) => afterEach region positions instructions
      = Some final
      ∧ allInShelters region final = True
      ∧ instructions.length = indices.sumBy stepsOf :=
  match indices with
    | [] =>
      Witness []
        (Witness positions
          (Both byComputing
            (Both
              (allShelteredOf region positions (index tile got => sheltered index tile got .impossible))
              byComputing)))
    | [index, ..rest] =>
      let (Witness start (Witness steps (Witness shelter (Both atStart (Both route (Both isShelter length)))))) :=
        routes index (Inl byComputing)
      let here: positions.get index = Some start := rewrite waiting index (Inl byComputing) then atStart
      let below := List.getSomeLt positions index start here
      let clear: ∀ (tile ∈ steps) (other: Nat) => positions.get other = Some tile → other = index :=
        tile member other got =>
          match DecEq.split other index with
            | Inl same => same
            | Inr differ =>
              let (Witness otherStart (Both otherAt otherReaches)) := inReach other tile got
              let before := isPathPrefix (canOccupy region) start steps shelter route tile member
              (apartRoutes region index other start otherStart tile atStart otherAt
                (same => differ same.flipped)
                before
                otherReaches).impossible
      let (Witness first (Both ranFirst firstLength)) :=
        followRoute region index steps start shelter positions here route clear
      let moved := positions.set index shelter
      let notRest: index ∉ rest := distinct.left
      let (Witness more (Witness final (Both ranMore (Both allIn moreLength)))) :=
        followAll region stepsOf rest moved distinct.right
          (other member => routes other (Inr member))
          (other member =>
            let differ: other ≠ index := same => notRest (rewrite <- same then member)
            rewrite List.getSetOther positions index shelter other differ then waiting other (Inr member))
          (other tile got out =>
            match DecEq.split other index with
              | Inl same =>
                let there: tile = shelter :=
                  Option.someInjective
                    (Eq.trans got.flipped (rewrite same then List.getSet positions index shelter below))
                rewrite there then isShelter
              | Inr differ =>
                sheltered other tile
                  (rewrite List.getSetOther positions index shelter other differ at got then got)
                  (match
                    | Inl same => differ same.flipped
                    | Inr later => out later))
          (other tile got =>
            match DecEq.split other index with
              | Inl same =>
                let there: tile = shelter :=
                  Option.someInjective
                    (Eq.trans got.flipped (rewrite same then List.getSet positions index shelter below))
                Witness start (Both (rewrite same then atStart) (Witness steps (rewrite there then route)))
              | Inr differ =>
                inReach other tile (rewrite List.getSetOther positions index shelter other differ at got then got))
      Witness
        (first ++ more)
        (Witness final
          (Both
            (rewrite afterEachAppend region positions first more, ranFirst then ranMore)
            (Both allIn (rewrite List.lengthAppend first more, List.sumByCons rest index stepsOf then arithmetic))))

--| Some instructions shelter every robot, as many as the counts sum to.
--| Proof idea: `followAll` over every robot's index, each with the route
--| `nearestRoute` gives it; the robots start where they are, each in reach
--| of itself.
theorem sheltersInSum ∀ (region: Region) (counts: List Nat)
    (each: RobotCounts region counts):
    ∃ (instructions: List (Nat, Direction)) => Shelters region instructions ∧ instructions.length = counts.sum :=
  let robots := region.robots.toList
  let sameLength := List.all2Length _ robots counts each
  let indices := List.rangeFrom robots.length 0
  let (Witness instructions (Witness final (Both ran (Both allIn length)))) :=
    followAll region
      (index => counts.getOr index 0)
      indices
      robots
      (List.distinctRangeFrom robots.length 0)
      (index member =>
        let (Both low high) := List.memRangeFrom index robots.length 0 member
        let (Witness robot found) := getOfLt robots index (arithmetic)
        let (Witness count (Both counted near)) := all2GetLeft _ robots counts each index robot found
        let (Witness steps (Witness shelter (Both route (Both isShelter stepCount)))) :=
          nearestRoute region robot count near
        Witness robot
          (Witness steps
            (Witness shelter
              (Both found
                (Both route (Both isShelter (rewrite List.getOrOfGet counts index 0 count counted then stepCount)))))))
      (index member => byComputing)
      (index tile got out =>
        (out
          (List.memRangeFromIntro index robots.length 0
            (arithmetic)
            (List.getSomeLt robots index tile got))).impossible)
      (index tile got => Witness tile (Both got (Witness [] (DecEq.refl tile))))
  let shifted :=
    List.sumByCongRangeFrom
      (index => counts.getOr index 0)
      (index => counts.getOr (index - 0) 0)
      robots.length
      0
      (index low high =>
        let zero: index - 0 = index := arithmetic
        rewrite zero)
  Witness instructions
    (Both (Witness final (Both ran allIn)) (rewrite length, shifted, sameLength then sumByRangeGetOr counts 0))

--| Instructions that shelter every robot number at least the counts' sum.
--| Proof idea: each robot ends on a shelter, and its instructions trace a
--| route there (`trail`), so its count is at most how many instructions are
--| its own (`nearestLeast`); summed over the robots, at most them all
--| (`sumIndexedLe`).
theorem sumAtMost ∀ (region: Region) (counts: List Nat)
    (each: RobotCounts region counts) (instructions: List (Nat, Direction))
    (shelters: Shelters region instructions):
    counts.sum ≤ instructions.length :=
  let robots := region.robots.toList
  let (Witness final (Both ran allIn)) := shelters
  let finalLength := afterEachLength region robots instructions final ran
  let sumAtMostCount := sumIndexedLe counts 0 instructions (index count counted =>
    let (Witness robot (Both found near)) := all2GetRight _ robots counts each index count counted
    let below := List.getSomeLt robots index robot found
    let (Witness tile ends) := getOfLt final index (arithmetic)
    let isShelter: IsShelter region tile :=
      DecEq.sound (List.allMember _ final allIn tile (List.memOfGet final index tile ends))
    let (Witness steps (Both route length)) := trail region instructions robots final ran index robot tile found ends
    let least := nearestLeast region robot count near steps tile route isShelter
    let zero: 0 + index = index := arithmetic
    rewrite zero then arithmetic)
  let atMostLength := List.countLeLength instructions (instruction => 0 ≤ instruction.fst)
  arithmetic

--| A robot's count, or why there is none.
def robotCount (region: Region) (robot: Position): {Fail} Nat :=
  shortestPathLengthToShelter region.graph region.shelters robot |> .orFail "the robot at ${robot} can reach no shelter"

--| What `fewestInstructions` gives: the counts' sum, or the first robot's
--| failure.
theorem fewestInstructionsSteps ∀ (region: Region):
    Fail.toResult (() => region.fewestInstructions)
      = Result.map
        (Result.traverse region.robots.toList (robot => Fail.toResult (() => robotCount region robot)))
        (counts => counts.sum) :=
  sumByToResult (robot => robotCount region robot) region.robots

--| A robot's count, when it has one, is what `shortestPathLengthToShelter`
--| found.
theorem robotCountFound ∀ (region: Region) (robot: Position) (count: Nat)
    (found: Fail.toResult (() => robotCount region robot) = Ok count):
    shortestPathLengthToShelter region.graph region.shelters robot = Some count :=
  let read: Option.toResult
    (shortestPathLengthToShelter region.graph region.shelters robot)
    "the robot at ${robot} can reach no shelter"
    = Ok count :=
    Eq.trans
      (Fail.toResultNeed
        "the robot at ${robot} can reach no shelter"
        (shortestPathLengthToShelter region.graph region.shelters robot)).flipped
      found
  match e: shortestPathLengthToShelter region.graph region.shelters robot with
    | Some other => rewrite Result.okInjective read

--| A robot without a count found no shelter.
theorem robotCountMissing ∀ (region: Region) (robot: Position) (message: Text)
    (failed: Fail.toResult (() => robotCount region robot) = Err message):
    shortestPathLengthToShelter region.graph region.shelters robot = None :=
  let read: Option.toResult
    (shortestPathLengthToShelter region.graph region.shelters robot)
    "the robot at ${robot} can reach no shelter"
    = Err message :=
    Eq.trans
      (Fail.toResultNeed
        "the robot at ${robot} can reach no shelter"
        (shortestPathLengthToShelter region.graph region.shelters robot)).flipped
      failed
  match e: shortestPathLengthToShelter region.graph region.shelters robot with | None => byComputing

--| When a region's count is found, it is the fewest instructions that
--| shelter every robot.
theorem fewestInstructionsSound ∀ (region: Region) (fewest: Nat)
    (found: Fail.toResult (() => region.fewestInstructions) = Ok fewest):
    IsFewestInstructions region fewest :=
  let robots := region.robots.toList
  let steps := Eq.trans (fewestInstructionsSteps region).flipped found
  match traversed: Result.traverse robots (robot => Fail.toResult (() => robotCount region robot)) with
    | Ok counts =>
      let sum: counts.sum = fewest := Result.okInjective steps
      let each: RobotCounts region counts :=
        Result.traverseAll2 _ _ (robot count got => robotCountFound region robot count got) robots counts traversed
      let (Witness instructions (Both shelters length)) := sheltersInSum region counts each
      Both (Witness instructions (Both shelters (rewrite length, sum))) (others shelters =>
        rewrite <- sum then sumAtMost region counts each others shelters)

--| When a region's count fails, no instructions shelter every robot. Proof
--| idea: some robot found no shelter, but any such instructions trace a
--| route for it to the shelter it ends on (`trail`, `nearestNone`).
theorem fewestInstructionsFails ∀ (region: Region) (message: Text)
    (failed: Fail.toResult (() => region.fewestInstructions) = Err message):
    ¬∃ (instructions: List (Nat, Direction)) => Shelters region instructions :=
  let robots := region.robots.toList
  let steps := Eq.trans (fewestInstructionsSteps region).flipped failed
  match traversed: Result.traverse robots (robot => Fail.toResult (() => robotCount region robot)) with
    | Err error =>
      let (robot, member, Witness other robotFailed) := traverseErr _ robots error traversed
      let none := robotCountMissing region robot other robotFailed
      (Witness instructions (Witness final (Both ran allIn))) =>
        let (Witness index found) := List.getOfMem robots robot member
        let finalLength := afterEachLength region robots instructions final ran
        let (Witness tile ends) := getOfLt final index (arithmetic [List.getSomeLt robots index robot found])
        let isShelter: IsShelter region tile :=
          DecEq.sound (List.allMember _ final allIn tile (List.memOfGet final index tile ends))
        let (Witness route (Both followed length)) :=
          trail region instructions robots final ran index robot tile found ends
        nearestNone region robot none route tile followed isShelter

--| When part 1 finds an answer, it is the product of each region's fewest
--| instructions.
theorem part1Sound ∀ (regions: NonEmptyList Region) (answer: Nat)
    (found: Fail.toResult (() => solvePart1 regions) = Ok answer):
    Part1 regions answer :=
  let steps := Eq.trans (productByToResult Region.fewestInstructions regions).flipped found
  match traversed: Result.traverse regions.toList (region => Fail.toResult (() => region.fewestInstructions)) with
    | Ok counts =>
      let each :=
        Result.traverseAll2 _ IsFewestInstructions
          (region count got => fewestInstructionsSound region count got)
          regions.toList
          counts
          traversed
      Witness counts
        (Both
          (List.all2Length _ regions.toList counts each).flipped
          (Both (all2Zip IsFewestInstructions regions.toList counts each) (Result.okInjective steps).flipped))

--| When part 1 fails, some region has no instructions that shelter every
--| robot.
theorem part1Fails ∀ (regions: NonEmptyList Region) (message: Text)
    (failed: Fail.toResult (() => solvePart1 regions) = Err message):
    ∃ (region ∈ regions) => ¬∃ (instructions: List (Nat, Direction)) => Shelters region instructions :=
  let steps := Eq.trans (productByToResult Region.fewestInstructions regions).flipped failed
  match traversed: Result.traverse regions.toList (region => Fail.toResult (() => region.fewestInstructions)) with
    | Err error =>
      let (region, member, Witness other regionFailed) := traverseErr _ regions.toList error traversed
      (
        region,
        (NonEmptyList.memToList region regions).backward member,
        fewestInstructionsFails region other regionFailed
      )
