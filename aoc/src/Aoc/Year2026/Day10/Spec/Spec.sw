--| Day 10 as the puzzle states it, over a region's tiles as read, with the
--| robots as a list of positions in reading order, so an instruction in part
--| 1 names its robot by its index. The proofs (Proofs/) show the program's
--| answers are these.

namespace Aoc.Year2026.Day10.Spec
import Aoc.Year2026.Day10 (..)
import Aoc.Common (Direction, Position)
import Std (Bool, List, Nat, NonEmptyList, Option)

--| "Robots may only occupy paths or shelters; they will never move onto
--| crystals".
def canOccupy (region: Region) (position: Position): Bool := region.tiles.at position |> .any (tile => tile != Crystal)

--| "every robot is in a shelter": each robot's position is a shelter. No two
--| robots ever share a tile, so each is in its own.
def allInShelters (region: Region) (positions: List Position): Bool :=
  positions.all (position => region.tiles.at position == Some Shelter)

-- Part 1

--| "you can send any single robot an instruction to move up, down, left, or
--| right": the robot at `index` moves one step in `direction`, onto a tile
--| it may occupy that no robot is on ("Two robots may not simultaneously
--| occupy the same path or shelter"). None when it can't: such an
--| instruction isn't one that can be sent.
def moveOne (region: Region) (positions: List Position) (index: Nat) (direction: Direction): Option (List Position) :=
  positions.get index
    |> .flatMap (.step direction)
    |> .filter (next => canOccupy region next && next ∉ positions)
    |> .map (next => positions.set index next)

--| The robots' positions after each instruction in turn; None if one of
--| them can't be followed.
def afterEach (region: Region) (positions: List Position):
    (instructions: List (Nat, Direction)) → Option (List Position)
  | [] => Some positions
  | [(index, direction), ..rest] =>
    moveOne region positions index direction |> .flatMap (moved => afterEach region moved rest)

--| Instructions that can all be followed and leave every robot in a shelter.
def Shelters (region: Region) (instructions: List (Nat, Direction)): Prop :=
  ∃ (final: List Position) => afterEach region region.robots.toList instructions = Some final
    ∧ allInShelters region final = True

--| "the fewest instructions required to move all robots onto a shelter":
--| some instructions take `fewest`, and none take fewer.
def IsFewestInstructions (region: Region) (fewest: Nat): Prop :=
  (∃ (instructions: List (Nat, Direction)) => Shelters region instructions ∧ instructions.length = fewest)
    ∧ (∀ (instructions: List (Nat, Direction)) => Shelters region instructions → fewest ≤ instructions.length)

-- Part 2

--| "you can only send an instruction to all robots in a group ... every
--| robot in the group will move right if it is able to do so (and will
--| otherwise do nothing)": each robot moves one step in `direction` if the
--| tile there may be occupied and no robot is on it before the move.
def moveAll (region: Region) (positions: List Position) (direction: Direction): List Position := positions.map (robot =>
  robot.step direction |> .filter (next => canOccupy region next && next ∉ positions) |> .getOrElse robot)

--| The robots' positions after each instruction in turn.
def afterAll (region: Region) (positions: List Position) (instructions: List Direction): List Position :=
  instructions.foldLeft positions (moveAll region)

--| Instructions after which every robot is in a shelter "at the same time".
--| Robots in a shelter still follow later instructions, as `moveAll` does.
def SheltersAll (region: Region) (instructions: List Direction): Prop :=
  allInShelters region (afterAll region region.robots.toList instructions) = True

--| "the minimum number of instructions required so that every robot is in a
--| shelter at the same time".
def IsFewestSharedInstructions (region: Region) (fewest: Nat): Prop :=
  (∃ (instructions: List Direction) => SheltersAll region instructions ∧ instructions.length = fewest)
    ∧ (∀ (instructions: List Direction) => SheltersAll region instructions → fewest ≤ instructions.length)

-- Answers

--| "multiply together the minimum instructions required for each region":
--| each region's count is the fewest by `isFewest`, and `answer` is their
--| product.
def IsProductOfFewest (isFewest: Region → Nat → Prop) (regions: NonEmptyList Region) (answer: Nat): Prop :=
  ∃ (counts: List Nat) => counts.length = regions.toList.length
    ∧ (∀ (pair ∈ List.zip regions.toList counts) => isFewest pair.fst pair.snd)
    ∧ answer = counts.product

def Part1 (regions: NonEmptyList Region) (answer: Nat): Prop := IsProductOfFewest IsFewestInstructions regions answer

def Part2 (regions: NonEmptyList Region) (answer: Nat): Prop :=
  IsProductOfFewest IsFewestSharedInstructions regions answer
