namespace Aoc.Year2026.Day10.Tests
import Aoc.Year2026.Day10 (..)
import Aoc.Year2026.Day10 (Spec)
import Aoc.Common (Direction)
import Std (Char, Fail, List, Nat, Option, Result, Text)

def directionOf (instruction: Char): Direction := match instruction with
  | 'U' => Up
  | 'D' => Down
  | 'L' => Left
  | _ => Right

def firstRegion: Result Region Text := Fail.toResult (() => parseRegions example |> .head)

def oneRobot (index: Nat) (instructions: Text): List (Nat, Direction) :=
  instructions.toList.map (instruction => (index, directionOf instruction))

test "spec, part 1: the first region's example instructions shelter every robot in 28" :=
  let instructions := oneRobot 0 "DDDDRRRR" ++ oneRobot 1 "RRRRDDDD" ++ oneRobot 2 "DDDDRRUURRDD"
  instructions.length == 28
    && firstRegion.map (region =>
      Spec.afterEach region region.robots.toList instructions |> .any (Spec.allInShelters region))
      == Ok True

test "spec, part 1: a robot can't move onto a crystal" :=
  firstRegion.map (region => Spec.moveOne region region.robots.toList 0 Right) == Ok None

test "spec, part 2: the first region's example instructions shelter every robot" :=
  firstRegion.map (region =>
    Spec.allInShelters region
      (Spec.afterAll region region.robots.toList ("RRRRDLLLLDDDDRRUURRDD".toList.map directionOf)))
    == Ok True

test "spec, part 2: one instruction short leaves a robot out" :=
  firstRegion.map (region =>
    Spec.allInShelters region
      (Spec.afterAll region region.robots.toList ("RRRRDLLLLDDDDRRUURRD".toList.map directionOf)))
    == Ok False
