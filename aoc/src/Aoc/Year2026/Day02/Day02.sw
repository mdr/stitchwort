--| Advent of Code 2026, day 2: Fulminating Farmland. The input is the
--| robot's program, one line of colour letters (`obbvb`).
--|
--|   $ stitchwort run Aoc.Year2026.Day02.main < inputs/2026/day02.txt
--|
--| The tests are in `Aoc.Year2026.Day02.Tests` (Tests/).

namespace Aoc.Year2026.Day02
import Std (Char, Fail, IO, List, Map, Option, Text, uncurry)

def main(): {IO, Fail} () :=
  let program := IO.readAll() |> parseProgram
  IO.print "Part 1: ${solvePart1 program}"
  IO.print "Part 2: ${solvePart2 program}"

--| A waypoint's colour. The waypoints repeat in this order, starting at red.
type Color = | Red | Orange | Yellow | Green | Blue | Violet

--| The robot's program: the colour of each waypoint to go to next, in order.
type Program = List Color

--| The puzzle input: one line of colour letters, `obbvb`.
def parseProgram (input: Text): {Fail} Program := input.trim.chars.map Color.fromLetter

--| The colour a letter names: its initial, `r` for red.
def Color.fromLetter: Char → {Fail} Color
  | 'r' => Red
  | 'o' => Orange
  | 'y' => Yellow
  | 'g' => Green
  | 'b' => Blue
  | 'v' => Violet
  | letter => Fail.fail "a program is colour letters (roygbv), not '${letter}'"

--| Where a colour comes in each run of six waypoints, red first.
def Color.position: Color → Nat
  | Red => 0
  | Orange => 1
  | Yellow => 2
  | Green => 3
  | Blue => 4
  | Violet => 5

--| How far the robot travels from a waypoint of one colour to the next
--| waypoint of the target colour. Colours come in runs of six, so the
--| target is later in this run, or else in the next run.
def distanceTo (here target: Color): Nat :=
  if here.position < target.position then target.position - here.position else target.position + 6 - here.position

--| The distance the program takes the robot, starting at a red waypoint: the
--| sum of its moves, each from one waypoint's colour to the next's.
def solvePart1 (program: Program): Nat := [Red, ..program].zipWithNext.sumBy (uncurry distanceTo)

--| The instructions not yet used, as a count of each colour. A colour none
--| are left of has no entry.
type Bag = Map Color Nat

--| The bag with one instruction of this colour used.
def Bag.take (bag: Bag) (color: Color): Bag := bag.alter color (match some | Some count if count > 1 => count - 1)

--| The colour left in the bag that would move the robot furthest from a
--| waypoint of this colour, if any are left. From one colour every other is
--| a different distance away, so there is never a tie.
def Bag.furthestFrom (bag: Bag) (here: Color): Option Color := bag.maxKeyBy (color _ => distanceTo here color)

--| The instructions in the bag in the order the robot should take them from
--| a waypoint of this colour, each the one left that moves it furthest, for
--| this many moves.
def rearrangeFrom (here: Color) (bag: Bag): (moves: Nat) → Program
  | Zero => []
  | Succ more =>
    match bag.furthestFrom here with
      | None => []
      | Some next => [next, ..rearrangeFrom next (bag.take next) more]

--| The program rearranged by the Elves' trick, starting at a red waypoint.
def Program.rearranged (program: Program): Program := rearrangeFrom Red (Map.counts program) program.length

--| The distance the rearranged program takes the robot.
def solvePart2 (program: Program): Nat := program.rearranged |> solvePart1
