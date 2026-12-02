--| Advent of Code 2026, day 2: Fulminating Farmland. The input is the
--| robot's program, one line of colour letters (`obbvb`).
--|
--|   $ stitchwort run Aoc.Year2026.Day02.main < inputs/2026/day02.txt
--|
--| The tests are in `Aoc.Year2026.Day02.Tests` (Tests/).

namespace Aoc.Year2026.Day02
import Std (Char, Fail, IO, List, Text)

def main(): {IO, Fail} () :=
  let program := IO.readAll() |> parseProgram
  IO.print "Part 1: ${solvePart1 program}"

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
def solvePart1 (program: Program): Nat := [Red, ..program].zipWithNext.sumBy (((here, next)) => distanceTo here next)
