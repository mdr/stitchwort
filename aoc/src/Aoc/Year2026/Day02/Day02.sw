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

--| How far the robot travels from a waypoint of one colour to the next
--| waypoint of the target colour. The waypoints come in runs of the colours
--| in order, so the target is later in this run, or else in the next run.
def distanceTo (here target: Color): Nat :=
  if here.index < target.index then target.index - here.index else target.index + Color.count - here.index

--| The distance the program takes the robot, starting at a red waypoint: the
--| sum of its moves, each from one waypoint's colour to the next's.
def solvePart1 (program: Program): Nat := [Red, ..program].zipWithNext.sumBy distanceTo.uncurry

--| How many colours back from red a colour is, going round: red 0, violet
--| 1, blue 2, … orange 5. Once on a colour, the robot goes furthest by
--| taking all of it (a whole run each); then the furthest colour left is
--| the next one back. So the Elves' trick takes the colours in this order.
def Color.backFromRed (color: Color): Nat := (Color.count - color.index) % Color.count

--| The program in the order the Elves' trick gives, each move as far as
--| any instruction left could take the robot, starting at a red waypoint.
def furthestFirst (program: Program): Program := program.sortOn .backFromRed

--| The distance the program takes the robot, put furthest-first.
def solvePart2: Program → Nat := solvePart1 ∘ furthestFirst
