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
--| waypoint of the target colour: 1 to 6, a whole run when they match. The
--| `+ 5` is `- 1` round the run of six, kept from going below zero.
def distanceTo (here target: Color): Nat := (target.position + 5 - here.position) % 6 + 1

--| How far the robot travels following the program from a waypoint of this colour.
def travel (here: Color): Program → Nat
  | [] => 0
  | [next, ..rest] => distanceTo here next + travel next rest

--| The distance the program takes the robot, starting at a red waypoint.
def solvePart1 (program: Program): Nat := travel Red program
