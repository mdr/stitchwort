--| Advent of Code 2026, day 2: Fulminating Farmland. The input is the
--| robot's program, one line of colour letters (`obbvb`).
--|
--|   $ stitchwort run Aoc.Year2026.Day02.main < inputs/2026/day02.txt
--|
--| The tests are in `Aoc.Year2026.Day02.Tests` (Tests/).

namespace Aoc.Year2026.Day02
import Std (Char, Fail, IO, List, Stream, Text, Void)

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

--| The waypoints, from the red one the robot starts at, forever.
def waypoints: Stream Color := Stream.cycle { head = Red, tail = [Orange, Yellow, Green, Blue, Violet] }

--| Where a colour comes in each run of six waypoints, red first.
def Color.position: Color → Nat
  | Red => 0
  | Orange => 1
  | Yellow => 2
  | Green => 3
  | Blue => 4
  | Violet => 5

--| The waypoints after one of this colour, the next first. Every waypoint of
--| a colour has the same ones after it.
def waypointsAfter (here: Color): Stream Color := waypoints.drop (here.position + 1)

--| Every colour is among the six waypoints after any waypoint. Each case
--| computes the search to `Some`, which the `()` shows can't be `None`; the
--| checker fills in the targets left out.
theorem alwaysFound ∀ (here target: Color) (missing: (waypointsAfter here).findIndex 6 (== target) = None): Void :=
  match here, target, missing with
    | Red, Red, ()
    | Orange, Red, ()
    | Yellow, Red, ()
    | Green, Red, ()
    | Blue, Red, ()
    | Violet, Red, ()

--| How far the robot travels from a waypoint of one colour to the next
--| waypoint of the target colour: 1 to 6.
def distanceTo (here target: Color): Nat := match found: (waypointsAfter here).findIndex 6 (== target) with
  | Some index => index + 1
  | None => Void.absurd (alwaysFound here target found)

--| How far the robot travels following the program from a waypoint of this colour.
def travel (here: Color): Program → Nat
  | [] => 0
  | [next, ..rest] => distanceTo here next + travel next rest

--| The distance the program takes the robot, starting at a red waypoint.
def solvePart1 (program: Program): Nat := travel Red program
