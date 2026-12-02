--| Day 2 as the puzzle states it: the robot walks along the waypoints,
--| which repeat in six colours from red, to the very next one of each colour
--| the program names in turn.
--|
--| The proofs (Proofs/) show that `solvePart1`, which works each step out
--| by arithmetic, gives the distance this walk covers, and that `solvePart2`
--| walks it for the one rearrangement the Elves' trick allows.

namespace Aoc.Year2026.Day02.Spec
import Aoc.Year2026.Day02 (..)
import Std (List, NonEmptyList, Option, Stream, Void)

--| The waypoints, from the red one the robot starts at, forever.
def waypoints: Stream Color := Stream.cycle { head = Red, tail = [Orange, Yellow, Green, Blue, Violet] }

--| The waypoints after one of this colour, the next first. Every waypoint of
--| a colour has the same ones after it.
def waypointsAfter (here: Color): Stream Color := waypoints.drop (here.position + 1)

--| Every colour is among the six waypoints after any waypoint: in each of
--| the 36 cases the search computes to `Some`.
theorem alwaysFound ∀ (here target: Color): (waypointsAfter here).findIndex 6 (== target) ≠ None := cases here, target

--| How far the robot walks from a waypoint of one colour to the next
--| waypoint of the target colour, searching the waypoints ahead.
def walkedDistance (here target: Color): Nat := match found: (waypointsAfter here).findIndex 6 (== target) with
  | Some index => index + 1
  | None => Void.absurd (alwaysFound here target found)

--| How far the robot walks following the program from a waypoint of this colour.
def walked (here: Color): Program → Nat
  | [] => 0
  | [next, ..rest] => walkedDistance here next + walked next rest

--| Each move goes at least as far as any instruction still to come would
--| have taken the robot from the same waypoint.
def Furthest (here: Color): Program → Prop
  | [] => True
  | [next, ..rest] => (∀ (other ∈ rest) => walkedDistance here other ≤ walkedDistance here next) ∧ Furthest next rest

--| Part 2: the Elves' trick. The program's instructions in a new order, each
--| moving the robot as far as any instruction left could, from a red waypoint.
def Rearranged (program arranged: Program): Prop := List.Perm arranged program ∧ Furthest Red arranged
