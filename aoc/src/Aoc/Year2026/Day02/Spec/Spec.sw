--| Day 2 as the puzzle states it: the robot walks along the waypoints,
--| which repeat in six colours from red, to the very next one of each colour
--| the program names in turn.
--|
--| The proofs (Proofs/) show that `solvePart1`, which works each step out
--| by arithmetic, gives the distance this walk covers.

namespace Aoc.Year2026.Day02.Spec
import Aoc.Year2026.Day02 (..)
import Std (List, NonEmptyList, Option, Stream, Void)

--| The waypoints, from the red one the robot starts at, forever.
def waypoints: Stream Color := Stream.cycle { head = Red, tail = [Orange, Yellow, Green, Blue, Violet] }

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

--| How far the robot walks from a waypoint of one colour to the next
--| waypoint of the target colour, searching the waypoints ahead.
def walkedDistance (here target: Color): Nat := match found: (waypointsAfter here).findIndex 6 (== target) with
  | Some index => index + 1
  | None => Void.absurd (alwaysFound here target found)

--| How far the robot walks following the program from a waypoint of this colour.
def walked (here: Color): Program → Nat
  | [] => 0
  | [next, ..rest] => walkedDistance here next + walked next rest
