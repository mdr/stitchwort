--| Day 2 as the puzzle states it: the waypoints stand in a line, numbered
--| from 0, their colours repeating red, orange, yellow, green, blue, violet.
--| The robot starts at waypoint 0 and, for each instruction, walks on to the
--| very next waypoint of that colour. It only walks forward, so the
--| distance it travels is the number of the waypoint it ends at.
--|
--| The proofs (Proofs/) show that `solvePart1`, which works each step out
--| by arithmetic on colours, gives that distance, and that `solvePart2`
--| gives it for the one rearrangement the Elves' trick allows.

namespace Aoc.Year2026.Day02.Spec
import Aoc.Year2026.Day02 (..)
import Std (Eq, List, Nat, NonEmptyList, Option, Stream, Void)

--| The waypoints' colours, from waypoint 0, forever.
def waypoints: Stream Color := Stream.cycle { head = Red, tail = [Orange, Yellow, Green, Blue, Violet] }

--| The colour of the waypoint at a position.
def colorAt (position: Nat): Color := waypoints.at position

--| The waypoints after a position, the next one first.
def waypointsAfter (position: Nat): Stream Color := waypoints.drop (position + 1)

--| The waypoints after a position are those after its place in the first
--| six, as the colours repeat every six.
theorem waypointsAfterLaps ∀ (position: Nat): waypointsAfter position = waypointsAfter (position % 6) :=
  Stream.ext _ _ (ahead =>
    rewrite Stream.dropAt waypoints (position + 1) ahead, Stream.dropAt waypoints (position % 6 + 1) ahead then
      calc waypoints.at (position + 1 + ahead)
        _ = waypoints.at (position / 6 * 6 + (position % 6 + 1 + ahead)) :=
          Eq.cong waypoints.at (arithmetic [Nat.divModEq position 6])
        _ = waypoints.at (position % 6 + 1 + ahead) := Stream.cycleAtLaps _ (position / 6) (position % 6 + 1 + ahead))

--| Every colour is among the six waypoints after any position: after each
--| of the first six, the search computes to `Some`, and every position is
--| like one of those (`waypointsAfterLaps`).
theorem alwaysFound ∀ (position: Nat) (target: Color): (waypointsAfter position).findIndex 6 (== target) ≠ None :=
  let firstSix: ∀ (place: Nat) (small: place < 6) => (waypointsAfter place).findIndex 6 (== target) ≠ None :=
    place small =>
      match place with
        | 0 => cases target
        | 1 => cases target
        | 2 => cases target
        | 3 => cases target
        | 4 => cases target
        | 5 => cases target
        | Succ (Succ (Succ (Succ (Succ (Succ _))))) => arithmetic [small]
  rewrite waypointsAfterLaps position then firstSix (position % 6) (Nat.modLess position 6 arithmetic)

--| The position of the very next waypoint of the target colour.
def nextOf (position: Nat) (target: Color): Nat := match found: (waypointsAfter position).findIndex 6 (== target) with
  | Some ahead => position + ahead + 1
  | None => Void.absurd (alwaysFound position target found)

--| Where the robot ends up following the program from a position: the
--| distance it travels from waypoint 0.
def simulateRobot (position: Nat): Program → Nat
  | [] => position
  | [next, ..rest] => simulateRobot (nextOf position next) rest

--| Each move goes at least as far as any instruction still to come would
--| have taken the robot from the same waypoint.
def Furthest (position: Nat): Program → Prop
  | [] => True
  | [next, ..rest] =>
    (∀ (other ∈ rest) => nextOf position other ≤ nextOf position next) ∧ Furthest (nextOf position next) rest

--| Part 2: the Elves' trick. The program's instructions in a new order, each
--| moving the robot as far as any instruction left could, from waypoint 0.
def Rearranged (program arranged: Program): Prop := List.Perm arranged program ∧ Furthest (position := 0) arranged
