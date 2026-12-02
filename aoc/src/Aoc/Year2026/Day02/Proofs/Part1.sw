--| Part 1 is correct: `solvePart1`'s answer is where the robot ends up
--| (`part1Correct`). Each move from a waypoint goes as far as `distanceTo`
--| says from its colour, and lands on the colour named (`moveFrom`): the
--| colours repeat every six (`colorLaps`), and from each of the first six
--| waypoints the search computes it (`firstSixDistance`).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Aoc.Year2026.Day02.Spec (..)
import Std (DecEq, Eq, Fin, Finite, List, Nat, Option, Stream)

--| A waypoint has the colour of its place in the first six.
theorem colorLaps ∀ (position: Nat): colorAt position = colorAt (position % 6) := calc waypoints.at position
  _ = waypoints.at (position / 6 * 6 + position % 6) := Eq.cong waypoints.at (Nat.divModEq position 6)
  _ = waypoints.at (position % 6) := Stream.cycleAtLaps _ (position / 6) (position % 6)

--| Every move goes at least one waypoint on.
theorem distancePositive ∀ (here target: Color): 1 ≤ distanceTo here target := cases here, target

--| From each of the first six waypoints, the search finds the target where
--| `distanceTo` says, checked by computing.
theorem firstSixDistance ∀ (place: Nat)
    (small: place < 6) (target: Color):
    (waypointsAfter place).findIndex 6 (== target) = Some (distanceTo (colorAt place) target - 1) :=
  let checked :=
    Finite.check
      (((at, target)) =>
        (waypointsAfter at.toNat).findIndex 6 (== target) == Some (distanceTo (colorAt at.toNat) target - 1))
      byComputing
      (Fin.ofNatLt 6 place small, target)
  (rewrite Fin.toNatOfNatLt 6 place small at checked then checked).read

--| A move from a waypoint goes as far as `distanceTo` says from its colour,
--| and lands on a waypoint of the colour named.
theorem moveFrom ∀ (position: Nat) (target: Color):
    nextOf position target = position + distanceTo (colorAt position) target
      ∧ colorAt (nextOf position target) = target :=
  let place := position % 6
  let distance := distanceTo (colorAt place) target
  let found: (waypointsAfter position).findIndex 6 (== target) = Some (distance - 1) :=
    rewrite waypointsAfterLaps position then firstSixDistance place (Nat.modLess position 6 arithmetic) target
  let moved: nextOf position target = position + (distance - 1) + 1 :=
    nextOf.eq.some position target (distance - 1) found
  let (_, landed, _) := Stream.findIndexSome (waypointsAfter position) 6 (distance - 1) (== target) found
  let atLanding: colorAt (position + (distance - 1) + 1) = target :=
    DecEq.sound
      (rewrite Stream.dropAt waypoints (position + 1) (distance - 1) at landed then
        rewrite (arithmetic: position + 1 + (distance - 1) = position + (distance - 1) + 1) at landed then landed)
  let positive := distancePositive (colorAt place) target
  (rewrite moved, colorLaps position then arithmetic [positive], rewrite moved then atLanding)

--| Summing the moves from a waypoint's colour gives how much further on the
--| robot ends up: by induction on the program, each move as `moveFrom` says.
theorem movesAgree ∀ (position: Nat) (program: Program):
    position + [colorAt position, ..program].zipWithNext.sumBy distanceTo.uncurry = simulateRobot position program :=
  match program with
    | [] => arithmetic
    | [next, ..rest] =>
      let (moved, landed) := moveFrom position next
      let later := movesAgree (nextOf position next) rest
      rewrite List.sumByCons then rewrite landed at later then arithmetic [moved, later]

--| Part 1's answer is where the robot ends up, starting at waypoint 0.
theorem part1Correct ∀ (program: Program): solvePart1 program = simulateRobot (position := 0) program :=
  let fromStart := movesAgree (position := 0) program
  arithmetic [fromStart]
