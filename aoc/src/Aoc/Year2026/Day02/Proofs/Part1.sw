--| Part 1 is correct: `solvePart1`'s answer is the distance the robot walks
--| (`part1Correct`). Each step's arithmetic agrees with the search along
--| the waypoints, as all 36 pairs of colours compute (`distanceAgrees`).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Aoc.Year2026.Day02.Spec (..)
import Std (Eq, List)

--| The arithmetic gives the distance the search finds.
theorem distanceAgrees ∀ (here target: Color): distanceTo here target = walkedDistance here target := cases here, target

--| Summing the moves along a program gives the distance the robot walks:
--| by induction on the program, each move's arithmetic agreeing with the
--| walk's search (`distanceAgrees`).
theorem movesAgree ∀ (here: Color) (program: Program):
    [here, ..program].zipWithNext.sumBy (((from, next)) => distanceTo from next) = walked here program :=
  match program with
    | [] => byComputing
    | [next, ..rest] => rewrite List.sumByCons, distanceAgrees here next, movesAgree next rest

--| Part 1's answer is the distance the robot walks from the red waypoint.
theorem part1Correct ∀ (program: Program): solvePart1 program = walked Red program := movesAgree Red program
