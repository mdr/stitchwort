--| Part 1 is correct: `solvePart1`'s answer is the distance the robot walks
--| (`part1Correct`). Each step's arithmetic agrees with the search along
--| the waypoints, as all 36 pairs of colours compute (`distanceAgrees`).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Aoc.Year2026.Day02.Spec (..)
import Std (Eq, List)

--| The arithmetic gives the distance the search finds.
theorem distanceAgrees ∀ (here target: Color): distanceTo here target = walkedDistance here target :=
  cases here then cases target then byComputing

--| Following a program, the arithmetic and the walk go the same distance.
theorem travelAgrees ∀ (here: Color) (program: Program): travel here program = walked here program := match program with
  | [] => byComputing
  | [next, ..rest] => arithmetic [distanceAgrees here next, travelAgrees next rest]

--| Part 1's answer is the distance the robot walks from the red waypoint.
theorem part1Correct ∀ (program: Program): solvePart1 program = walked Red program := travelAgrees Red program
