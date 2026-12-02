--| Part 1 is correct: `solvePart1`'s answer is the distance the robot walks
--| (`part1Correct`). Each step's arithmetic agrees with the search along
--| the waypoints, as all 36 pairs of colours compute (`distanceAgrees`).

namespace Aoc.Year2026.Day02.Proofs
import Aoc.Year2026.Day02 (..)
import Aoc.Year2026.Day02.Spec (..)
import Std (Eq, List)

--| The arithmetic gives the distance the search finds.
theorem distanceAgrees ∀ (here target: Color): distanceTo here target = walkedDistance here target :=
  match here, target with
    | Red, Red => byComputing
    | Red, Orange => byComputing
    | Red, Yellow => byComputing
    | Red, Green => byComputing
    | Red, Blue => byComputing
    | Red, Violet => byComputing
    | Orange, Red => byComputing
    | Orange, Orange => byComputing
    | Orange, Yellow => byComputing
    | Orange, Green => byComputing
    | Orange, Blue => byComputing
    | Orange, Violet => byComputing
    | Yellow, Red => byComputing
    | Yellow, Orange => byComputing
    | Yellow, Yellow => byComputing
    | Yellow, Green => byComputing
    | Yellow, Blue => byComputing
    | Yellow, Violet => byComputing
    | Green, Red => byComputing
    | Green, Orange => byComputing
    | Green, Yellow => byComputing
    | Green, Green => byComputing
    | Green, Blue => byComputing
    | Green, Violet => byComputing
    | Blue, Red => byComputing
    | Blue, Orange => byComputing
    | Blue, Yellow => byComputing
    | Blue, Green => byComputing
    | Blue, Blue => byComputing
    | Blue, Violet => byComputing
    | Violet, Red => byComputing
    | Violet, Orange => byComputing
    | Violet, Yellow => byComputing
    | Violet, Green => byComputing
    | Violet, Blue => byComputing
    | Violet, Violet => byComputing

--| Following a program, the arithmetic and the walk go the same distance.
theorem travelAgrees ∀ (here: Color) (program: Program): travel here program = walked here program := match program with
  | [] => byComputing
  | [next, ..rest] => arithmetic [distanceAgrees here next, travelAgrees next rest]

--| Part 1's answer is the distance the robot walks from the red waypoint.
theorem part1Correct ∀ (program: Program): solvePart1 program = walked Red program := travelAgrees Red program
