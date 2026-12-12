--| Day 6's tests: the example from the puzzle and unit tests.
--
-- Kept apart from the program, so `stitchwort run Aoc.Year2024.Day06.main`
-- doesn't check them.

namespace Aoc.Year2024.Day06.Tests
import Aoc.Year2024.Day06 (..)
import Aoc.Common (Direction, Position)
import Aoc.Year2024.Day06.Spec (after, positions)
import Std (Fail, List, Option, Text)

def example: List Text := """
  ....#.....
  .........#
  ..........
  ..#.......
  .......#..
  ..........
  .#..^.....
  ........#.
  #.........
  ......#...
  """.lines

def labOf (lines: List Text): Result Lab Text := Fail.toResult (() => parseLab lines)

def at (row column: Nat): Position := { row, column }

def stepsFrom (lab: Lab) (guard: Guard): Nat → List Guard
  | Zero => []
  | Succ count =>
    match lab.step guard with
      | None => []
      | Some next => [next, ..stepsFrom lab next count]

test "example, part 1" := solvePart1 (parseLab example) == Some 41
test "example, part 2" := solvePart2 (parseLab example) == Some 6
test "the example's size and start" :=
  let lab := parseLab example
  lab.height == 10 && lab.width == 10 && lab.start == at 6 4
test "the example's obstructions" :=
  let lab := parseLab example
  lab.obstructions.size == 8 && at 0 4 ∈ lab.obstructions
test "the example's guard doesn't loop" := !(parseLab example).loops
--| The six positions the puzzle shows for the new obstruction.
test "the example's six trapping positions" :=
  let lab := parseLab example
  [at 6 3, at 7 6, at 7 7, at 8 1, at 8 3, at 9 7].all (position => (lab.withObstruction position).loops)
test "a position off the route doesn't trap" := !((parseLab example).withObstruction (at 0 0)).loops
test "the guard turns at the first obstruction" :=
  let lab := parseLab example
  stepsFrom lab lab.startGuard 6 |> .map (guard => (guard.position, guard.facing))
    == [(at 5 4, Up), (at 4 4, Up), (at 3 4, Up), (at 2 4, Up), (at 1 4, Up), (at 1 4, Right)]
test "the next turn is short of the obstruction ahead" :=
  let lab := parseLab example
  (Sightlines.of lab.obstructions).nextTurn lab.startGuard == Some { position = at 1 4, facing = Right }
test "no next turn with nothing ahead" :=
  (Sightlines.of (parseLab example).obstructions).nextTurn { position = at 9 4, facing = Down } == None
--| The jumping loop test agrees with the step-by-step walk (still on the map
--| after `stateCount` steps, which `budgetEnough` proves is looping) for
--| every new obstruction in the example.
test "jumps agree with steps on the example" :=
  let lab := parseLab example
  positions lab
    |> .all (position =>
      let blocked := lab.withObstruction position
      blocked.loops == (after blocked blocked.stateCount).isSome)
test "turning right" := [Up, Right, Down, Left].map .turnRight == [Right, Down, Left, Up]

test "a guard on the top row leaves at once" := solvePart1 (parseLab ["..^.."]) == Some 1
test "turning at the edge, then leaving to the right" := solvePart1 (parseLab ["..#", "...", "..^"]) == Some 2
test "turning at a wall then leaving" := solvePart1 (parseLab ["#..", "^.."]) == Some 3
test "boxed in on all four sides loops" := solvePart1 (parseLab [".#.", "#^#", ".#."]) == None
test "a box loops in part 2 too" := solvePart2 (parseLab [".#.", "#^#", ".#."]) == None
test "a square route loops" := (parseLab [".#...", "....#", ".....", "#^...", "...#."]).loops
test "one obstruction can close a square" :=
  solvePart2 (parseLab [".#...", "....#", ".....", ".^...", "...#."]) == Some 1
test "no obstruction can trap a guard in one column" := solvePart2 (parseLab [".", ".", "^"]) == Some 0

test "parse the example's first row" :=
  parseLab ["..#^"] == { height = 1, width = 4, obstructions = [at 0 2].toSet, start = at 0 3 }
test "a stray character" := labOf ["..", ".x", "^."] == Err "line 2: expected '.', '#' or '^', got 'x'"
test "a short line" := labOf ["...", "..", "^.."] == Err "line 2: expected 3 characters, as on the first line, got 2"
test "no guard" := labOf ["..", ".."] == Err "expected a guard (^) on the map, found none"
test "two guards" := labOf ["^.", ".^"] == Err "expected one guard (^) on the map, found several"
