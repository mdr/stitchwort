namespace Aoc.Year2026.Day06.Tests
import Aoc.Year2026.Day06 (..)
import Std (Fail, NonEmptyList, Result, Text)
import Aoc.Common (Coords, YDown)

def example: Text := """
  7-8
  6-9,8
  1-4,6
  5-7,6,2
  9-2,4
  3-1
  8-3
  """

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => (parseManual input |> solvePart1).value)

test "the example's middle light is 6" := trySolve1 example == Ok 6
test "four lights in a square have no middle" :=
  trySolve1 "1-2,3\n4-2,3\n" == Err "a square of side 2 has no middle light"
test "three lights don't make a square" := trySolve1 "1-2\n2-3\n" == Err "3 lights don't make a square"

def lightWithNothingUnderIt: Text := """
  1-2,4
  3-2,4
  5-6
  6-7
  7-8
  8-9
  """

--| Nine lights: a loop of four, whose top row is 1, 4 and 3, and a path of five wired to nothing on it.
test "a light with nothing under it fails" :=
  trySolve1 lightWithNothingUnderIt == Err "light 4 doesn't have one light under it"

def exampleTargets: NonEmptyList LightTarget := [
  { light = LightId 1, at = { x = 11, y = 20 } },
  { light = LightId 2, at = { x = 10, y = 22 } },
  { light = LightId 3, at = { x = 12, y = 20 } }
]

def trySolve2 (input: Text) (targets: NonEmptyList LightTarget) (light: LightId): Result (Int, Int) Text :=
  Fail.toResult (() =>
    let found := parseManual input |> solvePart2 (targets := targets) (light := light)
    (found.x, found.y))

test "the example puts light 7 at 12,22" := trySolve2 example exampleTargets (LightId 7) == Ok (12, 22)
test "the example puts its lights at their targets" := trySolve2 example exampleTargets (LightId 2) == Ok (10, 22)

def wireAcrossASide: Text := """
  7-8
  6-9,8
  1-4,6
  5-7,6,2
  9-2,4
  3-1
  8-3
  7-3
  """

--| The example with one more wire, between two corners on the same side: no grid has it.
test "a wire across a side fails" := trySolve1 wireAcrossASide == Err "the wires don't make a grid"

def lightUnderTwoLights: Text := """
  1-2,4
  2-4,8,3
  4-7
  7-8
  8-9
  5-6
  """

--| The top row is 1, 4 and 7, and 1 and 4 both have only 2 under them.
test "a light under two lights fails" := trySolve1 lightUnderTwoLights == Err "a light is placed twice"

--| Targets all at one point would need the lights spaced 0 apart.
test "targets at a single point fail" :=
  let together := exampleTargets.map (target => { target | at = { x = 11, y = 20 } })
  trySolve2 example together (LightId 7) == Err "no single orientation puts the lights at their targets"

--| The first target given twice: the spacing comes from the next target at another position.
test "a repeated first target still places the grid" :=
  let repeated: NonEmptyList LightTarget := { head = exampleTargets.head, tail = exampleTargets.toList }
  trySolve2 example repeated (LightId 7) == Ok (12, 22)
