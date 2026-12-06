namespace Aoc.Year2026.Day06.Tests
import Aoc.Year2026.Day06 (..)
import Std (Fail, List, Result, Text)
import Aoc.Common (Coords, YDown)

def example: Text := "7-8\n6-9,8\n1-4,6\n5-7,6,2\n9-2,4\n3-1\n8-3\n"

def trySolve1 (input: Text): Result Nat Text := Fail.toResult (() => (parseManual input |> solvePart1).value)

test "the example's middle light is 6" := trySolve1 example == Ok 6
test "four lights in a square have no middle" :=
  trySolve1 "1-2,3\n4-2,3\n" == Err "a square of side 2 has no middle light"
test "three lights don't make a square" := trySolve1 "1-2\n2-3\n" == Err "3 lights don't make a square"

--| Nine lights: a loop of four the border walk goes round twice, and a path of five wired to nothing on it.
test "a border with nothing inside it fails" :=
  trySolve1 "1-2,4\n3-2,4\n5-6\n6-7\n7-8\n8-9\n" == Err "no lights lie inside the ring"

def exampleAnchors: List Anchor := [
  { light = LightId 1, at = { x = 11, y = 20 } },
  { light = LightId 2, at = { x = 10, y = 22 } },
  { light = LightId 3, at = { x = 12, y = 20 } }
]

def trySolve2 (input: Text) (anchors: List Anchor) (light: LightId): Result (Int, Int) Text := Fail.toResult (() =>
  let found := parseManual input |> solvePart2 (anchors := anchors) (light := light)
  (found.x, found.y))

test "the example puts light 7 at 12,22" := trySolve2 example exampleAnchors (LightId 7) == Ok (12, 22)
test "the example puts its anchors where they go" := trySolve2 example exampleAnchors (LightId 2) == Ok (10, 22)

--| The example with one more wire, from a corner to the middle: no grid has it.
test "a diagonal wire fails" :=
  trySolve1 "7-8\n6-9,8\n1-4,6\n5-7,6,2\n9-2,4\n3-1\n8-3\n4-6\n" == Err "the wires don't make a grid"

--| Nine lights: a loop of four the border walk goes round twice, all but its corner wired to 5, then a path.
test "a light on the border twice fails" :=
  trySolve1 "1-2,4\n3-2,4,5\n2-5\n4-5\n5-6\n6-7\n7-8\n8-9\n" == Err "a light is placed twice"

--| Anchors all at one point would need the lights spaced 0 apart.
test "anchors at a single point fail" :=
  let together := exampleAnchors.map (anchor => { anchor | at = { x = 11, y = 20 } })
  trySolve2 example together (LightId 7) == Err "no single orientation puts the anchors where they go"
