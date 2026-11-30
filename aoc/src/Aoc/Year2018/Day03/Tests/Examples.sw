--| Day 3's tests: the examples from the puzzle.

namespace Aoc.Year2018.Day03.Tests
import Aoc.Year2018.Day03 (..)
import Aoc.Common (Point)
import Std (Fail, List, Result, Text)

def tryParseClaims (input: Text): Result (List Claim) Text := Fail.toResult (() => parseClaims input)

--| The puzzle's example: claims 1 and 2 overlap on four square inches;
--| claim 3 touches them but overlaps neither.
def example: Text := """
#1 @ 1,3: 4x4
#2 @ 3,1: 4x4
#3 @ 5,5: 2x2
"""

test "parse, the example" :=
  tryParseClaims example
    == Ok [
      { id = 1, rect = { corner = { x = 1, y = 3 }, size = { width = 4, height = 4 } } },
      { id = 2, rect = { corner = { x = 3, y = 1 }, size = { width = 4, height = 4 } } },
      { id = 3, rect = { corner = { x = 5, y = 5 }, size = { width = 2, height = 2 } } }
    ]

test "part 1, the example" := tryParseClaims example |> .map solvePart1 == Ok 4

test "parse, the puzzle's #123" :=
  tryParseClaims "#123 @ 3,2: 5x4"
    == Ok [{ id = 123, rect = { corner = { x = 3, y = 2 }, size = { width = 5, height = 4 } } }]
test "parse, a missing size is refused" := !(tryParseClaims "#1 @ 1,3").isOk
test "parse, a negative offset is refused" := !(tryParseClaims "#1 @ -1,3: 4x4").isOk

test "a 2x2 rectangle covers four square inches, row by row" :=
  ({ corner = { x = 5, y = 5 }, size = { width = 2, height = 2 } }: Rect).points
    == [{ x = 5, y = 5 }, { x = 6, y = 5 }, { x = 5, y = 6 }, { x = 6, y = 6 }]

test "part 2, the example" := tryParseClaims example |> .map solvePart2 == Ok (Some 3)
test "part 2, two overlapping claims leave none intact" :=
  tryParseClaims "#1 @ 0,0: 2x2\n#2 @ 1,1: 2x2" |> .map solvePart2 == Ok None

test "the other methods agree on the example" :=
  tryParseClaims example |> .map solvePart1Array == Ok 4
    ∧ tryParseClaims example |> .map solvePart1Quadtree == Ok 4
    ∧ tryParseClaims example |> .map solvePart2Array == Ok (Some 3)
    ∧ tryParseClaims example |> .map solvePart2Quadtree == Ok (Some 3)
    ∧ tryParseClaims example |> .map solvePart2Pairwise == Ok (Some 3)

test "rectangles that only touch don't overlap" :=
  let left: Rect := { corner = { x = 0, y = 0 }, size = { width = 2, height = 2 } }
  let right: Rect := { corner = { x = 2, y = 0 }, size = { width = 2, height = 2 } }
  !left.overlaps right

test "rectangles crossing in a plus overlap" :=
  let across: Rect := { corner = { x = 0, y = 2 }, size = { width = 6, height = 1 } }
  let down: Rect := { corner = { x = 2, y = 0 }, size = { width = 1, height = 6 } }
  across.overlaps down

test "an empty rectangle overlaps nothing" :=
  let empty: Rect := { corner = { x = 1, y = 1 }, size = { width = 0, height = 3 } }
  let big: Rect := { corner = { x = 0, y = 0 }, size = { width = 5, height = 5 } }
  !empty.overlaps big

test "tiles and the sweep agree on the example" :=
  tryParseClaims example |> .map solvePart1Tiles == Ok 4
    ∧ tryParseClaims example |> .map solvePart2Tiles == Ok (Some 3)
    ∧ tryParseClaims example |> .map solvePart1Sweep == Ok 4

test "a rectangle minus a hole in its middle is four pieces, the hole's area smaller" :=
  let outer: Rect := { corner = { x = 0, y = 0 }, size = { width = 5, height = 5 } }
  let hole: Rect := { corner = { x = 1, y = 2 }, size = { width = 2, height = 2 } }
  let pieces := outer.minus hole
  pieces.length == 4 ∧ pieces.sumBy .area == 21

test "a rectangle minus one it doesn't touch is itself" :=
  let rect: Rect := { corner = { x = 0, y = 0 }, size = { width = 2, height = 2 } }
  let far: Rect := { corner = { x = 2, y = 0 }, size = { width = 2, height = 2 } }
  rect.minus far == [rect]

test "rectangles that only touch top to bottom aren't doubled by the sweep" :=
  doubledLength [
    { corner = { x = 0, y = 0 }, size = { width = 1, height = 2 } },
    { corner = { x = 0, y = 2 }, size = { width = 1, height = 2 } }
  ]
    == 0

--| A claim with no height starts and ends at the same place; it covers
--| nothing, so it mustn't make the claims below it look doubled.
test "the sweep counts nothing for a claim with no height" :=
  let claims := "#1 @ 0,0: 1x0\n#2 @ 0,0: 1x1\n#3 @ 0,5: 1x1\n"
  tryParseClaims claims |> .map solvePart1Sweep == Ok 0

--| The quadtree must grow as large as the claims need, however far out
--| they lie: here past `2 ^ 64`.
test "the quadtree reaches claims far from the corner" :=
  let claims := "#1 @ 18446744073709551616,0: 2x2\n#2 @ 18446744073709551616,0: 2x2\n"
  tryParseClaims claims |> .map solvePart1Quadtree == Ok 4 ∧ tryParseClaims claims |> .map solvePart2Quadtree == Ok None
