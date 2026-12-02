--| Advent of Code 2018, day 3: No Matter How You Slice It. Each line is an
--| Elf's claim on a rectangle of fabric, such as `#123 @ 3,2: 5x4`. Part 1:
--| how many square inches are within two or more claims?
--|
--|   $ stitchwort run Aoc.Year2018.Day03.main < inputs/2018/day03.txt
--|
--| The tests are in `Aoc.Year2018.Day03.Tests` (Tests/).

namespace Aoc.Year2018.Day03
import Aoc.Common (Point)
import Std (Bag, Fail, IO, List, Map, Nat, Parse, Text)

def main(): {IO, Fail} () :=
  let claims := parseClaims IO.readAll()
  IO.print "Part 1: ${solvePart1 claims}"
  IO.print "Part 2: ${solvePart2 claims |> .orFail "every claim overlaps another"}"

--| An Elf's claim: `#123 @ 3,2: 5x4` is claim 123, a rectangle whose top-left
--| corner is 3 inches from the fabric's left edge and 2 from its top, 5 inches
--| wide and 4 tall.
type Claim = { id: Nat, rect: Rect }

--| A rectangle of square inches: from `corner`, `size.width` across and
--| `size.height` down, the far edges excluded.
type Rect = { corner: Point, size: Size }

--| A rectangle's size in inches: `5x4` is 5 wide and 4 tall.
type Size = { width: Nat, height: Nat }

--| The puzzle input: one claim per line, such as `#123 @ 3,2: 5x4`.
def parseClaims (input: Text): {Fail} List Claim := Parse.eachLine input claim

--| One claim, `#123 @ 3,2: 5x4`.
def claim(): {Parse Char} Claim := { id = (Parse.char '#'; Parse.nat()), rect = (Parse.text " @ "; rect()) }

--| A claim's rectangle, `3,2: 5x4`.
def rect(): {Parse Char} Rect := { corner = point(), size = (Parse.text ": "; size()) }

--| A claim's corner, `3,2`.
def point(): {Parse Char} Point := { x = Parse.nat(), y = (Parse.char ','; Parse.nat()) }

--| A claim's size, `5x4`.
def size(): {Parse Char} Size := { width = Parse.nat(), height = (Parse.char 'x'; Parse.nat()) }

--| The square inches within two or more claims.
def solvePart1 (claims: List Claim): Nat := coverage claims |> .count (_ covering => covering > 1)

--| The ID of the claim that overlaps no other. A claim covers its own square
--| inches, so it is intact when each of them is covered exactly once. `None`
--| if every claim overlaps another.
def solvePart2 (claims: List Claim): Option Nat :=
  let covering := coverage claims
  claims.find (.isIntact covering) |> .map .id

--| How many claims cover each square inch; an inch no claim covers is absent.
def coverage (claims: List Claim): Map Point Nat := claims.flatMap .rect.points |> .toBag |> .counts

--| Whether no other claim covers any of this claim's square inches.
def Claim.isIntact (claim: Claim) (coverage: Map Point Nat): Bool :=
  claim.rect.points.all (point => coverage.getOr point 0 == 1)

--| The square inches a rectangle covers, each named by its top-left corner,
--| row by row.
def Rect.points (rect: Rect): List Point :=
  [ for down in 0 ..< rect.size.height,
        across in 0 ..< rect.size.width =>
    { x = rect.corner.x + across, y = rect.corner.y + down } ]

--| Just past the rectangle's right edge.
def Rect.right (rect: Rect): Nat := rect.corner.x + rect.size.width

--| Just past the rectangle's bottom edge.
def Rect.bottom (rect: Rect): Nat := rect.corner.y + rect.size.height

--| Whether the square inch `point` is within the rectangle.
def Rect.contains (rect: Rect) (point: Point): Bool :=
  rect.corner.x ≤ point.x && point.x < rect.right && rect.corner.y ≤ point.y && point.y < rect.bottom

--| Whether the rectangles share a square inch: across, the later left edge
--| comes before the earlier right edge, and likewise down. A rectangle with
--| no width or height overlaps nothing.
def Rect.overlaps (rect other: Rect): Bool :=
  Nat.max rect.corner.x other.corner.x < Nat.min rect.right other.right
    && Nat.max rect.corner.y other.corner.y < Nat.min rect.bottom other.bottom
