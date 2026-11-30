--| Idea 3: the fabric as one flat `Array` of counts, updated in place.
--|
--|   $ stitchwort run Aoc.Year2018.Day03.mainArray < inputs/2018/day03.txt

namespace Aoc.Year2018.Day03
import Aoc.Common (Point)
import Std (Array, Fail, IO, List, Nat, Option)

def mainArray(): {IO, Fail} () :=
  let claims := parseClaims IO.readAll()
  IO.print "Part 1 (array): ${solvePart1Array claims}"
  IO.print "Part 2 (array): ${solvePart2Array claims}"

--| How many claims cover each square inch, as one array, row by row:
--| `counts[y * width + x]`. Just big enough for every claim.
type Fabric = { width: Nat, counts: Array Nat }

def Fabric.of (claims: List Claim): Fabric :=
  let width := claims.map .rect.right |> .foldLeft 0 Nat.max
  let height := claims.map .rect.bottom |> .foldLeft 0 Nat.max
  let blank := Array.replicate (width * height) 0
  {
    width,
    counts = claims.flatMap .rect.points
      |> .foldLeft blank (counts point => counts.modify (point.y * width + point.x) (count => count + 1))
  }

--| How many claims cover the square inch at `point`.
def Fabric.at (fabric: Fabric) (point: Point): Nat := fabric.counts.getOr (point.y * fabric.width + point.x) 0

def solvePart1Array (claims: List Claim): Nat := (Fabric.of claims).counts.count (covering => covering > 1)

def solvePart2Array (claims: List Claim): Option Nat :=
  let fabric := Fabric.of claims
  claims.find (.rect.points.all (point => fabric.at point == 1)) |> .map .id
