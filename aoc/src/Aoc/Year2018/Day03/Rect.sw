--| Idea 1: part 2 by comparing every pair of claims' rectangles, with no
--| grid at all.
--|
--|   $ stitchwort run Aoc.Year2018.Day03.mainPairwise < inputs/2018/day03.txt

namespace Aoc.Year2018.Day03
import Aoc.Common (Point)
import Std (Fail, IO, List, Nat, Option)

def mainPairwise(): {IO, Fail} () :=
  let claims := parseClaims IO.readAll()
  IO.print "Part 2 (pairwise): ${solvePart2Pairwise claims}"

--| Part 2 again: the claim that overlaps no other claim in the list. Claims
--| are told apart by their place in the list, not their IDs, so a claim
--| listed twice overlaps its copy, as it does in `solvePart2`.
def solvePart2Pairwise (claims: List Claim): Option Nat :=
  let numbered := claims.withIndex
  numbered.find (isApart numbered) |> .map .snd.id

--| Whether the claim numbered `place` overlaps none of the claims at the
--| other places.
def isApart (numbered: List (Nat, Claim)) (entry: (Nat, Claim)): Bool :=
  let (place, claim) := entry
  numbered.all (match | (otherPlace, other) => otherPlace == place || !claim.rect.overlaps other.rect)
