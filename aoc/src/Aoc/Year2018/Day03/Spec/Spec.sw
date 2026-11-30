--| Day 3 as the puzzle states it. Each claim is a rectangle of square
--| inches on the fabric. Part 1 asks "How many square inches of fabric are
--| within two or more claims?", and part 2 for "the only claim that doesn't
--| overlap" any other. Claims are told apart by their place in the list,
--| not by their IDs, so a claim listed twice overlaps its copy.
--|
--| The proofs (Proofs/) show that `solvePart1` gives that number, and that
--| `solvePart2` and `solvePart2Pairwise` find an intact claim exactly when
--| there is one.

namespace Aoc.Year2018.Day03.Spec
import Aoc.Common (Point)
import Aoc.Year2018.Day03 (..)
import Std (List)

--| How many of the claims cover the square inch at `point`.
def coveredBy (claims: List Claim) (point: Point): Nat := claims.count (.rect.contains point)

--| `inches` lists every square inch within two or more claims, each once.
def Overlapping (claims: List Claim) (inches: List Point): Prop :=
  List.Distinct inches ∧ ∀ (point: Point) => point ∈ inches ↔ coveredBy claims point ≥ 2

--| The claim at `place` in the list shares no square inch with the claim at
--| any other place.
def Intact (claims: List Claim) (place: Nat) (claim: Claim): Prop :=
  claims.get place = Some claim
    ∧ ∀ (other: Nat) (otherClaim: Claim) (point: Point) => other ≠ place
      → claims.get other = Some otherClaim
      → claim.rect.contains point
      → ¬otherClaim.rect.contains point
