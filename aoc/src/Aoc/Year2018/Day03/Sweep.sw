--| Idea 5: a sweep line, for part 1. Cut the fabric into vertical strips at
--| every claim's left and right edge. Within a strip the same claims are
--| present all the way across, so the square inches covered twice or more
--| are the strip's width times the length, down the strip, that two or more
--| of those claims cover. That length comes from a second sweep, down the
--| strip, over where each claim starts and ends.
--|
--|   $ stitchwort run Aoc.Year2018.Day03.mainSweep < inputs/2018/day03.txt

namespace Aoc.Year2018.Day03
import Std (Fail, IO, List, Nat)

def mainSweep(): {IO, Fail} () :=
  let claims := parseClaims IO.readAll()
  IO.print "Part 1 (sweep): ${solvePart1Sweep claims}"

def solvePart1Sweep (claims: List Claim): Nat :=
  let edges := claims.flatMap (claim => [claim.rect.corner.x, claim.rect.right]) |> .sort |> .dedupAdjacent
  List.zip edges (edges.drop 1) |> .sumBy (strip claims)

--| The square inches covered twice or more in the strip between two
--| neighbouring edges.
def strip (claims: List Claim) (bounds: (Nat, Nat)): Nat :=
  let (left, right) := bounds
  let present := claims.filter (claim => claim.rect.corner.x ≤ left && right ≤ claim.rect.right)
  (right - left) * doubledLength (present.map .rect)

--| Where the sweep down a strip has got to: the last edge passed, how many
--| claims cover the fabric just below it, and the length so far covered by
--| two or more.
type Sweep = { at: Nat, depth: Nat, doubled: Nat }

--| The length down a strip that two or more of the rectangles cover. Each
--| rectangle starts at its top (`0`) and ends at its bottom (`1`). Sorting
--| starts before ends at the same place means every rectangle's start comes
--| before its own end, even when it has no height, so `depth` never has to
--| go below zero; the order within one place doesn't change the length,
--| which only grows when the sweep moves on to a new place.
def doubledLength (rects: List Rect): Nat :=
  let events := rects.flatMap (rect => [(rect.corner.y, 0), (rect.bottom, 1)]) |> .sort
  let swept := events.foldLeft ({ at = 0, depth = 0, doubled = 0 }: Sweep) Sweep.step
  swept.doubled

--| Moves the sweep down to `event`'s place, adding the length passed if two
--| or more claims covered it, and opens (`0`) or closes (`1`) a claim there.
def Sweep.step (sweep: Sweep) (event: (Nat, Nat)): Sweep :=
  let gained := if sweep.depth ≥ 2 then event.fst - sweep.at else 0
  {
    at = event.fst,
    depth = if event.snd == 0 then sweep.depth + 1 else sweep.depth - 1,
    doubled = sweep.doubled + gained
  }
