--| Part 1 is correct: `solvePart1` counts the square inches within two or
--| more claims (`part1Correct`), and that count is the same however the
--| inches are listed (`overlappingLength`).

namespace Aoc.Year2018.Day03.Proofs
import Aoc.Common (Point)
import Aoc.Year2018.Day03 (..)
import Aoc.Year2018.Day03.Spec (..)
import Std (Bool, Eq, List, Map, Nat)

--| The square inches of a rectangle's row `down`, as `Rect.points` lists them.
def Rect.row (rect: Rect) (down: Nat): List Point :=
  List.map (0 ..< rect.size.width) (across => { x = rect.corner.x + across, y = rect.corner.y + down })

--| A rectangle lists exactly the square inches it contains.
theorem memPoints ∀ (rect: Rect) (point: Point): point ∈ rect.points ↔ rect.contains point := {
  forward = member =>
    let (down, inDowns, inRow) := (List.memFlatMap rect.row point (0 ..< rect.size.height)).forward member
    let (across, inAcross, made) :=
      List.memMapElim
        (across => { x = rect.corner.x + across, y = rect.corner.y + down })
        point
        (0 ..< rect.size.width)
        inRow
    let downBounds := List.memRangeBounds down 0 rect.size.height inDowns
    let acrossBounds := List.memRangeBounds across 0 rect.size.width inAcross
    rewrite <- made then (arithmetic, arithmetic, arithmetic, arithmetic),
  backward = (left, (right, (top, bottom))) =>
    let column := point.x - rect.corner.x
    let row := point.y - rect.corner.y
    let rebuilt: { x = rect.corner.x + column, y = rect.corner.y + row } = point := match point with
      | { x, y } =>
        rewrite (arithmetic: rect.corner.x + (x - rect.corner.x) = x),
            (arithmetic: rect.corner.y + (y - rect.corner.y) = y)
    rewrite <- rebuilt then
      List.memFlatMapIntro rect.row row _
        (0 ..< rect.size.height)
        (List.memRangeOf row 0 rect.size.height (arithmetic))
        (List.memMap (0 ..< rect.size.width) column (List.memRangeOf column 0 rect.size.width (arithmetic)) (across =>
          { x = rect.corner.x + across, y = rect.corner.y + row }))
}

--| A rectangle lists no square inch twice: each row is a different `y`,
--| and within a row each inch is a different `x`.
theorem distinctPoints ∀ (rect: Rect): List.Distinct rect.points :=
  List.distinctFlatMap rect.row
    (.y - rect.corner.y)
    (0 ..< rect.size.height)
    (List.distinctRange 0 rect.size.height)
    (down _ =>
      List.distinctMap
        (0 ..< rect.size.width)
        (List.distinctRange 0 rect.size.width)
        (across => { x = rect.corner.x + across, y = rect.corner.y + down })
        (a b same => arithmetic [Eq.cong Point.x same]))
    (down _ point inRow =>
      let (across, _, made) :=
        List.memMapElim
          (across => { x = rect.corner.x + across, y = rect.corner.y + down })
          point
          (0 ..< rect.size.width)
          inRow
      rewrite <- made then arithmetic)

--| A rectangle lists a square inch once if it contains it, and otherwise not
--| at all.
theorem countInPoints ∀ (rect: Rect) (point: Point): rect.points.count (== point) = Bool.toNat (rect.contains point) :=
  let same: List.contains rect.points point = rect.contains point :=
    Bool.eqOf _ _
      (listed => (memPoints rect point).forward ((List.memContains rect.points point).forward listed))
      (inside => (List.memContains rect.points point).backward ((memPoints rect point).backward inside))
  rewrite List.countEqDistinct point rect.points (distinctPoints rect), same

--| The coverage holds, for each square inch, how many claims cover it.
theorem coverageAt ∀ (claims: List Claim) (point: Point): (coverage claims).getOr point 0 = coveredBy claims point :=
  calc (coverage claims).getOr point 0
    _ = (claims.flatMap .rect.points).count (== point) := Map.getOrCounts point (claims.flatMap .rect.points)
    _ = claims.sumBy (.rect.points.count (== point)) := List.countFlatMap .rect.points (== point) claims
    _ = claims.sumBy (claim => Bool.toNat (claim.rect.contains point)) :=
      List.sumByCong claims _ _ (claim => countInPoints claim.rect point)
    _ = coveredBy claims point := (List.countSumBy claims (.rect.contains point)).flipped

--| `solvePart1` counts the coverage's entries above 1, so the inches it
--| counts are those entries' keys: each once, since a map's keys are
--| distinct, and each covered by as many claims as its entry says
--| (`coverageAt`).
theorem part1Correct ∀ (claims: List Claim):
    ∃ (inches: List Point) => Overlapping claims inches ∧ solvePart1 claims = inches.length :=
  let covering := coverage claims
  let overOne: (Point, Nat) → Bool := entry => entry.snd > 1
  let entries := covering.toList.filter overOne
  let members: ∀ (point: Point) => point ∈ entries.map Pair.fst ↔ coveredBy claims point ≥ 2 := point =>
    {
      forward = member =>
        let (entry, inEntries, isPoint) := List.memMapElim Pair.fst point entries member
        let (inList, big) := List.memFilter covering.toList overOne inEntries
        match entry, inList, big, isPoint with
          | (key, count), inList, big, isPoint =>
            let found := (Map.memToList covering key count).forward inList
            let counted := Map.getOrSome covering key count 0 found
            rewrite <- isPoint, <- coverageAt claims key, counted then arithmetic,
      backward = twice =>
        let atLeast: covering.getOr point 0 ≥ 2 := rewrite coverageAt claims point then twice
        match found: covering.get point with
          | Some count =>
            List.memMap entries
              (point, count)
              (List.memFilterIntro covering.toList overOne
                ((Map.memToList covering point count).backward found)
                (arithmetic))
              Pair.fst
    }
  (
    entries.map Pair.fst,
    (List.distinctMapFilter covering.toList Pair.fst overOne (Map.keysDistinct covering), members),
    rewrite List.lengthMap entries Pair.fst, List.lengthFilter covering.toList overOne
  )

theorem overlappingLength ∀ (claims: List Claim) (some others: List Point)
    (listsSome: Overlapping claims some)
    (listsOthers: Overlapping claims others):
    some.length = others.length :=
  let (distinctSome, inSome) := listsSome
  let (distinctOthers, inOthers) := listsOthers
  Nat.leAntisym some.length others.length
    (List.distinctLength some others distinctSome (point member =>
      (inOthers point).backward ((inSome point).forward member)))
    (List.distinctLength others some distinctOthers (point member =>
      (inSome point).backward ((inOthers point).forward member)))
