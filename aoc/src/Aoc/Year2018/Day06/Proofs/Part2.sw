--| Part 2 is correct: `solvePart2`'s answer is the size of the region, for
--| every list of coordinates and every limit (`part2Correct`).
--|
--| A location's total distance is its column's total plus its row's
--| (`totalSplits`). A column more than `reach` steps beyond the
--| coordinates' box has a total of at least the limit (`withinReach`), and
--| so does a row, so the whole region lies in the box widened by `reach`
--| on every side (`searchBox`, `regionInSearchBox`). Counting that box's
--| locations in the region, a row at a time, is what `solvePart2` adds up
--| from the column and row totals (`searchBoxCount`).

namespace Aoc.Year2018.Day06.Proofs
import Aoc.Common (..)
import Aoc.Common.Proofs (
  boxAroundContains,
  boxContains,
  boxLocationsDistinct,
  boxLocationsFlat,
  boxMemLocations,
  sumByDistance
)
import Aoc.Year2018.Day06 (..)
import Aoc.Year2018.Day06.Spec (..)
import Std (Add, Bool, Eq, Int, List, Nat, NonEmptyList, Void)

-- Std candidates: sums and counts ----------------------------------------------

--| Summing the mapped list is summing by the function.
theorem sumMapIsSumBy ∀ [auto add: Add b] (xs: List a) (f: a → b): (xs.map f).sum = xs.sumBy f := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    calc [f x, ..rest.map f].sum
      _ = f x + (rest.map f).sum := List.sumCons (f x) (rest.map f)
      _ = f x + rest.sumBy f := Eq.cong (t => f x + t) (sumMapIsSumBy rest f)
      _ = [x, ..rest].sumBy f := Eq.flipped (List.sumByCons rest x f)

--| When every term is at least `least`, the sum is at least that many
--| times the number of terms.
theorem sumByAtLeast ∀ (xs: List a) (f: a → Nat) (least: Nat)
    (each: ∀ (x ∈ xs) => least ≤ f x):
    xs.length * least ≤ xs.sumBy f :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      let restAtLeast := sumByAtLeast rest f least (y member => each y (Inr member))
      let here := each x (Inl byComputing)
      let spread: (rest.length + 1) * least = rest.length * least + least := algebra
      let total := List.sumByCons rest x f
      arithmetic

--| One more than `n` over `d`, rounded down, times `d` is past `n`.
theorem ltMulDivSucc ∀ (n d: Nat) (positive: d ≠ 0): n < d * (n / d + 1) :=
  let split := Nat.divModEq n d
  let remainder := Nat.modLess n d positive
  let spread: d * (n / d + 1) = (n / d) * d + d := algebra
  arithmetic

-- Std candidate: on a line, far from every point -------------------------------

--| Points all between `low` and `high` on a line, with distances from `v`
--| adding up to less than `limit`: then `v` is within `limit` over the
--| number of points (rounded down) of that range. Each step beyond the
--| range adds 1 to the distance to every point.
--|
--| Proof idea: a `v` more than that far out is at least `reach + 1` from
--| every point, so the sum is at least the number of points times
--| `reach + 1` (`sumByAtLeast`), which is past `limit` (`ltMulDivSucc`).
theorem withinReach ∀ (points: List a) (position: a → Int) (low high v: Int) (limit: Nat)
    (nonempty: points.length ≠ 0)
    (inRange: ∀ (p ∈ points) => low ≤ position p ∧ position p ≤ high)
    (under: points.sumBy (p => (position p - v).natAbs) < limit):
    low - (limit / points.length).toInt ≤ v ∧ v ≤ high + (limit / points.length).toInt :=
  let enough := ltMulDivSucc limit points.length nonempty
  let left: low - (limit / points.length).toInt ≤ v :=
    if far: v < low - (limit / points.length).toInt then
      let total := sumByAtLeast points (p => (position p - v).natAbs) (limit / points.length + 1) (p member =>
        let (above, _) := inRange p member
        arithmetic)
      (arithmetic: Void).impossible
    else arithmetic
  let right: v ≤ high + (limit / points.length).toInt :=
    if far: high + (limit / points.length).toInt < v then
      let total := sumByAtLeast points (p => (position p - v).natAbs) (limit / points.length + 1) (p member =>
        let (_, below) := inRange p member
        arithmetic)
      (arithmetic: Void).impossible
    else arithmetic
  (left, right)

-- Part 2

--| A location's total distance is its column's total plus its row's.
theorem totalSplits ∀ (coordinates: NonEmptyList Location) (x y: Int):
    totalDistanceTo coordinates.toList { x, y } = columnTotal coordinates x + rowTotal coordinates y :=
  calc totalDistanceTo coordinates.toList { x, y }
    _ = coordinates.toList.sumBy (.distance { x, y }) := sumMapIsSumBy coordinates.toList (.distance { x, y })
    _ = columnTotal coordinates x + rowTotal coordinates y := sumByDistance coordinates.toList { x, y }

--| The box `solvePart2` searches: the coordinates' box, widened on every
--| side by the limit over the number of coordinates.
def searchBox (coordinates: NonEmptyList Location) (limit: Nat): Box YDown :=
  let box := Box.around coordinates
  let reach := (limit / coordinates.length).toInt
  { low = { x = box.low.x - reach, y = box.low.y - reach }, high = { x = box.high.x + reach, y = box.high.y + reach } }

--| Every location in the region is in the search box: its column's total
--| and its row's are each under the limit (`totalSplits`), so neither is
--| beyond reach (`withinReach`).
theorem regionInSearchBox ∀ (coordinates: NonEmptyList Location) (limit: Nat) (location: Location)
    (under: totalDistanceTo coordinates.toList location < limit):
    (searchBox coordinates limit).contains location :=
  let box := Box.around coordinates
  let inBox := (p: Location) (member: p ∈ coordinates.toList) =>
    (boxContains box p).forward (boxAroundContains coordinates p member)
  match location with
    | { x, y } =>
      let split := totalSplits coordinates x y
      let (left, right) :=
        withinReach coordinates.toList
          (.x)
          box.low.x
          box.high.x
          x
          limit
          (arithmetic)
          (p member =>
            let (lowX, highX, _, _) := inBox p member
            (lowX, highX))
          (arithmetic)
      let (top, bottom) :=
        withinReach coordinates.toList
          (.y)
          box.low.y
          box.high.y
          y
          limit
          (arithmetic)
          (p member =>
            let (_, _, lowY, highY) := inBox p member
            (lowY, highY))
          (arithmetic)
      (boxContains (searchBox coordinates limit) { x, y }).backward (left, right, top, bottom)

--| Counting the search box's locations in the region, row by row, is the
--| sum `solvePart2` makes of the rows' counts of columns.
--|
--| Proof idea: the box's locations are its rows one after another
--| (`boxLocationsFlat`), so the count is a sum over rows of counts over
--| columns (`List.countFlatMap`, `List.countMap`); `solvePart2` sums the
--| same counts over the mapped totals (`List.sumByMap`, `List.countMap`),
--| and the two tests agree by `totalSplits`.
theorem searchBoxCount ∀ (coordinates: NonEmptyList Location) (limit: Nat):
    (searchBox coordinates limit).locations.count (location => totalDistanceTo coordinates.toList location < limit)
      = solvePart2 coordinates limit :=
  let box := Box.around coordinates
  let reach := (limit / coordinates.length).toInt
  let xs := box.low.x - reach ..= box.high.x + reach
  let ys := box.low.y - reach ..= box.high.y + reach
  let inRegion := (location: Location) => totalDistanceTo coordinates.toList location < limit
  let pairs := (x y: Int) => columnTotal coordinates x + rowTotal coordinates y < limit
  calc (searchBox coordinates limit).locations.count inRegion
    _ = [for y in ys, x in xs => ({ x, y }: Location)].count inRegion :=
      rewrite boxLocationsFlat (searchBox coordinates limit)
    _ = ys.sumBy (y => (xs.map (x => ({ x, y }: Location))).count inRegion) :=
      List.countFlatMap (y => xs.map (x => ({ x, y }: Location))) inRegion ys
    _ = ys.sumBy (y => xs.count (x => pairs x y)) := List.sumByCong ys _ _ (y =>
      calc (xs.map (x => ({ x, y }: Location))).count inRegion
        _ = xs.count (x => inRegion { x, y }) := List.countMap xs inRegion (x => ({ x, y }: Location))
        _ = xs.count (x => pairs x y) := List.countCongMem xs _ _ (x _ => rewrite totalSplits coordinates x y))
    _ = ys.sumBy (y => (xs.map (columnTotal coordinates)).count (column => column + rowTotal coordinates y < limit)) :=
      List.sumByCong ys _ _ (y =>
        Eq.flipped (List.countMap xs (column => column + rowTotal coordinates y < limit) (columnTotal coordinates)))
    _ = solvePart2 coordinates limit :=
      Eq.flipped
        (List.sumByMap ys
          (row => (xs.map (columnTotal coordinates)).count (column => column + row < limit))
          (rowTotal coordinates))

--| Part 2's answer is the size of the region: the search box's locations
--| in the region, listed once each (`boxLocationsDistinct`), are the whole
--| region (`regionInSearchBox`), and there are `solvePart2`'s answer of
--| them (`searchBoxCount`).
theorem part2Correct ∀ (coordinates: NonEmptyList Location) (limit: Nat):
    RegionSize coordinates.toList limit (solvePart2 coordinates limit) :=
  let searched := searchBox coordinates limit
  let inRegion := (location: Location) => totalDistanceTo coordinates.toList location < limit
  (
    searched.locations.filter inRegion,
    List.distinctFilter _ _ (boxLocationsDistinct searched),
    location =>
      {
        forward = member =>
          let kept := (List.memFilter searched.locations inRegion member).right
          arithmetic,
        backward = under =>
          List.memFilterIntro searched.locations inRegion
            ((boxMemLocations searched location).backward (regionInSearchBox coordinates limit location under))
            (arithmetic)
      },
    rewrite List.lengthFilter searched.locations inRegion then searchBoxCount coordinates limit
  )
