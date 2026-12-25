--| Sums of lists over `Int`: the lemmas that need both `Int/Int.sw` and the
--| `List.sumBy` lemmas of `List/Map.sw`.
-- They live here so that a program using only `Int` does not load the list
-- files.

--| The cast of a sum is the sum of the casts.
theorem Int.toIntSumBy ∀ (f: a → Nat) (xs: List a): (List.sumBy xs f).toInt = List.sumBy xs (x => (f x).toInt) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      calc (List.sumBy [x, ..xs] f).toInt
        _ = (f x + List.sumBy xs f).toInt := Eq.cong Nat.toInt (List.sumByCons xs x f)
        _ = Int.add (Nat.toInt (f x)) (List.sumBy xs (y => (f y).toInt)) :=
          Eq.cong (t => Int.add (Nat.toInt (f x)) t) (Int.toIntSumBy f xs)
        _ = List.sumBy [x, ..xs] (y => (f y).toInt) := Eq.flipped (List.sumByCons xs x (y => (f y).toInt))

--| Summing what `filterMap` keeps is summing over the whole list, 0 where it
--| keeps nothing ([`List.sumFilterMap`] is this for `Nat`).
theorem Int.sumFilterMap ∀ (f: a → Option Int) (xs: List a): (xs.filterMap f).sum = xs.sumBy (x => (f x).getOr 0) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.sumByCons rest x (y => (f y).getOr 0), <- Int.sumFilterMap f rest then
        match value: f x with
          | Some v => List.sumByCons (rest.filterMap f) v (y => y)
          | None => arithmetic

--| A common factor comes out of a sum.
theorem Int.sumByMulLeft ∀ (c: Int) (f: a → Int) (xs: List a): List.sumBy xs (x => c * f x) = c * List.sumBy xs f :=
  match xs with
    | [] => (Int.mulZero c).flipped
    | [x, ..xs] =>
      calc List.sumBy [x, ..xs] (y => c * f y)
        _ = c * f x + List.sumBy xs (y => c * f y) := List.sumByCons xs x (y => c * f y)
        _ = c * f x + c * List.sumBy xs f := Eq.cong (t => c * f x + t) (Int.sumByMulLeft c f xs)
        _ = c * (f x + List.sumBy xs f) := Eq.flipped (Int.mulDistribLeft c (f x) (List.sumBy xs f))
        _ = c * List.sumBy [x, ..xs] f := Eq.flipped (Eq.cong (t => c * t) (List.sumByCons xs x f))

test "Int.toIntSumBy" := (List.sumBy [1, 2, 3] (x => x * x)).toInt == List.sumBy [1, 2, 3] (x => (x * x).toInt)

--| Points on a line all between `low` and `high`, whose distances from `v`
--| add up to less than `limit`: then `v` is within `limit` over the number
--| of points (rounded down) of that range. A `v` farther out than that is
--| at least one more than that from every point, so the distances add up
--| to at least the number of points times that, which is past `limit`.
--|
--| Proof idea: for `v` below the range (the other side is the same), every
--| point's distance is at least `limit / n + 1` (`List.sumByAtLeast`), so
--| the sum is at least `n * (limit / n + 1)`, which is more than `limit`
--| (`Nat.ltMulDivSucc`), against the sum being under it.
theorem Int.withinReach ∀ (points: List a) (position: a → Int) (low high v: Int) (limit: Nat)
    (nonempty: points.length ≠ 0)
    (inRange: ∀ (p ∈ points) => low ≤ position p ∧ position p ≤ high)
    (under: points.sumBy (p => (position p - v).natAbs) < limit):
    low - (limit / points.length).toInt ≤ v ∧ v ≤ high + (limit / points.length).toInt :=
  let enough := Nat.ltMulDivSucc limit points.length nonempty
  let left: low - (limit / points.length).toInt ≤ v :=
    if v < low - (limit / points.length).toInt then
      let total := List.sumByAtLeast points (p => (position p - v).natAbs) (limit / points.length + 1) (p member =>
        let (above, _) := inRange p member
        arithmetic)
      (arithmetic: Void).impossible
    else arithmetic
  let right: v ≤ high + (limit / points.length).toInt :=
    if high + (limit / points.length).toInt < v then
      let total := List.sumByAtLeast points (p => (position p - v).natAbs) (limit / points.length + 1) (p member =>
        let (_, below) := inRange p member
        arithmetic)
      (arithmetic: Void).impossible
    else arithmetic
  (left, right)
