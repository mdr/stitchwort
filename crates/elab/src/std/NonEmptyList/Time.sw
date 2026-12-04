--| How many calls `NonEmptyList.map`, `length`, `toList` and `sumBy` make
--| (docs/syntax.md, "Time functions"), in a pure use: as their `List` twins
--| (List/Time.sw), with the first element handled on its own.
-- A file of its own, so that programs that never name a time function
-- don't make these.

--| `NonEmptyList.map` calls `f` once per element, `List.map` once per later
--| element and once for `[]`, and itself and its record a few times.
theorem NonEmptyList.mapTimeIs ∀ (xs: NonEmptyList a) (f: a → b) (fTime: a → Nat):
    NonEmptyList.map.time xs f fTime = xs.sumBy fTime + xs.length + 3 :=
  arithmetic [List.mapTimeIs xs.tail f fTime, List.sumByFrom xs.tail (fTime xs.head) fTime]

--| `NonEmptyList.length` counts the later elements with `List.length`.
theorem NonEmptyList.lengthTimeIs ∀ (xs: NonEmptyList a): NonEmptyList.length.time xs = xs.length + 2 :=
  arithmetic [List.lengthTimeIs xs.tail]

theorem NonEmptyList.toListTimeIs ∀ (xs: NonEmptyList a): NonEmptyList.toList.time xs = 3 := byComputing

--| `NonEmptyList.sumBy` is `List.sumBy` on `toList`.
theorem NonEmptyList.sumByTimeIs ∀ (xs: NonEmptyList a) (f fTime: a → Nat) (addTime: Nat → Nat → Nat):
    NonEmptyList.sumBy.time xs f fTime addTime = List.sumBy.time xs.toList f fTime addTime + 4 :=
  byComputing

test "NonEmptyList.lengthTimeIs" :=
  NonEmptyList.length.time { head = 7, tail = [] } == 3 ∧ NonEmptyList.length.time { head = 4, tail = [5, 6] } == 5
