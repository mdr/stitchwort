--| How many entries a bag lists, as the size of what `Bag.entries` gives
--| (docs/proposals/aoc-2026-bounds.md): at most one per item counted, since
--| every entry has a positive count.

--| A list of items each worth at least 1 is at most as long as its total.
theorem List.lengthLeSumBy ∀ (xs: List a) (f: a → Nat) (positive: ∀ (x ∈ xs) => 0 < f x): xs.length ≤ xs.sumBy f :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      let ih := List.lengthLeSumBy rest f (y mem => positive y (Inr mem))
      arithmetic [ih, positive x (Inl byComputing), List.sumByCons rest x f]

--| A bag lists at most as many entries as it holds items.
theorem Bag.lengthEntries ∀ (bag: Bag k [ord := o]): bag.entries.length ≤ bag.size :=
  rewrite Bag.sumEntries bag then
    List.lengthLeSumBy bag.entries Pair.snd (entry mem =>
      let (item, count) := entry
      ((Bag.memEntries bag item count).forward mem).left)

--| A list's bag lists at most as many entries as the list has elements: the
--| number of different elements is at most their number.
theorem Bag.lengthEntriesFromList ∀ [auto ord: Ord k] (xs: List k): xs.toBag.entries.length ≤ xs.length :=
  arithmetic [Bag.lengthEntries xs.toBag, Bag.sizeFromList xs]
