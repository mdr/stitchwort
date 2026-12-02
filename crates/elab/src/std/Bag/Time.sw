--| How many calls `Bag`'s builders and readers make (docs/syntax.md, "Time
--| functions"), for `d` distinct items: `add` is O(log d), `fromList` of `n`
--| items O(n log d), and `entries` O(d). They are derived through `Map`'s
--| declared times (std/Map/Map.sw, "Time"), with a comparison that costs at
--| most `bound` a call.
-- A file of its own, so that programs that never name a time function
-- don't check these.

import Std.Cost (O)

--| How many distinct items the bag holds.
theorem Bag.lengthEntriesIsSize ∀ (bag: Bag k [ord := o]): bag.entries.length = bag.counts.size :=
  (Map.sizeToList bag.counts).flipped

--| Reading the entries walks the map once: `2 * d + 7` calls.
theorem Bag.entriesTimeIs ∀ (bag: Bag k [ord := o]): Bag.entries.time bag = 2 * bag.entries.length + 7 :=
  rewrite Bag.lengthEntriesIsSize bag then arithmetic

theorem Bag.entriesTimeBound: Bag.entries.time ∈ O (d) where d := bag.entries.length :=
  Cost.ofLe _ _ 2 7 (bag => arithmetic [Bag.entriesTimeIs bag])

--| Adding an item to a bag of `d` distinct items, with a comparison that
--| costs at most `bound`: O(log d).
theorem Bag.addTimeAtMost ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (a b: k) => compareTime a b ≤ bound):
    Bag.add.time bag x compareTime ≤ (3 * Nat.log2 (bag.entries.length + 1) + 3) * (bound + 36) + 10 :=
  rewrite Bag.lengthEntriesIsSize bag then
    let map := Map.insertWithTimeAtMost bag.counts x 1 Nat.add (a b => 1) compareTime (bound + 1) (kk vv =>
      arithmetic [cheap x kk])
    arithmetic [map]

--| Adding never takes a distinct item away.
theorem Bag.lengthEntriesAdd ∀ [auto ord: Ord k] (bag: Bag k) (x: k): bag.entries.length ≤ (bag.add x).entries.length :=
  rewrite Bag.lengthEntriesIsSize bag, Bag.lengthEntriesIsSize (bag.add x) then
    Map.sizeInsertWithAbove bag.counts x 1 Nat.add

theorem Bag.lengthEntriesFold ∀ [auto ord: Ord k] (xs: List k) (bag: Bag k):
    bag.entries.length ≤ (List.foldLeft xs bag (b x => b.add x)).entries.length :=
  match xs with
    | [] => Nat.leRefl bag.entries.length
    | [x, ..rest] =>
      Nat.leTrans bag.entries.length
        (bag.add x).entries.length
        (List.foldLeft rest (bag.add x) (b x => b.add x)).entries.length
        (Bag.lengthEntriesAdd bag x)
        (Bag.lengthEntriesFold rest (bag.add x))

--| Adding each of `xs` to a bag, with a comparison that costs at most
--| `bound`: each addition is O(log d) for the `d` distinct items at the
--| end.
--|
--| Proof idea: induction on `xs`; the bag only grows, so each addition's
--| bound is at most the one for the final bag, by `Nat.log2Mono`.
theorem Bag.foldAddTimeAtMost ∀ [auto ord: Ord k] (xs: List k) (bag: Bag k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (a b: k) => compareTime a b ≤ bound):
    List.foldLeft.time xs bag (b x => b.add x) (b x => Bag.add.time b x compareTime)
      ≤ ((3 * Nat.log2 ((List.foldLeft xs bag (b x => b.add x)).entries.length + 1) + 3) * (bound + 36) + 11)
        * xs.length
        + 1 :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      let final := (List.foldLeft rest (bag.add x) (b x => b.add x)).entries.length
      let perItem := (3 * Nat.log2 (final + 1) + 3) * (bound + 36)
      let ih := Bag.foldAddTimeAtMost rest (bag.add x) compareTime bound cheap
      let here := Bag.addTimeAtMost bag x compareTime bound cheap
      let grows :=
        Nat.leTrans bag.entries.length
          (bag.add x).entries.length
          final
          (Bag.lengthEntriesAdd bag x)
          (Bag.lengthEntriesFold rest (bag.add x))
      let succLe: ∀ (m n: Nat) => m ≤ n → m + 1 ≤ n + 1 := m n h => arithmetic [h]
      let levelsLe: ∀ (m n: Nat) => m ≤ n → 3 * m + 3 ≤ 3 * n + 3 := m n h => arithmetic [h]
      let logs := Nat.log2Mono (bag.entries.length + 1) (final + 1) (succLe bag.entries.length final grows)
      let wider :=
        Nat.leMulRight
          (3 * Nat.log2 (bag.entries.length + 1) + 3)
          (3 * Nat.log2 (final + 1) + 3)
          (bound + 36)
          (levelsLe (Nat.log2 (bag.entries.length + 1)) (Nat.log2 (final + 1)) logs)
      let fits: ∀ (t a b: Nat) => t ≤ a + 10 → a ≤ b → t + 1 ≤ b + 11 := t a b h1 h2 => arithmetic [h1, h2]
      let total: ∀ (h r s n: Nat) => h + 1 ≤ s → r ≤ s * n + 1 → 1 + (h + r) ≤ s * (n + 1) + 1 := h r s n hh hr =>
        let spread: s * (n + 1) = s * n + s := algebra
        arithmetic [hh, hr, spread]
      total
        (Bag.add.time bag x compareTime)
        (List.foldLeft.time rest (bag.add x) (b x => b.add x) (b x => Bag.add.time b x compareTime))
        (perItem + 11)
        rest.length
        (fits
          (Bag.add.time bag x compareTime)
          ((3 * Nat.log2 (bag.entries.length + 1) + 3) * (bound + 36))
          perItem
          here
          wider)
        ih

--| `xs.toBag` of `n` items, `d` of them distinct, with a comparison that
--| costs at most `bound`: O(n log d) ([`Bag.fromListTimeBound`]).
theorem Bag.fromListTimeAtMost ∀ [auto ord: Ord k] (xs: List k) (compareTime: k → k → Nat) (bound: Nat)
    (cheap: ∀ (a b: k) => compareTime a b ≤ bound):
    Bag.fromList.time xs compareTime
      ≤ ((3 * Nat.log2 (xs.toBag.entries.length + 1) + 3) * (bound + 36) + 11) * xs.length + 6 :=
  let start: ∀ (e f s: Nat) => e ≤ 4 → f ≤ s + 1 → 1 + (e + f) ≤ s + 6 := e f s he hf => arithmetic [he, hf]
  start (Bag.empty.time [k := k]) _ _ (arithmetic) (Bag.foldAddTimeAtMost xs Bag.empty compareTime bound cheap)

--| `xs.toBag` is O(n log d) for `n` items, `d` of them distinct, and a
--| comparison of constant cost `c`: `Bag.fromList.time ∈ O (n * (d.log2 +
--| 1)) where n := xs.length, d := xs.toBag.entries.length, compareTime :=
--| a b => c`, written out, since that form doesn't take an `auto`
--| parameter.
theorem Bag.fromListTimeBound ∀ [auto ord: Ord k] (c: Nat):
    Cost.O ((xs: List k) => xs.length * (Nat.log2 (xs.toBag.entries.length) + 1)) ((xs: List k) =>
      Bag.fromList.time xs (a b => c)) :=
  let each := 6 * (c + 36) + 11
  let perItem: ∀ (d: Nat) => (3 * Nat.log2 (d + 1) + 3) * (c + 36) + 11 ≤ each * (Nat.log2 d + 1) := d =>
    let log := Nat.log2 d
    let wider := Nat.leMulRight (3 * Nat.log2 (d + 1) + 3) (3 * log + 6) (c + 36) (arithmetic [Nat.log2Succ d])
    let halves := Cost.mulLe (3 * (c + 36)) (log + 2) (2 * (log + 1)) (arithmetic)
    let e1: (3 * log + 6) * (c + 36) = 3 * (c + 36) * (log + 2) := algebra
    let e2: 3 * (c + 36) * (2 * (log + 1)) = 6 * (c + 36) * (log + 1) := algebra
    let e3: each * (log + 1) = 6 * (c + 36) * (log + 1) + 11 * (log + 1) := algebra
    arithmetic [wider, halves, e1, e2, e3]
  let scaled: ∀ (t a n l: Nat) => t ≤ a * n + 6 → a ≤ each * l → t ≤ each * (n * l) + 6 := t a n l h1 h2 =>
    let all := Nat.leMulRight a (each * l) n h2
    let regroup: each * l * n = each * (n * l) := algebra
    arithmetic [h1, all, regroup]
  Cost.ofLe _ _ each 6 (xs =>
    scaled
      (Bag.fromList.time xs (a b => c))
      ((3 * Nat.log2 (xs.toBag.entries.length + 1) + 3) * (c + 36) + 11)
      xs.length
      (Nat.log2 xs.toBag.entries.length + 1)
      (Bag.fromListTimeAtMost xs (a b => c) c (a b => Nat.leRefl c))
      (perItem xs.toBag.entries.length))
