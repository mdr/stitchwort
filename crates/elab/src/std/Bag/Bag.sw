--| `Bag k`: a multiset, items with how many of each: `[3, 1, 3].toBag` holds
--| one 1 and two 3s. Bags with the same count of every item are equal
--| ([`Bag.ext`]), and `==`, `isEmpty` and `size` mean what they say.
--|
--| Build one with `xs.toBag` (or `Bag.fromList xs`), change it with `add`,
--| `addCount` and `take`, and read it with `count` (0 for an item that isn't
--| there), `size`, `mostCommon`, `toList`, `entries`, `toSet` and `toMap`. A
--| loop that takes one item at a time ends by `decreasing bag.size`, with
--| [`Bag.sizeTakeLess`] or [`Bag.sizeTakeMostCommon`] as the proof.
--|
--| `Bag` is abstract: outside `Std.Bag` it is used only through these
--| functions and their lemmas, which compute on values but not on variables
--| (docs/syntax.md, "Abstract types"). Inside, it is a `Map` of counts and a
--| proof that each is at least 1, so "none of x" is said one way only, by
--| having no entry; the proof is erased when the program runs.
--|
--| Planned, to be written with their first user: `addAll` (counts added),
--| `union` (the larger count of each item, so it agrees with `Set.union` on
--| the items), `intersect` (the smaller) and `difference` (counts
--| subtracted, down to 0).
-- docs/proposals/bag.md (D3862-D3865).

import Std (Eq)

--| Every count in the map is at least 1: the invariant a `Bag` keeps.
def Bag.Positive (counts: Map k Nat [ord := o]): Prop := ∀ (x: k) (n: Nat) => Map.get counts x = Some n → 0 < n

--| A multiset of items, ordered by the items: `Bag Text` counts texts.
abstract type Bag (k: Type) [auto ord: Ord k] = {
  counts: Map k Nat [ord := ord],
  positive: Bag.Positive counts
}

-- The invariant through each change of the map

theorem Bag.positiveInsertWith ∀ [auto ord: Ord k] (counts: Map k Nat)
    (positive: Bag.Positive counts)
    (x: k) (n: Nat)
    (nonzero: 0 < n):
    Bag.Positive (Map.insertWith counts x n Nat.add) :=
  y m found =>
    match same: y == x with
      | True =>
        let atKey := rewrite same.read, Map.getInsertWith counts x n Nat.add at found
        let value := Option.someInjective atKey
        match old: Map.get counts x with
          | None => rewrite <- value then nonzero
          | Some c => rewrite <- value then arithmetic
      | False => positive y m (rewrite Map.getInsertWithOther counts x n y same.read Nat.add at found)

--| One fewer: `None` once the count would reach 0, so the entry goes.
def Bag.lessOne: (found: Option Nat) → Option Nat
  | None => None
  | Some Zero => None
  | Some (Succ Zero) => None
  | Some (Succ (Succ n)) => Some (Succ n)

theorem Bag.lessOnePositive ∀ (found: Option Nat) (n: Nat) (h: Bag.lessOne found = Some n): 0 < n := match found with
  | Some (Succ (Succ c)) => rewrite <- Option.someInjective h

theorem Bag.lessOneGetOr ∀ (found: Option Nat): (Bag.lessOne found).getOrElse 0 = found.getOrElse 0 - 1 :=
  match found with
    | None | Some Zero | Some (Succ Zero) => byComputing
    | Some (Succ (Succ c)) => byComputing

theorem Bag.positiveAlter ∀ [auto ord: Ord k] (counts: Map k Nat)
    (positive: Bag.Positive counts) (x: k):
    Bag.Positive (Map.alter counts x Bag.lessOne) :=
  y m found =>
    match same: y == x with
      | True => Bag.lessOnePositive (Map.get counts x) m (rewrite same.read, Map.getAlter counts x Bag.lessOne at found)
      | False => positive y m (rewrite Map.getAlterOther counts x y same.read Bag.lessOne at found)

-- Building

--| The bag with nothing in it.
def Bag.empty [auto ord: Ord k]: Bag k :=
  { counts = Map.empty, positive = (x n found => (Option.noneNotSome n found).impossible) }

--| `n` more of `x` (the same bag when `n` is 0): [`Bag.countAddCount`], [`Bag.countAddCountOther`].
--| O(log d), for d distinct items.
def Bag.addCount [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat): Bag k := match n with
  | Zero => bag
  | Succ m => {
    counts = Map.insertWith bag.counts x (Succ m) Nat.add,
    positive = Bag.positiveInsertWith bag.counts bag.positive x (Succ m) byComputing
  }

--| One more `x`: [`Bag.countAdd`], [`Bag.countAddOther`]. O(log d).
def Bag.add [auto ord: Ord k] (bag: Bag k) (x: k): Bag k := bag.addCount x 1

--| One fewer `x`, or the same bag when there is no `x` ([`Bag.countTake`],
--| [`Bag.countTakeOther`], [`Bag.takeAbsent`]). Taking the last `x` removes
--| it, so a bag taken down to nothing is `Bag.empty`. O(log d).
def Bag.take [auto ord: Ord k] (bag: Bag k) (x: k): Bag k :=
  { counts = Map.alter bag.counts x Bag.lessOne, positive = Bag.positiveAlter bag.counts bag.positive x }

--| The bag with one `x`.
def Bag.singleton [auto ord: Ord k] (x: k): Bag k := Bag.empty.add x

--| The bag of the list's items, each counted as often as it occurs
--| ([`Bag.countFromList`], [`Bag.toListPerm`]).
def Bag.fromList [auto ord: Ord k] (xs: List k): Bag k := List.foldLeft xs Bag.empty (bag x => bag.add x)

--| The bag of the list's items: `Bag.fromList` with the list first, so
--| `[3, 1, 3].toBag` reads as a method.
def List.toBag [auto ord: Ord k] (items: List k): Bag k := Bag.fromList items

-- Reading

--| How many `x` the bag holds, 0 when there are none. O(log d).
def Bag.count [auto ord: Ord k] (bag: Bag k) (x: k): Nat := bag.counts.getOr x 0

--| Whether the bag holds at least one `x` ([`Bag.containsReads`]). O(log d).
def Bag.contains [auto ord: Ord k] (bag: Bag k) (x: k): Bool := x ∈ bag.counts

--| How many items the bag holds in all, repeats included: the length of
--| `Bag.toList` ([`Bag.sizeToList`]). O(d).
def Bag.size (bag: Bag k [ord := o]): Nat := bag.counts.toList.sumBy .snd

--| Whether the bag holds nothing. O(1).
def Bag.isEmpty (bag: Bag k [ord := o]): Bool := bag.counts.isEmpty

--| The items in order, each repeated as many times as the bag holds it:
--| `[3, 1, 3].toBag.toList` is `[1, 3, 3]`. O(size).
def Bag.toList (bag: Bag k [ord := o]): List k :=
  bag.counts.toList.flatMap (entry => List.replicate entry.snd entry.fst)

--| A bag lists its items, each repeated as often as it is held: `Bag.toList`.
instance Bag.instToList: ToList (Bag k [ord := o]) k := { toList = Bag.toList }

--| The distinct items, each once. Its `size` is the number of distinct items.
def Bag.toSet (bag: Bag k [ord := o]): Set k [ord := o] := bag.counts.keySet

--| Each distinct item once with how many the bag holds, in item order:
--| `[3, 1, 3].toBag.entries` is `[(1, 1), (3, 2)]`. A proof reads it through
--| [`Bag.memEntries`] (the entry of `x` is `(x, n)` exactly when `n` is its
--| nonzero count), [`Bag.entriesDistinct`], [`Bag.entriesAscend`],
--| [`Bag.memEntriesItems`] and [`Bag.sumEntries`], never the map. O(d).
def Bag.entries (bag: Bag k [ord := o]): List (k, Nat) := bag.counts.toList

--| Each item the bag holds, mapped to its count, which is never 0:
--| `[3, 1, 3].toBag.toMap` is `Map.fromList [(1, 1), (3, 2)]`. For code that
--| works on maps (`Map.filter`, `Map.values`, a fold over a map); a proof
--| reads it through [`Bag.getToMap`], [`Bag.getToMapNone`],
--| [`Bag.getOrToMap`] and [`Bag.toListToMap`]. O(1).
def Bag.toMap (bag: Bag k [ord := o]): Map k Nat [ord := o] := bag.counts

--| An item with the largest count, the smallest such item on a tie, or
--| `None` for an empty bag: `[2, 1, 2, 1].toBag.mostCommon` is `Some 1`
--| ([`Bag.mostCommonPresent`], [`Bag.mostCommonMax`], [`Bag.mostCommonNone`]). O(d).
def Bag.mostCommon (bag: Bag k [ord := o]): Option k := bag.counts.maxKeyBy (x n => n)

--| Every item with the largest count, in item order, and `[]` for an empty
--| bag: `[2, 1, 2, 1, 3].toBag.mostCommonAll` is `[1, 2]`, where
--| [`Bag.mostCommon`] keeps only the 1. A proof reads it through
--| [`Bag.memMostCommonAll`], [`Bag.mostCommonAllLower`],
--| [`Bag.mostCommonAllDistinct`], [`Bag.mostCommonAllNil`] and
--| [`Bag.mostCommonInAll`], never the map. O(d).
def Bag.mostCommonAll (bag: Bag k [ord := o]): List k := bag.counts.maxKeysBy (x n => n)

-- Equality, order and printing

--| Bags with the same map of counts are equal: their proofs are too.
theorem Bag.sameCounts ∀ (a b: Bag k [ord := o]) (same: a.toMap = b.toMap): a = b := match a, b with
  | { counts = ca, positive = pa }, { counts = cb, positive = pb } =>
    let ext :=
      J
        (cb' e =>
          ∀ (q: Bag.Positive cb') => ({ counts = ca, positive = pa }: Bag k [ord := o])
            = { counts = cb', positive = q })
        (q => byComputing)
        same
    ext pb

--| `==`: the same count of every item, decided by comparing the maps of counts.
def Bag.decEq (a b: Bag k [ord := o]): Decidable (a = b) :=
  Decidable.elim (Map.decEq a.toMap b.toMap) (same => Decidable.yes (Bag.sameCounts a b same)) (differ =>
    Decidable.no (same => differ (Eq.cong Bag.toMap same)))

--| `==` on bags: the same count of every item ([`Bag.ext`]).
instance Bag.instDecEq: DecEq (Bag k [ord := o]) := { decide = Bag.decEq }

--| Bags in the order of their maps of counts (`Map.instOrd`): the
--| (item, count) lists, lexicographically. Through `Bag.toMap`, not the
--| field, so that outside `Std.Bag` it computes on values only.
instance Bag.instOrd: Ord (Bag k [ord := o]) := Ord.byKey ((bag: Bag k [ord := o]) => bag.toMap) Bag.sameCounts

--| `Bag.fromList [1, 3, 3]`: the items in order with their repeats, as source.
instance Bag.instShow [auto show: Show k]: Show (Bag k [ord := o]) :=
  Show.fromText (bag => Text.append "Bag.fromList " (Show.list (x => Show.toSource x) (Bag.toList bag)))

-- What the changes do to the counts

--| A bag's count is its map's entry.
theorem Bag.countSome ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat)
    (found: bag.toMap.get x = Some n):
    bag.count x = n :=
  Map.getOrSome bag.counts x n 0 found

--| Every count in `toMap` is at least 1.
theorem Bag.toMapPositive ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat) (found: bag.toMap.get x = Some n): 0 < n :=
  bag.positive x n found

--| Reading `toMap` with 0 for a missing item is `count`.
theorem Bag.getOrToMap ∀ [auto ord: Ord k] (bag: Bag k) (x: k): bag.toMap.getOr x 0 = bag.count x := byComputing

--| `toMap`'s entry of `x` is `n` exactly when `n` is `x`'s count and not 0.
theorem Bag.getToMap ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat):
    bag.toMap.get x = Some n ↔ 0 < n ∧ bag.count x = n :=
  {
    forward = found => Both (Bag.toMapPositive bag x n found) (Bag.countSome bag x n found),
    backward = (Both positive counted) =>
      match g: bag.toMap.get x with
        | None =>
          let zero: bag.count x = 0 := Map.getOrNone bag.counts x 0 g
          Void.impossible (arithmetic)
        | Some m => Eq.cong Some (Eq.trans (Bag.countSome bag x m g).flipped counted)
  }

--| `toMap` has no entry for `x` exactly when the bag holds no `x`.
theorem Bag.getToMapNone ∀ [auto ord: Ord k] (bag: Bag k) (x: k): bag.toMap.get x = None ↔ bag.count x = 0 := {
  forward = missing => Map.getOrNone bag.counts x 0 missing,
  backward = zero =>
    match g: bag.toMap.get x with
      | None => byComputing
      | Some m =>
        let positive := Bag.toMapPositive bag x m g
        let counted := Bag.countSome bag x m g
        Void.impossible (arithmetic)
}

--| `toMap`'s entries are the bag's `entries`.
theorem Bag.toListToMap ∀ (bag: Bag k [ord := o]): bag.toMap.toList = bag.entries := byComputing

theorem Bag.countEmpty ∀ [auto ord: Ord k] (x: k): (Bag.empty: Bag k).count x = 0 := byComputing

theorem Bag.countAddCount ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat):
    (bag.addCount x n).count x = bag.count x + n :=
  match n with
    | Zero => arithmetic
    | Succ m =>
      let reached: (bag.addCount x (Succ m)).count x = Map.combine Nat.add (Succ m) (Map.get bag.counts x) :=
        rewrite Map.getInsertWithCombine bag.counts x (Succ m) Nat.add
      rewrite reached then
        match old: Map.get bag.counts x with
          | None => byComputing
          | Some c => arithmetic

theorem Bag.countAddCountOther ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat) (y: k)
    (other: y ≠ x):
    (bag.addCount x n).count y = bag.count y :=
  match n with
    | Zero => byComputing
    | Succ m => rewrite Map.getInsertWithOther bag.counts x (Succ m) y other Nat.add

theorem Bag.countAdd ∀ [auto ord: Ord k] (bag: Bag k) (x: k): (bag.add x).count x = bag.count x + 1 :=
  Bag.countAddCount bag x 1

theorem Bag.countAddOther ∀ [auto ord: Ord k] (bag: Bag k) (x y: k) (other: y ≠ x): (bag.add x).count y = bag.count y :=
  Bag.countAddCountOther bag x 1 y other

--| Taking `x` lowers its count by one, or leaves it at 0 when there is no
--| `x`: one statement for both cases.
theorem Bag.countTake ∀ [auto ord: Ord k] (bag: Bag k) (x: k): (bag.take x).count x = bag.count x - 1 :=
  let reached: (bag.take x).count x = (Bag.lessOne (Map.get bag.counts x)).getOrElse 0 :=
    rewrite Map.getAlter bag.counts x Bag.lessOne
  rewrite reached then Bag.lessOneGetOr (Map.get bag.counts x)

theorem Bag.countTakeOther ∀ [auto ord: Ord k] (bag: Bag k) (x y: k)
    (other: y ≠ x):
    (bag.take x).count y = bag.count y :=
  rewrite Map.getAlterOther bag.counts x y other Bag.lessOne

--| Adding `x` to a bag adds `x == y` to the count of `y`.
theorem Bag.countAddAny ∀ [auto ord: Ord k] (bag: Bag k) (x y: k):
    (bag.add x).count y = bag.count y + Bool.toNat (x == y) :=
  match same: x == y with
    | True => rewrite <- same.read, Bag.countAdd bag x
    | False => rewrite Bag.countAddOther bag x y (e => same.read e.flipped) then arithmetic

-- Equal counts, equal bags

theorem Bag.getSame ∀ [auto ord: Ord k] (a b: Bag k) (x: k)
    (same: a.count x = b.count x):
    a.toMap.get x = b.toMap.get x :=
  match ga: Map.get a.counts x, gb: Map.get b.counts x with
    | None, None => byComputing
    | Some n, Some m => Eq.cong Some same
    | Some n, None =>
      let more := a.positive x n ga
      (Nat.lessIrrefl 0 (rewrite same at more then more)).impossible
    | None, Some m =>
      let more := b.positive x m gb
      (Nat.lessIrrefl 0 (rewrite <- same at more then more)).impossible

--| Bags with the same count of every item are equal. True because a count of
--| 0 has one representation, no entry.
theorem Bag.ext ∀ [auto ord: Ord k] (a b: Bag k) (same: ∀ (x: k) => a.count x = b.count x): a = b :=
  Bag.sameCounts a b (Map.ext a.counts b.counts (x => Bag.getSame a b x (same x)))

--| Taking an item the bag doesn't hold leaves it as it was.
theorem Bag.takeAbsent ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (absent: bag.count x = 0): bag.take x = bag :=
  Bag.ext (bag.take x) bag (y =>
    match same: y == x with
      | True => rewrite same.read, Bag.countTake bag x, absent
      | False => Bag.countTakeOther bag x y same.read)

--| Taking an item the bag holds and adding it back gives the same bag.
theorem Bag.addTake ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (present: 0 < bag.count x): (bag.take x).add x = bag :=
  Bag.ext ((bag.take x).add x) bag (y =>
    match same: y == x with
      | True => rewrite same.read, Bag.countAdd (bag.take x) x, Bag.countTake bag x then arithmetic
      | False => rewrite Bag.countAddOther (bag.take x) x y same.read, Bag.countTakeOther bag x y same.read)

--| Adding an item and taking it again gives back the bag.
theorem Bag.takeAdd ∀ [auto ord: Ord k] (bag: Bag k) (x: k): (bag.add x).take x = bag :=
  Bag.ext ((bag.add x).take x) bag (y =>
    match same: y == x with
      | True => rewrite same.read, Bag.countTake (bag.add x) x, Bag.countAdd bag x then arithmetic
      | False => rewrite Bag.countTakeOther (bag.add x) x y same.read, Bag.countAddOther bag x y same.read)

-- Counting a list

theorem Bag.countFoldAdd ∀ [auto ord: Ord k] (xs: List k) (bag: Bag k) (y: k):
    (List.foldLeft xs bag (b x => b.add x)).count y = bag.count y + List.occurrences xs (== y) :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      calc (List.foldLeft [x, ..rest] bag (b x => b.add x)).count y
        _ = (bag.add x).count y + List.occurrences rest (== y) := Bag.countFoldAdd rest (bag.add x) y
        _ = bag.count y + Bool.toNat (x == y) + List.occurrences rest (== y) := rewrite Bag.countAddAny bag x y
        _ = bag.count y + List.occurrences [x, ..rest] (== y) := arithmetic [List.occurrencesCons rest x (== y)]

--| A list's bag counts each item as `List.count` does.
theorem Bag.countFromList ∀ [auto ord: Ord k] (xs: List k) (y: k): xs.toBag.count y = xs.count (== y) :=
  calc xs.toBag.count y
    _ = (Bag.empty: Bag k).count y + List.occurrences xs (== y) := Bag.countFoldAdd xs Bag.empty y
    _ = List.occurrences xs (== y) := byComputing
    _ = xs.count (== y) := (List.countOccurrences xs (== y)).flipped

--| The bag of a list with no repeats holds each of its elements once.
theorem Bag.countFromListDistinct ∀ [auto ord: Ord k] (xs: List k)
    (distinct: List.Distinct xs) (y: k):
    xs.toBag.count y = Bool.toNat (xs.contains y) :=
  Eq.trans (Bag.countFromList xs y) (List.countEqDistinct y xs distinct)

--| The empty list's bag is empty.
theorem Bag.toBagNil ∀ [auto ord: Ord k]: ([]: List k).toBag = Bag.empty := byComputing

--| A list's bag is its tail's bag with its head added.
theorem Bag.toBagCons ∀ [auto ord: Ord k] (x: k) (xs: List k): [x, ..xs].toBag = xs.toBag.add x :=
  Bag.ext [x, ..xs].toBag (xs.toBag.add x) (y =>
    rewrite Bag.countFromList [x, ..xs] y,
        Bag.countAddAny xs.toBag x y,
        Bag.countFromList xs y,
        List.countCons xs x (== y) then
      arithmetic)

--| The bag with one `x` is the empty bag with `x` added.
theorem Bag.singletonAdd ∀ [auto ord: Ord k] (x: k): Bag.singleton x = Bag.empty.add x := byComputing

-- The entries

--| An entry is in `entries` exactly when its count is the bag's count of
--| the item and is not 0.
theorem Bag.memEntries ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat):
    (x, n) ∈ bag.entries ↔ 0 < n ∧ bag.count x = n :=
  {
    forward = listed =>
      let found := (Map.memToList bag.counts x n).forward listed
      (bag.positive x n found, Bag.countSome bag x n found),
    backward = (positive, counted) =>
      match g: Map.get bag.counts x with
        | None =>
          let zero: bag.count x = 0 := Map.getOrNone bag.counts x 0 g
          let isZero: n = 0 := Eq.trans counted.flipped zero
          Void.impossible (arithmetic)
        | Some m =>
          let same: m = n := Eq.trans (Bag.countSome bag x m g).flipped counted
          (Map.memToList bag.counts x n).backward (rewrite same at g then g)
  }

--| No item is listed twice in `entries`.
theorem Bag.entriesDistinct ∀ (bag: Bag k [ord := o]): (bag.entries.map Pair.fst).Distinct :=
  Map.keysDistinct bag.counts

--| The entries ascend by item, strictly: each item is below all the ones after it.
theorem Bag.entriesAscend ∀ (bag: Bag k [ord := o]):
    List.Pairwise (a b => Ord.compare a b = Less) (bag.entries.map Pair.fst) :=
  Map.Spec.pairwiseKeys o None bag.entries (Map.toListSorted bag.counts)

--| The items of `entries` are the bag's `toSet`.
theorem Bag.memEntriesItems ∀ [auto ord: Ord k] (bag: Bag k) (x: k): x ∈ bag.entries.map Pair.fst ↔ x ∈ bag.toSet := {
  forward = listed =>
    let inMap := (Map.memKeys bag.counts x).forward listed
    rewrite <- Map.containsKeySet bag.counts x at inMap then inMap,
  backward = inSet => (Map.memKeys bag.counts x).backward (rewrite Map.containsKeySet bag.counts x at inSet then inSet)
}

--| An item in a bag's `toSet` is held at least once.
theorem Bag.toSetPositive ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (member: x ∈ bag.toSet): 0 < bag.count x :=
  let ((key, n), listed, sameKey) :=
    List.memMapElim Pair.fst x bag.entries ((Bag.memEntriesItems bag x).backward member)
  let (positive, counted) := (Bag.memEntries bag key n).forward listed
  let same: key = x := sameKey
  rewrite <- same then arithmetic

--| The counts in `entries` add up to `size`.
theorem Bag.sumEntries ∀ (bag: Bag k [ord := o]): bag.entries.sumBy Pair.snd = bag.size := byComputing

-- Size and the list of items

theorem Bag.occurrencesReplicate ∀ (x: k) (p: k → Bool) (n: Nat):
    List.occurrences (List.replicate n x) p = n * Bool.toNat (p x) :=
  match n with
    | Zero => byComputing
    | Succ m => rewrite List.occurrencesCons (List.replicate m x) x p, Bag.occurrencesReplicate x p m then arithmetic

--| What passes a test in `bag.toList`: each entry's count, where its item passes.
theorem Bag.occurrencesToList ∀ (bag: Bag k [ord := o]) (p: k → Bool):
    List.occurrences bag.toList p = List.sumBy bag.entries (entry => entry.snd * Bool.toNat (p entry.fst)) :=
  calc List.occurrences bag.toList p
    _ = List.sumBy bag.counts.toList (entry => List.occurrences (List.replicate entry.snd entry.fst) p) :=
      List.occurrencesFlatMap (entry => List.replicate entry.snd entry.fst) p bag.counts.toList
    _ = List.sumBy bag.counts.toList (entry => entry.snd * Bool.toNat (p entry.fst)) :=
      List.sumByCong bag.counts.toList _ _ (entry => Bag.occurrencesReplicate entry.fst p entry.snd)

theorem Bag.occurrencesAddCount ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat) (p: k → Bool):
    List.occurrences (bag.addCount x n).toList p = n * Bool.toNat (p x) + List.occurrences bag.toList p :=
  match n with
    | Zero => byComputing
    | Succ m =>
      rewrite Bag.occurrencesToList (bag.addCount x (Succ m)) p, Bag.occurrencesToList bag p then
        Map.weightInsertWith bag.counts x (Succ m) (Bool.toNat ∘ p)

theorem Bag.occurrencesFoldAdd ∀ [auto ord: Ord k] (xs: List k) (bag: Bag k) (p: k → Bool):
    List.occurrences (List.foldLeft xs bag (b x => b.add x)).toList p
      = List.occurrences xs p + List.occurrences bag.toList p :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      calc List.occurrences (List.foldLeft [x, ..rest] bag (b x => b.add x)).toList p
        _ = List.occurrences rest p + List.occurrences (bag.add x).toList p := Bag.occurrencesFoldAdd rest (bag.add x) p
        _ = List.occurrences rest p + (1 * Bool.toNat (p x) + List.occurrences bag.toList p) :=
          rewrite Bag.occurrencesAddCount bag x 1 p
        _ = List.occurrences [x, ..rest] p + List.occurrences bag.toList p := arithmetic [List.occurrencesCons rest x p]

--| Weighing a bag's counts by `f`: each count times `f` of its item, added up.
--| `n` more of `x` adds `n * f x`, whether `x` is new or already there.
theorem Bag.weightAddCount ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat) (f: k → Nat):
    List.sumBy (bag.addCount x n).entries (entry => entry.snd * f entry.fst)
      = n * f x + List.sumBy bag.entries (entry => entry.snd * f entry.fst) :=
  match n with
    | Zero => arithmetic
    | Succ m => Map.weightInsertWith bag.counts x (Succ m) f

--| Adding a list's items one at a time to a bag adds `xs.sumBy f` to its weight.
theorem Bag.weightFoldAdd ∀ [auto ord: Ord k] (xs: List k) (bag: Bag k) (f: k → Nat):
    List.sumBy (List.foldLeft xs bag (b x => b.add x)).entries (entry => entry.snd * f entry.fst)
      = List.sumBy xs f + List.sumBy bag.entries (entry => entry.snd * f entry.fst) :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      rewrite Bag.weightFoldAdd rest (bag.add x) f, Bag.weightAddCount bag x 1 f, List.sumByCons rest x f then algebra

--| Weighing the counts of `xs.toBag` by `f` is summing `f` over `xs`: each
--| count times `f` of its item, added up, equals `xs.sumBy f`.
theorem Bag.sumByCounts ∀ [auto ord: Ord k] (xs: List k) (f: k → Nat):
    List.sumBy xs.toBag.entries (entry => entry.snd * f entry.fst) = List.sumBy xs f :=
  Eq.trans (Bag.weightFoldAdd xs Bag.empty f) (arithmetic)

--| A nonzero number is among the counts of `xs.toBag` exactly when some
--| element occurs that many times.
theorem Bag.memCountsValuesFromList ∀ [auto ord: Ord k] (xs: List k) (n: Nat)
    (nonzero: n ≠ 0):
    n ∈ xs.toBag.toMap.values ↔ ∃ (x: k) => xs.count (== x) = n :=
  {
    forward = member =>
      let (x, found) := (Map.memValues xs.toBag.counts n).forward member
      (x, Eq.trans (Bag.countFromList xs x).flipped (Bag.countSome xs.toBag x n found)),
    backward = (x, counted) =>
      let there: xs.toBag.count x = n := rewrite Bag.countFromList xs x then counted
      match g: Map.get xs.toBag.counts x with
        | None => (nonzero there.flipped).impossible
        | Some m =>
          let same: m = n := Eq.trans (Bag.countSome xs.toBag x m g).flipped there
          (Map.memValues xs.toBag.counts n).backward (x, rewrite same at g then g)
  }

--| A list's bag lists the same items, repeats included, in some order.
theorem Bag.toListPerm ∀ [auto ord: Ord k] (xs: List k): List.Perm xs.toBag.toList xs := p =>
  calc List.occurrences xs.toBag.toList p
    _ = List.occurrences xs p + List.occurrences (Bag.empty: Bag k).toList p := Bag.occurrencesFoldAdd xs Bag.empty p
    _ = List.occurrences xs p := arithmetic

--| `size` is the length of `toList`.
theorem Bag.sizeToList ∀ (bag: Bag k [ord := o]): bag.size = bag.toList.length := calc bag.size
  _ = List.sumBy bag.counts.toList (entry => List.length (List.replicate entry.snd entry.fst)) :=
    List.sumByCong bag.counts.toList _ _ (entry => (List.lengthReplicate entry.fst entry.snd).flipped)
  _ = bag.toList.length := (List.lengthFlatMap (entry => List.replicate entry.snd entry.fst) bag.counts.toList).flipped

theorem Bag.sizeOccurrences ∀ (bag: Bag k [ord := o]): bag.size = List.occurrences bag.toList (x => True) :=
  rewrite List.occurrencesTrue bag.toList then Bag.sizeToList bag

theorem Bag.sizeAddCount ∀ [auto ord: Ord k] (bag: Bag k) (x: k) (n: Nat): (bag.addCount x n).size = bag.size + n :=
  rewrite Bag.sizeOccurrences (bag.addCount x n),
      Bag.sizeOccurrences bag,
      Bag.occurrencesAddCount bag x n (x => True) then
    arithmetic

theorem Bag.sizeAdd ∀ [auto ord: Ord k] (bag: Bag k) (x: k): (bag.add x).size = bag.size + 1 := Bag.sizeAddCount bag x 1

--| A list's bag holds as many items as the list.
theorem Bag.sizeFromList ∀ [auto ord: Ord k] (xs: List k): xs.toBag.size = xs.length :=
  rewrite Bag.sizeToList xs.toBag then List.permLength xs.toBag.toList xs (Bag.toListPerm xs)

--| Taking an item the bag holds leaves one item fewer.
theorem Bag.sizeTake ∀ [auto ord: Ord k] (bag: Bag k) (x: k)
    (present: 0 < bag.count x):
    (bag.take x).size + 1 = bag.size :=
  let grown := Bag.sizeAdd (bag.take x) x
  rewrite Bag.addTake bag x present at grown then grown.flipped

--| Taking an item the bag holds makes it smaller, so a loop that takes one
--| at a time ends by `decreasing bag.size`.
theorem Bag.sizeTakeLess ∀ [auto ord: Ord k] (bag: Bag k) (x: k)
    (present: 0 < bag.count x):
    (bag.take x).size < bag.size :=
  let fewer := Bag.sizeTake bag x present
  arithmetic

-- The most common item

--| `mostCommon` finds an item the bag holds.
theorem Bag.mostCommonPresent ∀ (bag: Bag k [ord := o]) (x: k) (found: bag.mostCommon = Some x): 0 < bag.count x :=
  let (n, there, _) := Map.maxKeyBySome bag.counts (y n => n) x found
  rewrite Bag.countSome bag x n there then bag.positive x n there

--| No item is held more often than the one `mostCommon` finds.
theorem Bag.mostCommonMax ∀ (bag: Bag k [ord := o]) (x: k)
    (found: bag.mostCommon = Some x) (y: k):
    bag.count y <= bag.count x :=
  let (n, there, atMost) := Map.maxKeyBySome bag.counts (y n => n) x found
  match other: Map.get bag.counts y with
    | None => byComputing
    | Some m => rewrite there then atMost y m other

--| `mostCommon` finds nothing exactly in the empty bag.
theorem Bag.mostCommonNone ∀ (bag: Bag k [ord := o]): bag.mostCommon = None ↔ bag = Bag.empty := {
  forward = none =>
    Bag.ext bag Bag.empty (y =>
      match there: Map.get bag.counts y with
        | None => Map.getOrNone bag.counts y 0 there
        | Some n => (Map.maxKeyByNotNone bag.counts (x n => n) y n there none).impossible),
  backward = empty => rewrite empty
}

--| Taking the most common item makes the bag smaller: the step of a loop
--| that ends by `decreasing bag.size`.
theorem Bag.sizeTakeMostCommon ∀ (bag: Bag k [ord := o]) (x: k)
    (found: bag.mostCommon = Some x):
    (bag.take x).size < bag.size :=
  Bag.sizeTakeLess bag x (Bag.mostCommonPresent bag x found)

--| An item is among `mostCommonAll`'s exactly when the bag holds it and no
--| item is held more often.
theorem Bag.memMostCommonAll ∀ [auto ord: Ord k] (bag: Bag k) (x: k):
    x ∈ bag.mostCommonAll ↔ 0 < bag.count x ∧ ∀ (y: k) => bag.count y <= bag.count x :=
  {
    forward = member =>
      let (n, there, atMost) := (Map.memMaxKeysBy bag.counts (y m => m) x).forward member
      let counted := Bag.countSome bag x n there
      Both (rewrite counted then bag.positive x n there) (y =>
        rewrite counted then
          match other: Map.get bag.counts y with
            | None => byComputing
            | Some m => atMost y m other),
    backward = (Both present most) =>
      match there: Map.get bag.counts x with
        | Some n => (Map.memMaxKeysBy bag.counts (y m => m) x).backward (
          n,
          there,
          (y m found =>
            let atMost := most y
            rewrite Bag.countSome bag y m found at atMost then atMost)
        )
  }

--| An item the bag holds that `mostCommonAll` leaves out is held strictly
--| less often than each item it lists: one held as often would be listed.
theorem Bag.mostCommonAllLower ∀ [auto ord: Ord k] (bag: Bag k) (x y: k)
    (present: 0 < bag.count x)
    (out: x !in bag.mostCommonAll)
    (listed: y ∈ bag.mostCommonAll):
    bag.count x < bag.count y :=
  let (Both _ most) := (Bag.memMostCommonAll bag y).forward listed
  match Ord.lessOrLe (bag.count x) (bag.count y) with
    | Inl below => below
    | Inr atLeast =>
      (out ((Bag.memMostCommonAll bag x).backward (Both present (z => Ord.leTrans _ _ _ (most z) atLeast)))).impossible

--| `mostCommonAll` names no item twice.
theorem Bag.mostCommonAllDistinct ∀ (bag: Bag k [ord := o]): List.Distinct bag.mostCommonAll :=
  Map.maxKeysByDistinct bag.counts (x n => n)

--| `mostCommonAll` is empty exactly for the empty bag.
theorem Bag.mostCommonAllNil ∀ (bag: Bag k [ord := o]): bag.mostCommonAll = [] ↔ bag = Bag.empty := {
  forward = none =>
    Bag.ext bag Bag.empty (y =>
      match there: Map.get bag.counts y with
        | None => Map.getOrNone bag.counts y 0 there
        | Some n => (Map.maxKeysByNotNil bag.counts (x m => m) y n there none).impossible),
  backward = empty => rewrite empty
}

--| The item `mostCommon` finds is among `mostCommonAll`'s.
theorem Bag.mostCommonInAll ∀ [auto ord: Ord k] (bag: Bag k) (x: k)
    (found: bag.mostCommon = Some x):
    x ∈ bag.mostCommonAll :=
  (Bag.memMostCommonAll bag x).backward (Both (Bag.mostCommonPresent bag x found) (Bag.mostCommonMax bag x found))

-- Containing

--| `bag.contains x` reads as `x` having a count of at least 1.
@[reading]
theorem Bag.containsReads ∀ [auto ord: Ord k] (bag: Bag k) (x: k): (x ∈ bag) ↔ 0 < bag.count x := {
  forward = holds => match there: Map.get bag.counts x with | Some n => bag.positive x n there,
  backward = more => match there: Map.get bag.counts x with | Some n => byComputing
}

def Bag.example: Bag Nat := [3, 1, 3, 2, 3].toBag

test "bag: count" := Bag.example.count 3 == 3 && Bag.example.count 1 == 1 && Bag.example.count 7 == 0
test "bag: size, toList" := Bag.example.size == 5 && Bag.example.toList == [1, 2, 3, 3, 3]
test "bag: take down to nothing is empty" := ([7].toBag.take 7) == Bag.empty && ([7].toBag.take 7).isEmpty
test "bag: take of an absent item" := Bag.example.take 9 == Bag.example
test "bag: order of adding doesn't matter" := [1, 2, 1].toBag == [2, 1, 1].toBag
test "bag: mostCommon" := Bag.example.mostCommon == Some 3 && (Bag.empty: Bag Nat).mostCommon == None
test "bag: mostCommonAll, a tie" := [2, 1, 2, 1, 3].toBag.mostCommonAll == [1, 2]
test "bag: mostCommonAll, one winner" := Bag.example.mostCommonAll == [3]
test "bag: mostCommonAll, an empty bag" := (Bag.empty: Bag Nat).mostCommonAll == []
test "bag: entries" := Bag.example.entries == [(1, 1), (2, 1), (3, 3)] && (Bag.empty: Bag Nat).entries == []
test "bag: toSet" := Bag.example.toSet.toList == [1, 2, 3]
test "bag: show" := "${Bag.example}" == "Bag.fromList [1, 2, 3, 3, 3]"
test "bag: addCount" := (Bag.example.addCount 1 4).count 1 == 5 && Bag.example.addCount 1 0 == Bag.example
