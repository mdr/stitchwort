--| What both parts share: `idCounts` lists each ID once with how often it
--| occurs, and any reordering of it is a ranking (`Ranks`, `ranksOfPerm`);
--| sorted by count, ascending or descending (`sortOnAscending`,
--| `sortOnDescending`), `productOfFirstThree` on it gives the only answer the
--| spec allows, failing exactly when there is none (`firstThreeCorrect`,
--| `firstThreeFails`). Part 1 ranks most common first and part 2 least
--| common first, so the shared statements take the direction as
--| `descending`.

namespace Aoc.Year2026.Day01.Proofs
import Aoc.Year2026.Day01 (..)
import Aoc.Year2026.Day01.Spec (..)
import Std (Bag, Bool, DecEq, Eq, List, Map, Nat, Ord, Ordering, Pair)

-- Std candidates: facts about `List.Pairwise` -------------------------------

--| A relation that holds pairwise between the images holds pairwise of the
--| elements through the function.
theorem pairwiseOfMap ∀ (rel: b → b → Prop) (f: a → b) (xs: List a)
    (pairs: List.Pairwise rel (xs.map f)):
    List.Pairwise (x y => rel (f x) (f y)) xs :=
  match xs, pairs with
    | [], _ => ()
    | [x, ..rest], (first, more) => (
      List.allOfMem _ rest (y inRest => List.allMem _ (f y) (rest.map f) first (List.memMap rest y inRest f)),
      pairwiseOfMap rel f rest more
    )

--| A weaker relation holds pairwise wherever a stronger one does.
theorem pairwiseImplies ∀ (rel1 rel2: a → a → Prop) (weaker: ∀ (x y: a) => rel1 x y → rel2 x y) (xs: List a)
    (pairs: List.Pairwise rel1 xs):
    List.Pairwise rel2 xs :=
  match xs, pairs with
    | [], _ => ()
    | [x, ..rest], (first, more) =>
      (List.allImplies _ _ (y => weaker x y) rest first, pairwiseImplies rel1 rel2 weaker rest more)

-- Directions ----------------------------------------------------------------

--| A count `count` wins over `other`: by being larger when ranking most
--| common first (`descending`), smaller otherwise.
def Beats (descending: Bool) (count other: Nat): Prop := if descending then other < count else other > count

--| A count `first` may be ranked ahead of `later`.
def Ahead (descending: Bool) (first later: Nat): Prop := if descending then later ≤ first else first ≤ later

--| `MostCommonThree` (`descending`) and `LeastCommonThree` (not) in one
--| statement: they are this, word for word (`mostCommonIsTop`,
--| `leastCommonIsTop`).
def TopThree (descending: Bool) (ids: List ContainerId) (answer: Nat): Prop :=
  ∃ (a b c: ContainerId) => [a, b, c].Distinct
    ∧ (∀ (id ∈ [a, b, c]) => id ∈ ids)
    ∧ (∀ (id other: ContainerId) => id ∈ [a, b, c]
      → other ∈ ids
      → other ∉ [a, b, c]
      → Beats descending (occurrences ids id) (occurrences ids other))
    ∧ answer = a.value * b.value * c.value

theorem mostCommonIsTop ∀ (ids: List ContainerId) (answer: Nat):
    MostCommonThree ids answer ↔ TopThree True ids answer :=
  { forward = top => top, backward = top => top }

theorem leastCommonIsTop ∀ (ids: List ContainerId) (answer: Nat):
    LeastCommonThree ids answer ↔ TopThree False ids answer :=
  { forward = top => top, backward = top => top }

theorem aheadRefl ∀ (descending: Bool) (count: Nat): Ahead descending count count := cases

--| A count ahead of the third, which is ahead of a count it doesn't tie
--| with, beats that count.
theorem beatsPastThird ∀ (descending: Bool) (count third other: Nat)
    (countAhead: Ahead descending count third)
    (thirdAhead: Ahead descending third other)
    (untied: (other == third) = False):
    Beats descending count other :=
  cases

--| A count can't beat one ranked ahead of it.
theorem aheadNotBeaten ∀ (descending: Bool) (first later: Nat)
    (ahead: Ahead descending first later)
    (beaten: Beats descending later first):
    Void :=
  cases descending then arithmetic

-- The ranking -----------------------------------------------------------------

--| `ranked` lists each ID in `ids` once, with how many times it occurs.
def Ranks (ids: List ContainerId) (ranked: List (ContainerId, Nat)): Prop :=
  (∀ (id: ContainerId) (count: Nat) => (id, count) ∈ ranked → id ∈ ids ∧ count = occurrences ids id)
    ∧ (∀ (id ∈ ids) => (id, occurrences ids id) ∈ ranked)
    ∧ (ranked.map Pair.fst).Distinct

theorem idCountsRanks ∀ (ids: List ContainerId): Ranks ids (idCounts ids) :=
  let bag := ids.toBag
  let counts := bag.counts
  (
    (id count listed =>
      let found := (Map.memToList counts id count).forward listed
      let same := Eq.trans (Bag.countSome bag id count found).flipped (Bag.countFromList ids id)
      let positive := bag.positive id count found
      (List.memOfCountPositive id ids (rewrite <- same then positive), same)),
    (id inIds =>
      let occurs := List.countPositive ids (== id) id inIds (DecEq.refl id)
      let counted: counts.getOr id 0 = occurrences ids id := Bag.countFromList ids id
      let found: Map.get counts id = Some (occurrences ids id) := match g: Map.get counts id with
        | Some n => rewrite Eq.trans (Bag.countSome bag id n g).flipped (Bag.countFromList ids id)
        | None => rewrite <- counted at occurs then (Nat.lessIrrefl 0 occurs).impossible
      (Map.memToList counts id _).backward found),
    Map.keysDistinct counts
  )

--| Any reordering of `idCounts` is a ranking.
theorem ranksOfPerm ∀ (ids: List ContainerId) (ranked: List (ContainerId, Nat))
    (perm: List.Perm ranked (idCounts ids)):
    Ranks ids ranked :=
  let (listed, every, distinct) := idCountsRanks ids
  (
    (id count inRanked => listed id count (List.memPerm ranked (idCounts ids) perm (id, count) inRanked)),
    (id inIds => List.memPerm (idCounts ids) ranked (List.permSym _ _ perm) (id, occurrences ids id) (every id inIds)),
    List.distinctMapPerm ranked Pair.fst (idCounts ids) perm distinct
  )

--| Sorted by count, `idCounts` puts the least common first.
theorem leastCommonFirst ∀ (ids: List ContainerId):
    List.Pairwise (x y => Ahead False x.snd y.snd) ((idCounts ids).sortOn .snd) :=
  let entries := idCounts ids
  let key := (((_, count)): (ContainerId, Nat)) => count
  let counts: List.Pairwise (m n => Nat.leq m n = True) ((entries.sortOn key).map key) :=
    rewrite List.sortOnMap entries key then
      List.pairwiseOfSorted Nat.leq (x y z xy yz => arithmetic) _ (List.sortSortedNat (entries.map key))
  pairwiseImplies _ _ (((_, m)) ((_, n)) ordered => ordered) _ (pairwiseOfMap _ key _ counts)

--| Sorted by count descending, `idCounts` puts the most common first.
theorem mostCommonFirst ∀ (ids: List ContainerId):
    List.Pairwise (x y => Ahead True x.snd y.snd) ((idCounts ids).sortOnDescending .snd) :=
  let key := (((_, count)): (ContainerId, Nat)) => count
  let pairs :=
    List.pairwiseOfSorted
      (x y => Ordering.isLessEq (Ord.compare (key y) (key x)))
      (x y z xy yz => Ord.isLessEqTrans (key z) (key y) (key x) yz xy) _
      (List.sortOnDescendingSorted (idCounts ids) key)
  pairwiseImplies _ _ (((_, m)) ((_, n)) ordered => (rewrite <- Nat.compareLeq n m then ordered)) _ pairs
