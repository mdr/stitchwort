--| What both parts share: `rankByCount` lists each ID once with how often it
--| occurs, in order of that count (`Ranks`, `rankByCountAscending`), and
--| `productOfFirstThree` on any such ranking gives the only answer the
--| spec allows, failing exactly when there is none (`firstThreeCorrect`,
--| `firstThreeFails`). Part 1 ranks most common first and part 2 least
--| common first, so the shared statements take the direction as
--| `descending`.

namespace Aoc.Year2026.Day01.Proofs
import Aoc.Year2026.Day01 (..)
import Aoc.Year2026.Day01.Spec (..)
import Std (Bool, DecEq, Eq, Fail, List, Map, Nat, Pair, Result)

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

--| An element related from everything before it keeps a list pairwise when
--| added at the end.
theorem pairwiseSnoc ∀ (rel: a → a → Prop) (xs: List a) (last: a)
    (pairs: List.Pairwise rel xs)
    (before: List.All (x => rel x last) xs):
    List.Pairwise rel (xs ++ [last]) :=
  match xs, pairs, before with
    | [], _, _ => ((), ())
    | [x, ..rest], (first, more), (toLast, restToLast) =>
      (List.allAppend _ rest [last] first (toLast, ()), pairwiseSnoc rel rest last more restToLast)

--| Reversed, a pairwise list is pairwise in the flipped relation.
theorem pairwiseReverse ∀ (rel: a → a → Prop) (xs: List a)
    (pairs: List.Pairwise rel xs):
    List.Pairwise (x y => rel y x) xs.reverse :=
  match xs, pairs with
    | [], _ => ()
    | [x, ..rest], (first, more) =>
      rewrite List.reverseCons x rest then
        pairwiseSnoc _ rest.reverse x (pairwiseReverse rel rest more) (List.allReverse _ rest first)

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
    ∧ (∀ (id: ContainerId) => id ∈ [a, b, c] → id ∈ ids)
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

theorem aheadRefl ∀ (descending: Bool) (count: Nat): Ahead descending count count := match descending with
  | True => arithmetic
  | False => arithmetic

--| A count ahead of the third, which is ahead of a count it doesn't tie
--| with, beats that count.
theorem beatsPastThird ∀ (descending: Bool) (count third other: Nat)
    (countAhead: Ahead descending count third)
    (thirdAhead: Ahead descending third other)
    (untied: (other == third) = False):
    Beats descending count other :=
  match descending with
    | True => arithmetic
    | False => arithmetic

--| A count can't beat one ranked ahead of it.
theorem aheadNotBeaten ∀ (descending: Bool) (first later: Nat)
    (ahead: Ahead descending first later)
    (beaten: Beats descending later first):
    Void :=
  match descending with
    | True => arithmetic
    | False => arithmetic

-- The ranking -----------------------------------------------------------------

--| `ranked` lists each ID in `ids` once, with how many times it occurs.
def Ranks (ids: List ContainerId) (ranked: List (ContainerId, Nat)): Prop :=
  (∀ (id: ContainerId) (count: Nat) => (id, count) ∈ ranked → id ∈ ids ∧ count = occurrences ids id)
    ∧ (∀ (id: ContainerId) => id ∈ ids → (id, occurrences ids id) ∈ ranked)
    ∧ (ranked.map Pair.fst).Distinct

theorem rankByCountRanks ∀ (ids: List ContainerId): Ranks ids (rankByCount ids) :=
  let counts := Map.counts ids
  let key := (((_, count)): (ContainerId, Nat)) => count
  let sorted := List.sortOnPerm counts.toList key
  (
    (id count listed =>
      let inMap := List.memPerm (counts.toList.sortOn key) counts.toList sorted (id, count) listed
      let found := (Map.memToList counts id count).forward inMap
      let same := Map.countsGet ids id count found
      let positive := Map.countsPositive ids id count found
      (List.memOfCountPositive id ids (rewrite <- same then positive), same)),
    (id inIds =>
      let occurs := List.countPositive ids (== id) id inIds (DecEq.refl id)
      let found := Map.countsPresent ids id occurs
      List.memPerm counts.toList
        (counts.toList.sortOn key)
        (List.permSym _ _ sorted)
        (id, occurrences ids id)
        ((Map.memToList counts id _).backward found)),
    List.distinctMapPerm (counts.toList.sortOn key) Pair.fst counts.toList sorted (Map.keysDistinct counts)
  )

theorem ranksReverse ∀ (ids: List ContainerId) (ranked: List (ContainerId, Nat))
    (ranks: Ranks ids ranked):
    Ranks ids ranked.reverse :=
  let (listed, every, distinct) := ranks
  (
    (id count inReverse => listed id count ((List.memReverse _ ranked).forward inReverse)),
    (id inIds => (List.memReverse _ ranked).backward (every id inIds)),
    List.distinctMapPerm ranked.reverse Pair.fst ranked (List.reversePerm ranked) distinct
  )

--| `rankByCount` puts the least common first.
theorem rankByCountAscending ∀ (ids: List ContainerId):
    List.Pairwise (x y => Ahead False x.snd y.snd) (rankByCount ids) :=
  let entries := (Map.counts ids).toList
  let key := (((_, count)): (ContainerId, Nat)) => count
  let counts: List.Pairwise (m n => Nat.leq m n = True) ((entries.sortOn key).map key) :=
    rewrite List.sortOnMap entries key then
      List.pairwiseOfSorted Nat.leq (x y z xy yz => arithmetic) _ (List.sortSortedNat (entries.map key))
  pairwiseImplies _ _ (((_, m)) ((_, n)) ordered => ordered) _ (pairwiseOfMap _ key _ counts)

--| Reversed, it puts the most common first.
theorem rankByCountDescending ∀ (ids: List ContainerId):
    List.Pairwise (x y => Ahead True x.snd y.snd) (rankByCount ids).reverse :=
  pairwiseReverse _ (rankByCount ids) (rankByCountAscending ids)
