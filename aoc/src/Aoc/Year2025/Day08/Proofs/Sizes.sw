--| Day 8's circuit sizes, proved: the program's sizes, a histogram of the
--| boxes' labels (`Circuits.sizes`), are the spec's `circuitSizes` in another
--| order (`sizesPerm`, at the bottom), and an order makes no difference to
--| the product of the three largest (`threeLargestPerm`). Part1.sw uses both.
--
-- The argument:
--   1. Sorting, largest first, gives one list for any order of the sizes
--      (`List.sortEqOfPerm`, by `Ord.reverse`).
--   2. Two lists without repeats and with the same members are the same
--      elements in another order (`List.permOfSameMembers`).
--   3. The histogram's entries (`Bag.entries`) name the labels, without
--      repeats (`Bag.entriesDistinct`), and the count at each label is how
--      many boxes have it (`Bag.countFromList`), never 0 (`Bag.memEntries`).
--   4. The spec counts each circuit at its first box: those boxes' labels
--      are the labels too, without repeats, and the size it counts at a
--      box is how many boxes have that box's label.

namespace Aoc.Year2025.Day08.Proofs
import Aoc.Year2025.Day08 (..)
import Aoc.Year2025.Day08.Spec (..)
import Std (And, Bag, Bool, DecEq, Eq, List, Nat, Ord, Pair, Void)

-- Order makes no difference to the three largest ----------------------------

--| The three largest of the same sizes in any order: sorting largest first is
--| sorting by the reverse order.
theorem threeLargestPerm ∀ (xs ys: List Nat) (p: List.Perm xs ys): threeLargestProduct xs = threeLargestProduct ys :=
  Eq.cong (sorted => List.product (List.take sorted 3)) (List.sortEqOfPerm [ord := Ord.reverse] xs ys p)

-- The histogram's keys --------------------------------------------------------

--| How many of the boxes 0 to n - 1 have the label.
def labelCount (c: Circuits) (n label: Nat): Nat := List.count (List.map (0 ..< n) c.labelOf) (x => x == label)

--| The histogram of the labels: each label once, with its count.
def labelCounts (c: Circuits) (n: Nat): List (Nat, Nat) := (List.map (0 ..< n) c.labelOf).toBag.entries

--| Each entry of the histogram is a label and its count.
theorem entryCount ∀ (c: Circuits) (n: Nat) (e: (Nat, Nat)) (m: e ∈ labelCounts c n): e.snd = labelCount c n e.fst :=
  let bag := (List.map (0 ..< n) c.labelOf).toBag
  let (_, counted) := (Bag.memEntries bag e.fst e.snd).forward m
  Eq.trans counted.flipped (Bag.countFromList (List.map (0 ..< n) c.labelOf) e.fst)

--| A label is counted once at least exactly when some box has it.
theorem memOfCount ∀ (c: Circuits) (n label: Nat)
    (h: 0 < labelCount c n label):
    label ∈ List.map (List.range 0 n) c.labelOf :=
  let found: (List.map (0 ..< n) c.labelOf).any (x => x == label) = True :=
    rewrite List.anyOccurrences (List.map (0 ..< n) c.labelOf) (x => x == label),
        <- List.countOccurrences _ (x => x == label) then
      h
  let Witness x (Both m e) := found
  rewrite <- e.read then m

theorem countOfMem ∀ (c: Circuits) (n label: Nat)
    (m: label ∈ List.map (List.range 0 n) c.labelOf):
    0 < labelCount c n label :=
  rewrite List.countOccurrences _ (x => x == label), <- List.anyOccurrences _ (x => x == label) then
    Witness label (Both m (DecEq.refl label))

--| The histogram's keys are the labels.
theorem keyOfLabel ∀ (c: Circuits) (n label: Nat)
    (m: label ∈ List.map (List.range 0 n) c.labelOf):
    label ∈ List.map (labelCounts c n) Pair.fst :=
  let bag := (List.map (0 ..< n) c.labelOf).toBag
  List.memMapIntro
    (labelCounts c n)
    (label, labelCount c n label)
    ((Bag.memEntries bag label (labelCount c n label)).backward (countOfMem c n label m, Bag.countFromList _ label))
    Pair.fst

theorem labelOfKey ∀ (c: Circuits) (n label: Nat)
    (m: label ∈ List.map (labelCounts c n) Pair.fst):
    label ∈ List.map (List.range 0 n) c.labelOf :=
  List.anyElim
    ((e: (Nat, Nat)) => e.fst = label)
    (label ∈ List.map (0 ..< n) c.labelOf)
    (labelCounts c n)
    (List.memMapAny (labelCounts c n) Pair.fst label m)
    (e me key =>
      let positive: 0 < e.snd := ((Bag.memEntries (List.map (0 ..< n) c.labelOf).toBag e.fst e.snd).forward me).left
      rewrite <- key then memOfCount c n e.fst (rewrite <- entryCount c n e me then positive))

--| The histogram's counts are those of its labels.
theorem valuesAreCounts ∀ (c: Circuits) (n: Nat):
    c.sizes n = List.map (List.map (labelCounts c n) Pair.fst) (labelCount c n) :=
  rewrite List.mapMap (labelCounts c n) (labelCount c n) Pair.fst then
    List.mapCongMem (labelCounts c n) Pair.snd (e => labelCount c n e.fst) (entryCount c n)

-- The spec's first boxes -----------------------------------------------------

--| No lower box has b's label: the spec counts b's circuit at b.
def firstBox (c: Circuits) (b: Nat): Bool := ¬(0 ..< b |> .any (other => c.labelOf other == c.labelOf b))

--| The labels of the first boxes don't repeat ...
theorem firstsDistinct ∀ (c: Circuits) (k s: Nat):
    List.Distinct (List.map (List.filter (List.rangeFrom k s) (firstBox c)) c.labelOf) :=
  match k with
    | Zero => Trivial
    | Succ k =>
      match e: firstBox c s with
        | True =>
          Both
            (m =>
              List.anyElim
                (b => c.labelOf b = c.labelOf s)
                Void
                (List.filter (List.rangeFrom k (Succ s)) (firstBox c))
                (List.memMapAny _ c.labelOf (c.labelOf s) m)
                (b mb same =>
                  match List.memFilterElim (List.rangeFrom k (Succ s)) (firstBox c) mb with
                    | Both inRange first =>
                      let lower: List.any (0 ..< b) (other => c.labelOf other == c.labelOf b) = True :=
                        List.anyRangeIntro
                          (other => c.labelOf other == c.labelOf b)
                          b
                          0
                          s
                          arithmetic
                          (arithmetic [List.memRangeFrom b k (Succ s) inRange])
                          (rewrite same, DecEq.refl (c.labelOf s))
                      Bool.falseNotTrue (rewrite lower at first)))
            (firstsDistinct c k (Succ s))
        | False => firstsDistinct c k (Succ s)

--| ... and they are all the labels: each box's label is a first box's.
theorem firstOf ∀ (c: Circuits) (n fuel b: Nat)
    (h: b < fuel)
    (hb: b < n):
    c.labelOf b ∈ List.map (List.filter (List.range 0 n) (firstBox c)) c.labelOf :=
  match fuel with
    | Succ fuel =>
      match g: List.any (0 ..< b) (other => c.labelOf other == c.labelOf b) with
        | False =>
          List.memMapIntro _ b
            (List.memFilterIntro (0 ..< n) (firstBox c) (List.memRangeFromIntro b n 0 arithmetic hb) (rewrite g))
            c.labelOf
        | True =>
          let Witness other (Both mo same) := g
          let below := List.memRangeFrom other b 0 mo
          rewrite <- same.read then firstOf c n fuel other arithmetic arithmetic

theorem labelOfFirst ∀ (c: Circuits) (n label: Nat)
    (m: label ∈ List.map (List.filter (List.range 0 n) (firstBox c)) c.labelOf):
    label ∈ List.map (List.range 0 n) c.labelOf :=
  List.anyElim
    (b => c.labelOf b = label)
    (label ∈ List.map (0 ..< n) c.labelOf)
    (List.filter (0 ..< n) (firstBox c))
    (List.memMapAny _ c.labelOf label m)
    (b mb e =>
      rewrite <- e then
        List.memMapIntro (0 ..< n) b (And.left (List.memFilterElim (0 ..< n) (firstBox c) mb)) c.labelOf)

theorem firstOfLabel ∀ (c: Circuits) (n label: Nat)
    (m: label ∈ List.map (List.range 0 n) c.labelOf):
    label ∈ List.map (List.filter (List.range 0 n) (firstBox c)) c.labelOf :=
  List.anyElim
    (b => c.labelOf b = label)
    (label ∈ List.map (List.filter (0 ..< n) (firstBox c)) c.labelOf)
    (0 ..< n)
    (List.memMapAny _ c.labelOf label m)
    (b mb e => rewrite <- e then firstOf c n (Succ b) b arithmetic (List.memRangeFrom b n 0 mb).right)

--| The spec's sizes, with "same label" as the test, are the counts of the
--| first boxes' labels.
theorem circuitSizesAreCounts ∀ (c: Circuits) (n: Nat):
    circuitSizes n (a b => c.labelOf a == c.labelOf b)
      = List.map (List.map (List.filter (List.range 0 n) (firstBox c)) c.labelOf) (labelCount c n) :=
  rewrite List.mapMap _ (labelCount c n) c.labelOf, List.countMap (0 ..< n) (x => x == c.labelOf _) c.labelOf

--| The program's sizes are the spec's, in another order.
theorem sizesPerm ∀ (c: Circuits) (n: Nat):
    List.Perm (c.sizes n) (circuitSizes n (a b => c.labelOf a == c.labelOf b)) :=
  rewrite valuesAreCounts c n, circuitSizesAreCounts c n then
    List.permMap
      (List.map (labelCounts c n) Pair.fst)
      (List.map (List.filter (0 ..< n) (firstBox c)) c.labelOf)
      (List.permOfSameMembers
        (List.map (labelCounts c n) Pair.fst)
        (List.map (List.filter (0 ..< n) (firstBox c)) c.labelOf)
        (Bag.entriesDistinct (List.map (0 ..< n) c.labelOf).toBag)
        (firstsDistinct c n 0)
        (label m => firstOfLabel c n label (labelOfKey c n label m))
        (label m => keyOfLabel c n label (labelOfFirst c n label m)))
      (labelCount c n)
