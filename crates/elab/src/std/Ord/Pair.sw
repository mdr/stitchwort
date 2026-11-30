--| How `Pair.instOrd` orders pairs: `<` and `≤` on pairs in terms of their parts.

--| Pairs are ordered by their first parts, then their second (the order of
--| `Pair.instOrd`).
theorem Pair.lessIff ∀ [auto ordA: Ord a] [auto ordB: Ord b] (x1 x2: a) (y1 y2: b):
    ((x1, y1) < (x2, y2)) ↔ ((x1 < x2) ∨ ((x1 = x2) ∧ (y1 < y2))) :=
  {
    forward = less =>
      match order: Ord.compare x1 x2 with
        | Less => Inl (ordA.lessThanOf x1 x2 order)
        | Equal =>
          let second: Ord.compare y1 y2 = Less := less
          Inr (ordA.equal x1 x2 order, ordB.lessThanOf y1 y2 second),
    backward = match
      | Inl first =>
        let order: Ord.compare x1 x2 = Less := ordA.lessThanTo x1 x2 first
        rewrite order
      | Inr (same, second) =>
        rewrite <- same then
          let order: Ord.compare y1 y2 = Less := ordB.lessThanTo y1 y2 second
          rewrite Ord.compareSelf x1 then order
  }

--| A pair at most another has a first part at most the other's.
theorem Pair.leFst ∀ [auto ordA: Ord a] [auto ordB: Ord b] (x1 x2: a) (y1 y2: b) (le: (x1, y1) ≤ (x2, y2)): x1 ≤ x2 :=
  match (Pair.leIff x1 x2 y1 y2).forward le with
    | Inl less => Ord.lessLe x1 x2 less
    | Inr (same, _) => rewrite <- same then Ord.leRefl x1

--| A pair at most another whose second part is not above `y1` has a first
--| part below the other's: with `y2` the least value (`0` for `Nat`) and `y1`
--| anything else, the first parts can't be equal.
theorem Pair.lessFstOfSnd ∀ [auto ordA: Ord a] [auto ordB: Ord b] (x1 x2: a) (y1 y2: b)
    (le: (x1, y1) ≤ (x2, y2))
    (above: ¬(y1 ≤ y2)):
    x1 < x2 :=
  match (Pair.leIff x1 x2 y1 y2).forward le with
    | Inl less => less
    | Inr (_, second) => (above second).impossible

--| `≤` on pairs: the first parts are less, or equal with the second parts at
--| most.
theorem Pair.leIff ∀ [auto ordA: Ord a] [auto ordB: Ord b] (x1 x2: a) (y1 y2: b):
    ((x1, y1) ≤ (x2, y2)) ↔ ((x1 < x2) ∨ ((x1 = x2) ∧ (y1 ≤ y2))) :=
  {
    forward = le =>
      match order: Ord.compare x1 x2 with
        | Less => Inl (ordA.lessThanOf x1 x2 order)
        | Equal =>
          let second: Ord.compare y1 y2 ≠ Greater := le
          Inr (ordA.equal x1 x2 order, ordB.lessEqOf y1 y2 second)
        | Greater => Void.impossible (le byComputing),
    backward = match
      | Inl first =>
        let order: Ord.compare x1 x2 = Less := ordA.lessThanTo x1 x2 first
        rewrite order then Ordering.lessNotGreater
      | Inr (same, second) =>
        rewrite <- same then
          let order: Ord.compare y1 y2 ≠ Greater := ordB.lessEqTo y1 y2 second
          rewrite Ord.compareSelf x1 then order
  }

test "Pair.lessIff, Pair.leIff" :=
  ((1, 5): (Nat, Nat)) < (2, 0)
    ∧ ((2, 1): (Nat, Nat)) < (2, 3)
    ∧ ¬(((2, 3): (Nat, Nat)) < (2, 3))
    ∧ ((2, 3): (Nat, Nat)) ≤ (2, 3)
    ∧ ¬(((3, 0): (Nat, Nat)) ≤ (2, 9))

--| [`Pair.leFst`] for the order `List.sortBy` uses: a pair sorted before
--| another has a first part at most the other's.
theorem Pair.isLessEqFst ∀ [auto ordA: Ord a] [auto ordB: Ord b] (x1 x2: a) (y1 y2: b)
    (le: Ordering.isLessEq (Ord.compare (x1, y1) (x2, y2)) = True):
    x1 ≤ x2 :=
  Pair.leFst x1 x2 y1 y2 (Ordering.notGreaterOfIsLessEq (Ord.compare (x1, y1) (x2, y2)) le)

--| [`Pair.lessFstOfSnd`] for the order `List.sortBy` uses: a pair sorted
--| before another whose second part is not above `y1` has a first part below
--| the other's.
theorem Pair.isLessEqLessFst ∀ [auto ordA: Ord a] [auto ordB: Ord b] (x1 x2: a) (y1 y2: b)
    (le: Ordering.isLessEq (Ord.compare (x1, y1) (x2, y2)) = True)
    (above: ¬(y1 ≤ y2)):
    x1 < x2 :=
  Pair.lessFstOfSnd x1 x2 y1 y2 (Ordering.notGreaterOfIsLessEq (Ord.compare (x1, y1) (x2, y2)) le) above
