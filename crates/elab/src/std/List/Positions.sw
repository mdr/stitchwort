--| Lemmas about positions in lists, and ranges of numbers, that need
--| `arithmetic` or `DecEq`: where `List.indexOf` finds an element (and
--| `List.contains` by it), folds of `Nat.max` and `Nat.min`, counting a
--| number in a range, running sums by position, sorted lists of numbers by
--| position, and `List.all` over a range that includes its end.
-- Kept out of Index.sw and Sort.sw, which small programs load, so that those
-- don't load Omega.

--| The element at `x`'s position is `x`.
theorem List.getOrIndexOf ∀ [auto eq: DecEq a] (xs: List a) (d x: a)
    (m: x ∈ xs):
    List.getOr xs (List.indexOf xs x) d = x :=
  match xs with
    | [y, ..ys] =>
      match DecEq.split y x with
        | Inl same => rewrite DecEq.ifEq same _ _ then same
        | Inr apart =>
          match m with
            | Inl q => (apart q).impossible
            | Inr rest => rewrite DecEq.ifNe apart _ _ then List.getOrIndexOf ys d x rest

--| An element's position is inside the list.
theorem List.indexOfLt ∀ [auto eq: DecEq a] (xs: List a) (x: a) (m: x ∈ xs): List.indexOf xs x < List.length xs :=
  match xs with
    | [y, ..ys] =>
      match DecEq.split y x with
        | Inl same => rewrite DecEq.ifEq same _ _
        | Inr apart =>
          match m with
            | Inl q => (apart q).impossible
            | Inr rest => rewrite DecEq.ifNe apart _ _ then List.indexOfLt ys x rest

--| `x` is in `xs` exactly when its first place is inside it.
theorem List.containsIndexOf ∀ [auto eq: DecEq a] (x: a) (xs: List a):
    List.contains xs x = (List.indexOf xs x < List.length xs) :=
  match xs with
    | [] => byComputing
    | [y, ..rest] =>
      match DecEq.decide y x with
        | { holds = True, sound = _, complete = _ } => byComputing
        | { holds = False, sound = _, complete = _ } => List.containsIndexOf x rest

--| `x` is in `xs` exactly when its first place in `xs` followed by more is inside `xs`.
theorem List.containsIndexOfAppend ∀ [auto eq: DecEq a] (x: a) (more xs: List a):
    List.contains xs x = (List.indexOf (List.append xs more) x < List.length xs) :=
  match xs with
    | [] => byComputing
    | [y, ..rest] =>
      match DecEq.decide y x with
        | { holds = True, sound = _, complete = _ } => byComputing
        | { holds = False, sound = _, complete = _ } => List.containsIndexOfAppend x more rest

--| A fold of `Nat.max` is below `k` exactly when its start and every `f x` are.
theorem List.foldMaxLt ∀ (f: a → Nat) (k: Nat) (xs: List a) (start: Nat):
    ((List.foldLeft xs start (m x => Nat.max m (f x)) < k): Bool) = (start < k ∧ List.all xs (x => f x < k)) :=
  match xs with
    | [] => cases
    | [x, ..rest] => rewrite List.foldMaxLt f k rest (Nat.max start (f x)) then cases

--| A fold of `Nat.min` is below `k` exactly when its start or some `f x` is.
theorem List.foldMinLt ∀ (f: a → Nat) (k: Nat) (xs: List a) (start: Nat):
    ((List.foldLeft xs start (m x => Nat.min m (f x)) < k): Bool) = (start < k ∨ List.any xs (x => f x < k)) :=
  match xs with
    | [] => cases
    | [x, ..rest] => rewrite List.foldMinLt f k rest (Nat.min start (f x)) then cases

--| A run of numbers has `k` once if `k` is in it, and not at all otherwise.
theorem List.countRangeFromEq ∀ (k c s: Nat): List.count (List.rangeFrom c s) (== k) = Bool.toNat (s ≤ k < s + c) :=
  match c with
    | Zero => cases
    | Succ c =>
      rewrite List.countCons (List.rangeFrom c (Succ s)) s (== k), List.countRangeFromEq k c (Succ s) then cases

--| `List.range 0 n` has `k` once if `k < n`, and not at all otherwise.
theorem List.countRangeEq ∀ (n k: Nat): List.count (List.range 0 n) (== k) = Bool.toNat (k < n) :=
  rewrite List.countRangeFromEq k n 0 then cases

--| The range `a ..< b` has `x` once if `a ≤ x < b`, and not at all otherwise.
theorem List.countRangeBetweenEq ∀ (a b x: Nat): (a ..< b).count (== x) = Bool.toNat (a ≤ x && x < b) :=
  rewrite List.countRangeFromEq x (b - a) a then cases

--| In a sorted list of numbers, an element is at most every later one.
theorem List.sortedGetOrLe: ∀ (xs: List Nat) (d: Nat) => List.Sorted Nat.leq xs
      → ∀ (i j: Nat) => i ≤ j → j < List.length xs → List.getOr xs i d ≤ List.getOr xs j d
  | [], d, s, i, j, h, lt => cases
  | [x, ..rest], d, s, Zero, Zero, h, lt => Nat.leRefl x
  | [x], d, s, Zero, Succ j, h, lt => cases
  | [x, y, ..ys], d, Both first s, Zero, Succ j, h, lt =>
    Nat.leTrans x y (List.getOr [y, ..ys] j d) first (List.sortedGetOrLe [y, ..ys] d s 0 j byComputing lt)
  | [x, ..rest], d, s, Succ i, Zero, h, lt => cases
  | [x, ..rest], d, Both first s, Succ i, Succ j, h, lt => List.sortedGetOrLe rest d s i j h lt

--| In a sorted list of numbers, the smaller of two elements comes no later
--| (each at its first position). With [`List.getOrIndexOf`] this places the
--| smaller and larger of two elements at the smaller and larger of their
--| positions.
--|
--| Proof idea: were `u` later than `v`, [`List.sortedGetOrLe`] between the
--| two positions would give `v ≤ u`, so `u = v`, and they'd be at one
--| position.
theorem List.indexOfMonoSorted ∀ (xs: List Nat)
    (sorted: List.Sorted Nat.leq xs) (u v: Nat)
    (uIn: u ∈ xs)
    (vIn: v ∈ xs)
    (le: u ≤ v):
    xs.indexOf u ≤ xs.indexOf v :=
  let atU: xs.getOr (xs.indexOf u) 0 = u := List.getOrIndexOf xs 0 u uIn
  let atV: xs.getOr (xs.indexOf v) 0 = v := List.getOrIndexOf xs 0 v vIn
  match later: xs.indexOf u ≤ xs.indexOf v with
    | True => later
    | False =>
      let back := List.sortedGetOrLe xs 0 sorted (xs.indexOf v) (xs.indexOf u) arithmetic (List.indexOfLt xs u uIn)
      let same: u = v := arithmetic
      rewrite same at later then arithmetic

--| A value of a sorted list between the elements at positions i and j is one
--| of the elements from i to j. So anything true of those elements is true
--| of it.
theorem List.sortedBetween ∀ (d: Nat) (p: Nat → Prop) (xs: List Nat)
    (s: List.Sorted Nat.leq xs) (i j: Nat)
    (ij: i ≤ j)
    (jIn: j < List.length xs)
    (each: ∀ (k: Nat) => i ≤ k → k ≤ j → p (List.getOr xs k d)) (v: Nat)
    (m: v ∈ xs)
    (above: List.getOr xs i d ≤ v)
    (below: v ≤ List.getOr xs j d):
    p v :=
  let k := List.indexOf xs v
  let at: List.getOr xs k d = v := List.getOrIndexOf xs d v m
  let kIn: k < List.length xs := List.indexOfLt xs v m
  match ki: Nat.leq i k with
    | True =>
      match kj: Nat.leq k j with
        | True => rewrite <- at then each k ki kj
        -- Past j: the element at j is at most v and at least it, so v is it.
        | False =>
          let up := List.sortedGetOrLe xs d s j k (arithmetic) kIn
          rewrite (arithmetic: v = List.getOr xs j d) then each j ij (Nat.leRefl j)
    -- Before i: the same, at i.
    | False =>
      let down := List.sortedGetOrLe xs d s k i (arithmetic) (arithmetic)
      rewrite (arithmetic: v = List.getOr xs i d) then each i (Nat.leRefl i) ij

theorem List.allBetweenElim ∀ [q: Nat → Bool] [lo hi: Nat]
    (h: List.all (List.range lo (hi + 1)) q = True) [k: Nat]
    (lk: lo ≤ k)
    (kh: k ≤ hi):
    q k = True :=
  List.allRangeElim q (hi + 1 - lo) lo h k lk (arithmetic)

theorem List.allBetweenIntro ∀ [q: Nat → Bool] [lo hi: Nat]
    (h: ∀ (k: Nat) => lo ≤ k → k ≤ hi → q k = True):
    List.all (List.range lo (hi + 1)) q = True :=
  List.allRangeIntro q (hi + 1 - lo) lo (k lk kh => h k lk (arithmetic))
