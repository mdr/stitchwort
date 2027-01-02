--| Lemmas about filtering and searching: counts of distinct values,
--| `findMap`, `span`, `takeWhile`/`dropWhile`, maps of folds, and folds of
--| `Nat.max`, with the examples and tests that use them.

--| In a list without repeats, a value matches at most one element, and exactly
--| one when it is a member: `xs.count (== v)` is 1 if `xs.contains v` and 0 if
--| not. With [`List.lengthFilter`] this turns "the filter keeps exactly one"
--| into `xs.contains v`, e.g. for a fixed list of allowed names. The `Distinct`
--| argument for a literal list is `byDecision` (`import Std (byDecision)`);
--| it is not filled in by `auto`.
--| Example: `List.countEqDistinct "b" ["a", "b", "c"] byDecision` says
--| `["a", "b", "c"].count (== "b") = Bool.toNat (["a", "b", "c"].contains "b")`.
theorem List.countEqDistinct ∀ [auto eq: DecEq a] (v: a) (xs: List a)
    (h: List.Distinct xs):
    List.count xs (== v) = Bool.toNat (List.contains xs v) :=
  match xs, h with
    | [], d => byComputing
    | [y, ..ys], Both notMem d =>
      let finish: Bool.toNat (y == v) + Bool.toNat (v ∈ ys) = Bool.toNat (v ∈ [y, ..ys]) := match same: y == v with
        | True =>
          match later: List.contains ys v with
            | True => Void.impossible (notMem (rewrite same.read then later.read))
            | False => byComputing
        | False => byComputing
      calc List.count [y, ..ys] (== v)
        _ = Bool.toNat (y == v) + List.count ys (== v) := List.countCons ys y (== v)
        _ = Bool.toNat (y == v) + Bool.toNat (v ∈ ys) :=
          Eq.cong (n => Bool.toNat (y == v) + n) (List.countEqDistinct v ys d)
        _ = Bool.toNat (v ∈ [y, ..ys]) := finish

--| What `(.find p)` finds passes any other test some element passes.
theorem List.findAny ∀ (xs: List a) (p q: a → Bool) (y: a)
    (qy: q y = True)
    (h: List.find xs p = Some y):
    List.any xs q = True :=
  match List.findSome xs p y h with | Both py m => Witness y (Both m qy)

--| With distinct keys, finding by an element's key finds that element (and
--| [`List.findKey`], std/List/Keys.sw, says what is found has the key).
theorem List.findKeyDistinct ∀ [auto eq: DecEq k] (key: a → k):
    ∀ (xs: List a) => List.Distinct (List.map xs key) → ∀ (x ∈ xs) => List.find xs (y => key y == key x) = Some x
  | [], d, x, m => m.impossible
  | [z, ..zs], Both notMem d, x, Inl e => rewrite e, DecEq.refl (key x)
  | [z, ..zs], Both notMem d, x, Inr m =>
    match c: key z == key x with
      | True => Void.impossible (notMem (rewrite c.read then List.memMapIntro zs x m key))
      | False => List.findKeyDistinct key zs d x m

theorem List.findKeyDistinctExample: List.find [(1, "a"), (2, "b")] (y => y.fst == 2) = Some (2, "b") :=
  List.findKeyDistinct Pair.fst
    [(1, "a"), (2, "b")]
    (Both
      (match
        | Inl p => Nat.succNotZero 0 (Nat.succInjective p)
        | Inr v => v)
      (Both (m => m) Trivial))
    (2, "b")
    (Inr (Inl byComputing))

--| A key of part of the list is a key of the list.
theorem List.memMapOfSub ∀ (key: a → k) (s xs: List a)
    (sub: s ⊆ xs) (z: k)
    (m: z ∈ List.map s key):
    z ∈ List.map xs key :=
  List.anyElim (y => key y = z) (z ∈ List.map xs key) s (List.memMapAny s key z m) (y inS e =>
    rewrite <- e then List.memMapIntro xs y (sub y inS) key)

--| Keeping some elements keeps their keys distinct.
theorem List.distinctMapFilter ∀ (xs: List a) (key: a → k) (p: a → Bool)
    (h: List.Distinct (List.map xs key)):
    List.Distinct (List.map (List.filter xs p) key) :=
  match xs, h with
    | [], d => Trivial
    | [x, ..xs], Both notMem d =>
      match e: p x with
        | True =>
          Both
            (m =>
              notMem
                (List.memMapOfSub key
                  (List.filter xs p)
                  xs
                  (y inFiltered => match List.memFilterElim xs p inFiltered with | Both inXs py => inXs)
                  (key x)
                  m))
            (List.distinctMapFilter xs key p d)
        | False => List.distinctMapFilter xs key p d

--| The elements `List.maxAllBy` keeps have distinct keys, if the list's
--| elements do: it is a filter of the list.
theorem List.maxAllByDistinctMap ∀ [auto ord: Ord b] (xs: List a) (f: a → b) (key: a → k)
    (distinct: List.Distinct (xs.map key)):
    List.Distinct ((xs.maxAllBy f).map key) :=
  match found: List.maxBy xs f with
    | None => Trivial
    | Some best => List.distinctMapFilter xs key (z => List.maxAllByKeep f best z) distinct

--| The elements `List.minAllBy` keeps have distinct keys, if the list's
--| elements do: it is a filter of the list.
theorem List.minAllByDistinctMap ∀ [auto ord: Ord b] (xs: List a) (f: a → b) (key: a → k)
    (distinct: List.Distinct (xs.map key)):
    List.Distinct ((xs.minAllBy f).map key) :=
  match found: List.minBy xs f with
    | None => Trivial
    | Some best => List.distinctMapFilter xs key (z => List.minAllByKeep f best z) distinct

--| `List.maxAllBy` of a list without repeats has no repeats.
theorem List.maxAllByDistinct ∀ [auto ord: Ord b] (xs: List a) (f: a → b)
    (distinct: List.Distinct xs):
    List.Distinct (List.maxAllBy xs f) :=
  match found: List.maxBy xs f with
    | None => Trivial
    | Some best => List.distinctFilter xs (z => List.maxAllByKeep f best z) distinct

--| `List.maxAllBy` keeps every copy of an element it keeps: `x` appears as
--| often in `xs.maxAllBy f` as in `xs`.
theorem List.maxAllByCount ∀ [auto ord: Ord b] [auto eq: DecEq a] (xs: List a) (f: a → b) (x: a)
    (kept: x ∈ List.maxAllBy xs f):
    List.count (List.maxAllBy xs f) (== x) = List.count xs (== x) :=
  match found: List.maxBy xs f with
    | Some best =>
      let (_, keepX) := List.memFilterElim xs (z => List.maxAllByKeep f best z) kept
      List.countFilter xs (== x) (z => List.maxAllByKeep f best z) (z same => rewrite DecEq.sound same then keepX)

--| `List.maxAllBy` is empty exactly when the list is.
theorem List.maxAllByNil ∀ [auto ord: Ord b] (xs: List a) (f: a → b): (List.maxAllBy xs f = []) ↔ (xs = []) := {
  forward = none =>
    match xs with
      | [] => byComputing
      | [x, ..rest] =>
        let wins: ∃ (winner: a) => winner ∈ List.maxAllBy [x, ..rest] f := match found: List.maxBy [x, ..rest] f with
          | Some best =>
            let (Both bestIn bestMax) := List.maxBySome [x, ..rest] f best found
            (best, (List.memMaxAllBy [x, ..rest] f best).backward (Both bestIn bestMax))
        match wins with
          | Witness winner member => (rewrite none at member then member).impossible,
  backward = empty => rewrite empty
}

--| A lone winner of `List.maxAllBy` has a strictly larger key than every
--| other member of the list. A member with a key at least as large would be
--| a winner too.
theorem List.maxAllByLone ∀ [auto ord: Ord b] (xs: List a) (f: a → b) (winner other: a)
    (lone: List.maxAllBy xs f = [winner])
    (member: other ∈ xs)
    (differs: other ≠ winner):
    f other < f winner :=
  let (Both _ most) := (List.memMaxAllBy xs f winner).forward (rewrite lone then Inl byComputing)
  match Ord.lessOrLe (f other) (f winner) with
    | Inl beaten => beaten
    | Inr atLeast =>
      let alsoWins: other ∈ List.maxAllBy xs f :=
        (List.memMaxAllBy xs f other).backward (Both member (y inXs => Ord.leTrans _ _ _ (most y inXs) atLeast))
      rewrite lone at alsoWins then
        match alsoWins with
          | Inl same => (differs same.flipped).impossible
          | Inr never => never.impossible

--| In a list without repeats, a member whose key is strictly larger than
--| every other member's is the lone winner of `List.maxAllBy`: it is a
--| winner, and any other winner would have a key both smaller and at least
--| as large. The elements need a decidable equality, to tell `best` from another.
theorem List.maxAllByOfBeater ∀ [auto eq: DecEq a] [auto ord: Ord b] (xs: List a) (f: a → b) (best: a)
    (distinct: List.Distinct xs)
    (member: best ∈ xs)
    (beats: ∀ (other ∈ xs) => other ≠ best → f other < f best):
    List.maxAllBy xs f = [best] :=
  let bestWins: best ∈ List.maxAllBy xs f :=
    (List.memMaxAllBy xs f best).backward
      (Both member (other inXs =>
        match same: other == best with
          | True => rewrite same.read then Ord.leRefl (f best)
          | False => Ord.lessLe _ _ (beats other inXs same.read)))
  List.eqSingletonOfAll (List.maxAllBy xs f) best (List.maxAllByDistinct xs f distinct) bestWins (winner won =>
    let (Both inXs most) := (List.memMaxAllBy xs f winner).forward won
    match same: winner == best with
      | True => same.read
      | False =>
        let below := beats winner inXs same.read
        let above := most best member
        (Ord.lessIrrefl _ (Ord.lessLeTrans _ _ _ below above)).impossible)

--| With two or more winners tied in `List.maxAllBy` of a list without
--| repeats, no member has a strictly larger key than every other: it would
--| be the lone winner ([`List.maxAllByOfBeater`]), which needs the elements'
--| decidable equality.
theorem List.maxAllByTie ∀ [auto eq: DecEq a] [auto ord: Ord b] (xs: List a) (f: a → b) (first second: a) (rest: List a)
    (distinct: List.Distinct xs)
    (tied: List.maxAllBy xs f = [first, second, ..rest]):
    ¬∃ (best ∈ xs) => ∀ (other ∈ xs) => other ≠ best → f other < f best :=
  match
    | Witness best (Both member beats) =>
      let lone := List.maxAllByOfBeater xs f best distinct member beats
      let sizes := Eq.cong List.length (Eq.trans tied.flipped lone)
      Nat.succNotZero (List.length rest) (Nat.succInjective sizes)

--| `List.minAllBy` of a list without repeats has no repeats.
theorem List.minAllByDistinct ∀ [auto ord: Ord b] (xs: List a) (f: a → b)
    (distinct: List.Distinct xs):
    List.Distinct (List.minAllBy xs f) :=
  match found: List.minBy xs f with
    | None => Trivial
    | Some best => List.distinctFilter xs (z => List.minAllByKeep f best z) distinct

--| `List.minAllBy` keeps every copy of an element it keeps: `x` appears as
--| often in `xs.minAllBy f` as in `xs`.
theorem List.minAllByCount ∀ [auto ord: Ord b] [auto eq: DecEq a] (xs: List a) (f: a → b) (x: a)
    (kept: x ∈ List.minAllBy xs f):
    List.count (List.minAllBy xs f) (== x) = List.count xs (== x) :=
  match found: List.minBy xs f with
    | Some best =>
      let (_, keepX) := List.memFilterElim xs (z => List.minAllByKeep f best z) kept
      List.countFilter xs (== x) (z => List.minAllByKeep f best z) (z same => rewrite DecEq.sound same then keepX)

--| `List.minAllBy` is empty exactly when the list is.
theorem List.minAllByNil ∀ [auto ord: Ord b] (xs: List a) (f: a → b): (List.minAllBy xs f = []) ↔ (xs = []) := {
  forward = none =>
    match xs with
      | [] => byComputing
      | [x, ..rest] =>
        let wins: ∃ (winner: a) => winner ∈ List.minAllBy [x, ..rest] f := match found: List.minBy [x, ..rest] f with
          | Some best =>
            let (Both bestIn bestMax) := List.minBySome [x, ..rest] f best found
            (best, (List.memMinAllBy [x, ..rest] f best).backward (Both bestIn bestMax))
        match wins with
          | Witness winner member => (rewrite none at member then member).impossible,
  backward = empty => rewrite empty
}

--| A lone winner of `List.minAllBy` has a strictly smaller key than every
--| other member of the list. A member with a key at most as large would be
--| a winner too.
theorem List.minAllByLone ∀ [auto ord: Ord b] (xs: List a) (f: a → b) (winner other: a)
    (lone: List.minAllBy xs f = [winner])
    (member: other ∈ xs)
    (differs: other ≠ winner):
    f winner < f other :=
  let (Both _ most) := (List.memMinAllBy xs f winner).forward (rewrite lone then Inl byComputing)
  match Ord.lessOrLe (f winner) (f other) with
    | Inl beaten => beaten
    | Inr atLeast =>
      let alsoWins: other ∈ List.minAllBy xs f :=
        (List.memMinAllBy xs f other).backward (Both member (y inXs => Ord.leTrans _ _ _ atLeast (most y inXs)))
      rewrite lone at alsoWins then
        match alsoWins with
          | Inl same => (differs same.flipped).impossible
          | Inr never => never.impossible

--| In a list without repeats, a member whose key is strictly smaller than
--| every other member's is the lone winner of `List.minAllBy`: it is a
--| winner, and any other winner would have a key both larger and at most
--| as large. The elements need a decidable equality, to tell `best` from another.
theorem List.minAllByOfBeater ∀ [auto eq: DecEq a] [auto ord: Ord b] (xs: List a) (f: a → b) (best: a)
    (distinct: List.Distinct xs)
    (member: best ∈ xs)
    (beats: ∀ (other ∈ xs) => other ≠ best → f best < f other):
    List.minAllBy xs f = [best] :=
  let bestWins: best ∈ List.minAllBy xs f :=
    (List.memMinAllBy xs f best).backward
      (Both member (other inXs =>
        match same: other == best with
          | True => rewrite same.read then Ord.leRefl (f best)
          | False => Ord.lessLe _ _ (beats other inXs same.read)))
  List.eqSingletonOfAll (List.minAllBy xs f) best (List.minAllByDistinct xs f distinct) bestWins (winner won =>
    let (Both inXs most) := (List.memMinAllBy xs f winner).forward won
    match same: winner == best with
      | True => same.read
      | False =>
        let below := beats winner inXs same.read
        let above := most best member
        (Ord.lessIrrefl _ (Ord.lessLeTrans _ _ _ below above)).impossible)

--| With two or more winners tied in `List.minAllBy` of a list without
--| repeats, no member has a strictly smaller key than every other: it would
--| be the lone winner ([`List.minAllByOfBeater`]), which needs the elements'
--| decidable equality.
theorem List.minAllByTie ∀ [auto eq: DecEq a] [auto ord: Ord b] (xs: List a) (f: a → b) (first second: a) (rest: List a)
    (distinct: List.Distinct xs)
    (tied: List.minAllBy xs f = [first, second, ..rest]):
    ¬∃ (best ∈ xs) => ∀ (other ∈ xs) => other ≠ best → f best < f other :=
  match
    | Witness best (Both member beats) =>
      let lone := List.minAllByOfBeater xs f best distinct member beats
      let sizes := Eq.cong List.length (Eq.trans tied.flipped lone)
      Nat.succNotZero (List.length rest) (Nat.succInjective sizes)

--| Keeping some elements keeps them distinct.
theorem List.distinctFilter ∀ (xs: List a) (p: a → Bool) (h: List.Distinct xs): List.Distinct (List.filter xs p) :=
  match xs, h with
    | [], d => Trivial
    | [x, ..xs], Both notMem d =>
      match e: p x with
        | True => Both (m => notMem (List.memFilterElim xs p m).left) (List.distinctFilter xs p d)
        | False => List.distinctFilter xs p d

--| A key of a `filterMap`'s result is the key of an element it came from,
--| when each result has the key of its element.
theorem List.memMapFilterMap ∀ (f: a → Option b) (ka: a → k) (kb: b → k)
    (hk: ∀ (x: a) (y: b) => f x = Some y → kb y = ka x)
    (z: k) (xs: List a)
    (m: z ∈ List.map (List.filterMap xs f) kb):
    z ∈ List.map xs ka :=
  match xs with
    | [x, ..xs] =>
      match e: f x with
        | None => Inr (List.memMapFilterMap f ka kb hk z xs m)
        | Some y =>
          match m with
            | Inl q => Inl (Eq.trans (hk x y e).flipped q)
            | Inr r => Inr (List.memMapFilterMap f ka kb hk z xs r)

--| `filterMap` keeps keys distinct, when `f` keeps each element's key.
theorem List.distinctMapFilterMap ∀ (f: a → Option b) (ka: a → k) (kb: b → k)
    (hk: ∀ (x: a) (y: b) => f x = Some y → kb y = ka x) (xs: List a)
    (h: List.Distinct (List.map xs ka)):
    List.Distinct (List.map (List.filterMap xs f) kb) :=
  match xs, h with
    | [], d => Trivial
    | [x, ..xs], Both notMem d =>
      match e: f x with
        | None => List.distinctMapFilterMap f ka kb hk xs d
        | Some y =>
          Both
            (m => notMem (rewrite <- hk x y e then List.memMapFilterMap f ka kb hk (kb y) xs m))
            (List.distinctMapFilterMap f ka kb hk xs d)

--| Two lists with distinct keys and no key in common, joined, have distinct keys.
theorem List.distinctMapAppend ∀ (key: a → k) (xs ys: List a)
    (dx: List.Distinct (List.map xs key))
    (dy: List.Distinct (List.map ys key))
    (dj: List.Disjoint (List.map xs key) (List.map ys key)):
    List.Distinct (List.map (List.append xs ys) key) :=
  rewrite List.mapAppend xs ys key then List.distinctAppend (List.map xs key) (List.map ys key) dx dy dj

theorem List.distinctMapFilterExample: List.Distinct (List.map (List.filter [1, 2] (x => Nat.leq 2 x)) Succ) :=
  List.distinctMapFilter [1, 2] Succ (x => Nat.leq 2 x) List.distinctMapExample

--| `findMap` is the first of the `filterMap` results, found without building
--| the rest.
theorem List.findMapIsHeadFilterMap ∀ (xs: List a) (f: a → Option b):
    List.findMap xs f = List.head (List.filterMap xs f) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match f x with
        | None => List.findMapIsHeadFilterMap xs f
        | Some y => byComputing

--| What `List.findMap` finds, `f` gives for some element of the list; the
--| element that gave it is in the list ([`List.findMapIsHeadFilterMap`] says
--| which one, by way of `filterMap`).
theorem List.memOfFindMap ∀ (f: a → Option b) (xs: List a) (y: b)
    (found: List.findMap xs f = Some y):
    ∃ (x ∈ xs) => f x = Some y :=
  match xs with
    | [x, ..xs] =>
      match c: f x with
        | Some z => Witness x (Both (Inl byComputing) (rewrite c then found))
        | None =>
          match List.memOfFindMap f xs y found with
            | Witness later (Both member made) => Witness later (Both (Inr member) made)

theorem List.lengthTails ∀ (xs: List a): List.length (List.tails xs) = Succ (List.length xs) := match xs with
  | [] => byComputing
  | [x, ..xs] => Eq.cong Succ (List.lengthTails xs)

theorem List.splitAtFst ∀ (xs: List a) (n: Nat): Pair.fst (List.splitAt xs n) = List.take xs n := byComputing

--| The loop's prefix is `takeWhile`'s, after what it had taken.
theorem List.spanOntoTakeDrop ∀ (p: a → Bool) (taken xs: List a):
    List.spanOnto taken p xs = MkPair (List.reverseOnto taken (List.takeWhile xs p)) (List.dropWhile xs p) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match p x with
        | True => List.spanOntoTakeDrop p [x, ..taken] xs
        | False => byComputing

--| `span` is `takeWhile` and `dropWhile`.
-- (its definition before it became one pass)
theorem List.spanTakeDrop ∀ (xs: List a) (p: a → Bool):
    List.span xs p = MkPair (List.takeWhile xs p) (List.dropWhile xs p) :=
  List.spanOntoTakeDrop p [] xs

theorem List.spanExample: List.span [1, 2, 3, 1] (x => Nat.leq x 2) = MkPair [1, 2] [3, 1] := byComputing

--| `takeWhile` over a prefix that passes: the prefix, then what passes after.
theorem List.takeWhileAppend ∀ (p: a → Bool) (rest prefix: List a)
    (all: List.all prefix p = True):
    List.takeWhile (List.append prefix rest) p = List.append prefix (List.takeWhile rest p) :=
  match prefix with
    | [] => byComputing
    | [x, ..xs] =>
      match p x with
        | True => Eq.cong (Cons x) (List.takeWhileAppend p rest xs all)

--| `dropWhile` over a prefix that passes drops it.
theorem List.dropWhileAppend ∀ (p: a → Bool) (rest prefix: List a)
    (all: List.all prefix p = True):
    List.dropWhile (List.append prefix rest) p = List.dropWhile rest p :=
  match prefix with
    | [] => byComputing
    | [x, ..xs] =>
      match p x with
        | True => List.dropWhileAppend p rest xs all

--| Where `takeWhile` takes nothing, `dropWhile` drops nothing.
theorem List.dropWhileStops ∀ (p: a → Bool) (xs: List a) (stops: List.takeWhile xs p = []): List.dropWhile xs p = xs :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match p x with
        | False => byComputing

--| Where `takeWhile` took all of `read` from `read` followed by `rest`, it
--| takes nothing from `rest`: it stopped at `rest`'s start.
theorem List.takeWhileAppendStops ∀ (p: a → Bool) (read rest: List a)
    (taken: read = List.takeWhile (List.append read rest) p):
    List.takeWhile rest p = [] :=
  match read, taken with
    | [], taken => taken.flipped
    | [x, ..more], taken =>
      let unfolded: [x, ..more] = (if p x then [x, ..List.takeWhile (List.append more rest) p] else []) := taken
      match passed: p x with
        | True =>
          List.takeWhileAppendStops p more rest
            (List.consInjective x more (List.takeWhile (List.append more rest) p) unfolded)

--| What `takeWhile` takes and `dropWhile` leaves make up the list.
theorem List.takeWhileDropWhile ∀ (p: a → Bool) (xs: List a):
    List.append (List.takeWhile xs p) (List.dropWhile xs p) = xs :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match p x with
        | True => Eq.cong (Cons x) (List.takeWhileDropWhile p xs)
        | False => byComputing

--| Taking from a mapped list while `p` holds is mapping what is taken from the
--| list while `p` of the mapped element holds.
theorem List.takeWhileMap ∀ (f: a → b) (p: b → Bool) (xs: List a):
    List.takeWhile (List.map xs f) p = List.map (List.takeWhile xs (x => p (f x))) f :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => rewrite List.takeWhileMap f p rest then cases

--| Counting up from `start`, `takeWhile` stops by `cutoff` when nothing from
--| `cutoff` on passes, so any count reaching it gives the same.
theorem List.takeWhileRangeCutoff ∀ (p: Nat → Bool) (cutoff: Nat)
    (fails: ∀ (k: Nat) => cutoff ≤ k → p k = False) (n m start: Nat)
    (reachesN: cutoff ≤ start + n)
    (reachesM: cutoff ≤ start + m):
    List.takeWhile (List.rangeFrom n start) p = List.takeWhile (List.rangeFrom m start) p :=
  match n, m with
    | Zero, Zero => byComputing
    | Zero, Succ m => rewrite fails start arithmetic
    | Succ n, Zero => rewrite fails start arithmetic
    | Succ n, Succ m =>
      match passes: p start with
        | True => rewrite List.takeWhileRangeCutoff p cutoff fails n m (Succ start) arithmetic arithmetic
        | False => byComputing

--| Everything `takeWhile` takes passes.
theorem List.allTakeWhile ∀ (p: a → Bool) (xs: List a): List.all (List.takeWhile xs p) p = True := match xs with
  | [] => byComputing
  | [x, ..xs] =>
    match e: p x with
      | True => rewrite e then List.allTakeWhile p xs
      | False => byComputing

--| `span` of a prefix that passes, then a rest that starts with an element
--| that doesn't (or is empty), splits between the two.
theorem List.spanAppend ∀ (p: a → Bool) (taken rest: List a)
    (all: List.all taken p = True)
    (stops: List.takeWhile rest p = []):
    List.span (List.append taken rest) p = MkPair taken rest :=
  rewrite List.spanTakeDrop (List.append taken rest) p,
      List.takeWhileAppend p rest taken all,
      stops,
      List.appendNil taken,
      List.dropWhileAppend p rest taken all,
      List.dropWhileStops p rest stops

-- `map` through the other list functions (SW-198, day 8).

theorem List.mapAppend ∀ (xs ys: List a) (f: a → b):
    List.map (List.append xs ys) f = List.append (List.map xs f) (List.map ys f) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite List.mapAppend xs ys f

--| The converse of [`List.mapAppend`]: where a mapped list is two lists
--| joined, the list itself splits at the same place into what gives each. For
--| a list of tokens with their places, say, known by its values alone.
theorem List.mapEqAppend ∀ (xs: List a) (f: a → b) (ys zs: List b)
    (same: xs.map f = ys ++ zs):
    ∃ (front back: List a) => xs = front ++ back ∧ front.map f = ys ∧ back.map f = zs :=
  match ys with
    | [] => ([], xs, byComputing, byComputing, same)
    | [y, ..more] =>
      match xs with
        | [x, ..rest] =>
          let first: f x = y := cases
          let others: rest.map f = more ++ zs := cases
          let (front, back, whole, frontIs, backIs) := List.mapEqAppend rest f more zs others
          ([x, ..front], back, (rewrite whole), (rewrite first, frontIs), backIs)

--| Where a mapped list is one element, so is the list itself: one that gives it.
theorem List.mapEqSingle ∀ (xs: List a) (f: a → b) (y: b) (same: xs.map f = [y]): ∃ (x: a) => xs = [x] ∧ f x = y :=
  match xs with | [x] => (x, byComputing, cases)

theorem List.takeMap ∀ (xs: List a) (k: Nat) (f: a → b): List.take (List.map xs f) k = List.map (List.take xs k) f :=
  match xs, k with
    | xs, Zero => byComputing
    | [], Succ k => byComputing
    | [x, ..xs], Succ k => rewrite List.takeMap xs k f

--| The first `k` of two lists combined are the first `k` of each combined.
theorem List.takeZipWith ∀ (f: a → b → c) (xs: List a) (ys: List b) (k: Nat):
    List.take (List.zipWith xs ys f) k = List.zipWith (List.take xs k) (List.take ys k) f :=
  match xs, ys, k with
    | xs, ys, Zero => byComputing
    | [], ys, Succ k => byComputing
    | [x, ..xs], [], Succ k => byComputing
    | [x, ..xs], [y, ..ys], Succ k => Eq.cong (Cons (f x y)) (List.takeZipWith f xs ys k)

theorem List.takeZipWithExample: List.take (List.zipWith [1, 2, 3] [10, 20, 30] Nat.add) 2
      = List.zipWith [1, 2] [10, 20] Nat.add :=
  List.takeZipWith Nat.add [1, 2, 3] [10, 20, 30] 2

theorem List.foldLeftMap ∀ (xs: List a) (z: c) (f: c → b → c) (g: a → b):
    List.foldLeft (List.map xs g) z f = List.foldLeft xs z (acc x => f acc (g x)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => List.foldLeftMap xs (f z (g x)) f g

--| A fold over `zipWith` folds over the pairs, combining each as it goes.
theorem List.foldLeftZipWith ∀ (g: a → b → c) (f: d → c → d) (xs: List a) (ys: List b) (z: d):
    List.foldLeft (List.zipWith xs ys g) z f = List.foldLeft (List.zip xs ys) z (acc p => f acc (g p.fst p.snd)) :=
  match xs, ys with
    | [], ys => byComputing
    | [x, ..xs], [] => byComputing
    | [x, ..xs], [y, ..ys] => List.foldLeftZipWith g f xs ys (f z (g x y))

--| A fold over `zip xs ys` whose step uses only each pair's first element is
--| the fold over `xs`, when `ys` is at least as long.
theorem List.foldLeftZipLeft ∀ (step: c → Pair a b → c) (f: c → a → c)
    (same: ∀ (acc: c) (x: a) (y: b) => step acc (MkPair x y) = f acc x)
    (xs: List a) (ys: List b) (z: c)
    (le: List.length xs ≤ List.length ys):
    List.foldLeft (List.zip xs ys) z step = List.foldLeft xs z f :=
  match xs, ys with
    | [], ys => byComputing
    | [x, ..xs], [y, ..ys] => rewrite same z x y then List.foldLeftZipLeft step f same xs ys (f z x) le

theorem List.foldRightZipLeft ∀ (step: Pair a b → c → c) (f: a → c → c)
    (same: ∀ (x: a) (y: b) (acc: c) => step (MkPair x y) acc = f x acc)
    (xs: List a) (ys: List b) (z: c)
    (le: List.length xs ≤ List.length ys):
    List.foldRight (List.zip xs ys) z step = List.foldRight xs z f :=
  match xs, ys with
    | [], ys => byComputing
    | [x, ..xs], [y, ..ys] =>
      calc List.foldRight [MkPair x y, ..List.zip xs ys] z step
        _ = step (MkPair x y) (List.foldRight (List.zip xs ys) z step) :=
          List.foldRightCons (List.zip xs ys) (MkPair x y) z step
        _ = f x (List.foldRight (List.zip xs ys) z step) := same x y (List.foldRight (List.zip xs ys) z step)
        _ = f x (List.foldRight xs z f) := rewrite List.foldRightZipLeft step f same xs ys z le
        _ = List.foldRight [x, ..xs] z f := (List.foldRightCons xs x z f).flipped

test "List.foldLeftZipLeft" :=
  List.foldLeft (List.zip [1, 2, 3] ["a", "b", "c", "d"]) 0 (acc pair => acc + pair.fst) == 6

theorem List.anyMap ∀ (xs: List a) (p: b → Bool) (f: a → b): List.any (List.map xs f) p = List.any xs (x => p (f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite List.anyMap xs p f

--| `List.all` of a `map` is `List.all` of the composed test. ([`List.allMap`] is about the proposition `List.All`.)
theorem List.allMapBool ∀ (xs: List a) (p: b → Bool) (f: a → b):
    List.all (List.map xs f) p = List.all xs (x => p (f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite List.allMapBool xs p f

--| Some element of a `flatMap` passes exactly when some list it is made of
--| has one.
theorem List.anyFlatMap ∀ (f: a → List b) (p: b → Bool) (xs: List a):
    List.any (List.flatMap xs f) p = List.any xs (x => List.any (f x) p) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Eq.trans
        (List.anyAppend (f x) (List.flatMap xs f) p)
        (Eq.cong (later => List.any (f x) p ∨ later) (List.anyFlatMap f p xs))

--| `List.any` of an `∨` is the `∨` of the `List.any`s.
theorem List.anyOr ∀ (p q: a → Bool) (xs: List a): List.any xs (x => p x ∨ q x) = (List.any xs p ∨ List.any xs q) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite List.anyOr p q xs then cases

--| Two `List.any`s, in either order.
theorem List.anyComm ∀ (related: a → b → Bool) (ys: List b) (xs: List a):
    List.any xs (x => List.any ys (y => related x y)) = List.any ys (y => List.any xs (x => related x y)) :=
  match xs with
    | [] => Eq.flipped (List.anyFalse ys (y => False) (y => byComputing))
    | [x, ..xs] =>
      rewrite List.anyComm related ys xs then
        Eq.flipped (List.anyOr (y => related x y) (y => List.any xs (other => related other y)) ys)

theorem List.anyFlatMapExample: List.any (List.flatMap [1, 2] (x => [x, x * 10])) (== 20)
      = List.any [1, 2] (x => List.any [x, x * 10] (== 20)) :=
  List.anyFlatMap (x => [x, x * 10]) (== 20) [1, 2]

theorem List.countMap ∀ (xs: List a) (p: b → Bool) (f: a → b):
    List.count (List.map xs f) p = List.count xs (x => p (f x)) :=
  List.foldLeftMap xs 0 (n x => Nat.succIf n (p x)) f

theorem List.occurrencesMap ∀ (xs: List a) (f: a → b) (p: b → Bool):
    List.occurrences (List.map xs f) p = List.occurrences xs (x => p (f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      rewrite List.occurrencesCons (List.map xs f) (f x) p,
          List.occurrencesCons xs x (p ∘ f),
          List.occurrencesMap xs f p

--| Mapping both lists of a permutation keeps it one.
theorem List.permMap ∀ (xs ys: List a) (h: List.Perm xs ys) (f: a → b): List.Perm (List.map xs f) (List.map ys f) :=
  p => rewrite List.occurrencesMap xs f p, List.occurrencesMap ys f p then h (p ∘ f)

--| Counting what `(.filter keep)` kept is counting what passes both tests.
theorem List.occurrencesFilter ∀ (xs: List a) (keep p: a → Bool):
    List.occurrences (List.filter xs keep) p = List.occurrences xs (x => p x ∧ keep x) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      rewrite List.occurrencesCons xs x (x => p x ∧ keep x) then
        match e: keep x with
          | True =>
            rewrite List.occurrencesCons (List.filter xs keep) x p, List.occurrencesFilter xs keep p then
              match p x with
                | True | False => byComputing
          | False =>
            rewrite List.occurrencesFilter xs keep p then
              match p x with
                | True | False => byComputing

--| The first k numbers of a longer run.
theorem List.takeRangeFrom ∀ (k n s: Nat) (h: k ≤ n): List.take (List.rangeFrom n s) k = List.rangeFrom k s :=
  match k, n with
    | Zero, n => byComputing
    | Succ k, Succ n => rewrite List.takeRangeFrom k n (Succ s) h

--| The pairs of a mapped list are the list's pairs, mapped.
theorem List.pairsMap ∀ (xs: List a) (f: a → b):
    List.pairs (List.map xs f) = List.map (List.pairs xs) (p => MkPair (f (Pair.fst p)) (f (Pair.snd p))) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      rewrite List.mapAppend (List.map xs (y => MkPair x y)) (List.pairs xs) (p =>
            MkPair (f (Pair.fst p)) (f (Pair.snd p))),
          List.mapMap xs (y => MkPair (f x) y) f,
          List.mapMap xs (p => MkPair (f (Pair.fst p)) (f (Pair.snd p))) (y => MkPair x y),
          List.pairsMap xs f

--| A `filterMap` that keeps every element, changed by `g`, is a `map`.
theorem List.filterMapSomeMem ∀ (xs: List a) (f: a → Option b) (g: a → b)
    (h: ∀ (x ∈ xs) => f x = Some (g x)):
    List.filterMap xs f = List.map xs g :=
  Eq.trans (List.filterMapCongMem xs f (x => Some (g x)) h) (List.filterMapSome xs g)

--| A `filterMap` that keeps every element as it is gives the list back.
theorem List.filterMapAll ∀ (f: a → Option a) (xs: List a) (h: ∀ (x ∈ xs) => f x = Some x): List.filterMap xs f = xs :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite h x (Inl byComputing) then Eq.cong (Cons x) (List.filterMapAll f xs (y m => h y (Inr m)))

--| `filterMap` after `map`, when each element maps back to itself.
theorem List.filterMapMapSelf ∀ (g: a → b) (f: b → Option a) (xs: List a)
    (h: ∀ (x ∈ xs) => f (g x) = Some x):
    List.filterMap (List.map xs g) f = xs :=
  Eq.trans (List.filterMapMap xs f g) (List.filterMapAll (f ∘ g) xs h)

test "List.pairsMap" :=
  (List.map [1, 2, 3] Succ).pairs == List.map [1, 2, 3].pairs (p => MkPair (Succ p.fst) (Succ p.snd))

-- the largest by folding Nat.max --------------------------------------------

--| The fold starts at `start` and never goes down.
theorem List.foldMaxGe ∀ (xs: List Nat) (start: Nat): start ≤ List.foldLeft xs start Nat.max := match xs with
  | [] => Nat.leRefl start
  | [x, ..xs] =>
    Nat.leTrans start
      (Nat.max start x)
      (List.foldLeft xs (Nat.max start x) Nat.max)
      (Nat.leMaxLeft start x)
      (List.foldMaxGe xs (Nat.max start x))

--| Every element is at most the largest.
theorem List.leFoldMax ∀ (xs: List Nat) (x start: Nat) (h: x ∈ xs): x ≤ List.foldLeft xs start Nat.max :=
  match xs, h with
    | [], m => m.impossible
    | [y, ..ys], Inl e =>
      rewrite <- e then
        Nat.leTrans y
          (Nat.max start y)
          (List.foldLeft ys (Nat.max start y) Nat.max)
          (Nat.leMaxRight start y)
          (List.foldMaxGe ys (Nat.max start y))
    | [y, ..ys], Inr m => List.leFoldMax ys x (Nat.max start y) m

--| The largest is the start or one of the elements.
theorem List.foldMaxMem ∀ (xs: List Nat) (start: Nat):
    (List.foldLeft xs start Nat.max = start) ∨ (List.foldLeft xs start Nat.max ∈ xs) :=
  match xs with
    | [] => Inl byComputing
    | [y, ..ys] =>
      match List.foldMaxMem ys (Nat.max start y) with
        | Inr m => Inr (Inr m)
        | Inl e =>
          match h: Nat.leq start y with
            | True => Inr (Inl e.flipped)
            | False => Inl e

-- lengths, and sums over ranges ---------------------------------------------

--| Zipping two lists of at least n elements gives at least n.
theorem List.lengthZipWithAtLeast: ∀ (u: List a) (n: Nat) (v: List b) => n ≤ List.length u
      → n ≤ List.length v
      → ∀ (f: a → b → c) => n ≤ List.length (List.zipWith u v f)
  | u, Zero, v, hu, hv, f => byComputing
  | [], Succ n, v, hu, hv, f => hu
  | [x, ..xs], Succ n, [], hu, hv, f => hv
  | [x, ..xs], Succ n, [y, ..ys], hu, hv, f => List.lengthZipWithAtLeast xs n ys hu hv f

--| A sum over the numbers below b is the sum below t and the sum from t up to b.
theorem List.sumByRangeSplit ∀ [auto add: Add c] (f: Nat → c) (t b: Nat)
    (tb: t ≤ b):
    List.sumBy (List.rangeFrom b 0) f = List.sumBy (List.rangeFrom t 0) f + List.sumBy (List.rangeFrom (b - t) t) f :=
  calc List.sumBy (List.rangeFrom b 0) f
    _ = List.sumBy (List.rangeFrom (t + (b - t)) 0) f :=
      Eq.cong (n => List.sumBy (List.rangeFrom n 0) f) (Nat.addSubCancel t b tb).flipped
    _ = List.sumBy (List.append (List.rangeFrom t 0) (List.rangeFrom (b - t) (0 + t))) f :=
      Eq.cong (.sumBy f) (List.rangeFromAppend t (b - t) 0)
    _ = List.sumBy (List.rangeFrom t 0) f + List.sumBy (List.rangeFrom (b - t) t) f :=
      List.sumByAppend (List.rangeFrom t 0) (List.rangeFrom (b - t) t) f

-- sums of zero -----------------------------------------------------------------

--| A sum of numbers is 0 only if each is.
theorem List.sumByZeroElim: ∀ (xs: List a) (f: a → Nat) => List.sumBy xs f = 0 → ∀ (x ∈ xs) => f x = 0
  | [], f, h, x, m => m.impossible
  | [y, ..ys], f, h, x, Inl e =>
    rewrite <- e then (Nat.addEqZero (f y) (List.sumBy ys f) (Eq.trans (List.sumByCons ys y f).flipped h)).left
  | [y, ..ys], f, h, x, Inr m =>
    List.sumByZeroElim ys f
      (Nat.addEqZero (f y) (List.sumBy ys f) (Eq.trans (List.sumByCons ys y f).flipped h)).right
      x
      m

theorem List.sumByZeroIntro ∀ (xs: List a) (f: a → Nat) (h: ∀ (x ∈ xs) => f x = 0): List.sumBy xs f = 0 := match xs with
  | [] => byComputing
  | [y, ..ys] => rewrite List.sumByCons ys y f, h y (Inl byComputing), List.sumByZeroIntro ys f (x m => h x (Inr m))

--| A sum of numbers is above 0 only if one of them is: what was counted is there
--| to be found.
theorem List.sumByPositive ∀ (xs: List a) (f: a → Nat) (positive: xs.sumBy f > 0): ∃ (x ∈ xs) => f x > 0 :=
  match xs with
    | [x, ..rest] =>
      match here: f x with
        | Succ _ => (x, Inl byComputing, rewrite here then arithmetic)
        | Zero =>
          let (y, there, its) := List.sumByPositive rest f positive
          (y, Inr there, its)

--| When every term is at least `least`, the sum is at least that many
--| times the number of terms.
theorem List.sumByAtLeast ∀ (xs: List a) (f: a → Nat) (least: Nat)
    (each: ∀ (x ∈ xs) => least ≤ f x):
    xs.length * least ≤ xs.sumBy f :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      let restAtLeast := List.sumByAtLeast rest f least (y member => each y (Inr member))
      let here := each x (Inl byComputing)
      let spread: (rest.length + 1) * least = rest.length * least + least := algebra
      let total := List.sumByCons rest x f
      arithmetic

--| When every term is at most `most`, the sum is at most that many times
--| the number of terms.
theorem List.sumByAtMost ∀ (xs: List a) (f: a → Nat) (most: Nat)
    (each: ∀ (x ∈ xs) => f x ≤ most):
    xs.sumBy f ≤ xs.length * most :=
  match xs with
    | [] => arithmetic
    | [x, ..rest] =>
      let restAtMost := List.sumByAtMost rest f most (y member => each y (Inr member))
      let here := each x (Inl byComputing)
      let spread: (rest.length + 1) * most = rest.length * most + most := algebra
      let total := List.sumByCons rest x f
      arithmetic

--| A count over `from ..< until` is the count over `from ..< cut` when no
--| number from `cut` on passes: the tail of the range adds nothing.
theorem List.countRangePast ∀ (p: Nat → Bool) (from cut until: Nat)
    (fromCut: from ≤ cut)
    (cutUntil: cut ≤ until)
    (none: ∀ (x: Nat) => cut ≤ x → x < until → p x = False):
    List.count (List.range from until) p = List.count (List.range from cut) p :=
  let after: List.count (cut ..< until) p = 0 := List.countNone (cut ..< until) p (x member =>
    let (low, high) := List.memRangeBounds x cut until member
    none x low high)
  calc List.count (from ..< until) p
    _ = List.count ((from ..< cut) ++ (cut ..< until)) p := rewrite List.rangeAppend from cut until fromCut cutUntil
    _ = List.count (from ..< cut) p + List.count (cut ..< until) p := List.countAppend (from ..< cut) (cut ..< until) p
    _ = List.count (from ..< cut) p := rewrite after then arithmetic

--| A sum over `from ..< until` is the sum over `from ..< cut` when `f` is 0
--| from `cut` on: the tail of the range adds nothing.
theorem List.sumByRangePast ∀ (f: Nat → Nat) (from cut until: Nat)
    (fromCut: from ≤ cut)
    (cutUntil: cut ≤ until)
    (none: ∀ (x: Nat) => cut ≤ x → x < until → f x = 0):
    List.sumBy (List.range from until) f = List.sumBy (List.range from cut) f :=
  let after: List.sumBy (cut ..< until) f = 0 := List.sumByZeroIntro (cut ..< until) f (x member =>
    let (low, high) := List.memRangeBounds x cut until member
    none x low high)
  calc List.sumBy (from ..< until) f
    _ = List.sumBy ((from ..< cut) ++ (cut ..< until)) f := rewrite List.rangeAppend from cut until fromCut cutUntil
    _ = List.sumBy (from ..< cut) f + List.sumBy (cut ..< until) f := List.sumByAppend (from ..< cut) (cut ..< until) f
    _ = List.sumBy (from ..< cut) f := rewrite after then arithmetic

--| A sum over `from ..< until` is the sum over `cut ..< until` when `f` is 0
--| below `cut`: the head of the range adds nothing.
theorem List.sumByRangeBefore ∀ (f: Nat → Nat) (from cut until: Nat)
    (fromCut: from ≤ cut)
    (cutUntil: cut ≤ until)
    (none: ∀ (x: Nat) => from ≤ x → x < cut → f x = 0):
    List.sumBy (List.range from until) f = List.sumBy (List.range cut until) f :=
  let before: List.sumBy (from ..< cut) f = 0 := List.sumByZeroIntro (from ..< cut) f (x member =>
    let (low, high) := List.memRangeBounds x from cut member
    none x low high)
  calc List.sumBy (from ..< until) f
    _ = List.sumBy ((from ..< cut) ++ (cut ..< until)) f := rewrite List.rangeAppend from cut until fromCut cutUntil
    _ = List.sumBy (from ..< cut) f + List.sumBy (cut ..< until) f := List.sumByAppend (from ..< cut) (cut ..< until) f
    _ = List.sumBy (cut ..< until) f := rewrite before then arithmetic

-- filtering what can't pass anyway ------------------------------------------

--| Dropping elements that fail `q`, when only elements that pass `q` can pass
--| `p`, changes neither `any p` nor `count p`.
theorem List.anyFilter ∀ (xs: List a) (p q: a → Bool)
    (h: ∀ (x: a) => p x = True → q x = True):
    List.any (List.filter xs q) p = List.any xs p :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match e: q x with
        | True => rewrite List.anyFilter xs p q h
        | False =>
          match f: p x with
            | True => Void.impossible (Bool.falseNotTrue (Eq.trans e.flipped (h x f)))
            | False => List.anyFilter xs p q h

theorem List.countFromFilter ∀ (xs: List a) (n: Nat) (p q: a → Bool)
    (h: ∀ (x: a) => p x = True → q x = True):
    List.foldLeft (List.filter xs q) n (k x => Nat.succIf k (p x)) = List.foldLeft xs n (k x => Nat.succIf k (p x)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match e: q x with
        | True => List.countFromFilter xs (Nat.succIf n (p x)) p q h
        | False =>
          match f: p x with
            | True => Void.impossible (Bool.falseNotTrue (Eq.trans e.flipped (h x f)))
            | False => List.countFromFilter xs n p q h

theorem List.countFilter ∀ (xs: List a) (p q: a → Bool)
    (h: ∀ (x: a) => p x = True → q x = True):
    List.count (List.filter xs q) p = List.count xs p :=
  List.countFromFilter xs 0 p q h

-- membership through zip, take, drop and filter ------------------------------

--| A pair in `List.zip xs ys` is an element of `xs` with one of `ys`.
theorem List.memZip ∀ (p: (a, b)) (xs: List a) (ys: List b) (h: p ∈ List.zip xs ys): (p.fst ∈ xs) ∧ (p.snd ∈ ys) :=
  match xs, ys, h with
    | [], ys, m => m.impossible
    | [x, ..xs], [], m => m.impossible
    | [x, ..xs], [y, ..ys], Inl e => rewrite <- e then Both (Inl byComputing) (Inl byComputing)
    | [x, ..xs], [y, ..ys], Inr m =>
      match List.memZip p xs ys m with
        | Both inXs inYs => Both (Inr inXs) (Inr inYs)

theorem List.memTake ∀ (xs: List a) (v: a) (n: Nat) (h: v ∈ List.take xs n): v ∈ xs := match xs, n, h with
  | xs, Zero, m => m.impossible
  | [], Succ n, m => m
  | [x, ..xs], Succ n, Inl e => Inl e
  | [x, ..xs], Succ n, Inr m => Inr (List.memTake xs v n m)

theorem List.memDrop ∀ (xs: List a) (v: a) (n: Nat) (m: v ∈ List.drop xs n): v ∈ xs := match xs, n with
  | xs, Zero => m
  | [x, ..xs], Succ n => Inr (List.memDrop xs v n m)

--| Filtering a mapped list is mapping the filtered list.
theorem List.filterOfMap ∀ (xs: List a) (q: b → Bool) (g: a → b):
    List.filter (List.map xs g) q = List.map (List.filter xs (x => q (g x))) g :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      match e: q (g x) with
        | True => rewrite List.filterOfMap xs q g
        | False => List.filterOfMap xs q g

--| A pair in `List.pairs xs` is two elements of `xs`.
theorem List.memPairs ∀ (p: (a, a)) (xs: List a) (m: p ∈ List.pairs xs): (p.fst ∈ xs) ∧ (p.snd ∈ xs) := match xs with
  | [x, ..xs] =>
    match List.memAppendElim p (List.map xs (y => (x, y))) (List.pairs xs) m with
      | Inl first =>
        List.anyElim
          (y => (x, y) = p)
          ((p.fst ∈ [x, ..xs]) ∧ (p.snd ∈ [x, ..xs]))
          xs
          (List.memMapAny xs (y => (x, y)) p first)
          (y inXs e => rewrite <- e then Both (Inl byComputing) (Inr inXs))
      | Inr later =>
        match List.memPairs p xs later with
          | Both one other => Both (Inr one) (Inr other)

--| A pair in a list mapped to pairs with a fixed first part: that part, and a member of the list.
theorem List.memMapPair ∀ (c u: a) (v: b) (xs: List b): ((u, v) ∈ List.map xs (y => (c, y))) ↔ ((u = c) ∧ (v ∈ xs)) := {
  forward = m =>
    Exists.elim (List.memMapElim (y => (c, y)) (u, v) xs m) (y both =>
      Both (Pair.mkInjectiveFst both.right).flipped (rewrite <- Pair.mkInjectiveSnd both.right then And.left both)),
  backward = both => rewrite And.left both then List.memMapIntro xs v both.right (y => (c, y))
}

--| Taking apart a pair of `List.pairs (Cons x rest)`: `x` with a later element, or a pair of `rest`.
--| (Each way round, so a proof can use it both to take a pair apart and to put one together.)
theorem List.memPairsCons ∀ (u v x: a) (rest: List a):
    ((u, v) ∈ List.pairs [x, ..rest]) ↔ (((u = x) ∧ (v ∈ rest)) ∨ ((u, v) ∈ List.pairs rest)) :=
  {
    forward = m =>
      match List.memAppendElim (u, v) (List.map rest (y => (x, y))) (List.pairs rest) m with
        | Inl inMap => Inl ((List.memMapPair x u v rest).forward inMap)
        | Inr inRest => Inr inRest,
    backward = match
      | Inl both =>
        List.memAppendLeft
          (u, v)
          (List.map rest (y => (x, y)))
          (List.pairs rest)
          ((List.memMapPair x u v rest).backward both)
      | Inr inRest => List.memAppendRight (u, v) (List.map rest (y => (x, y))) (List.pairs rest) inRest
  }

--| Two different members of a list are a pair of `List.pairs`, one way round or
--| the other: the one that comes first in the list is first in the pair. It holds
--| of a list with repeats too, where both ways round may be pairs. Equal values
--| are left out, since `(x, x)` is a pair only where `x` occurs twice. The other
--| direction, that both parts of a pair are members, is [`List.memPairs`].
--|
--| Proof idea: follow the list to whichever of the two comes first; the other is
--| later in it ([`List.memPairsCons`]).
theorem List.memPairsEitherWay ∀ (one other: a) (xs: List a)
    (oneIn: one ∈ xs)
    (otherIn: other ∈ xs)
    (differ: one ≠ other):
    (one, other) ∈ xs.pairs ∨ (other, one) ∈ xs.pairs :=
  match xs with
    | [x, ..rest] =>
      match oneIn, otherIn with
        | Inl a, Inl b => (differ (rewrite <- a, <- b)).impossible
        | Inl a, Inr b => Inl ((List.memPairsCons one other x rest).backward (Inl (a.flipped, b)))
        | Inr a, Inl b => Inr ((List.memPairsCons other one x rest).backward (Inl (b.flipped, a)))
        | Inr a, Inr b =>
          match List.memPairsEitherWay one other rest a b differ with
            | Inl pair => Inl ((List.memPairsCons one other x rest).backward (Inr pair))
            | Inr pair => Inr ((List.memPairsCons other one x rest).backward (Inr pair))

theorem List.memPairsConsExample: (1, 3) ∈ List.pairs [1, 2, 3] :=
  (List.memPairsCons 1 3 1 [2, 3]).backward (Inl (Both byComputing (Inr (Inl byComputing))))

--| In a list without repeats, the two parts of a pair of `List.pairs` are different
--| ([`List.distinctOfPairs`] is the converse).
theorem List.neOfMemPairs ∀ (xs: List a) (distinct: xs.Distinct) (one other: a)
    (pair: (one, other) ∈ xs.pairs):
    one ≠ other :=
  match xs with
    | [x, ..rest] =>
      match (List.memPairsCons one other x rest).forward pair with
        | Inl (is, later) => same => distinct.left (rewrite <- is, same then later)
        | Inr further => List.neOfMemPairs rest distinct.right one other further

--| A list has no repeats if the two parts of each of its pairs are different
--| ([`List.neOfMemPairs`] is the converse).
theorem List.distinctOfPairs ∀ (xs: List a)
    (differ: ∀ (one other: a) => (one, other) ∈ xs.pairs → one ≠ other):
    xs.Distinct :=
  match xs with
    | [] => ()
    | [x, ..rest] =>
      Both
        (again => differ x x ((List.memPairsCons x x x rest).backward (Inl (Both byComputing again))) byComputing)
        (List.distinctOfPairs rest (one other pair =>
          differ one other ((List.memPairsCons one other x rest).backward (Inr pair))))

--| The pairs of `xs.filterMap f` are what `f` gives on both parts of a pair of `xs`: the
--| order is kept. ([`List.pairsMap`] is the equation for `map`.)
--|
--| Proof idea: follow the list. A pair starts either at the first element, if `f` keeps it, and
--| ends in what `filterMap` keeps of the rest ([`List.memFilterMap`]), or lies wholly in the rest.
theorem List.memPairsFilterMap ∀ (xs: List a) (f: a → Option b) (one other: b):
    ((one, other) ∈ (xs.filterMap f).pairs) ↔ (∃ (x y: a) => (x, y) ∈ xs.pairs ∧ f x = Some one ∧ f y = Some other) :=
  match xs with
    | [] => {
      forward = .impossible,
      backward = found =>
        let (_, _, among, _) := found
        among.impossible
    }
    | [x, ..rest] => {
      forward = pair =>
        match is: f x with
          | None =>
            let (p, q, among, facts) := (List.memPairsFilterMap rest f one other).forward pair
            (p, q, (List.memPairsCons p q x rest).backward (Inr among), facts)
          | Some first =>
            match (List.memPairsCons one other first (rest.filterMap f)).forward pair with
              | Inl (same, later) =>
                let (y, isIn, gives) := (List.memFilterMap f other rest).forward later
                let among := (List.memPairsCons x y x rest).backward (Inl (Both byComputing isIn))
                (x, y, among, (rewrite same then is), gives)
              | Inr further =>
                let (p, q, among, facts) := (List.memPairsFilterMap rest f one other).forward further
                (p, q, (List.memPairsCons p q x rest).backward (Inr among), facts),
      backward = found =>
        let (p, q, among, givesOne, givesOther) := found
        match (List.memPairsCons p q x rest).forward among with
          | Inl (same, later) =>
            let gives: f x = Some one := rewrite <- same then givesOne
            let there := List.memFilterMapIntro f q other rest later givesOther
            rewrite gives then
              (List.memPairsCons one other one (rest.filterMap f)).backward (Inl (Both byComputing there))
          | Inr further =>
            let there := (List.memPairsFilterMap rest f one other).backward (p, q, further, givesOne, givesOther)
            match is: f x with
              | None => there
              | Some first => (List.memPairsCons one other first (rest.filterMap f)).backward (Inr there)
    }

--| The last element, if there is one, is an element.
theorem List.lastMem ∀ (xs: List a) (x: a) (h: List.last xs = Some x): x ∈ xs := match xs with
  | [y] => Inl (Option.someInjective h)
  | [y, z, ..zs] => Inr (List.lastMem [z, ..zs] x h)

theorem List.lastMemExample: 3 ∈ [1, 2, 3] := List.lastMem [1, 2, 3] 3 byComputing

--| The last element of a list with `x` added at the end is `x`.
--| A list with a first element has a last one.
theorem List.lastSome ∀ (first: a) (rest: List a): ∃ (last: a) => List.last [first, ..rest] = Some last :=
  match rest with
    | [] => (first, byComputing)
    | [next, ..more] => List.lastSome next more

--| A list with a last element is some elements and then it.
theorem List.endsInLast ∀ (xs: List a) (last: a) (is: xs.last = Some last): ∃ (front: List a) => xs = front ++ [last] :=
  match xs with
    | [x] => Witness [] (rewrite Option.someInjective is)
    | [x, y, ..rest] =>
      match List.endsInLast [y, ..rest] last is with
        | Witness front same => Witness [x, ..front] (rewrite same)

--| Only of an empty list have the first few, one or more, no last element.
theorem List.takeNoLast ∀ (xs: List a) (size: Nat) (some: 0 < size) (none: (xs.take size).last = None): xs = [] :=
  match xs, size with
    | [], _ => byComputing
    | [x, ..rest], Succ size =>
      match List.lastSome x (rest.take size) with
        | Witness last is => rewrite is at none then cases

theorem List.lastSnoc ∀ (x: a) (xs: List a): List.last (List.append xs [x]) = Some x := match xs with
  | [] | [_] => byComputing
  | [y, z, ..zs] => List.lastSnoc x [z, ..zs]

--| `filterMap` keeps `y` when an element maps to `Some y`.
theorem List.memFilterMapIntro ∀ (f: a → Option b) (x: a) (y: b) (xs: List a)
    (h: x ∈ xs)
    (e: f x = Some y):
    y ∈ List.filterMap xs f :=
  match xs, h with
    | [], m => m.impossible
    | [z, ..zs], Inl q => rewrite q, e then Inl byComputing
    | [z, ..zs], Inr m =>
      match c: f z with
        | None => List.memFilterMapIntro f x y zs m e
        | Some w => Inr (List.memFilterMapIntro f x y zs m e)

--| What `filterMap` keeps is `Some` of some element.
theorem List.memFilterMapElim ∀ (f: a → Option b) (y: b) (xs: List a)
    (m: y ∈ List.filterMap xs f):
    List.Any (x => f x = Some y) xs :=
  match xs with
    | [z, ..zs] =>
      match c: f z with
        | None => Inr (List.memFilterMapElim f y zs m)
        | Some w =>
          match m with
            | Inl q => Inl (Eq.cong Some q)
            | Inr r => Inr (List.memFilterMapElim f y zs r)

--| What `filterMap` keeps is exactly the `Some` results of the elements: `y` is in `xs.filterMap f`
--| just when some element `x` of `xs` has `f x = Some y`. This is [`List.memFilterMapElim`] and
--| [`List.memFilterMapIntro`] as one statement: `(List.memFilterMap f y xs).forward` gives the element,
--| and `.backward` takes it. It holds for `filterMap (match some | …)` as for any `f`.
theorem List.memFilterMap ∀ (f: a → Option b) (y: b) (xs: List a):
    (y ∈ List.filterMap xs f) ↔ (∃ (x ∈ xs) => (f x = Some y)) :=
  {
    forward = m => List.anyMember (x => f x = Some y) xs (List.memFilterMapElim f y xs m),
    backward = found => Exists.elim found (x both => List.memFilterMapIntro f x y xs both.left both.right)
  }

--| Where some element of the list gives `Some y`, `findMap` finds something:
--| it needn't be `y`, since an earlier element may give another answer
--| ([`List.memOfFindMap`] is the converse).
theorem List.findMapOfMem ∀ (xs: List a) (f: a → Option b) (x: a) (y: b)
    (member: x ∈ xs)
    (gives: f x = Some y):
    ∃ (z: b) => List.findMap xs f = Some z :=
  let found := (List.memFilterMap f y xs).backward (Witness x (Both member gives))
  match e: xs.filterMap f with | [z, ..zs] => Witness z (rewrite List.findMapIsHeadFilterMap xs f, e)

--| A `filterMap` whose function gives nothing on any element is empty.
theorem List.filterMapNone ∀ (xs: List a) (f: a → Option b)
    (none: ∀ (x ∈ xs) => f x = None):
    List.filterMap xs f = [] :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => rewrite none x (Inl byComputing), List.filterMapNone rest f (other later => none other (Inr later))

--| `filterMap` gives nothing just when `f` gives nothing on every element
--| ([`List.filterMapNone`] is one way round).
theorem List.isEmptyFilterMap ∀ (f: a → Option b) (xs: List a): (xs.filterMap f).isEmpty ↔ (∀ (x ∈ xs) => f x = None) :=
  {
    forward = none =>
      x member =>
        match found: f x with
          | None => byComputing
          | Some y =>
            let filled := List.notEmptyOfMem (xs.filterMap f) y (List.memFilterMapIntro f x y xs member found)
            (Bool.falseNotTrue (Eq.trans filled.flipped none)).impossible,
    backward = all => rewrite List.filterMapNone xs f all
  }

--| A filtered list is empty just when no element passes the test.
theorem List.isEmptyFilter ∀ (xs: List a) (p: a → Bool): (xs.filter p).isEmpty = !(xs.any p) := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    match holds: p x with
      | True => byComputing
      | False => List.isEmptyFilter rest p

--| `flatMap` gives nothing just when `f` gives the empty list on every element.
--|
--| Proof idea: something in `f x` is something in the whole, and something in the
--| whole came from some `f x`.
theorem List.isEmptyFlatMap ∀ (f: a → List b) (xs: List a): (xs.flatMap f).isEmpty ↔ (∀ (x ∈ xs) => (f x).isEmpty) := {
  forward = none =>
    x member =>
      match made: f x with
        | [] => byComputing
        | [y, .._] =>
          let among: y ∈ f x := rewrite made then Inl byComputing
          let filled := List.notEmptyOfMem (xs.flatMap f) y (List.memFlatMapIntro f x y xs member among)
          (Bool.falseNotTrue (Eq.trans filled.flipped none)).impossible,
  backward = all =>
    match made: xs.flatMap f with
      | [] => byComputing
      | [y, ..rest] =>
        let listed: y ∈ xs.flatMap f := rewrite made then Inl byComputing
        let (x, member, among) := List.memFlatMap.forward listed
        let filled := List.notEmptyOfMem (f x) y among
        (Bool.falseNotTrue (Eq.trans filled.flipped (all x member))).impossible
}

--| `concatMap` gives nothing just when `f` gives the empty list on every element
--| ([`List.isEmptyFlatMap`] is the same for `flatMap`).
--|
--| Proof idea: `concatMap` is a join of `f x` and the rest, empty just when both
--| are ([`List.isEmptyAppend`]).
theorem List.isEmptyConcatMap ∀ (f: a → List b) (xs: List a):
    (xs.concatMap f).isEmpty ↔ (∀ (x ∈ xs) => (f x).isEmpty) :=
  match xs with
    | [] => cases
    | [x, ..rest] =>
      let later := List.isEmptyConcatMap f rest
      let split := List.isEmptyAppend (f x) (rest.concatMap f)
      {
        forward = none =>
          let (here, others) := (rewrite split at none then none).read
          y member =>
            match member with
              | Inl same => rewrite <- same then here
              | Inr among => later.forward others y among,
        backward = all =>
          rewrite split then Both (all x (Inl byComputing)) (later.backward (y among => all y (Inr among)))
      }

--| A list with no repeats, on which `f` gives something only at `chosen`, keeps
--| only what `f` gives there: `xs.filterMap f = [kept]`.
theorem List.filterMapOnly ∀ (xs: List a) (f: a → Option b) (chosen: a) (kept: b)
    (distinct: List.Distinct xs)
    (member: chosen ∈ xs)
    (gives: f chosen = Some kept)
    (only: ∀ (x ∈ xs) (y: b) => f x = Some y → x = chosen):
    List.filterMap xs f = [kept] :=
  match xs, distinct with
    | [x, ..rest], Both out restDistinct =>
      match given: f x with
        | Some y =>
          let same: x = chosen := only x (Inl byComputing) y given
          let keptSame: y = kept := Option.someInjective (rewrite <- given, same then gives)
          let restNone: List.filterMap rest f = [] := List.filterMapNone rest f (other later =>
            match otherGiven: f other with
              | None => byComputing
              | Some z =>
                let otherSame := only other (Inr later) z otherGiven
                Void.impossible (out (rewrite same, <- otherSame then later)))
          rewrite restNone, keptSame
        | None =>
          match member with
            | Inl same => Void.impossible (rewrite <- same, given at gives then cases)
            | Inr later => List.filterMapOnly rest f chosen kept restDistinct later gives (other inRest y otherGives =>
              only other (Inr inRest) y otherGives)

--| A `filterMap` whose function is "if `p x` then `Some (f x)` else `None`" is a `filter` then a `map`:
--| the lowering of `[for x in xs, if p x => f x]`.
theorem List.filterMapIf ∀ (xs: List a) (p: a → Bool) (f: a → b):
    List.filterMap xs (x => if p x then Some (f x) else None) = List.map (List.filter xs p) f :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Bool.inspect
        (p x)
        (b =>
          List.filterMap [x, ..rest] (x => if p x then Some (f x) else None) = List.map (List.filter [x, ..rest] p) f)
        (h =>
          calc List.filterMap [x, ..rest] (x => if p x then Some (f x) else None)
            _ = [f x, ..List.filterMap rest (x => if p x then Some (f x) else None)] := rewrite h
            _ = [f x, ..List.map (List.filter rest p) f] := Eq.cong (t => [f x, ..t]) (List.filterMapIf rest p f)
            _ = List.map [x, ..List.filter rest p] f := byComputing
            _ = List.map (List.filter [x, ..rest] p) f :=
              Eq.cong (t => List.map t f) (List.filterKeep rest p x h).flipped)
        (h =>
          calc List.filterMap [x, ..rest] (x => if p x then Some (f x) else None)
            _ = List.filterMap rest (x => if p x then Some (f x) else None) := rewrite h
            _ = List.map (List.filter rest p) f := List.filterMapIf rest p f
            _ = List.map (List.filter [x, ..rest] p) f :=
              Eq.cong (t => List.map t f) (List.filterSkip rest p x h).flipped)

--| What a guarded `filterMap` (a comprehension with an `if`) keeps: `y` is in it just when some element of the
--| list passes `p` and has `y = f x`.
theorem List.memFilterMapIf ∀ (xs: List a) (p: a → Bool) (f: a → b) (y: b):
    (y ∈ List.filterMap xs (x => if p x then Some (f x) else None)) ↔ (∃ (x ∈ xs) => (p x = True) ∧ (y = f x)) :=
  {
    forward = m =>
      Exists.elim ((List.memFilterMap (x => if p x then Some (f x) else None) y xs).forward m) (x both =>
        Bool.inspect
          (p x)
          (b => p x = b → ∃ (x ∈ xs) => (p x = True) ∧ (y = f x))
          (h _ => Witness x (Both both.left (Both h (Eq.flipped (Option.someInjective (rewrite h at both.right))))))
          (h _ => Void.impossible (Option.noneNotSome y (rewrite h at both.right)))
          byComputing),
    backward = found =>
      Exists.elim found (x both =>
        (List.memFilterMap (x => if p x then Some (f x) else None) y xs).backward
          (Witness x (Both both.left (rewrite both.right.left, <- both.right.right))))
  }

--| A `flatMap` whose function is "if `p x` then `g x` else `[]`" is a `filter` then a `flatMap`: a guard on an
--| earlier generator of a comprehension.
theorem List.flatMapIf ∀ (xs: List a) (p: a → Bool) (g: a → List b):
    List.flatMap xs (x => if p x then g x else []) = List.flatMap (List.filter xs p) g :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Bool.inspect
        (p x)
        (b => List.flatMap [x, ..rest] (x => if p x then g x else []) = List.flatMap (List.filter [x, ..rest] p) g)
        (h =>
          calc List.flatMap [x, ..rest] (x => if p x then g x else [])
            _ = List.append (g x) (List.flatMap rest (x => if p x then g x else [])) := rewrite h
            _ = List.append (g x) (List.flatMap (List.filter rest p) g) :=
              Eq.cong (t => List.append (g x) t) (List.flatMapIf rest p g)
            _ = List.flatMap [x, ..List.filter rest p] g := byComputing
            _ = List.flatMap (List.filter [x, ..rest] p) g :=
              Eq.cong (t => List.flatMap t g) (List.filterKeep rest p x h).flipped)
        (h =>
          calc List.flatMap [x, ..rest] (x => if p x then g x else [])
            _ = List.append [] (List.flatMap rest (x => if p x then g x else [])) := rewrite h
            _ = List.flatMap rest (x => if p x then g x else []) := byComputing
            _ = List.flatMap (List.filter rest p) g := List.flatMapIf rest p g
            _ = List.flatMap (List.filter [x, ..rest] p) g :=
              Eq.cong (t => List.flatMap t g) (List.filterSkip rest p x h).flipped)

--| What a two-generator comprehension with a guard on the last generator holds,
--| `[for x in xs, z in g x, if p x z => f x z]`: `y` is in it just when some `x` of `xs` and some `z` of `g x`
--| have `p x z` and `y = f x z`. [`List.memFlatMap`] and [`List.memFilterMapIf`] in one step.
theorem List.memFlatMapFilterMapIf ∀ (xs: List a) (g: a → List b) (p: a → b → Bool) (f: a → b → c) (y: c):
    (y ∈ List.flatMap xs (x => List.filterMap (g x) (z => if p x z then Some (f x z) else None)))
      ↔ (∃ (x: a) (z: b) => (x ∈ xs) ∧ (z ∈ g x) ∧ (p x z = True) ∧ (y = f x z)) :=
  {
    forward = m =>
      Exists.elim (List.memFlatMap.forward m) (x both =>
        Exists.elim ((List.memFilterMapIf (g x) (p x) (f x) y).forward both.right) (z kept =>
          Witness x (Witness z (Both both.left kept)))),
    backward = found =>
      Exists.elim found (x rest =>
        Exists.elim rest (z all =>
          List.memFlatMap.backward
            (Witness x (Both all.left ((List.memFilterMapIf (g x) (p x) (f x) y).backward (Witness z all.right))))))
  }

--| A two-generator comprehension with a guard on the last generator has no repeats when `xs` has none, each
--| `g x` has none, `f x` is injective on the elements of `g x` that pass `p x`, and `key` recovers `x` from
--| each result `f x z` (so results of different `x` differ).
theorem List.distinctFlatMapFilterMapIf ∀ (xs: List a) (g: a → List b) (p: a → b → Bool) (f: a → b → c) (key: c → a)
    (d: List.Distinct xs)
    (distinctEach: ∀ (x ∈ xs) => List.Distinct (g x))
    (injective: ∀ (x ∈ xs) => ∀ (z1 z2: b) => z1 ∈ g x
      → z2 ∈ g x
      → p x z1 = True
      → p x z2 = True
      → f x z1 = f x z2
      → z1 = z2)
    (keyed: ∀ (x ∈ xs) => ∀ (z ∈ g x) => p x z = True → key (f x z) = x):
    List.Distinct (List.flatMap xs (x => List.filterMap (g x) (z => if p x z then Some (f x z) else None))) :=
  List.distinctFlatMap
    (x => List.filterMap (g x) (z => if p x z then Some (f x z) else None))
    key
    xs
    d
    (x inXs =>
      rewrite List.filterMapIf (g x) (p x) (f x) then
        List.distinctMapOn
          (f x)
          (List.filter (g x) (p x))
          (List.distinctFilter (g x) (p x) (distinctEach x inXs))
          (z1 z2 in1 in2 same =>
            injective x inXs z1 z2
              (List.memFilterElim (g x) (p x) in1).left
              (List.memFilterElim (g x) (p x) in2).left
              (List.memFilterElim (g x) (p x) in1).right
              (List.memFilterElim (g x) (p x) in2).right
              same))
    (x inXs y fromX =>
      match (List.memFilterMapIf (g x) (p x) (f x) y).forward fromX with
        | Witness z (Both inG (Both passes isF)) => rewrite isF then keyed x inXs z inG passes)

--| `somes` keeps `y` exactly when `Some y` is an element.
theorem List.memSomes ∀ (y: a) (xs: List (Option a)): (y ∈ List.somes xs) ↔ (Some y ∈ xs) := {
  forward = m =>
    Exists.elim ((List.memFilterMap id y xs).forward m) (x both =>
      Eq.subst (z => z ∈ xs) (And.right both: x = Some y) both.left),
  backward = m => (List.memFilterMap id y xs).backward (Witness (Some y) (Both m (byComputing: id (Some y) = Some y)))
}

--| Everything `filterMap` keeps has `q` when every element's `Some` result
--| would; and back.
theorem List.allFilterMap ∀ (q: b → Prop) (f: a → Option b) (xs: List a)
    (h1: List.All (x => ∀ (y: b) => f x = Some y → q y) xs):
    List.All q (List.filterMap xs f) :=
  match xs, h1 with
    | [], h => Trivial
    | [z, ..zs], Both hz h =>
      match c: f z with
        | None => List.allFilterMap q f zs h
        | Some w => Both (hz w byComputing) (List.allFilterMap q f zs h)

theorem List.allFilterMapElim ∀ (q: b → Prop) (f: a → Option b) (xs: List a)
    (h: List.All q (List.filterMap xs f)):
    List.All (x => ∀ (y: b) => f x = Some y → q y) xs :=
  match xs with
    | [] => Trivial
    | [z, ..zs] =>
      match c: f z with
        | None => Both (y e => (Option.noneNotSome y e).impossible) (List.allFilterMapElim q f zs h)
        | Some w =>
          match h with
            | Both hw rest =>
              Both (y e => rewrite <- Option.someInjective e then hw) (List.allFilterMapElim q f zs rest)

theorem List.memFilterMapExample: 4 ∈ List.filterMap [1, 2, 3] (x => if x == 2 then Some (x * 2) else None) :=
  List.memFilterMapIntro (x => if x == 2 then Some (x * 2) else None) 2 4 [1, 2, 3] (Inr (Inl byComputing)) byComputing

--| Counting the values of a `filterMap` that pass `p` counts the elements
--| whose value passes: `(xs.filterMap f).count p = xs.count (x => (f x).any p)`.
--| An element with no value (`f x = None`) is counted by neither side.
theorem List.countFilterMap ∀ (f: a → Option b) (p: b → Bool) (xs: List a):
    (xs.filterMap f).count p = xs.count (x => (f x).any p) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.countCons rest x (x => (f x).any p) then
        match f x with
          | None => rewrite List.countFilterMap f p rest
          | Some y => rewrite List.countCons (rest.filterMap f) y p, List.countFilterMap f p rest

--| Counting one value `wanted` among the results of a `filterMap` is counting
--| the elements that give `Some wanted`. The `==` form of
--| [`List.countFilterMap`].
theorem List.countFilterMapEq ∀ [auto eq: DecEq b] (f: a → Option b) (wanted: b) (xs: List a):
    (xs.filterMap f).count (== wanted) = xs.count (x => f x == Some wanted) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.countCons rest x (y => f y == Some wanted) then
        match e: f x with
          | None => List.countFilterMapEq f wanted rest
          | Some found =>
            rewrite List.countCons (rest.filterMap f) found (== wanted), Option.someBeqSome found wanted then
              Eq.cong (count => Bool.toNat (found == wanted) + count) (List.countFilterMapEq f wanted rest)

--| `filterMap` keeps at most every element.
theorem List.lengthFilterMapLe ∀ (f: a → Option b) (xs: List a): (xs.filterMap f).length ≤ xs.length := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    let shorter := List.lengthFilterMapLe f rest
    match f x with
      | None | Some _ => arithmetic

--| A `filterMap` to `Bool`s is as long as the number of elements that give
--| `Some True` plus the number that give `Some False`: every value it keeps is
--| one or the other.
theorem List.lengthFilterMapBool ∀ (f: a → Option Bool) (xs: List a):
    (xs.filterMap f).length = xs.count (x => f x == Some True) + xs.count (x => f x == Some False) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.countCons rest x (x => f x == Some True), List.countCons rest x (x => f x == Some False) then
        match f x with
          | None => List.lengthFilterMapBool f rest
          | Some True => rewrite List.lengthFilterMapBool f rest
          | Some False => rewrite List.lengthFilterMapBool f rest then arithmetic

--| A `filterMap` drops an element the function gives `None` for, so it is shorter than the list.
--| By induction on the list.
theorem List.lengthFilterMapLt ∀ (f: a → Option b) (xs: List a) (x: a)
    (member: x ∈ xs)
    (none: f x = None):
    (xs.filterMap f).length < xs.length :=
  match xs with
    | [y, ..rest] =>
      match member with
        | Inl same =>
          let noneHead: f y = None := rewrite same then none
          match cf: f y with
            | None => arithmetic [List.lengthFilterMapLe f rest]
        | Inr inRest =>
          match cf: f y with
            | None => arithmetic [List.lengthFilterMapLe f rest]
            | Some _ => arithmetic [List.lengthFilterMapLt f rest x inRest none]

--| A `filterMap` that drops nothing gives a value for every element.
theorem List.filterMapSomeOfFull ∀ (f: a → Option b) (xs: List a) (x: a)
    (member: x ∈ xs)
    (full: (xs.filterMap f).length = xs.length):
    ∃ (y: b) => f x = Some y :=
  match cf: f x with
    | Some y => (y, cf)
    | None => Void.impossible (arithmetic [List.lengthFilterMapLt f xs x member cf])

--| Two `filterMap`s that keep every element, and agree wherever both give a value, are equal. By
--| induction on the list: a `None` would make its result shorter than the list.
theorem List.filterMapAgree ∀ (f g: a → Option b) (xs: List a)
    (lengthF: (xs.filterMap f).length = xs.length)
    (lengthG: (xs.filterMap g).length = xs.length)
    (same: ∀ (x: a) (u w: b) => x ∈ xs → f x = Some u → g x = Some w → u = w):
    xs.filterMap f = xs.filterMap g :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      match cf: f x, cg: g x with
        | Some u, Some w =>
          let sameHead: u = w := same x u w (Inl byComputing) cf cg
          rewrite sameHead then
            Eq.cong
              (List.Cons w)
              (List.filterMapAgree f g rest arithmetic arithmetic (y u2 w2 inRest => same y u2 w2 (Inr inRest)))
        | Some _, None => Void.impossible (arithmetic [List.lengthFilterMapLe g rest])
        | None, _ => Void.impossible (arithmetic [List.lengthFilterMapLe f rest])

--| Elements `filterMap` keeps as one value are the same element, when the kept values have no
--| repeats. By induction on the list: a repeat of the head's value would be in the rest's.
theorem List.filterMapInjective ∀ (f: a → Option b) (xs: List a)
    (distinct: List.Distinct (xs.filterMap f))
    (u w: a) (y: b)
    (inU: u ∈ xs)
    (inW: w ∈ xs)
    (fu: f u = Some y)
    (fw: f w = Some y):
    u = w :=
  match xs with
    | [x, ..rest] =>
      match cf: f x with
        | None =>
          match inU, inW with
            | Inl sameU, _ =>
              let atHead: f x = Some y := rewrite sameU then fu
              Void.impossible (Option.noneNotSome y (Eq.trans cf.flipped atHead))
            | Inr _, Inl sameW =>
              let atHead: f x = Some y := rewrite sameW then fw
              Void.impossible (Option.noneNotSome y (Eq.trans cf.flipped atHead))
            | Inr restU, Inr restW => List.filterMapInjective f rest distinct u w y restU restW fu fw
        | Some z =>
          let (fresh, restDistinct) := distinct
          match inU, inW with
            | Inl sameU, Inl sameW => Eq.trans sameU.flipped sameW
            | Inl sameU, Inr restW =>
              let sameY: z = y := Option.someInjective (Eq.trans cf.flipped (rewrite sameU then fu))
              Void.impossible (fresh (rewrite sameY then List.memFilterMapIntro f w y rest restW fw))
            | Inr restU, Inl sameW =>
              let sameY: z = y := Option.someInjective (Eq.trans cf.flipped (rewrite sameW then fw))
              Void.impossible (fresh (rewrite sameY then List.memFilterMapIntro f u y rest restU fu))
            | Inr restU, Inr restW => List.filterMapInjective f rest restDistinct u w y restU restW fu fw

--| Mapping over a `concat` is the `concat` of mapping over each part.
theorem List.mapConcat ∀ (xss: List (List a)) (k: a → b): xss.concat.map k = (xss.map (xs => xs.map k)).concat :=
  match xss with
    | [] => byComputing
    | [xs, ..rest] => rewrite List.mapAppend xs (List.concat rest) k, List.mapConcat rest k

--| A list whose keys are distinct is distinct. The converse needs `key` to
--| be injective ([`List.distinctMap`]).
theorem List.distinctOfMap ∀ (key: a → k) (xs: List a) (h: List.Distinct (xs.map key)): List.Distinct xs :=
  match xs, h with
    | [], distinct => Trivial
    | [x, ..rest], Both fresh distinct =>
      Both (member => fresh (List.memMapIntro rest x member key)) (List.distinctOfMap key rest distinct)

--| Putting an element not in a list with no repeats at its end leaves no
--| repeats. (`List.uniqueSnoc` is about the function `List.unique`.)
theorem List.distinctSnoc ∀ (xs: List a) (y: a) (out: y ∉ xs) (h: List.Distinct xs): List.Distinct (xs ++ [y]) :=
  match xs, h with
    | [], distinct => Both (m => m) Trivial
    | [x, ..xs], Both xOut distinct =>
      Both
        (m =>
          match List.memAppendElim x xs [y] m with
            | Inl inRest => xOut inRest
            | Inr (Inl same) => out (Inl same.flipped)
            | Inr (Inr none) => none)
        (List.distinctSnoc xs y (m => out (Inr m)) distinct)

--| Replacing one element of a list with no repeats by one that is not among
--| the others leaves no repeats: `before ++ [x, ..after]` becomes
--| `before ++ [y, ..after]` when `y` is not in `before ++ after`.
theorem List.distinctSwapMiddle ∀ (x y: a) (after before: List a)
    (h: List.Distinct (before ++ [x, ..after]))
    (fresh: y ∉ before ++ after):
    List.Distinct (before ++ [y, ..after]) :=
  match before, h with
    | [], Both notMem rest => Both fresh rest
    | [first, ..others], Both notMem rest =>
      let away: first ∉ others ++ [y, ..after] := inside =>
        match List.memAppendElim first others [y, ..after] inside with
          | Inl early => notMem (List.memAppendLeft first others [x, ..after] early)
          | Inr (Inl same) => fresh (Inl same.flipped)
          | Inr (Inr late) => notMem (List.memAppendRight first others [x, ..after] (Inr late))
      Both away (List.distinctSwapMiddle x y after others rest (inside => fresh (Inr inside)))

--| A `filterMap` whose function never gives the same value for two different
--| elements keeps a list free of repeats free of repeats. See
--| [`List.distinctMapFilterMap`] when only a key of the values is known to
--| be determined by the element.
theorem List.distinctFilterMap ∀ (f: a → Option b)
    (inj: ∀ (x z: a) (y: b) => f x = Some y → f z = Some y → x = z) (xs: List a)
    (h: List.Distinct xs):
    List.Distinct (List.filterMap xs f) :=
  match xs, h with
    | [], d => Trivial
    | [x, ..xs], Both notMem d =>
      match e: f x with
        | None => List.distinctFilterMap f inj xs d
        | Some y =>
          Both
            (m =>
              List.anyElim (z => f z = Some y) Void xs (List.memFilterMapElim f y xs m) (z inXs fz =>
                notMem (rewrite inj x z y e fz then inXs)))
            (List.distinctFilterMap f inj xs d)

--| What is in a suffix of a list is in the list: the elements of any member
--| of `xs.tails` are elements of `xs`.
theorem List.memOfMemTails ∀ (x: a) (xs later: List a) (h: later ∈ xs.tails) (inLater: x ∈ later): x ∈ xs :=
  match xs, h with
    | [], Inl same => rewrite Eq.flipped same at inLater then inLater
    | [], Inr none => none.impossible
    | [first, ..rest], Inl same => rewrite Eq.flipped same at inLater then inLater
    | [first, ..rest], Inr deeper => Inr (List.memOfMemTails x rest later deeper inLater)

--| What holds of every element and its image under `g` holds along a zip of
--| a list with that `zipWith`: `xs.zip (xs.zipWith ys g)` pairs each `x` with
--| `g x y` for the `y` in its place.
theorem List.allZipWithSelf ∀ (holds: a → c → Prop) (g: a → b → c) (each: ∀ (x: a) (y: b) => holds x (g x y))
    (xs: List a) (ys: List b):
    List.All (pair => holds pair.fst pair.snd) (xs.zip (xs.zipWith ys g)) :=
  match xs, ys with
    | [], ys => Trivial
    | [x, ..rest], [] => Trivial
    | [x, ..rest], [y, ..others] => Both (each x y) (List.allZipWithSelf holds g each rest others)

--| A member of a list of rows that all have length `n` has length `n`.
theorem List.allLengthMem ∀ [row: List a] (rows: List (List a)) (n: Nat)
    (h: List.AllLength n rows)
    (member: row ∈ rows):
    row.length = n :=
  match rows, h, member with
    | [], sized, member => member.impossible
    | [first, ..rest], Both sized more, Inl same => rewrite <- same then sized
    | [first, ..rest], Both sized more, Inr later => List.allLengthMem rest n more later

--| `reverseOnto` keeps every row the length `n`: reversing `xs` onto `acc`
--| gives rows all of length `n` when `xs` and `acc` have.
theorem List.allLengthReverseOnto ∀ (n: Nat) (xs acc: List (List a))
    (h: List.AllLength n xs)
    (accSized: List.AllLength n acc):
    List.AllLength n (List.reverseOnto xs acc) :=
  match xs, h with
    | [], sized => accSized
    | [x, ..rest], Both sized more => List.allLengthReverseOnto n rest [x, ..acc] more (Both sized accSized)

--| `List.all` and `List.any` (the `Bool`s a program computes) are `List.All`
--| and `List.Any` (the propositions proofs use), so a lemma needs only one
--| form.
theorem List.allToAll ∀ (p: a → Bool) (xs: List a) (h: List.all xs p = True): List.All (x => p x = True) xs :=
  match xs with
    | [] => Trivial
    | [x, ..xs] =>
      match c: p x with
        | True => Both byComputing (List.allToAll p xs h)

theorem List.allOfAll ∀ (p: a → Bool) (xs: List a) (h1: List.All (x => p x = True) xs): List.all xs p = True :=
  match xs, h1 with
    | [], h => byComputing
    | [x, ..xs], Both px h => rewrite px then List.allOfAll p xs h

theorem List.allIff ∀ (xs: List a) (p: a → Bool): List.all xs p = True ↔ List.All (x => p x = True) xs :=
  { forward = List.allToAll p xs, backward = List.allOfAll p xs }

--| `List.all` holds of each member.
theorem List.allMember ∀ (p: a → Bool) (xs: List a) (all: List.all xs p = True) (x: a) (member: x ∈ xs): p x = True :=
  List.allMem (y => p y = True) x xs (List.allToAll p xs all) member

theorem List.anyToAny ∀ (p: a → Bool) (xs: List a) (h: List.any xs p = True): List.Any (x => p x = True) xs :=
  match xs with
    | [x, ..xs] =>
      match c: p x with
        | True => Inl byComputing
        | False => Inr (List.anyToAny p xs h)

theorem List.anyOfAny ∀ (p: a → Bool) (xs: List a) (h1: List.Any (x => p x = True) xs): List.any xs p = True :=
  match xs, h1 with
    | [], h => h.impossible
    | [x, ..xs], Inl px => rewrite px
    | [x, ..xs], Inr h =>
      match c: p x with
        | True => byComputing
        | False => List.anyOfAny p xs h

theorem List.anyIff ∀ (xs: List a) (p: a → Bool): List.any xs p = True ↔ List.Any (x => p x = True) xs :=
  { forward = List.anyToAny p xs, backward = List.anyOfAny p xs }

--| Membership written with `any` and `==` is `x ∈ xs`. (`x ∈ xs` as a
--| `Bool` is `List.decMem`'s decision: its `sound` and
--| `complete` take it to the proposition and back.)
theorem List.anyEqIff ∀ [auto eq: DecEq a] (x: a) (xs: List a): List.any xs (== x) = True ↔ x ∈ xs := {
  forward = h => List.anyTrueElim xs (== x) (x ∈ xs) h (y m e => rewrite <- e.read then m),
  backward = m => List.anyOfMem xs (== x) x (DecEq.refl x) m
}

theorem List.allIffExample: List.All (x => 1 ≤ x) [1, 2, 3] :=
  (List.allIff [1, 2, 3] (x => Nat.leq 1 x)).forward byComputing

--| `any` is whether `find` finds something.
theorem List.anyFind ∀ (p: a → Bool) (xs: List a): List.any xs p = Option.isSome (List.find xs p) := match xs with
  | [] => byComputing
  | [x, ..xs] =>
    match c: p x with
      | True => byComputing
      | False => List.anyFind p xs

--| `find` finds nothing exactly when no element passes ([`List.findNoneFails`] and
--| [`List.findNoneOfMem`] say it per element).
theorem List.findNone ∀ (xs: List a) (p: a → Bool): xs.find p = None ↔ xs.any p = False := {
  forward = none => rewrite List.anyFind p xs, none then byComputing,
  backward = no => (Option.isSomeReadsFalse (xs.find p)).forward (rewrite <- List.anyFind p xs then no)
}
