--| `NonEmptyList`'s lemmas, stated on the `NonEmptyList` itself as `List`'s
--| are on a list (`NonEmptyList.getMap`, `NonEmptyList.lengthMap`, …), what it
--| can say about membership, and each function's bridge to its `List` twin on
--| `toList`. A `List` lemma that a `NonEmptyList` proof needs belongs here in
--| its `NonEmptyList` form, rather than the proof going through `toList`.
-- docs/proposals/non-empty-lists.md §9

import Std (Eq)

--| The basics.

theorem NonEmptyList.toListNotNil ∀ (xs: NonEmptyList a): xs.toList ≠ [] := List.consNotNil xs.head xs.tail

theorem NonEmptyList.lengthToList ∀ (xs: NonEmptyList a): List.length xs.toList = xs.length := byComputing

theorem NonEmptyList.lengthPos ∀ (xs: NonEmptyList a): 0 < xs.length := arithmetic

theorem NonEmptyList.singletonToList ∀ (x: a): (NonEmptyList.singleton x).toList = [x] := byComputing

theorem NonEmptyList.consToList ∀ (x: a) (rest: List a): (NonEmptyList.cons x rest).toList = [x, ..rest] := byComputing

--| The bridges from `List`.

theorem NonEmptyList.toListToNonEmpty ∀ (xs: NonEmptyList a):
    List.toNonEmpty xs.toList [nonEmpty := NonEmptyList.toListNotNil xs] = xs :=
  match xs with | { head = x, tail = rest } => byComputing

theorem List.nonEmptyNil: List.nonEmpty ([]: List a) = None := byComputing

theorem List.nonEmptyCons ∀ (x: a) (rest: List a): List.nonEmpty [x, ..rest] = Some { head = x, tail = rest } :=
  byComputing

theorem NonEmptyList.nonEmptyToList ∀ (xs: NonEmptyList a): List.nonEmpty xs.toList = Some xs := match xs with
  | { head = x, tail = rest } => byComputing

theorem List.nonEmptyToNonEmpty ∀ (xs: List a)
    (h: xs ≠ []):
    List.nonEmpty xs = Some (List.toNonEmpty xs [nonEmpty := h]) :=
  match xs with
    | [] => (h byComputing).impossible
    | [x, ..rest] => byComputing

--| A `NonEmptyList` that `nonEmpty` gives back lists the original list, so a
--| proof can switch to its head and tail without losing the list. This is
--| the converse of [`List.nonEmptyToNonEmpty`], which starts from a list
--| known not to be empty; [`NonEmptyList.nonEmptyToList`] starts from the
--| other side.
theorem List.toListOfNonEmpty ∀ (xs: List a) (ys: NonEmptyList a) (made: List.nonEmpty xs = Some ys): ys.toList = xs :=
  match xs, ys with | [x, ..rest], ordered => rewrite <- Option.someInjective made

--| The `List` twins.

--| The count is the head's, 1 if it passes, plus the tail's ([`List.countCons`]).
theorem NonEmptyList.countHead ∀ (xs: NonEmptyList a) (p: a → Bool):
    xs.count p = Bool.toNat (p xs.head) + List.count xs.tail p :=
  match p xs.head with | True | False => arithmetic

theorem NonEmptyList.countToList ∀ (xs: NonEmptyList a) (p: a → Bool): xs.count p = List.count xs.toList p :=
  Eq.trans (NonEmptyList.countHead xs p) (List.countCons xs.tail xs.head p).flipped

theorem NonEmptyList.sumByToList ∀ [auto add: Add b] (xs: NonEmptyList a) (f: a → b):
    xs.sumBy f = List.sumBy xs.toList f :=
  byComputing

theorem NonEmptyList.productByToList ∀ [auto mul: Mul b] (xs: NonEmptyList a) (f: a → b):
    xs.productBy f = List.productBy xs.toList f :=
  byComputing

--| A sum over a non-empty list whose terms may fail fails as the first
--| failing term does, or is the sum of every term's value
--| ([`Fail.toResultSumBy`] for a list).
theorem NonEmptyList.sumByToResult ∀ (f: a → {Fail} Nat) (xs: NonEmptyList a):
    Fail.toResult (() => xs.sumBy f)
      = Result.map (Result.traverse xs.toList (x => Fail.toResult (() => f x))) (ys => ys.sum) :=
  Fail.toResultFoldLeft f (acc y => acc + y) xs.toList 0

--| A product over a non-empty list whose terms may fail fails as the first
--| failing term does, or is the product of every term's value
--| ([`Fail.toResultProductBy`] for a list).
theorem NonEmptyList.productByToResult ∀ (f: a → {Fail} Nat) (xs: NonEmptyList a):
    Fail.toResult (() => xs.productBy f)
      = Result.map (Result.traverse xs.toList (x => Fail.toResult (() => f x))) (ys => ys.product) :=
  Fail.toResultFoldLeft f (acc y => acc * y) xs.toList 1

theorem NonEmptyList.sumToList ∀ [auto add: Add a] (xs: NonEmptyList a): xs.sum = List.sum xs.toList := byComputing

theorem NonEmptyList.productToList ∀ [auto mul: Mul a] (xs: NonEmptyList a): xs.product = List.product xs.toList :=
  byComputing

theorem NonEmptyList.foldLeftToList ∀ (xs: NonEmptyList a) (initial: b) (f: b → a → b):
    xs.foldLeft initial f = List.foldLeft xs.toList initial f :=
  byComputing

theorem NonEmptyList.foldRightToList ∀ (xs: NonEmptyList a) (initial: b) (f: a → b → b):
    xs.foldRight initial f = List.foldRight xs.toList initial f :=
  (List.foldRightCons xs.tail xs.head initial f).flipped

theorem NonEmptyList.reduceSingleton ∀ (x: a) (f: a → a → a): (NonEmptyList.singleton x).reduce f = x := byComputing

theorem NonEmptyList.reduceFoldLeft ∀ (xs: NonEmptyList a) (f: a → a → a):
    xs.reduce f = List.foldLeft xs.tail xs.head f :=
  byComputing

theorem NonEmptyList.lastFromToList ∀ (x: a) (rest: List a):
    List.last [x, ..rest] = Some (NonEmptyList.lastFrom x rest) :=
  match rest with
    | [] => byComputing
    | [y, ..ys] => NonEmptyList.lastFromToList y ys

theorem NonEmptyList.lastToList ∀ (xs: NonEmptyList a): List.last xs.toList = Some xs.last :=
  NonEmptyList.lastFromToList xs.head xs.tail

theorem NonEmptyList.onlyToList ∀ (xs: NonEmptyList a): xs.only = List.only xs.toList := match xs with
  | { head = x, tail = [] } | { head = x, tail = [_, .._] } => byComputing

--| A `NonEmptyList` has an only element `x` exactly when it is the singleton of `x`.
theorem NonEmptyList.onlySome ∀ (xs: NonEmptyList a) (x: a): xs.only = Some x ↔ xs = NonEmptyList.singleton x := {
  forward = h =>
    match xs, h with
      | { head = y, tail = [] }, h => rewrite Option.someInjective h
      | { head = y, tail = [_, .._] }, h => cases,
  backward = h => rewrite h
}

theorem NonEmptyList.getToList ∀ (xs: NonEmptyList a) (index: Nat): xs.get index = List.get xs.toList index :=
  match index with | Zero | Succ _ => byComputing

theorem NonEmptyList.getOrToList ∀ (xs: NonEmptyList a) (index: Nat) (fallback: a):
    xs.getOr index fallback = List.getOr xs.toList index fallback :=
  match index with | Zero | Succ _ => byComputing

theorem NonEmptyList.maximumToList ∀ [auto ord: Ord a] (xs: NonEmptyList a): List.maximum xs.toList = Some xs.maximum :=
  byComputing

theorem NonEmptyList.minimumToList ∀ [auto ord: Ord a] (xs: NonEmptyList a): List.minimum xs.toList = Some xs.minimum :=
  byComputing

--| The largest of a non-empty list of numbers, as a fold with `Nat.max`, which `arithmetic`
--| reads (`NonEmptyList.maximum` folds with `Ord.max`, which it doesn't: see
--| [`Ord.maxNat`] and [`List.maximumNat`]).
theorem NonEmptyList.maximumNat ∀ (xs: NonEmptyList Nat): xs.maximum = List.foldLeft xs.tail xs.head Nat.max :=
  List.foldLeftOrdMaxNat xs.tail xs.head

--| The smallest of a non-empty list of numbers, as a fold with `Nat.min` (see
--| [`NonEmptyList.maximumNat`]).
theorem NonEmptyList.minimumNat ∀ (xs: NonEmptyList Nat): xs.minimum = List.foldLeft xs.tail xs.head Nat.min :=
  List.foldLeftOrdMinNat xs.tail xs.head

theorem NonEmptyList.maxByToList ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b):
    List.maxBy xs.toList f = Some (xs.maxBy f) :=
  byComputing

theorem NonEmptyList.minByToList ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b):
    List.minBy xs.toList f = Some (xs.minBy f) :=
  byComputing

theorem NonEmptyList.maximumOfToList ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b):
    List.maximumOf xs.toList f = Some (xs.maximumOf f) :=
  byComputing

theorem NonEmptyList.minimumOfToList ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b):
    List.minimumOf xs.toList f = Some (xs.minimumOf f) :=
  byComputing

--| The smaller bound of `NonEmptyList.minMaxStep`'s fold is the minimum of the keys, folded on.
theorem NonEmptyList.foldMinMaxFst ∀ [auto ord: Ord b] (f: a → b) (ys: List a) (bounds: Pair b b):
    (List.foldLeft ys bounds (NonEmptyList.minMaxStep f)).fst = List.foldLeft (List.map ys f) bounds.fst Ord.min :=
  match ys with
    | [] => byComputing
    | [y, ..rest] => NonEmptyList.foldMinMaxFst f rest (NonEmptyList.minMaxStep f bounds y)

--| The larger bound of `NonEmptyList.minMaxStep`'s fold is the maximum of the keys, folded on.
theorem NonEmptyList.foldMinMaxSnd ∀ [auto ord: Ord b] (f: a → b) (ys: List a) (bounds: Pair b b):
    (List.foldLeft ys bounds (NonEmptyList.minMaxStep f)).snd = List.foldLeft (List.map ys f) bounds.snd Ord.max :=
  match ys with
    | [] => byComputing
    | [y, ..rest] => NonEmptyList.foldMinMaxSnd f rest (NonEmptyList.minMaxStep f bounds y)

--| `minMaxOf`'s first result is `minimumOf`.
theorem NonEmptyList.minMaxOfFst ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b):
    (xs.minMaxOf f).fst = xs.minimumOf f :=
  NonEmptyList.foldMinMaxFst f xs.tail (MkPair (f xs.head) (f xs.head))

--| `minMaxOf`'s second result is `maximumOf`.
theorem NonEmptyList.minMaxOfSnd ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b):
    (xs.minMaxOf f).snd = xs.maximumOf f :=
  NonEmptyList.foldMinMaxSnd f xs.tail (MkPair (f xs.head) (f xs.head))

theorem NonEmptyList.mapToList ∀ (xs: NonEmptyList a) (f: a → b): (xs.map f).toList = List.map xs.toList f :=
  byComputing

theorem NonEmptyList.flatMapToList ∀ (xs: NonEmptyList a) (f: a → List b): xs.flatMap f = List.flatMap xs.toList f :=
  byComputing

theorem NonEmptyList.zipToList ∀ (xs: NonEmptyList a) (ys: NonEmptyList b):
    (xs.zip ys).toList = List.zip xs.toList ys.toList :=
  byComputing

theorem NonEmptyList.zipWithToList ∀ (xs: NonEmptyList a) (ys: NonEmptyList b) (f: a → b → c):
    (xs.zipWith ys f).toList = List.zipWith xs.toList ys.toList f :=
  byComputing

theorem NonEmptyList.reverseOntoToList ∀ (acc: NonEmptyList a) (ys: List a):
    (NonEmptyList.reverseOnto acc ys).toList = List.reverseOnto ys acc.toList :=
  match ys with
    | [] => byComputing
    | [y, ..ys] => NonEmptyList.reverseOntoToList [y, acc.head, ..acc.tail] ys

theorem NonEmptyList.reverseToList ∀ (xs: NonEmptyList a): xs.reverse.toList = List.reverse xs.toList :=
  NonEmptyList.reverseOntoToList [xs.head] xs.tail

theorem NonEmptyList.appendListToList ∀ (xs: NonEmptyList a) (ys: List a):
    (xs.appendList ys).toList = List.append xs.toList ys :=
  byComputing

theorem NonEmptyList.prependListToList ∀ (prefix: List a) (xs: NonEmptyList a):
    (NonEmptyList.prependList prefix xs).toList = List.append prefix xs.toList :=
  match prefix with | [] | [_, .._] => byComputing

theorem NonEmptyList.sortByToList ∀ (xs: NonEmptyList a) (cmp: a → a → Ordering):
    (xs.sortBy cmp).toList = List.sortBy xs.toList cmp :=
  List.toNonEmptyToList (List.sortBy xs.toList cmp) [nonEmpty := NonEmptyList.sortByNotNil xs cmp]

theorem NonEmptyList.sortToList ∀ [auto ord: Ord a] (xs: NonEmptyList a): xs.sort.toList = List.sort xs.toList :=
  NonEmptyList.sortByToList xs Ord.compare

theorem NonEmptyList.sortSorted ∀ [auto ord: Ord a] (xs: NonEmptyList a):
    List.Sorted (x y => Ordering.isLessEq (Ord.compare x y)) xs.sort.toList :=
  J
    (l e => List.Sorted (x y => Ordering.isLessEq (Ord.compare x y)) l)
    (List.sortSorted xs.toList)
    (NonEmptyList.sortToList xs).flipped

theorem NonEmptyList.sortPerm ∀ [auto ord: Ord a] (xs: NonEmptyList a): List.Perm xs.sort.toList xs.toList :=
  J (l e => List.Perm l xs.toList) (List.sortPerm xs.toList) (NonEmptyList.sortToList xs).flipped

theorem NonEmptyList.sortLength ∀ [auto ord: Ord a] (xs: NonEmptyList a): xs.sort.length = xs.length :=
  rewrite (NonEmptyList.lengthToList xs.sort).flipped, NonEmptyList.sortToList xs then
    Eq.trans (List.sortLength xs.toList) (NonEmptyList.lengthToList xs)

theorem NonEmptyList.containsToList ∀ [auto eq: DecEq a] (xs: NonEmptyList a) (x: a):
    xs.contains x = List.contains xs.toList x :=
  byComputing

theorem NonEmptyList.anyToList ∀ (xs: NonEmptyList a) (p: a → Bool): xs.any p = List.any xs.toList p := byComputing

theorem NonEmptyList.allToList ∀ (xs: NonEmptyList a) (p: a → Bool): xs.all p = List.all xs.toList p := byComputing

theorem NonEmptyList.anyCons ∀ (xs: NonEmptyList a) (p: a → Bool): xs.any p = (p xs.head ∨ List.any xs.tail p) :=
  byComputing

theorem NonEmptyList.allCons ∀ (xs: NonEmptyList a) (p: a → Bool): xs.all p = (p xs.head ∧ List.all xs.tail p) :=
  byComputing

--| Membership.

--| Membership of a `NonEmptyList` is membership of its elements as a list.
theorem NonEmptyList.memToList ∀ (x: a) (xs: NonEmptyList a): x ∈ xs ↔ x ∈ xs.toList :=
  { forward = member => member, backward = member => member }

theorem NonEmptyList.headMem ∀ (xs: NonEmptyList a): xs.head ∈ xs := Inl byComputing

theorem NonEmptyList.tailMem ∀ (xs: NonEmptyList a) (x: a) (m: x ∈ xs.tail): x ∈ xs := Inr m

--| The last of `x` followed by `rest` is one of them.
theorem NonEmptyList.lastFromMem ∀ (x: a) (rest: List a):
    NonEmptyList.Mem (NonEmptyList.lastFrom x rest) { head = x, tail = rest } :=
  match rest with
    | [] => Inl byComputing
    | [y, ..ys] => Inr ((NonEmptyList.memToList _ { head = y, tail = ys }).forward (NonEmptyList.lastFromMem y ys))

theorem NonEmptyList.lastMem ∀ (xs: NonEmptyList a): xs.last ∈ xs := NonEmptyList.lastFromMem xs.head xs.tail

theorem NonEmptyList.mapMem ∀ (xs: NonEmptyList a) (f: a → b) (x: a) (m: x ∈ xs): f x ∈ xs.map f := match m with
  | Inl same => Inl (Eq.cong f same)
  | Inr inTail => Inr (List.memMapIntro xs.tail x inTail f)

theorem NonEmptyList.maximumMem ∀ [auto ord: Ord a] (xs: NonEmptyList a): xs.maximum ∈ xs :=
  match List.foldMaxMember xs.tail xs.head with
    | Inl isHead => Inl isHead.flipped
    | Inr inTail => Inr inTail

theorem NonEmptyList.maximumLe ∀ [auto ord: Ord a] (xs: NonEmptyList a) (x: a) (m: x ∈ xs): x <= xs.maximum :=
  match m with
    | Inl isHead => rewrite Eq.flipped isHead then List.foldMaxGeStart xs.tail xs.head
    | Inr inTail => List.foldMaxGeMember xs.tail xs.head x inTail

theorem NonEmptyList.minimumMem ∀ [auto ord: Ord a] (xs: NonEmptyList a): xs.minimum ∈ xs :=
  match List.foldMinMember xs.tail xs.head with
    | Inl isHead => Inl isHead.flipped
    | Inr inTail => Inr inTail

theorem NonEmptyList.minimumLe ∀ [auto ord: Ord a] (xs: NonEmptyList a) (x: a) (m: x ∈ xs): xs.minimum <= x :=
  match m with
    | Inl isHead => rewrite Eq.flipped isHead then List.foldMinLeStart xs.tail xs.head
    | Inr inTail => List.foldMinLeMember xs.tail xs.head x inTail

theorem NonEmptyList.filterToList ∀ (xs: NonEmptyList a) (p: a → Bool): xs.filter p = List.filter xs.toList p :=
  byComputing

theorem NonEmptyList.filterMapToList ∀ (xs: NonEmptyList a) (f: a → Option b):
    xs.filterMap f = List.filterMap xs.toList f :=
  byComputing

theorem NonEmptyList.takeToList ∀ (xs: NonEmptyList a) (count: Nat): xs.take count = List.take xs.toList count :=
  match count with | Zero | Succ _ => byComputing

theorem NonEmptyList.dropToList ∀ (xs: NonEmptyList a) (count: Nat): xs.drop count = List.drop xs.toList count :=
  match count with | Zero | Succ _ => byComputing

theorem NonEmptyList.dedupAdjacentToList ∀ [auto eq: DecEq a] (xs: NonEmptyList a):
    xs.dedupAdjacent.toList = List.dedupAdjacent xs.toList :=
  byComputing

theorem NonEmptyList.withIndexToList ∀ (xs: NonEmptyList a): xs.withIndex.toList = List.withIndex xs.toList :=
  byComputing

theorem NonEmptyList.mapWithIndexToList ∀ (xs: NonEmptyList a) (f: Nat → a → b):
    (xs.mapWithIndex f).toList = List.mapWithIndex xs.toList f :=
  byComputing

theorem NonEmptyList.findMapToList ∀ (xs: NonEmptyList a) (f: a → Option b): xs.findMap f = List.findMap xs.toList f :=
  byComputing

theorem NonEmptyList.findToList ∀ (xs: NonEmptyList a) (p: a → Bool): xs.find p = List.find xs.toList p := byComputing

theorem NonEmptyList.findIndexToList ∀ (xs: NonEmptyList a) (p: a → Bool):
    xs.findIndex p = List.findIndex xs.toList p :=
  byComputing

theorem NonEmptyList.indexOfToList ∀ [auto eq: DecEq a] (xs: NonEmptyList a) (x: a):
    xs.indexOf x = List.indexOf xs.toList x :=
  byComputing

theorem NonEmptyList.partitionToList ∀ (xs: NonEmptyList a) (p: a → Bool):
    xs.partition p = List.partition xs.toList p :=
  byComputing

theorem NonEmptyList.takeWhileToList ∀ (xs: NonEmptyList a) (p: a → Bool):
    xs.takeWhile p = List.takeWhile xs.toList p :=
  byComputing

theorem NonEmptyList.dropWhileToList ∀ (xs: NonEmptyList a) (p: a → Bool):
    xs.dropWhile p = List.dropWhile xs.toList p :=
  byComputing

theorem NonEmptyList.spanToList ∀ (xs: NonEmptyList a) (p: a → Bool): xs.span p = List.span xs.toList p := byComputing

theorem NonEmptyList.splitAtToList ∀ (xs: NonEmptyList a) (count: Nat):
    xs.splitAt count = List.splitAt xs.toList count :=
  byComputing

theorem NonEmptyList.takeRightToList ∀ (xs: NonEmptyList a) (count: Nat):
    xs.takeRight count = List.takeRight xs.toList count :=
  byComputing

theorem NonEmptyList.dropRightToList ∀ (xs: NonEmptyList a) (count: Nat):
    xs.dropRight count = List.dropRight xs.toList count :=
  byComputing

--| `find` finds nothing exactly when no element passes: the twin of [`List.findNone`].
theorem NonEmptyList.findNone ∀ (xs: NonEmptyList a) (p: a → Bool): xs.find p = None ↔ xs.any p = False := {
  forward = none =>
    Eq.trans
      (NonEmptyList.anyToList xs p)
      ((List.findNone xs.toList p).forward (Eq.trans (NonEmptyList.findToList xs p).flipped none)),
  backward = no =>
    Eq.trans
      (NonEmptyList.findToList xs p)
      ((List.findNone xs.toList p).backward (Eq.trans (NonEmptyList.anyToList xs p).flipped no))
}

--| Finding nothing means every element fails the test, each one by name: the twin of [`List.findNoneFails`].
theorem NonEmptyList.findNoneFails ∀ (xs: NonEmptyList a) (p: a → Bool)
    (none: xs.find p = None) (x: a)
    (member: x ∈ xs):
    p x = False :=
  (NonEmptyList.anyReadsFalse xs p).forward ((NonEmptyList.findNone xs p).forward none) x member

theorem NonEmptyList.joinToList ∀ (texts: NonEmptyList Text) (separator: Char):
    texts.join separator = Text.join texts.toList separator :=
  byComputing

theorem NonEmptyList.joinWithToList ∀ (texts: NonEmptyList Text) (separator: Text):
    texts.joinWith separator = List.joinWith texts.toList separator :=
  byComputing

theorem NonEmptyList.concatToList ∀ (xss: NonEmptyList (List a)): xss.concat = List.concat xss.toList := byComputing

theorem NonEmptyList.startsWithToList ∀ [auto eq: DecEq a] (xs: NonEmptyList a) (prefix: List a):
    xs.startsWith prefix = List.startsWith xs.toList prefix :=
  byComputing

theorem NonEmptyList.chunksOfToList ∀ (xs: NonEmptyList a) (size: Nat):
    xs.chunksOf size = List.chunksOf xs.toList size :=
  byComputing

theorem NonEmptyList.windowsToList ∀ (xs: NonEmptyList a) (size: Nat): xs.windows size = List.windows xs.toList size :=
  byComputing

theorem NonEmptyList.initToList ∀ (xs: NonEmptyList a): xs.init = List.init xs.toList := byComputing

--| The smallest key `xs.minimumOf f` is at most the key of every element.
theorem NonEmptyList.minimumOfLe ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b) (x: a)
    (m: x ∈ xs):
    xs.minimumOf f <= f x :=
  NonEmptyList.minimumLe (xs.map f) (f x) (NonEmptyList.mapMem xs f x m)

--| The largest key `xs.maximumOf f` is at least the key of every element.
theorem NonEmptyList.maximumOfGe ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b) (x: a)
    (m: x ∈ xs):
    f x <= xs.maximumOf f :=
  NonEmptyList.maximumLe (xs.map f) (f x) (NonEmptyList.mapMem xs f x m)

--| The smallest key `xs.minimumOf f` is the key of some element.
theorem NonEmptyList.minimumOfAttained ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b):
    ∃ (x ∈ xs) => f x = xs.minimumOf f :=
  NonEmptyList.memMapElim xs f (xs.minimumOf f) (NonEmptyList.minimumMem (xs.map f))

--| The largest key `xs.maximumOf f` is the key of some element.
theorem NonEmptyList.maximumOfAttained ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b):
    ∃ (x ∈ xs) => f x = xs.maximumOf f :=
  NonEmptyList.memMapElim xs f (xs.maximumOf f) (NonEmptyList.maximumMem (xs.map f))

--| `List`'s indexing lemmas, stated for a `NonEmptyList` itself.

theorem NonEmptyList.lengthMap ∀ (xs: NonEmptyList a) (f: a → b): (xs.map f).length = xs.length :=
  Eq.cong Succ (List.lengthMap xs.tail f)

theorem NonEmptyList.getMap ∀ (xs: NonEmptyList a) (f: a → b) (index: Nat):
    (xs.map f).get index = Option.map (xs.get index) f :=
  match index with
    | Zero => byComputing
    | Succ i => List.getMap xs.tail f i

--| An index with an element is below the length.
theorem NonEmptyList.getSomeLt ∀ (xs: NonEmptyList a) (index: Nat) (x: a)
    (found: xs.get index = Some x):
    index < xs.length :=
  match index with
    | Zero => NonEmptyList.lengthPos xs
    | Succ i => arithmetic [List.getSomeLt xs.tail i x found]

theorem NonEmptyList.getOrOfGet ∀ (xs: NonEmptyList a) (index: Nat) (fallback x: a)
    (found: xs.get index = Some x):
    xs.getOr index fallback = x :=
  match index with
    | Zero => Option.someInjective found
    | Succ i => List.getOrOfGet xs.tail i fallback x found

theorem NonEmptyList.getOfGetOr ∀ (xs: NonEmptyList a) (index: Nat) (fallback: a)
    (below: index < xs.length):
    xs.get index = Some (xs.getOr index fallback) :=
  match index with
    | Zero => byComputing
    | Succ i => List.getOfGetOr xs.tail i fallback arithmetic

theorem NonEmptyList.getOrMap ∀ (xs: NonEmptyList a) (index: Nat) (fallback: a) (f: a → b):
    (xs.map f).getOr index (f fallback) = f (xs.getOr index fallback) :=
  match index with
    | Zero => byComputing
    | Succ i => List.getOrMap xs.tail i fallback f

theorem NonEmptyList.getOrMapLt ∀ (xs: NonEmptyList a) (index: Nat) (fallback: a) (other: b)
    (below: index < xs.length) (f: a → b):
    (xs.map f).getOr index other = f (xs.getOr index fallback) :=
  match index with
    | Zero => byComputing
    | Succ i => List.getOrMapLt xs.tail i fallback other arithmetic f

theorem NonEmptyList.flattenToList ∀ (xss: NonEmptyList (NonEmptyList a)):
    xss.flatten.toList = xss.toList.flatMap NonEmptyList.toList :=
  byComputing

--| A flattened list is as long as its lists put together.
theorem NonEmptyList.lengthFlatten ∀ (xss: NonEmptyList (NonEmptyList a)):
    xss.flatten.length = xss.sumBy NonEmptyList.length :=
  let rest := xss.tail.flatMap NonEmptyList.toList
  arithmetic [
    List.lengthAppend xss.head.tail rest,
    List.lengthFlatMap NonEmptyList.toList xss.tail,
    List.sumByCons xss.tail xss.head NonEmptyList.length
  ]

theorem NonEmptyList.replaceToList ∀ [auto eq: DecEq a] (xs pattern replacement: NonEmptyList a):
    (xs.replace pattern replacement).toList = xs.toList.replace pattern.toList replacement.toList :=
  rewrite List.replace.unfold xs.toList pattern.toList replacement.toList then
    match starts: xs.startsWith pattern.toList with
      | True => byComputing
      | False => byComputing

--| Direct lemmas, as `List`'s: length, membership, `map`, folds, `any` and `all`, stated and proved on the
--| `NonEmptyList` (by cases on the head and the `List` lemma for the tail), not through `toList`.

--| `append` adds the lengths.
theorem NonEmptyList.lengthAppend ∀ (xs ys: NonEmptyList a): (xs.append ys).length = xs.length + ys.length :=
  arithmetic [List.lengthAppend xs.tail ys.toList]

--| `appendList` adds the list's length.
theorem NonEmptyList.lengthAppendList ∀ (xs: NonEmptyList a) (ys: List a):
    (xs.appendList ys).length = xs.length + List.length ys :=
  arithmetic [List.lengthAppend xs.tail ys]

--| `reverseOnto` adds the lengths of its two parts.
theorem NonEmptyList.lengthReverseOnto ∀ (acc: NonEmptyList a) (ys: List a):
    (NonEmptyList.reverseOnto acc ys).length = acc.length + List.length ys :=
  match ys with
    | [] => byComputing
    | [y, ..rest] => arithmetic [NonEmptyList.lengthReverseOnto [y, acc.head, ..acc.tail] rest]

--| Reversing keeps the length.
theorem NonEmptyList.lengthReverse ∀ (xs: NonEmptyList a): xs.reverse.length = xs.length :=
  arithmetic [NonEmptyList.lengthReverseOnto [xs.head] xs.tail]

--| `zipWith` is as long as the shorter list.
theorem NonEmptyList.lengthZipWith ∀ (xs: NonEmptyList a) (ys: NonEmptyList b) (f: a → b → c):
    (xs.zipWith ys f).length = Nat.min xs.length ys.length :=
  arithmetic [List.lengthZipWith f xs.tail ys.tail]

--| `filter` keeps at most as many elements as there are.
theorem NonEmptyList.lengthFilterLe ∀ (xs: NonEmptyList a) (p: a → Bool): List.length (xs.filter p) ≤ xs.length :=
  match first: p xs.head with | True | False => arithmetic [List.lengthFilterLe xs.tail p]

--| Membership of `append`, `appendList`, `reverse` and `filter`.

--| A member of `append` is a member of one of the two lists, and conversely.
theorem NonEmptyList.memAppend ∀ (x: a) (xs ys: NonEmptyList a): x ∈ xs.append ys ↔ (x ∈ xs ∨ x ∈ ys) := {
  forward = match
    | Inl same => Inl (Inl same)
    | Inr inTail =>
      match List.memAppendElim x xs.tail ys.toList inTail with
        | Inl left => Inl (Inr left)
        | Inr right => Inr right,
  backward = match
    | Inl (Inl same) => Inl same
    | Inl (Inr left) => Inr (List.memAppendLeft x xs.tail ys.toList left)
    | Inr right => Inr (List.memAppendRight x xs.tail ys.toList right)
}

--| A member of `appendList` is a member of the `NonEmptyList` or of the plain list, and conversely.
theorem NonEmptyList.memAppendList ∀ (x: a) (xs: NonEmptyList a) (ys: List a):
    x ∈ xs.appendList ys ↔ (x ∈ xs ∨ x ∈ ys) :=
  {
    forward = match
      | Inl same => Inl (Inl same)
      | Inr inTail =>
        match List.memAppendElim x xs.tail ys inTail with
          | Inl left => Inl (Inr left)
          | Inr right => Inr right,
    backward = match
      | Inl (Inl same) => Inl same
      | Inl (Inr left) => Inr (List.memAppendLeft x xs.tail ys left)
      | Inr right => Inr (List.memAppendRight x xs.tail ys right)
  }

--| Every element of `acc` and of `ys` is in the result, and nothing else is.
theorem NonEmptyList.memReverseOnto ∀ (x: a) (acc: NonEmptyList a) (ys: List a):
    x ∈ NonEmptyList.reverseOnto acc ys ↔ (x ∈ ys ∨ x ∈ acc) :=
  match ys with
    | [] => {
      forward = m => Inr m,
      backward = match
        | Inl none => none.impossible
        | Inr inAcc => inAcc
    }
    | [y, ..rest] => {
      forward = m =>
        match (NonEmptyList.memReverseOnto x [y, acc.head, ..acc.tail] rest).forward m with
          | Inl inRest => Inl (Inr inRest)
          | Inr (Inl same) => Inl (Inl same)
          | Inr (Inr inAcc) => Inr inAcc,
      backward = m =>
        (NonEmptyList.memReverseOnto x [y, acc.head, ..acc.tail] rest).backward
          (match m with
            | Inl (Inl same) => Inr (Inl same)
            | Inl (Inr inRest) => Inl inRest
            | Inr inAcc => Inr (Inr inAcc))
    }

--| `reverse` has the same members.
theorem NonEmptyList.memReverse ∀ (x: a) (xs: NonEmptyList a): x ∈ xs.reverse ↔ x ∈ xs := {
  forward = m =>
    match (NonEmptyList.memReverseOnto x [xs.head] xs.tail).forward m with
      | Inl inTail => Inr inTail
      | Inr (Inl same) => Inl same
      | Inr (Inr none) => none.impossible,
  backward = m =>
    (NonEmptyList.memReverseOnto x [xs.head] xs.tail).backward
      (match m with
        | Inl same => Inr (Inl same)
        | Inr inTail => Inl inTail)
}

--| A member of a filtered list is a member of the original that passes the test.
theorem NonEmptyList.memFilterElim ∀ (xs: NonEmptyList a) (p: a → Bool) (x: a)
    (m: x ∈ xs.filter p):
    x ∈ xs ∧ p x = True :=
  match first: p xs.head with
    | True =>
      match m with
        | Inl same => (Inl same, rewrite <- same then first)
        | Inr inTail =>
          let (member, holds) := List.memFilterElim xs.tail p inTail
          (Inr member, holds)
    | False =>
      let (member, holds) := List.memFilterElim xs.tail p m
      (Inr member, holds)

--| A member that passes the test is in the filtered list.
theorem NonEmptyList.memFilterIntro ∀ (xs: NonEmptyList a) (p: a → Bool) (x: a)
    (m: x ∈ xs)
    (holds: p x = True):
    x ∈ xs.filter p :=
  match first: p xs.head with
    | True =>
      match m with
        | Inl same => Inl same
        | Inr inTail => Inr (List.memFilterIntro xs.tail p inTail holds)
    | False =>
      match m with
        | Inl same => Void.impossible (Bool.falseNotTrue (Eq.trans first.flipped (rewrite same then holds)))
        | Inr inTail => List.memFilterIntro xs.tail p inTail holds

--| What a filtered list holds is the members that pass the test:
--| [`NonEmptyList.memFilterIntro`] and [`NonEmptyList.memFilterElim`] as one
--| statement.
theorem NonEmptyList.memFilter ∀ [xs: NonEmptyList a] [p: a → Bool] [x: a]: (x ∈ xs.filter p) ↔ (x ∈ xs ∧ p x = True) :=
  {
    forward = NonEmptyList.memFilterElim xs p x,
    backward = both => NonEmptyList.memFilterIntro xs p x both.left both.right
  }

--| A member of a mapped list is the image of a member.
theorem NonEmptyList.memMapElim ∀ (xs: NonEmptyList a) (f: a → b) (y: b) (m: y ∈ xs.map f): ∃ (x ∈ xs) => f x = y :=
  match m with
    | Inl same => (xs.head, NonEmptyList.headMem xs, same)
    | Inr inTail =>
      let (x, member, same) := List.memMapElim f y xs.tail inTail
      (x, NonEmptyList.tailMem xs x member, same)

--| The image of a member is in the mapped list.
theorem NonEmptyList.memMapIntro ∀ (xs: NonEmptyList a) (x: a) (member: x ∈ xs) (f: a → b): f x ∈ xs.map f :=
  match member with
    | Inl same => Inl (Eq.cong f same)
    | Inr inTail => Inr (List.memMapIntro xs.tail x inTail f)

--| What a mapped list holds is the images of the members:
--| [`NonEmptyList.memMapElim`] and [`NonEmptyList.memMapIntro`] as one
--| statement.
theorem NonEmptyList.memMap ∀ [f: a → b] [y: b] [xs: NonEmptyList a]: (y ∈ xs.map f) ↔ (∃ (x ∈ xs) => f x = y) := {
  forward = member => NonEmptyList.memMapElim xs f y member,
  backward = found => Exists.elim found (x both => rewrite <- both.right then NonEmptyList.memMapIntro xs x both.left f)
}

--| `map`.

--| Mapping twice maps the composition once (map fusion).
theorem NonEmptyList.mapMap ∀ (xs: NonEmptyList a) (f: b → c) (g: a → b): (xs.map g).map f = xs.map (x => f (g x)) :=
  rewrite List.mapMap xs.tail f g

--| `map` distributes over `append`.
theorem NonEmptyList.mapAppend ∀ (xs ys: NonEmptyList a) (f: a → b):
    (xs.append ys).map f = (xs.map f).append (ys.map f) :=
  rewrite List.mapAppend xs.tail ys.toList f

--| Folds and sums.

--| A left fold starts from the head, then folds the tail.
theorem NonEmptyList.foldLeftHead ∀ (xs: NonEmptyList a) (z: b) (f: b → a → b):
    xs.foldLeft z f = List.foldLeft xs.tail (f z xs.head) f :=
  byComputing

--| Folding a mapped list folds the original with the map inside the step.
theorem NonEmptyList.foldLeftMap ∀ (xs: NonEmptyList a) (z: c) (f: c → b → c) (g: a → b):
    (xs.map g).foldLeft z f = xs.foldLeft z (acc x => f acc (g x)) :=
  List.foldLeftMap xs.tail (f z (g xs.head)) f g

--| Folding an `append` folds the second list from the first one's result.
theorem NonEmptyList.foldLeftAppend ∀ (xs ys: NonEmptyList a) (z: b) (f: b → a → b):
    (xs.append ys).foldLeft z f = ys.foldLeft (xs.foldLeft z f) f :=
  List.foldLeftAppend xs.tail (f z xs.head) ys.toList f

--| The sum of `f` is its value on the head plus the sum over the tail ([`List.sumByCons`]).
theorem NonEmptyList.sumByHead ∀ (xs: NonEmptyList a) (f: a → Nat): xs.sumBy f = f xs.head + List.sumBy xs.tail f :=
  List.sumByCons xs.tail xs.head f

--| `append` adds the sums.
theorem NonEmptyList.sumByAppend ∀ (xs ys: NonEmptyList a) (f: a → Nat):
    (xs.append ys).sumBy f = xs.sumBy f + ys.sumBy f :=
  arithmetic [
    NonEmptyList.sumByHead (xs.append ys) f,
    NonEmptyList.sumByHead xs f,
    List.sumByAppend xs.tail ys.toList f
  ]

--| Summing a mapped list sums the composition.
theorem NonEmptyList.sumByMap ∀ (xs: NonEmptyList a) (g: a → b) (f: b → Nat):
    (xs.map g).sumBy f = xs.sumBy (x => f (g x)) :=
  arithmetic [NonEmptyList.sumByHead (xs.map g) f, NonEmptyList.sumByHead xs (f ∘ g), List.sumByMap xs.tail f g]

--| `any` and `all`, in terms of members.

--| Every member of a list that passes `all` satisfies the test.
theorem NonEmptyList.allMember ∀ (xs: NonEmptyList a) (p: a → Bool)
    (all: xs.all p = True) (x: a)
    (member: x ∈ xs):
    p x = True :=
  let (headPasses, tailPasses) := (Bool.andReads (p xs.head) (List.all xs.tail p)).forward all
  match member with
    | Inl same => rewrite <- same then headPasses
    | Inr inTail => List.allMember p xs.tail tailPasses x inTail

--| A member that satisfies the test makes `any` true.
theorem NonEmptyList.anyOfMem ∀ (xs: NonEmptyList a) (p: a → Bool) (x: a)
    (member: x ∈ xs)
    (holds: p x = True):
    xs.any p = True :=
  (Bool.orReads (p xs.head) (List.any xs.tail p)).backward
    (match member with
      | Inl same => Inl (rewrite same then holds)
      | Inr inTail => Inr (List.anyOfMem xs.tail p x holds inTail))

--| If every member satisfies the test, `all` is true.
theorem NonEmptyList.allOfMem ∀ (xs: NonEmptyList a) (p: a → Bool) (every: ∀ (x ∈ xs) => p x = True): xs.all p = True :=
  (Bool.andReads (p xs.head) (List.all xs.tail p)).backward (
    every xs.head (NonEmptyList.headMem xs),
    List.allOfAll p xs.tail (List.allOfMem (x => p x = True) xs.tail (x inTail => every x (Inr inTail)))
  )

--| `any` over a mapped list tests the composition.
theorem NonEmptyList.anyMap ∀ (xs: NonEmptyList a) (f: a → b) (p: b → Bool): (xs.map f).any p = xs.any (x => p (f x)) :=
  match p (f xs.head) with
    | True => byComputing
    | False => List.anyMap xs.tail p f

--| `reverse` with `map` and sums.

--| `reverseOnto` adds the sums of its two parts.
theorem NonEmptyList.sumByReverseOnto ∀ (acc: NonEmptyList a) (ys: List a) (f: a → Nat):
    (NonEmptyList.reverseOnto acc ys).sumBy f = acc.sumBy f + List.sumBy ys f :=
  match ys with
    | [] => arithmetic
    | [y, ..rest] =>
      arithmetic [
        NonEmptyList.sumByReverseOnto [y, acc.head, ..acc.tail] rest f,
        NonEmptyList.sumByHead [y, acc.head, ..acc.tail] f,
        List.sumByCons rest y f
      ]

--| Reversing keeps the sum.
theorem NonEmptyList.sumByReverse ∀ (xs: NonEmptyList a) (f: a → Nat): xs.reverse.sumBy f = xs.sumBy f :=
  arithmetic [NonEmptyList.sumByReverseOnto [xs.head] xs.tail f, NonEmptyList.sumByHead xs f]

--| `map` goes through `reverseOnto`.
theorem NonEmptyList.mapReverseOnto ∀ (acc: NonEmptyList a) (ys: List a) (f: a → b):
    (NonEmptyList.reverseOnto acc ys).map f = NonEmptyList.reverseOnto (acc.map f) (List.map ys f) :=
  match ys with
    | [] => byComputing
    | [y, ..rest] => NonEmptyList.mapReverseOnto [y, acc.head, ..acc.tail] rest f

--| `map` and `reverse` commute.
theorem NonEmptyList.mapReverse ∀ (xs: NonEmptyList a) (f: a → b): xs.reverse.map f = (xs.map f).reverse :=
  NonEmptyList.mapReverseOnto [xs.head] xs.tail f

--| `reverse` again, `append`, and the lemmas stated by going through `List`'s.

--| Reversing twice gives the list back.
theorem NonEmptyList.reverseReverse ∀ (xs: NonEmptyList a): xs.reverse.reverse = xs :=
  NonEmptyList.toListInjective xs.reverse.reverse xs
    (calc xs.reverse.reverse.toList
      _ = List.reverse xs.reverse.toList := NonEmptyList.reverseToList xs.reverse
      _ = List.reverse (List.reverse xs.toList) := Eq.cong List.reverse (NonEmptyList.reverseToList xs)
      _ = xs.toList := List.reverseReverse xs.toList)

--| Reversing an `append` appends the reverses, in the opposite order.
theorem NonEmptyList.reverseAppend ∀ (xs ys: NonEmptyList a): (xs.append ys).reverse = ys.reverse.append xs.reverse :=
  NonEmptyList.toListInjective
    (xs.append ys).reverse
    (ys.reverse.append xs.reverse)
    (calc (xs.append ys).reverse.toList
      _ = List.reverse (xs.append ys).toList := NonEmptyList.reverseToList (xs.append ys)
      _ = List.reverse (List.append xs.toList ys.toList) := Eq.cong List.reverse (NonEmptyList.appendToList xs ys)
      _ = List.append (List.reverse ys.toList) (List.reverse xs.toList) := List.reverseAppend xs.toList ys.toList
      _ = List.append ys.reverse.toList (List.reverse xs.toList) :=
        Eq.cong (l => List.append l (List.reverse xs.toList)) (NonEmptyList.reverseToList ys).flipped
      _ = List.append ys.reverse.toList xs.reverse.toList :=
        Eq.cong (l => List.append ys.reverse.toList l) (NonEmptyList.reverseToList xs).flipped
      _ = (ys.reverse.append xs.reverse).toList := (NonEmptyList.appendToList ys.reverse xs.reverse).flipped)

--| `any` and `all` over `append`, `map` and `filter`.

--| `append` has a member that passes if either list does.
theorem NonEmptyList.anyAppend ∀ (xs ys: NonEmptyList a) (p: a → Bool): (xs.append ys).any p = (xs.any p ∨ ys.any p) :=
  rewrite NonEmptyList.anyToList (xs.append ys) p,
      NonEmptyList.appendToList xs ys,
      NonEmptyList.anyToList xs p,
      NonEmptyList.anyToList ys p then
    List.anyAppend xs.toList ys.toList p

--| Every element of `append` passes if every element of both lists does, and only then.
theorem NonEmptyList.allAppendBool ∀ (xs ys: NonEmptyList a) (p: a → Bool):
    (xs.append ys).all p = (xs.all p ∧ ys.all p) :=
  rewrite NonEmptyList.allToList (xs.append ys) p,
      NonEmptyList.appendToList xs ys,
      NonEmptyList.allToList xs p,
      NonEmptyList.allToList ys p then
    List.allAppendBool xs.toList ys.toList p

--| `all` over a mapped list tests the composition.
theorem NonEmptyList.allMapBool ∀ (xs: NonEmptyList a) (f: a → b) (p: b → Bool):
    (xs.map f).all p = xs.all (x => p (f x)) :=
  match p (f xs.head) with
    | True => List.allMapBool xs.tail p f
    | False => byComputing

--| Dropping the elements that fail `q`, when only elements that pass `q` can pass `p`, doesn't change `any p`.
theorem NonEmptyList.anyFilter ∀ (xs: NonEmptyList a) (p q: a → Bool)
    (h: ∀ (x: a) => p x = True → q x = True):
    List.any (xs.filter q) p = xs.any p :=
  rewrite NonEmptyList.filterToList xs q, NonEmptyList.anyToList xs p then List.anyFilter xs.toList p q h

--| Counting and filtering.

--| `append` adds the counts.
theorem NonEmptyList.countAppend ∀ (xs ys: NonEmptyList a) (p: a → Bool):
    (xs.append ys).count p = xs.count p + ys.count p :=
  rewrite NonEmptyList.countToList (xs.append ys) p,
      NonEmptyList.appendToList xs ys,
      NonEmptyList.countToList xs p,
      NonEmptyList.countToList ys p then
    List.countAppend xs.toList ys.toList p

--| Filtering twice is filtering once by both tests.
theorem NonEmptyList.filterFilter ∀ (xs: NonEmptyList a) (p q: a → Bool):
    List.filter (xs.filter p) q = xs.filter (x => p x ∧ q x) :=
  rewrite NonEmptyList.filterToList xs p, NonEmptyList.filterToList xs (x => p x ∧ q x) then
    List.filterFilter p q xs.toList

--| Indexing `append`, and `zip`.

--| An index of `append` is the first list's element, else the second's, counting on from the end of the first.
theorem NonEmptyList.getAppend ∀ (xs ys: NonEmptyList a) (k: Nat):
    (xs.append ys).get k = Option.orElse (xs.get k) (ys.get (k - xs.length)) :=
  match k with
    | Zero => byComputing
    | Succ k =>
      Eq.trans
        (List.getAppend xs.tail ys.toList k)
        (Eq.cong
          (o => Option.orElse (List.get xs.tail k) o)
          (NonEmptyList.getToList ys (k - List.length xs.tail)).flipped)

--| `zip` has the pairs where both lists have an element.
theorem NonEmptyList.getZip ∀ (xs: NonEmptyList a) (ys: NonEmptyList b) (k: Nat):
    (xs.zip ys).get k = Option.map2 MkPair (xs.get k) (ys.get k) :=
  match k with
    | Zero => byComputing
    | Succ k => List.getZip xs.tail ys.tail k

--| `zip` is as long as the shorter list.
theorem NonEmptyList.lengthZip ∀ (xs: NonEmptyList a) (ys: NonEmptyList b):
    (xs.zip ys).length = Nat.min xs.length ys.length :=
  arithmetic [List.lengthZip xs.tail ys.tail]

--| Each half of a pair in `zip` is a member of its list.
theorem NonEmptyList.memZip ∀ (xs: NonEmptyList a) (ys: NonEmptyList b) (pair: (a, b))
    (m: pair ∈ xs.zip ys):
    (pair.fst ∈ xs) ∧ (pair.snd ∈ ys) :=
  match m with
    | Inl same => (Inl (Eq.cong (.fst) same), Inl (Eq.cong (.snd) same))
    | Inr inTail =>
      let (left, right) := List.memZip pair xs.tail ys.tail inTail
      (Inr left, Inr right)

--| Membership of `flatten` and `sort`, and `maxBy` and `minBy`.

--| A member of a flattened list is a member of one of its lists, and conversely.
--| Proof: `flatten` is `flatMap toList` on `toList` ([`NonEmptyList.flattenToList`]), so `List.memFlatMap` applies,
--| and each membership moves between a `NonEmptyList` and its `toList` by [`NonEmptyList.memToList`].
theorem NonEmptyList.memFlatten ∀ (x: a) (xss: NonEmptyList (NonEmptyList a)):
    x ∈ xss.flatten ↔ ∃ (xs ∈ xss) => x ∈ xs :=
  {
    forward = m =>
      let inFlat: x ∈ xss.flatMap NonEmptyList.toList :=
        J (l e => x ∈ l) ((NonEmptyList.memToList x xss.flatten).forward m) (NonEmptyList.flattenToList xss)
      Exists.elim ((List.memFlatMap [f := NonEmptyList.toList] [xs := xss.toList]).forward inFlat) (xs found =>
        Witness xs
          (Both
            ((NonEmptyList.memToList xs xss).backward found.left)
            ((NonEmptyList.memToList x xs).backward found.right))),
    backward = found =>
      let inFlat: x ∈ xss.flatMap NonEmptyList.toList :=
        (List.memFlatMap [f := NonEmptyList.toList] [xs := xss.toList]).backward
          (Exists.elim found (xs both =>
            Witness xs
              (Both
                ((NonEmptyList.memToList xs xss).forward both.left)
                ((NonEmptyList.memToList x xs).forward both.right))))
      (NonEmptyList.memToList x xss.flatten).backward (J (l e => x ∈ l) inFlat (NonEmptyList.flattenToList xss).flipped)
  }

--| A flattened list's sum is the sum of its lists' sums.
theorem NonEmptyList.sumByFlatten ∀ (xss: NonEmptyList (NonEmptyList a)) (f: a → Nat):
    xss.flatten.sumBy f = xss.sumBy (xs => xs.sumBy f) :=
  arithmetic [
    NonEmptyList.sumByHead xss.flatten f,
    NonEmptyList.sumByHead xss (.sumBy f),
    NonEmptyList.sumByHead xss.head f,
    List.sumByAppend xss.head.tail (xss.tail.flatMap NonEmptyList.toList) f,
    List.sumByFlatMap xss.tail f NonEmptyList.toList
  ]

--| Sorting keeps the members: a member of the sorted list is a member of the original, and conversely.
theorem NonEmptyList.memSort ∀ [auto ord: Ord a] (x: a) (xs: NonEmptyList a): x ∈ xs.sort ↔ x ∈ xs := {
  forward = m =>
    (NonEmptyList.memToList x xs).backward
      (List.memPermElim xs.sort.toList xs.toList
        (NonEmptyList.sortPerm xs)
        x
        ((NonEmptyList.memToList x xs.sort).forward m)),
  backward = m =>
    (NonEmptyList.memToList x xs.sort).backward
      (List.memPermElim xs.toList xs.sort.toList
        (List.permSym xs.sort.toList xs.toList (NonEmptyList.sortPerm xs))
        x
        ((NonEmptyList.memToList x xs).forward m))
}

--| `maxBy` returns one of the elements.
theorem NonEmptyList.maxByMem ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b): xs.maxBy f ∈ xs :=
  (NonEmptyList.memToList (xs.maxBy f) xs).backward
    (List.maxBySome xs.toList f (xs.maxBy f) (NonEmptyList.maxByToList xs f)).left

--| No element's key is above the key of `maxBy`'s result.
theorem NonEmptyList.maxByLe ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b) (x: a)
    (m: x ∈ xs):
    f x <= f (xs.maxBy f) :=
  (List.maxBySome xs.toList f (xs.maxBy f) (NonEmptyList.maxByToList xs f)).right x
    ((NonEmptyList.memToList x xs).forward m)

--| `minBy` returns one of the elements.
theorem NonEmptyList.minByMem ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b): xs.minBy f ∈ xs :=
  (NonEmptyList.memToList (xs.minBy f) xs).backward
    (List.minBySome xs.toList f (xs.minBy f) (NonEmptyList.minByToList xs f)).left

--| No element's key is below the key of `minBy`'s result.
theorem NonEmptyList.minByLe ∀ [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b) (x: a)
    (m: x ∈ xs):
    f (xs.minBy f) <= f x :=
  (List.minBySome xs.toList f (xs.minBy f) (NonEmptyList.minByToList xs f)).right x
    ((NonEmptyList.memToList x xs).forward m)

--| Taking, dropping, indexing, `map` and `zipWith`.

--| A member of the first `n` elements is a member of the list.
theorem NonEmptyList.memTake ∀ (xs: NonEmptyList a) (x: a) (n: Nat) (m: x ∈ xs.take n): x ∈ xs := match n, m with
  | Zero, m => m.impossible
  | Succ n, Inl same => Inl same
  | Succ n, Inr inTail => Inr (List.memTake xs.tail x n inTail)

--| A member of what is left after dropping `n` elements is a member of the list.
theorem NonEmptyList.memDrop ∀ (xs: NonEmptyList a) (x: a) (n: Nat) (m: x ∈ xs.drop n): x ∈ xs := match n with
  | Zero => (NonEmptyList.memToList x xs).backward m
  | Succ n => Inr (List.memDrop xs.tail x n m)

--| `withIndex` pairs `x` with `i` exactly when `x` is element `i`.
theorem NonEmptyList.memWithIndex ∀ (xs: NonEmptyList a) (i: Nat) (x: a): (i, x) ∈ xs.withIndex ↔ xs.get i = Some x := {
  forward = m =>
    let inList: (i, x) ∈ List.withIndex xs.toList :=
      J (l e => (i, x) ∈ l) ((NonEmptyList.memToList (i, x) xs.withIndex).forward m) (NonEmptyList.withIndexToList xs)
    Eq.trans (NonEmptyList.getToList xs i) ((List.memWithIndex xs.toList i x).forward inList),
  backward = found =>
    let inList: (i, x) ∈ List.withIndex xs.toList :=
      (List.memWithIndex xs.toList i x).backward (Eq.trans (NonEmptyList.getToList xs i).flipped found)
    (NonEmptyList.memToList (i, x) xs.withIndex).backward
      (J (l e => (i, x) ∈ l) inList (NonEmptyList.withIndexToList xs).flipped)
}

--| Mapping with the identity changes nothing.
theorem NonEmptyList.mapId ∀ (xs: NonEmptyList a): xs.map (x => x) = xs := rewrite List.mapId xs.tail

--| Mapping over zipped lists is zipping with `f` followed by the map.
theorem NonEmptyList.mapZipWith ∀ (xs: NonEmptyList a) (ys: NonEmptyList b) (f: a → b → c) (g: c → d):
    (xs.zipWith ys f).map g = xs.zipWith ys (x y => g (f x y)) :=
  rewrite List.mapZipWith f g xs.tail ys.tail

--| Maximum and minimum of `append`.

--| The largest of two lists put together is the larger of their largest elements.
--| Proof: `≤` both ways by antisymmetry. The left side is a member of one list, so is at most that list's maximum,
--| which is at most the right side; the right side is one of the two maxima, a member of the append.
theorem NonEmptyList.maximumAppend ∀ [auto ord: Ord a] (xs ys: NonEmptyList a):
    (xs.append ys).maximum = Ord.max xs.maximum ys.maximum :=
  Ord.leAntisymm _ _
    (match (NonEmptyList.memAppend (xs.append ys).maximum xs ys).forward (NonEmptyList.maximumMem (xs.append ys)) with
      | Inl inXs => Ord.leTrans _ _ _ (NonEmptyList.maximumLe xs _ inXs) (Ord.leMaxLeft xs.maximum ys.maximum)
      | Inr inYs => Ord.leTrans _ _ _ (NonEmptyList.maximumLe ys _ inYs) (Ord.leMaxRight xs.maximum ys.maximum))
    (match Ord.maxEither xs.maximum ys.maximum with
      | Inl isXs =>
        rewrite isXs then
          NonEmptyList.maximumLe
            (xs.append ys)
            xs.maximum
            ((NonEmptyList.memAppend xs.maximum xs ys).backward (Inl (NonEmptyList.maximumMem xs)))
      | Inr isYs =>
        rewrite isYs then
          NonEmptyList.maximumLe
            (xs.append ys)
            ys.maximum
            ((NonEmptyList.memAppend ys.maximum xs ys).backward (Inr (NonEmptyList.maximumMem ys))))

--| The smallest of two lists put together is the smaller of their smallest elements.
--| Proof: as [`NonEmptyList.maximumAppend`], with the order reversed.
theorem NonEmptyList.minimumAppend ∀ [auto ord: Ord a] (xs ys: NonEmptyList a):
    (xs.append ys).minimum = Ord.min xs.minimum ys.minimum :=
  Ord.leAntisymm _ _
    (match Ord.minEither xs.minimum ys.minimum with
      | Inl isXs =>
        rewrite isXs then
          NonEmptyList.minimumLe
            (xs.append ys)
            xs.minimum
            ((NonEmptyList.memAppend xs.minimum xs ys).backward (Inl (NonEmptyList.minimumMem xs)))
      | Inr isYs =>
        rewrite isYs then
          NonEmptyList.minimumLe
            (xs.append ys)
            ys.minimum
            ((NonEmptyList.memAppend ys.minimum xs ys).backward (Inr (NonEmptyList.minimumMem ys))))
    (match (NonEmptyList.memAppend (xs.append ys).minimum xs ys).forward (NonEmptyList.minimumMem (xs.append ys)) with
      | Inl inXs => Ord.leTrans _ _ _ (Ord.minLeLeft xs.minimum ys.minimum) (NonEmptyList.minimumLe xs _ inXs)
      | Inr inYs => Ord.leTrans _ _ _ (Ord.minLeRight xs.minimum ys.minimum) (NonEmptyList.minimumLe ys _ inYs))
