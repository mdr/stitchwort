--| `NonEmptyList a`: a list with at least one element, as a first element
--| and the rest, `{ head = 1, tail = [2, 3] }`. Where `List` returns an
--| `Option` (`List.maximum`, `List.last`, …) the `NonEmptyList` function
--| returns the value, and the ones that keep a list non-empty (`map`, `zip`,
--| `sort`, `reverse`, `append`) return a `NonEmptyList` again.
--|
--| Each function has the name of its `List` twin, and its lemmas are stated
--| on the `NonEmptyList` itself, as `List`'s are (Lemmas.sw). Each also has a
--| lemma saying it is that twin on `toList` (`NonEmptyList.maximumToList`:
--| `xs.toList.maximum` is `Some xs.maximum`). `toList` is
--| `[xs.head, ..xs.tail]`, a `Cons` for every `xs`, which is why most of those
--| lemmas are `byComputing`. There are no coercions: `xs.toList` goes back to a
--| `List`, and `ys.toNonEmpty` (given a proof that `ys ≠ []`, found by `auto`)
--| or `ys.nonEmpty` (an `Option`) goes forward.
--|
--| `++` is `List`'s and `Text`'s only, so the joins are `append` (two
--| `NonEmptyList`s), `appendList` and `prependList`.
-- docs/proposals/non-empty-lists.md

import Std (Eq)

--| The number of elements, at least one ([`NonEmptyList.lengthPos`]): the length of `toList` ([`NonEmptyList.lengthToList`]).
def NonEmptyList.length (xs: NonEmptyList a): Nat := Succ (List.length xs.tail)

--| How many elements satisfy `p`, at most the length; `p` may perform
--| abilities, which run in list order ([`NonEmptyList.countToList`]).
def NonEmptyList.count (xs: NonEmptyList a) (p: a → {e} Bool): {e} Nat :=
  let first := p xs.head
  Nat.succIf (List.count xs.tail p) first

--| The sum of `f` over the elements ([`NonEmptyList.sumByToList`]). `f` may
--| perform abilities, which run in list order.
def NonEmptyList.sumBy [auto add: Add b] (xs: NonEmptyList a) (f: a → {e} b): {e} b :=
  let first := Add.zero + f xs.head
  List.foldLeft xs.tail first (acc x => acc + f x)

--| Sums over the same elements agree when the functions agree on each.
theorem NonEmptyList.sumByCongMem ∀ [auto add: Add b] (xs: NonEmptyList a) (f g: a → b)
    (agree: ∀ (x ∈ xs) => f x = g x):
    xs.sumBy f = xs.sumBy g :=
  let headSame := agree xs.head (Inl byComputing)
  let tailSame :=
    List.foldLeftCongMem xs.tail (Add.zero + g xs.head) (acc x => acc + f x) (acc x => acc + g x) (acc x m =>
      Eq.cong (value => acc + value) (agree x (Inr m)))
  Eq.trans (Eq.cong (value => List.foldLeft xs.tail (Add.zero + value) (acc x => acc + f x)) headSame) tailSame

--| The product of `f` over the elements ([`NonEmptyList.productByToList`]).
--| `f` may perform abilities, which run in list order.
def NonEmptyList.productBy [auto mul: Mul b] (xs: NonEmptyList a) (f: a → {e} b): {e} b :=
  let first := Mul.one * f xs.head
  List.foldLeft xs.tail first (acc x => acc * f x)

--| Products over the same elements agree when the functions agree on each.
theorem NonEmptyList.productByCongMem ∀ [auto mul: Mul b] (xs: NonEmptyList a) (f g: a → b)
    (agree: ∀ (x ∈ xs) => f x = g x):
    xs.productBy f = xs.productBy g :=
  let headSame := agree xs.head (Inl byComputing)
  let tailSame :=
    List.foldLeftCongMem xs.tail (Mul.one * g xs.head) (acc x => acc * f x) (acc x => acc * g x) (acc x m =>
      Eq.cong (value => acc * value) (agree x (Inr m)))
  Eq.trans (Eq.cong (value => List.foldLeft xs.tail (Mul.one * value) (acc x => acc * f x)) headSame) tailSame

--| The sum of the elements ([`NonEmptyList.sumToList`]).
def NonEmptyList.sum [auto add: Add a] (xs: NonEmptyList a): a := List.foldLeft xs.tail (Add.zero + xs.head) Add.add

--| The product of the elements ([`NonEmptyList.productToList`]).
def NonEmptyList.product [auto mul: Mul a] (xs: NonEmptyList a): a := List.foldLeft xs.tail (Mul.one * xs.head) Mul.mul

--| Left fold, from `initial` through the elements in order ([`NonEmptyList.foldLeftToList`]).
--| `f` may perform abilities, which run in list order.
def NonEmptyList.foldLeft (xs: NonEmptyList a) (initial: b) (f: b → a → {e} b): {e} b :=
  let first := f initial xs.head
  List.foldLeft xs.tail first f

--| Right fold, from `initial` through the elements last first ([`NonEmptyList.foldRightToList`]).
--| `f` may perform abilities, which run last element first.
def NonEmptyList.foldRight (xs: NonEmptyList a) (initial: b) (f: a → b → {e} b): {e} b :=
  let rest := List.foldRight xs.tail initial f
  f xs.head rest

--| Combines the elements left to right, starting from the first: `[x, y, z].reduce f` is
--| `f (f x y) z`. Where `List` has no first element to start from and
--| `foldLeft` needs a made-up one, this is total: `people.map .answers |> .reduce Set.intersect`.
def NonEmptyList.reduce (xs: NonEmptyList a) (f: a → a → {e} a): {e} a := List.foldLeft xs.tail xs.head f

--| The last element ([`NonEmptyList.lastToList`]).
def NonEmptyList.last (xs: NonEmptyList a): a := NonEmptyList.lastFrom xs.head xs.tail

--| The last of `x` followed by `rest`.
@[noReceiver]
def NonEmptyList.lastFrom (x: a) (xs: List a): a := xs.foldLeft x (_ y => y)

--| The element when there is exactly one, else `None` ([`NonEmptyList.onlyToList`],
--| [`NonEmptyList.onlySome`]); the twin of [`List.only`].
def NonEmptyList.only (xs: NonEmptyList a): Option a := match xs.tail with
  | [] => Some xs.head
  | [_, .._] => None

--| All but the last element (empty for one element).
def NonEmptyList.init (xs: NonEmptyList a): List a := List.init xs.toList

--| The element at `index`, counting from 0, or `None` past the end
--| ([`NonEmptyList.getToList`]).
def NonEmptyList.get (xs: NonEmptyList a) (index: Nat): Option a := match index with
  | Zero => Some xs.head
  | Succ i => List.get xs.tail i

--| The element at `index`, or `fallback` past the end ([`NonEmptyList.getOrToList`]).
def NonEmptyList.getOr (xs: NonEmptyList a) (index: Nat) (fallback: a): a := match index with
  | Zero => xs.head
  | Succ i => List.getOr xs.tail i fallback

--| The largest element by the type's `Ord`: `Some xs.maximum` is `xs.toList.maximum` ([`NonEmptyList.maximumToList`]). It folds with `Ord.max`, which `arithmetic` can't read; for numbers, [`NonEmptyList.maximumNat`] restates it with `Nat.max`.
def NonEmptyList.maximum [auto ord: Ord a] (xs: NonEmptyList a): a := List.foldLeft xs.tail xs.head Ord.max

--| The smallest element by the type's `Ord`: `Some xs.minimum` is `xs.toList.minimum` ([`NonEmptyList.minimumToList`]). It folds with `Ord.min`, which `arithmetic` can't read; for numbers, [`NonEmptyList.minimumNat`] restates it with `Nat.min`.
def NonEmptyList.minimum [auto ord: Ord a] (xs: NonEmptyList a): a := List.foldLeft xs.tail xs.head Ord.min

--| The element with the largest key; on a tie the FIRST one wins, as for
--| `List.maxBy` ([`NonEmptyList.maxByToList`]).
def NonEmptyList.maxBy [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b): a :=
  List.foldLeft xs.tail xs.head (best y => List.maxByStep f best y)

--| The element with the smallest key; on a tie the FIRST one wins, as for
--| `List.minBy` ([`NonEmptyList.minByToList`]).
def NonEmptyList.minBy [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b): a :=
  List.foldLeft xs.tail xs.head (best y => List.minByStep f best y)

--| The largest value of `f` over the elements ([`NonEmptyList.maximumOfToList`]).
def NonEmptyList.maximumOf [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b): b :=
  NonEmptyList.maximum (NonEmptyList.map xs f)

--| The smallest value of `f` over the elements ([`NonEmptyList.minimumOfToList`]).
def NonEmptyList.minimumOf [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b): b :=
  NonEmptyList.minimum (NonEmptyList.map xs f)

--| One step of `NonEmptyList.minMaxOf`: the smallest and largest key so far,
--| widened by the key of `x`.
def NonEmptyList.minMaxStep [auto ord: Ord b] (f: a → b) (bounds: Pair b b) (x: a): Pair b b :=
  MkPair (Ord.min bounds.fst (f x)) (Ord.max bounds.snd (f x))

--| The smallest and largest value of `f` over the elements, as a `Pair`
--| (`std`'s two-result type, as for `List.span`) with the smallest first, found
--| in one pass over the list: `(xs.minMaxOf f).fst` is `xs.minimumOf f` and
--| `.snd` is `xs.maximumOf f` ([`NonEmptyList.minMaxOfFst`],
--| [`NonEmptyList.minMaxOfSnd`]).
def NonEmptyList.minMaxOf [auto ord: Ord b] (xs: NonEmptyList a) (f: a → b): Pair b b :=
  List.foldLeft xs.tail (MkPair (f xs.head) (f xs.head)) (NonEmptyList.minMaxStep f)

--| `f` on every element, in order; `f` may perform abilities ([`NonEmptyList.mapToList`]).
def NonEmptyList.map (xs: NonEmptyList a) (f: a → {e} b): {e} NonEmptyList b :=
  let first := f xs.head
  { head = first, tail = List.map xs.tail f }

--| `map` agrees when the functions agree on the members.
theorem NonEmptyList.mapCongMem ∀ (xs: NonEmptyList a) (f g: a → b)
    (agree: ∀ (x: a) => NonEmptyList.Mem x xs → f x = g x):
    xs.map f = xs.map g :=
  let headSame := agree xs.head (Inl byComputing)
  let tailSame := List.mapCongMem xs.tail f g (x m => agree x (Inr m))
  rewrite headSame, tailSame

--| `f` on every element, joined ([`NonEmptyList.flatMapToList`]). `f` may
--| perform abilities, which run in list order.
def NonEmptyList.flatMap (xs: NonEmptyList a) (f: a → {e} List b): {e} List b :=
  let first := f xs.head
  List.append first (List.flatMap xs.tail f)

--| The elements of two lists paired up, up to the shorter one's length ([`NonEmptyList.zipToList`]).
def NonEmptyList.zip (xs: NonEmptyList a) (ys: NonEmptyList b): NonEmptyList (Pair a b) :=
  { head = MkPair xs.head ys.head, tail = List.zip xs.tail ys.tail }

--| The elements of two lists combined with `f`, up to the shorter one's length ([`NonEmptyList.zipWithToList`]).
def NonEmptyList.zipWith (xs: NonEmptyList a) (ys: NonEmptyList b) (f: a → b → c): NonEmptyList c :=
  { head = f xs.head ys.head, tail = List.zipWith xs.tail ys.tail f }

--| Adds the elements of `acc` to `rest`, last first, for [`NonEmptyList.reverse`].
@[noReceiver]
@[allow "fold"] -- `NonEmptyList.Time` proves bounds on its `.time` cost function, which a fold doesn't have
def NonEmptyList.reverseOnto (acc: NonEmptyList a): (xs: List a) → NonEmptyList a
  | [] => acc
  | [y, ..ys] => NonEmptyList.reverseOnto [y, acc.head, ..acc.tail] ys

--| The elements in the opposite order ([`NonEmptyList.reverseToList`]).
def NonEmptyList.reverse (xs: NonEmptyList a): NonEmptyList a := NonEmptyList.reverseOnto [xs.head] xs.tail

--| `xs` then `ys` ([`NonEmptyList.appendToList`]).
def NonEmptyList.append (xs ys: NonEmptyList a): NonEmptyList a :=
  { head = xs.head, tail = List.append xs.tail ys.toList }

theorem NonEmptyList.appendToList ∀ (xs ys: NonEmptyList a): (xs.append ys).toList = List.append xs.toList ys.toList :=
  byComputing

--| `xs` then the elements of a plain list ([`NonEmptyList.appendListToList`]).
def NonEmptyList.appendList (xs: NonEmptyList a) (ys: List a): NonEmptyList a :=
  { head = xs.head, tail = List.append xs.tail ys }

--| `xs` with each occurrence of `pattern` replaced by `replacement`, found
--| left to right without overlapping, as [`List.replace`] does; never empty,
--| since `replacement` isn't ([`NonEmptyList.replaceToList`]).
def NonEmptyList.replace [auto eq: DecEq a] (xs pattern replacement: NonEmptyList a): NonEmptyList a :=
  if xs.startsWith pattern.toList then
    replacement.appendList (List.replace (xs.tail.drop pattern.tail.length) pattern.toList replacement.toList)
  else { head = xs.head, tail = List.replace xs.tail pattern.toList replacement.toList }

--| The lists one after another ([`NonEmptyList.flattenToList`]):
--| `{ head = [1, 2], tail = [[3]] }` flattens to `[1, 2, 3]`.
def NonEmptyList.flatten (xss: NonEmptyList (NonEmptyList a)): NonEmptyList a :=
  xss.head.appendList (xss.tail.flatMap .toList)

--| A plain list, then `xs` ([`NonEmptyList.prependListToList`]).
@[noReceiver]
def NonEmptyList.prependList (prefix: List a) (xs: NonEmptyList a): NonEmptyList a := match prefix with
  | [] => xs
  | [y, ..rest] => { head = y, tail = List.append rest xs.toList }

--| The elements satisfying `p`, in order: a `List`, since there may be none ([`NonEmptyList.filterToList`]).
def NonEmptyList.filter (xs: NonEmptyList a) (p: a → {e} Bool): {e} List a :=
  let keep := p xs.head
  List.filterStep xs.head (List.filter xs.tail p) keep

--| `f` on every element, keeping the `Some`s, in order: a `List`, since there may be none ([`NonEmptyList.filterMapToList`]).
def NonEmptyList.filterMap (xs: NonEmptyList a) (f: a → {e} Option b): {e} List b :=
  let first := f xs.head
  List.consSome first (List.filterMap xs.tail f)

--| The first `count` elements: a `List`, since `count` may be 0 ([`NonEmptyList.takeToList`]).
def NonEmptyList.take (xs: NonEmptyList a) (count: Nat): List a := match count with
  | Zero => []
  | Succ n => [xs.head, ..List.take xs.tail n]

--| All but the first `count` elements: a `List`, since there may be none left ([`NonEmptyList.dropToList`]).
def NonEmptyList.drop (xs: NonEmptyList a) (count: Nat): List a := match count with
  | Zero => xs.toList
  | Succ n => List.drop xs.tail n

--| Drops each element equal to the one just before it, as `List.dedupAdjacent`
--| (only adjacent repeats: it removes every repeat only from a sorted list).
--| The first element always stays, so the result is a `NonEmptyList`
--| ([`NonEmptyList.dedupAdjacentToList`]).
def NonEmptyList.dedupAdjacent [auto eq: DecEq a] (xs: NonEmptyList a): NonEmptyList a :=
  { head = xs.head, tail = List.dedupAdjacentAfter xs.head xs.tail }

--| Pairs each element with its position, counting from 0, the position first,
--| as `List.withIndex` ([`NonEmptyList.withIndexToList`]).
def NonEmptyList.withIndex (xs: NonEmptyList a): NonEmptyList (Pair Nat a) :=
  { head = MkPair 0 xs.head, tail = List.withIndexFrom 1 xs.tail }

--| `f` of each element's index and the element, as `List.mapWithIndex`; `f` may
--| perform abilities, which run in list order ([`NonEmptyList.mapWithIndexToList`]).
def NonEmptyList.mapWithIndex (xs: NonEmptyList a) (f: Nat → a → {e} b): {e} NonEmptyList b :=
  NonEmptyList.map xs.withIndex (pair => f pair.fst pair.snd)

--| The first `Some` that `f` gives, as `List.findMap`; `f` isn't called after it ([`NonEmptyList.findMapToList`]).
def NonEmptyList.findMap (xs: NonEmptyList a) (f: a → {e} Option b): {e} Option b :=
  List.findMapStep (f xs.head) (() => List.findMap xs.tail f)

--| The first element that satisfies `p`, or `None`; `p` isn't called after it
--| ([`NonEmptyList.findToList`], [`NonEmptyList.findNone`]).
def NonEmptyList.find (xs: NonEmptyList a) (p: a → {e} Bool): {e} Option a :=
  if p xs.head then Some xs.head else List.find xs.tail p

--| The index of the first element that satisfies `p`, counting from 0
--| ([`NonEmptyList.findIndexToList`]).
def NonEmptyList.findIndex (xs: NonEmptyList a) (p: a → Bool): Option Nat := List.findIndex xs.toList p

--| The index of the first element equal to `x`, or the length when there is none, as
--| `List.indexOf` ([`NonEmptyList.indexOfToList`]).
def NonEmptyList.indexOf [auto eq: DecEq a] (xs: NonEmptyList a) (x: a): Nat := List.indexOf xs.toList x

--| The elements that pass `p` and those that don't, each in order: two `List`s, since either may be empty
--| ([`NonEmptyList.partitionToList`]). `p` may perform abilities, which run in list order.
def NonEmptyList.partition (xs: NonEmptyList a) (p: a → {e} Bool): {e} Pair (List a) (List a) :=
  List.partition xs.toList p

--| The longest prefix whose elements all pass `p`: a `List`, since the first element may fail
--| ([`NonEmptyList.takeWhileToList`]).
def NonEmptyList.takeWhile (xs: NonEmptyList a) (p: a → {e} Bool): {e} List a := List.takeWhile xs.toList p

--| What is left after [`NonEmptyList.takeWhile`]: a `List`, since every element may pass
--| ([`NonEmptyList.dropWhileToList`]).
def NonEmptyList.dropWhile (xs: NonEmptyList a) (p: a → Bool): List a := List.dropWhile xs.toList p

--| The prefix whose elements all pass `p` and the rest, as `List.span` ([`NonEmptyList.spanToList`]).
def NonEmptyList.span (xs: NonEmptyList a) (p: a → {e} Bool): {e} Pair (List a) (List a) := List.span xs.toList p

--| The first `count` elements and the rest, as `List.splitAt` ([`NonEmptyList.splitAtToList`]).
def NonEmptyList.splitAt (xs: NonEmptyList a) (count: Nat): Pair (List a) (List a) := List.splitAt xs.toList count

--| The last `count` elements: a `List`, since `count` may be 0 ([`NonEmptyList.takeRightToList`]).
def NonEmptyList.takeRight (xs: NonEmptyList a) (count: Nat): List a := List.takeRight xs.toList count

--| All but the last `count` elements: a `List`, since there may be none left ([`NonEmptyList.dropRightToList`]).
def NonEmptyList.dropRight (xs: NonEmptyList a) (count: Nat): List a := List.dropRight xs.toList count

--| The texts with `separator` between them, as `Text.join` ([`NonEmptyList.joinToList`]).
def NonEmptyList.join (texts: NonEmptyList Text) (separator: Char): Text := Text.join texts.toList separator

--| The texts with a `Text` separator between them, as `List.joinWith` ([`NonEmptyList.joinWithToList`]).
def NonEmptyList.joinWith (texts: NonEmptyList Text) (separator: Text): Text := Text.joinWith texts.toList separator

--| The lists end to end, as `List.concat` ([`NonEmptyList.concatToList`]): a `List`, since they may all be empty.
def NonEmptyList.concat (xss: NonEmptyList (List a)): List a := List.concat xss.toList

--| Whether the elements begin with `prefix`, as `List.startsWith` ([`NonEmptyList.startsWithToList`]).
def NonEmptyList.startsWith [auto eq: DecEq a] (xs: NonEmptyList a) (prefix: List a): Bool :=
  List.startsWith xs.toList prefix

--| The elements in pieces of `size`, the last one shorter if need be, as `List.chunksOf`
--| ([`NonEmptyList.chunksOfToList`]).
def NonEmptyList.chunksOf (xs: NonEmptyList a) (size: Nat): List (List a) := List.chunksOf xs.toList size

--| Every run of `size` neighbouring elements, as `List.windows` ([`NonEmptyList.windowsToList`]).
def NonEmptyList.windows (xs: NonEmptyList a) (size: Nat): List (List a) := List.windows xs.toList size

--| Sorting a `NonEmptyList` leaves a list with elements: the sorted list is as long as the original.
theorem NonEmptyList.sortByNotNil ∀ (xs: NonEmptyList a) (cmp: a → a → Ordering): List.sortBy xs.toList cmp ≠ [] :=
  sorted =>
    let same := List.permLength (List.sortBy xs.toList cmp) xs.toList (List.sortByPerm xs.toList cmp)
    let empty := rewrite sorted at same then same
    arithmetic

--| Sorts by a comparison; stable, as `List.sortBy`. The result has the same elements ([`NonEmptyList.sortByToList`]).
def NonEmptyList.sortBy (xs: NonEmptyList a) (cmp: a → a → Ordering): NonEmptyList a :=
  List.toNonEmpty (List.sortBy xs.toList cmp) [nonEmpty := NonEmptyList.sortByNotNil xs cmp]

--| Sorts into ascending order by the type's `Ord`, as `List.sort` ([`NonEmptyList.sortToList`]).
def NonEmptyList.sort [auto ord: Ord a] (xs: NonEmptyList a): NonEmptyList a := NonEmptyList.sortBy xs Ord.compare

--| Whether `x` is one of the elements, by its `DecEq` ([`NonEmptyList.containsToList`]).
def NonEmptyList.contains [auto eq: DecEq a] (xs: NonEmptyList a) (x: a): Bool := xs.head == x || x ∈ xs.tail

--| Whether `p` holds for some element ([`NonEmptyList.anyToList`]).
def NonEmptyList.any (xs: NonEmptyList a) (p: a → {e} Bool): {e} Bool := if p xs.head then True else List.any xs.tail p

--| Whether `p` holds for every element ([`NonEmptyList.allToList`]).
def NonEmptyList.all (xs: NonEmptyList a) (p: a → {e} Bool): {e} Bool := if p xs.head then List.all xs.tail p else False

--| `x` is one of the elements, as a proposition: the first, or one of the rest.
--| It is what `x ∈ xs.toList` says ([`NonEmptyList.memToList`]).
@[noReceiver]
def NonEmptyList.Mem (x: a) (xs: NonEmptyList a): Prop := xs.head = x ∨ x ∈ xs.tail

--| `xs.contains x` is `True` exactly when `x` is one of the elements: its
--| reading, as `List.contains`'s.
@[reading]
theorem NonEmptyList.containsMem ∀ [auto eq: DecEq a] (xs: NonEmptyList a) (x: a):
    (xs.contains x = True) ↔ NonEmptyList.Mem x xs :=
  {
    forward = found =>
      match (Bool.orReads (xs.head == x) (xs.tail.contains x)).forward found with
        | Inl same => Inl (Decidable.sound (DecEq.decide xs.head x) same)
        | Inr inTail => Inr ((List.memContains xs.tail x).forward inTail),
    backward = member =>
      (Bool.orReads (xs.head == x) (xs.tail.contains x)).backward
        (match member with
          | Inl same => Inl (Decidable.complete (DecEq.decide xs.head x) same)
          | Inr inTail => Inr ((List.memContains xs.tail x).backward inTail))
  }

--| `xs.contains x` is `False` exactly when `x` is not an element.
@[reading]
theorem NonEmptyList.containsReadsFalse ∀ [auto eq: DecEq a] (xs: NonEmptyList a) (x: a):
    (xs.contains x = False) ↔ ¬(NonEmptyList.Mem x xs) :=
  {
    forward = h member => Bool.falseNotTrue (Eq.trans h.flipped ((NonEmptyList.containsMem xs x).backward member)),
    backward = no =>
      match found: xs.contains x with
        | True => Void.impossible (no ((NonEmptyList.containsMem xs x).forward found))
        | False => byComputing
  }

--| `xs.any p` is true exactly when some element passes: its reading, as `List.any`'s.
@[reading]
theorem NonEmptyList.anyReads ∀ (xs: NonEmptyList a) (p: a → Bool): xs.any p ↔ ∃ (x ∈ xs) => p x := {
  forward = found =>
    match (Bool.orReads (p xs.head) (List.any xs.tail p)).forward found with
      | Inl atHead => Witness xs.head (Both (Inl byComputing) atHead)
      | Inr inTail => Exists.elim ((List.anyReads xs.tail p).forward inTail) (x there =>
        Witness x (Both (Inr there.left) there.right)),
  backward = found =>
    (Bool.orReads (p xs.head) (List.any xs.tail p)).backward
      (match found with
        | Witness x (Both (Inl same) passes) => Inl (rewrite same then passes)
        | Witness x (Both (Inr inTail) passes) =>
          Inr ((List.anyReads xs.tail p).backward (Witness x (Both inTail passes))))
}

--| `xs.any p` is false exactly when no element passes.
@[reading]
theorem NonEmptyList.anyReadsFalse ∀ (xs: NonEmptyList a) (p: a → Bool): xs.any p = False ↔ ∀ (x ∈ xs) => p x = False :=
  {
    forward = none x member =>
      let (atHead, inTail) := (Bool.orReadsFalse (p xs.head) (List.any xs.tail p)).forward none
      match member with
        | Inl same => rewrite <- same then atHead
        | Inr there => (List.anyReadsFalse xs.tail p).forward inTail x there,
    backward = every =>
      (Bool.orReadsFalse (p xs.head) (List.any xs.tail p)).backward (
        every xs.head (Inl byComputing),
        (List.anyReadsFalse xs.tail p).backward (x there => every x (Inr there))
      )
  }

--| `xs.all p` is true exactly when every element passes: its reading, as `List.all`'s.
@[reading]
theorem NonEmptyList.allReads ∀ (xs: NonEmptyList a) (p: a → Bool): xs.all p ↔ ∀ (x ∈ xs) => p x := {
  forward = holds x member =>
    let (atHead, inTail) := (Bool.andReads (p xs.head) (List.all xs.tail p)).forward holds
    match member with
      | Inl same => rewrite <- same then atHead
      | Inr there => (List.allReads xs.tail p).forward inTail x there,
  backward = every =>
    (Bool.andReads (p xs.head) (List.all xs.tail p)).backward (
      every xs.head (Inl byComputing),
      (List.allReads xs.tail p).backward (x there => every x (Inr there))
    )
}

--| `xs.all p` is false exactly when some element fails.
@[reading]
theorem NonEmptyList.allReadsFalse ∀ (xs: NonEmptyList a) (p: a → Bool): xs.all p = False ↔ ∃ (x ∈ xs) => p x = False :=
  {
    forward = failed =>
      match (Bool.andReadsFalse (p xs.head) (List.all xs.tail p)).forward failed with
        | Inl atHead => Witness xs.head (Both (Inl byComputing) atHead)
        | Inr inTail => Exists.elim ((List.allReadsFalse xs.tail p).forward inTail) (x there =>
          Witness x (Both (Inr there.left) there.right)),
    backward = found =>
      (Bool.andReadsFalse (p xs.head) (List.all xs.tail p)).backward
        (match found with
          | Witness x (Both (Inl same) fails) => Inl (rewrite same then fails)
          | Witness x (Both (Inr inTail) fails) =>
            Inr ((List.allReadsFalse xs.tail p).backward (Witness x (Both inTail fails))))
  }

--| Decides `x ∈ xs` from the element type's `DecEq`, so `x ∈ xs` is a
--| `Bool` where one is expected (`if x ∈ seen`) and `if h: x ∈ xs` names the
--| proof: `x` is the first element, or one of the rest.
-- Its type spells out `NonEmptyList.Mem`: `∈` there would make the type
-- mention the instance itself.
instance NonEmptyList.decMem [auto eq: DecEq a] (x: a) (xs: NonEmptyList a): Decidable (NonEmptyList.Mem x xs) := {
  holds = xs.contains x,
  sound = (NonEmptyList.containsMem xs x).forward,
  complete = (NonEmptyList.containsMem xs x).backward
}

test "NonEmptyList.decMem" :=
  2 ∈ NonEmptyList.cons 1 [2, 3] ∧ 1 ∈ NonEmptyList.singleton 1 ∧ 4 ∉ NonEmptyList.cons 1 [2, 3]

theorem NonEmptyList.compareToList ∀ [auto ord: Ord a] (xs ys: NonEmptyList a):
    Ord.compare xs ys = Ord.compare xs.toList ys.toList :=
  byComputing
