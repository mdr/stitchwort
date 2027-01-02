--| The list toolkit: `map`, `filter`, folds, sums, `zip`, `take`/`drop`, `get`,
--| `splitBy`, padding, transpose and the like, with the congruence lemmas that
--| `decreasing` and `rewrite` look up beside each function. The other lemmas are
--| in the other List lemma files, so a program that only calls these checks none
--| of them.

--| List toolkit. Every function is structurally recursive.
--|
--| The callbacks of `map`, `filter`, `foldLeft`, `foldRight`, `sumBy`,
--| `count`, `any`, `all`, `find`, `filterMap`, `findMap`, `takeWhile`,
--| `flatMap`, `partition`, `span`, `forEach` and `mapWithIndex` may perform abilities, such as `Fail`,
--| `Log` or `Partial`. Their types say so with `{e}`: in `p: a → {e} Bool`,
--| `e` is the callback's row, and the result `{e} List a` performs the same.
--| With a pure callback the row is empty and `{e} b` is `b`, so each is the
--| plain function: its lemmas are about that, and the backends compile it to
--| the same loop. The other callbacks (`zipWith`, `scanLeft`, the sorts, …)
--| must be pure. With an effectful callback:
--| - the effects run in list order, first element first (`foldRight`'s run
--|   last to first, as its definition reads);
--| - the callback is called at most once per element;
--| - `any`, `all`, `find`, `findMap`, `takeWhile` and `span` stop calling it
--|   once the answer is decided.
-- (docs/proposals/effect-polymorphism.md and effect-polymorphic-list.md)

--| `f` on each element, in order: as long as the list ([`List.lengthMap`]). `f` may perform abilities, such as `Fail`:
--| `xs.map Range.read` fails at the first element that isn't a range. With a
--| pure `f` the row is empty and `{e} b` is `b`, so this is the plain map: its
--| lemmas are proved by computation as before, and the backends compile it to
--| the same loop.
-- (docs/proposals/errors.md §3.4)
def List.map: (xs: List a) → (f: a → {e} b) → {e} List b
  | [], _ => []
  | [x, ..xs], f => [f x, ..List.map xs f]

--| `f` on each element, in order, for what it performs: `rows.forEach (row =>
--| Fail.ensure …)` checks every row, stopping at the first that fails.
@[tailrec]
def List.forEach: (xs: List a) → (f: a → {e} ()) → {e} ()
  | [], _ => ()
  | [x, ..xs], f =>
    f x
    List.forEach xs f

--| One step of `List.filter`: `x` in front of the filtered rest, or not.
-- A function of its own so the recursive call is written once: with an `if`
-- around it in both branches, a condition the checker can't decide (one on a
-- variable) keeps both branches, and the value doubles with every element.
@[noReceiver]
def List.filterStep (x: a) (rest: List a): (keep: Bool) → List a
  | True => [x, ..rest]
  | False => rest

--| The elements satisfying `p`, in order ([`List.memFilterElim`]; there are `List.count xs p` of them,
--| [`List.lengthFilter`]). `p` may perform abilities: it runs on
--| each element once, in list order (the `let` runs it before the rest of the
--| list is filtered), so a `Fail` reports the first bad element.
def List.filter: (xs: List a) → (p: a → {e} Bool) → {e} List a
  | [], _ => []
  | [x, ..xs], p =>
    let keep := p x
    List.filterStep x (List.filter xs p) keep

--| Left fold, tail-recursive: `List.foldLeft [x, y] initial f` is `f (f initial x) y`.
--| `f` may perform abilities, which run in list order.
@[tailrec]
def List.foldLeft: (xs: List a) → (initial: b) → (f: b → a → {e} b) → {e} b
  | [], initial, _ => initial
  | [x, ..xs], initial, f => List.foldLeft xs (f initial x) f

--| The loop `List.foldRight` runs as: a left fold over the reversed list, so
--| a long list doesn't run out of stack ([`List.foldRightLoopEq`]). Call
--| `List.foldRight`, which proofs compute through.
def List.foldRightLoop (xs: List a) (initial: b) (f: a → b → {e} b): {e} b :=
  List.foldLeft (List.reverseOnto xs []) initial (acc x => f x acc)

--| Right fold: `List.foldRight [x, y] initial f` is `f x (f y initial)`. `f`
--| may perform abilities, which run last element first, as the definition
--| reads: `f y initial` is computed before `f x …`. Proofs compute through
--| its cons case; the runtimes run it as [`List.foldRightLoop`], so it is
--| stack-safe on long lists.
def List.foldRight: (xs: List a) → (initial: b) → (f: a → b → {e} b) → {e} b
  | [], initial, _ => initial
  | [x, ..rest], initial, f =>
    let later := List.foldRight rest initial f
    f x later

theorem List.foldLeftReverseOnto ∀ (xs acc: List a) (z: b) (f: a → b → b):
    List.foldLeft (List.reverseOnto xs acc) z (r x => f x r)
      = List.foldLeft acc (List.foldLeft (List.reverseOnto xs []) z (r x => f x r)) (r x => f x r) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Eq.trans
        (List.foldLeftReverseOnto xs [x, ..acc] z f)
        (Eq.flipped (Eq.cong (r => List.foldLeft acc r (r2 y => f y r2)) (List.foldLeftReverseOnto xs [x] z f)))

--| The loop the runtimes run for `List.foldRight` folds the same.
theorem List.foldRightLoopEq ∀ (xs: List a) (z: b) (f: a → b → b): List.foldRightLoop xs z f = List.foldRight xs z f :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => Eq.trans (List.foldLeftReverseOnto xs [x] z f) (Eq.cong (f x) (List.foldRightLoopEq xs z f))

--| The step of the right fold, as an equation to rewrite with.
theorem List.foldRightCons ∀ (xs: List a) (x: a) (z: b) (f: a → b → b):
    List.foldRight [x, ..xs] z f = f x (List.foldRight xs z f) :=
  byComputing

--| The sum of the elements, of any type with `Add`: `[1, 2, 3].sum` is `6`,
--| `[3, -5, 1].sum` is `-1`. The sum of a join is the sum of the sums ([`List.sumAppend`]).
-- (docs/proposals/interfaces.md §7.7)
def List.sum [auto add: Add a] (xs: List a): a := List.foldLeft xs Add.zero Add.add

--| The sum of `f` over the elements: `List.sumBy xs f` is
--| `List.sum (List.map xs f)` without building the intermediate list. `f` may
--| perform abilities, which run in list order.
def List.sumBy [auto add: Add b] (xs: List a) (f: a → {e} b): {e} b := List.foldLeft xs Add.zero (acc x => acc + f x)

--| The product of the elements, `Mul.one` (1) for an empty list; [`List.sum`] is the same fold with `Add`.
def List.product [auto mul: Mul a] (xs: List a): a := List.foldLeft xs Mul.one Mul.mul

--| The product of `f` over the elements: `List.productBy xs f` is
--| `List.product (List.map xs f)` without building the intermediate list
--| ([`List.productMap`]); [`List.sumBy`] is the same fold with `Add`. `f` may
--| perform abilities, which run in list order.
def List.productBy [auto mul: Mul b] (xs: List a) (f: a → {e} b): {e} b := List.foldLeft xs Mul.one (acc x => acc * f x)

--| The largest element by the type's `Ord`, the first of equal maxima, or `None` for an empty list; to compare by a key, use [`List.maxBy`]. It folds with `Ord.max`, which `arithmetic` can't read; for numbers, [`List.maximumNat`] restates it with `Nat.max`.
def List.maximum [auto ord: Ord a]: (xs: List a) → Option a
  | [] => None
  | [x, ..xs] => Some (List.foldLeft xs x Ord.max)

--| The smallest element by the type's `Ord`, the first of equal minima, or `None` for an empty list; to compare by a key, use [`List.minBy`]. It folds with `Ord.min`, which `arithmetic` can't read; for numbers, [`List.minimumNat`] restates it with `Nat.min`.
def List.minimum [auto ord: Ord a]: (xs: List a) → Option a
  | [] => None
  | [x, ..xs] => Some (List.foldLeft xs x Ord.min)

--| A fold with `Ord.max` over numbers is the fold with `Nat.max` ([`Ord.maxNat`]).
theorem List.foldLeftOrdMaxNat ∀ (xs: List Nat) (z: Nat): List.foldLeft xs z Ord.max = List.foldLeft xs z Nat.max :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Eq.trans (Eq.cong (r => List.foldLeft xs r Ord.max) (Ord.maxNat z x)) (List.foldLeftOrdMaxNat xs (Nat.max z x))

--| A fold with `Ord.min` over numbers is the fold with `Nat.min` ([`Ord.minNat`]).
theorem List.foldLeftOrdMinNat ∀ (xs: List Nat) (z: Nat): List.foldLeft xs z Ord.min = List.foldLeft xs z Nat.min :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Eq.trans (Eq.cong (r => List.foldLeft xs r Ord.min) (Ord.minNat z x)) (List.foldLeftOrdMinNat xs (Nat.min z x))

--| The largest of a list of numbers, as a fold with `Nat.max`, which `arithmetic`
--| reads (`List.maximum` folds with `Ord.max`, which it doesn't: see [`Ord.maxNat`]).
--| `(rows.map List.length).maximum` is then `Some` of such a fold.
theorem List.maximumNat ∀ (x: Nat) (xs: List Nat): List.maximum [x, ..xs] = Some (List.foldLeft xs x Nat.max) :=
  Eq.cong Some (List.foldLeftOrdMaxNat xs x)

--| The smallest of a list of numbers, as a fold with `Nat.min` (see [`List.maximumNat`]).
theorem List.minimumNat ∀ (x: Nat) (xs: List Nat): List.minimum [x, ..xs] = Some (List.foldLeft xs x Nat.min) :=
  Eq.cong Some (List.foldLeftOrdMinNat xs x)

--| The elements of two lists paired up, up to the shorter list's length: `[1, 2, 3].zip ["a", "b"]` is `[(1, "a"), (2, "b")]`.
def List.zip: (xs: List a) → (ys: List b) → List (Pair a b)
  | [], _ => []
  | [_, .._], [] => []
  | [x, ..xs], [y, ..ys] => [MkPair x y, ..List.zip xs ys]

--| `f` of the elements of two lists, pair by pair, up to the shorter list's length ([`List.lengthZipWithLe`]).
def List.zipWith: (xs: List a) → (ys: List b) → (f: a → b → c) → List c
  | [], _, _ => []
  | [_, .._], [], _ => []
  | [x, ..xs], [y, ..ys], f => [f x y, ..List.zipWith xs ys f]

--| Combines three lists up to the shortest list's length.
def List.zipWith3: (xs: List a) → (ys: List b) → (zs: List c) → (f: a → b → c → d) → List d
  | [], _, _, _ => []
  | [_, .._], [], _, _ => []
  | [_, .._], [_, .._], [], _ => []
  | [x, ..xs], [y, ..ys], [z, ..zs], f => [f x y z, ..List.zipWith3 xs ys zs f]

--| Combines four lists up to the shortest list's length.
def List.zipWith4: (xs: List a) → (ys: List b) → (zs: List c) → (ws: List d) → (f: a → b → c → d → e) → List e
  | [], _, _, _, _ => []
  | [_, .._], [], _, _, _ => []
  | [_, .._], [_, .._], [], _, _ => []
  | [_, .._], [_, .._], [_, .._], [], _ => []
  | [x, ..xs], [y, ..ys], [z, ..zs], [w, ..ws], f => [f x y z w, ..List.zipWith4 xs ys zs ws f]

--| Each element paired with the next: `[1, 2, 3].zipWithNext` is
--| `[(1, 2), (2, 3)]`, empty for fewer than two elements.
def List.zipWithNext: (xs: List a) → List (Pair a a)
  | [] | [_] => []
  | [x, next, ..rest] => [MkPair x next, ..List.zipWithNext [next, ..rest]]

--| Whether `holds` is true of each element and the next:
--| `[1, 2, 4].chain (x y => x < y)` is true. True for fewer than two elements.
--| `List.Sorted le xs` says the same as a `Prop` ([`List.sortedOfChain`]).
@[tailrec]
def List.chain: (xs: List a) → (holds: a → a → Bool) → Bool
  | [] | [_], _ => True
  | [x, next, ..rest], holds => holds x next ∧ List.chain [next, ..rest] holds

--| Tests that agree on every pair give the same answer.
theorem List.chainCong ∀ (xs: List a) (holds1 holds2: a → a → Bool)
    (eh: ∀ (x y: a) => holds1 x y = holds2 x y):
    List.chain xs holds1 = List.chain xs holds2 :=
  match xs with
    | [] | [_] => byComputing
    | [x, next, ..rest] => rewrite eh x next, List.chainCong [next, ..rest] holds1 holds2 eh

--| A chain of a stronger test is a chain of a weaker one: if `q` holds
--| whenever `p` does on every pair, `List.chain xs p = True` gives
--| `List.chain xs q = True`.
theorem List.chainMono ∀ (xs: List a) (p q: a → a → Bool)
    (weaker: ∀ (x y: a) => p x y = True → q x y = True)
    (h: List.chain xs p = True):
    List.chain xs q = True :=
  match xs with
    | [] | [_] => byComputing
    | [x, next, ..rest] =>
      let Both first more := h
      Both (weaker x next first) (List.chainMono [next, ..rest] p q weaker more)

test "List.zipWithNext" :=
  List.zipWithNext [1, 2, 3] == [MkPair 1 2, MkPair 2 3]
    ∧ List.zipWithNext [7] == []
    ∧ List.zipWithNext ([]: List Nat) == []
test "List.chain" :=
  List.chain [1, 2, 4] (x y => x < y) ∧ ¬(List.chain [1, 3, 2] (x y => x < y)) ∧ List.chain [5] (x y => x < y)

--| The first `count` elements (all of them if there are fewer): `count` of them when the list is long enough ([`List.lengthTake`]).
def List.take: (xs: List a) → (count: Nat) → List a
  | _, Zero => []
  | [], Succ _ => []
  | [x, ..xs], Succ n => [x, ..List.take xs n]

--| All but the first `count` elements; after `List.take` of the same `count`, the whole list ([`List.appendTakeDrop`]).
@[tailrec]
def List.drop: (xs: List a) → (count: Nat) → List a
  | xs, Zero => xs
  | [], Succ _ => []
  | [_, ..xs], Succ n => List.drop xs n

--| The element at `index`, counting from 0, or `None` past the end: unlike [`List.getOr`], `None` says the index was past the end, even when the fallback would equal an element.
@[tailrec]
def List.get: (xs: List a) → (index: Nat) → Option a
  | [], _ => None
  | [x, .._], Zero => Some x
  | [_, ..xs], Succ i => List.get xs i

--| The list with the element at `index` replaced by `value`, counting from 0;
--| past the end, and on the empty list, it is unchanged:
--| `[1, 2, 3].set 1 9` is `[1, 9, 3]`, and `.set 3 9` is `[1, 2, 3]`.
--| O(index): only the part up to `index` is rebuilt. Scala's `updated`. To
--| read the element first, use [`List.get`]; the properties are
--| [`List.lengthSet`], [`List.getSet`] and [`List.getSetOther`].
def List.set: (xs: List a) → (index: Nat) → (value: a) → List a
  | [], _, _ => []
  | [_, ..xs], Zero, value => [value, ..xs]
  | [x, ..xs], Succ index, value => [x, ..List.set xs index value]

test "List.set" := [1, 2, 3].set 1 9 == [1, 9, 3] ∧ ([]: List Nat).set 0 9 == []
test "List.set past the end leaves the list" := [1, 2, 3].set 3 9 == [1, 2, 3] ∧ [1, 2].set 5 9 == [1, 2]

--| Whether some element satisfies `p`. `p` may perform abilities: it runs in
--| list order and isn't called after the first element that satisfies it.
@[tailrec]
def List.any: (xs: List a) → (p: a → {e} Bool) → {e} Bool
  | [], _ => False
  | [x, ..xs], p => if p x then True else List.any xs p

--| Whether every element satisfies `p`. `p` may perform abilities: it runs in
--| list order and isn't called after the first element that fails it.
@[tailrec]
def List.all: (xs: List a) → (p: a → {e} Bool) → {e} Bool
  | [], _ => True
  | [x, ..xs], p => if p x then List.all xs p else False

--| `n`, plus one if `cond`: `List.count`'s step.
-- A function of its own so `n` is written once: `if cond then Succ n else n`
-- writes it twice, so when the checker can't decide the conditions, a count
-- doubles in size with every element.
def Nat.succIf (n: Nat): (cond: Bool) → Nat
  | True => Succ n
  | False => n

--| How many elements satisfy `p`, at most the length ([`List.countLeLength`]).
--| `p` may perform abilities, which run in list order.
def List.count (xs: List a) (p: a → {e} Bool): {e} Nat := List.foldLeft xs 0 (n x => Nat.succIf n (p x))

--| The first element satisfying `p`, which is in the list ([`List.findSome`]).
--| `p` may perform abilities: it runs in list order and stops at the found
--| element. For its position use [`List.findIndex`]; for a transformed result, [`List.findMap`].
@[tailrec]
def List.find: (xs: List a) → (p: a → {e} Bool) → {e} Option a
  | [], _ => None
  | [x, ..xs], p => if p x then Some x else List.find xs p

--| The list with the option's value in front, if it has one.
@[noReceiver]
def List.consSome: (item: Option b) → (rest: List b) → List b
  | None, rest => rest
  | Some y, rest => [y, ..rest]

--| Keeps the `Some` results, in order. `[1, 2, 3].filterMap (x => if x > 1 then Some (x * 10) else None)`
--| is `[20, 30]`. This is Scala's `collect`: `match some` writes the function as the cases to keep,
--| `lines.filterMap (match some | Corrupted illegal => illegal)`, and the lemma
--| [`List.memFilterMap`] says what is kept. `f` may perform abilities, which run in
--| list order (`f x` is the first argument, so it runs before the rest).
def List.filterMap: (xs: List a) → (f: a → {e} Option b) → {e} List b
  | [], _ => []
  | [x, ..xs], f => List.consSome (f x) (List.filterMap xs f)

--| The values of the `Some` elements, in order, dropping the `None`s:
--| `[Some 1, None, Some 3].somes` is `[1, 3]`. It is `filterMap id`, so
--| [`List.memFilterMap`] applies, and [`List.memSomes`] says it directly.
def List.somes (xs: List (Option a)): List a := List.filterMap xs id

test "List.somes" :=
  [Some 1, None, Some 3].somes == [1, 3] ∧ ([]: List (Option Nat)).somes == [] ∧ [None, None].somes == ([]: List Nat)

--| Joins a list of lists, in order: `[[1, 2], [], [3]].concat` is `[1, 2, 3]`.
--| O(the total length); [`List.concatMap`] and [`List.flatMap`] map while joining.
def List.concat (xss: List (List a)): List a := xss.foldRight [] List.append

--| `count` copies of `x`: `List.replicate 3 'a'` is `['a', 'a', 'a']` ([`List.lengthReplicate`]).
def List.replicate: (count: Nat) → (x: a) → List a
  | Zero, _ => []
  | Succ n, x => [x, ..List.replicate n x]

--| `count` numbers counting up from `start`: `List.rangeFrom 3 5` is `[5, 6, 7]` ([`List.lengthRangeFrom`]).
def List.rangeFrom (count start: Nat): List Nat := match count with
  | Zero => []
  | Succ n => [start, ..List.rangeFrom n (Succ start)]

--| The numbers from `from` up to, not including, `until`: `List.range 2 5` is
--| `[2, 3, 4]`. Empty when `until ≤ from`. It is written `from ..< until`, and
--| `from ..= last` is `List.range from (last + 1)`. Its facts are [`List.memRange`], [`List.lengthRange`]
--| and [`List.rangeAppend`]; recursion and induction go through
--| [`List.rangeFrom`], which this unfolds to.
def List.range (from until: Nat): List Nat := List.rangeFrom (until - from) from
test "List.range, empty and single" :=
  List.range 5 1 == [] ∧ List.range 3 3 == [] ∧ List.range 0 1 == [0] ∧ List.range 7 8 == [7]

--| The elements in the opposite order: reversing twice gives the list back
--| ([`List.reverseReverse`]). O(n), and tail-recursive, so a long list is safe.
def List.reverse (xs: List a): List a := List.reverseOnto xs []

--| The last element, or `None` for an empty list. O(n) and tail-recursive;
--| for a position from the front, use [`List.get`].
@[tailrec]
def List.last: (xs: List a) → Option a
  | [] => None
  | [x] => Some x
  | [_, y, ..ys] => List.last [y, ..ys]

--| The first element, or `None` for an empty list. O(1); [`List.headOr`] takes
--| a fallback instead, which can't tell an empty list from that value.
def List.head: (xs: List a) → Option a
  | [] => None
  | [x, .._] => Some x

--| The element of a one-element list, and `None` for any other length
--| ([`List.onlySome`], [`List.onlyNone`]). It reads a search that must find
--| exactly one: `candidates |> .only |> .orFail "no single candidate"`. For the
--| first of many use [`List.head`].
def List.only: (xs: List a) → Option a
  | [x] => Some x
  | [] | [_, _, .._] => None

test "List.only" := [7].only == Some 7 ∧ ([]: List Nat).only == None ∧ [1, 2].only == None ∧ [1, 2, 3].only == None

--| All but the last element (`Nil` for an empty list or a one-element list),
--| O(n); for all but the first `n`, use [`List.drop`].
def List.init: (xs: List a) → List a
  | [] | [_] => []
  | [x, y, ..ys] => [x, ..List.init [y, ..ys]]

--| Membership, given a decision for equality (as `List.decEq` takes).
@[tailrec]
def List.elem: (xs: List a) → (target: a) → (decEq: (x: a) → (y: a) → Decidable (x = y)) → Bool
  | [], _, _ => False
  | [x, ..xs], target, decEq => if Decidable.holds (decEq target x) then True else List.elem xs target decEq

--| Whether `x` is on the list, by its `DecEq` ([`List.memContains`] says it is
--| membership).
def List.contains [auto eq: DecEq a] (xs: List a) (x: a): Bool := List.any xs (member => member == x)

--| An element that passes makes `List.any` true.
theorem List.anyOfMem ∀ (xs: List a) (q: a → Bool) (y: a) (qy: q y = True) (h: List.Mem y xs): List.any xs q = True :=
  match xs, h with
    | [], m => m.impossible
    | [x, ..xs], Inl e => rewrite e, qy
    | [x, ..xs], Inr m =>
      match c: q x with
        | True => byComputing
        | False => List.anyOfMem xs q y qy m

--| When `List.any` is true, some element of the list passes.
theorem List.anyTrueElim: ∀ (xs: List a) (p: a → Bool) (goal: Prop) => List.any xs p = True
      → ∀ (cont: ∀ (x: a) => List.Mem x xs → p x = True → goal) => goal
  | [], p, goal, h, k => cases
  | [z, ..zs], p, goal, h, k =>
    match c: p z with
      | True => k z (Inl byComputing) c
      | False => List.anyTrueElim zs p goal h (x inZs px => k x (Inr inZs) px)

-- The four readings of `any` and `all` are stated with a pure `p`, as every
-- test fact of theirs has one: with a `p` that performs, `xs.any p` isn't a
-- `Bool`.

--| `xs.any p` is true exactly when some element passes.
@[reading]
theorem List.anyReads ∀ (xs: List a) (p: a → Bool): xs.any p ↔ ∃ (x ∈ xs) => p x := {
  forward = h => List.anyTrueElim xs p (∃ (x ∈ xs) => p x = True) h (x m px => Witness x (Both m px)),
  backward = h => Exists.elim h (x found => List.anyOfMem xs p x found.right found.left)
}

--| `xs.any p` is false exactly when no element passes.
@[reading]
theorem List.anyReadsFalse ∀ (xs: List a) (p: a → Bool): xs.any p = False ↔ ∀ (x ∈ xs) => p x = False := match xs with
  | [] => { forward = h x m => m.impossible, backward = h => byComputing }
  | [y, ..ys] =>
    match c: p y with
      | True => {
        forward = h => (Bool.falseNotTrue h.flipped).impossible,
        backward = h => Void.impossible (Bool.falseNotTrue (Eq.flipped (Eq.trans c.flipped (h y (Inl byComputing)))))
      }
      | False => {
        forward = h x m =>
          match m with
            | Inl e => J (z q => p z = False) c e
            | Inr m => (List.anyReadsFalse ys p).forward h x m,
        backward = h => (List.anyReadsFalse ys p).backward (x m => h x (Inr m))
      }

--| `xs.all p` is true exactly when every element passes.
@[reading]
theorem List.allReads ∀ (xs: List a) (p: a → Bool): xs.all p ↔ ∀ (x ∈ xs) => p x := match xs with
  | [] => { forward = h x m => m.impossible, backward = h => byComputing }
  | [y, ..ys] =>
    match c: p y with
      | True => {
        forward = h x m =>
          match m with
            | Inl e => J (z q => p z = True) c e
            | Inr m => (List.allReads ys p).forward h x m,
        backward = h => (List.allReads ys p).backward (x m => h x (Inr m))
      }
      | False => {
        forward = h => (Bool.falseNotTrue h).impossible,
        backward = h => Void.impossible (Bool.falseNotTrue (Eq.trans c.flipped (h y (Inl byComputing))))
      }

--| `xs.all p` is false exactly when some element fails.
@[reading]
theorem List.allReadsFalse ∀ (xs: List a) (p: a → Bool): xs.all p = False ↔ ∃ (x ∈ xs) => p x = False := match xs with
  | [] => {
    forward = h => (Bool.falseNotTrue h.flipped).impossible,
    backward = h => Exists.elim h (x found => found.left.impossible)
  }
  | [y, ..ys] =>
    match c: p y with
      | True => {
        forward = h =>
          Exists.elim ((List.allReadsFalse ys p).forward h) (x found => Witness x (Both (Inr found.left) found.right)),
        backward = match
          | Witness x (Both (Inl e) px) =>
            Void.impossible (Bool.falseNotTrue (Eq.trans (Eq.flipped (J (z q => p z = False) px e.flipped)) c))
          | Witness x (Both (Inr m) px) => (List.allReadsFalse ys p).backward (Witness x (Both m px))
      }
      | False => { forward = h => Witness y (Both (Inl byComputing) c), backward = h => byComputing }

--| `List.contains xs x` is `True` exactly when `x` is in `xs`: the reading
--| of `contains`, so a fact `xs.contains x = True` is taken apart as `x ∈ xs`
--| and built from one.
@[reading]
theorem List.memContains ∀ [auto eq: DecEq a] (xs: List a) (x: a): (List.contains xs x = True) ↔ (List.Mem x xs) := {
  forward = found =>
    List.anyTrueElim xs (member => member == x) (List.Mem x xs) found (member isIn same =>
      rewrite <- Decidable.sound (DecEq.decide member x) same then isIn),
  backward = isIn => List.anyOfMem xs (member => member == x) x (Decidable.complete (DecEq.decide x x) byComputing) isIn
}

--| `List.contains xs x` is `False` exactly when `x` is not in `xs`: a fact
--| `xs.contains x = False` reads as `x ∉ xs`.
@[reading]
theorem List.containsReadsFalse ∀ [auto eq: DecEq a] (xs: List a) (x: a): (List.contains xs x = False) ↔ x ∉ xs := {
  forward = h m => Bool.falseNotTrue (Eq.trans h.flipped (Iff.backward (List.memContains xs x) m)),
  backward = no =>
    match c: List.contains xs x with
      | True => Void.impossible (no (Iff.forward (List.memContains xs x) c))
      | False => byComputing
}

--| Whether the list has no elements, in O(1): `List.length xs == 0` costs O(n).
--| [`List.IsNil`] is the same as a `Prop` ([`List.isEmptyEqNil`]).
def List.isEmpty: (xs: List a) → Bool
  | [] => True
  | [_, .._] => False

--| `xs.length == 0` is `xs.isEmpty`, which is the `is-empty` lint's rewrite.
theorem List.lengthEqZeroIsEmpty ∀ (xs: List a): (List.length xs == 0) = List.isEmpty xs := match xs with
  | [] => byComputing
  | [x, ..rest] => byComputing

--| `xs.isEmpty` reads as `xs = []`.
@[reading]
theorem List.isEmptyReads ∀ (xs: List a): List.isEmpty xs ↔ xs = [] := match xs with
  | [] => { forward = h => byComputing, backward = h => byComputing }
  | [x, ..rest] =>
    { forward = h => (Bool.falseNotTrue h).impossible, backward = h => (List.consNotNil x rest h).impossible }

--| Whether `xs` begins with `prefix`. Every list starts with `[]`.
@[tailrec]
def List.startsWith [auto eq: DecEq a]: (xs: List a) → (prefix: List a) → Bool
  | _, [] => True
  | [], [_, .._] => False
  | [x, ..xs], [p, ..ps] => x == p && List.startsWith xs ps

--| The rest of `xs` after `prefix`, or `None` if `xs` doesn't start with it.
--| The empty prefix gives `Some xs`.
@[tailrec]
def List.stripPrefix [auto eq: DecEq a]: (xs: List a) → (prefix: List a) → Option (List a)
  | xs, [] => Some xs
  | [x, ..xs], [x, ..ps] => List.stripPrefix xs ps
  | _, _ => None

--| The rest of `xs` after `prefix`, or `None` if `xs` doesn't start with it,
--| comparing each item of `prefix` with the one in `xs` by `same`:
--| `List.stripPrefix` for items whose equality isn't `==`, such as
--| tokens that also record where they were read. The empty prefix gives
--| `Some xs`.
@[tailrec]
def List.stripPrefixBy (xs prefix: List a) (same: a → a → Bool): Option (List a) := match xs, prefix with
  | xs, [] => Some xs
  | [], [_, .._] => None
  | [x, ..rest], [p, ..ps] => if same p x then List.stripPrefixBy rest ps same else None

--| `xs` with each occurrence of `pattern` replaced by `replacement`, found
--| left to right without overlapping: `[1, 0, 1].replace [1] [8, 8]` is
--| `[8, 8, 0, 8, 8]`. An empty `pattern` leaves `xs` as it is.
def List.replace [auto eq: DecEq a] (xs pattern replacement: List a): List a
    decreasing xs.length
:=
  match xs, pattern with
    | [], _ => []
    | _, [] => xs
    | [x, ..rest], [_, ..others] =>
      if xs.startsWith pattern then
        replacement
          ++ List.replace
            (rest.drop others.length)
            pattern
            replacement
            [decreasing := List.lengthDropLe rest others.length]
      else [x, ..List.replace rest pattern replacement [decreasing := Nat.leRefl rest.length]]

test "List.replace" :=
  [1, 0, 1].replace [1] [8, 8] == [8, 8, 0, 8, 8]
    ∧ [1, 1, 1].replace [1, 1] [2] == [2, 1]
    ∧ [1, 2, 3].replace [4] [5] == [1, 2, 3]
    ∧ [1, 2].replace [] [5] == [1, 2]
    ∧ [1, 2, 1, 2].replace [1, 2] [] == []
test "List.isEmpty" := List.isEmpty ([]: List Nat) ∧ ¬(List.isEmpty [3])
test "List.startsWith" :=
  List.startsWith [1, 2, 3] [1, 2]
    ∧ List.startsWith [1, 2] []
    ∧ ¬(List.startsWith [1, 2] [1, 3])
    ∧ ¬(List.startsWith [1] [1, 2])
test "List.stripPrefix" :=
  List.stripPrefix [1, 2, 3] [1, 2] == Some [3]
    ∧ List.stripPrefix [1, 2] [] == Some [1, 2]
    ∧ List.stripPrefix [1, 2] [2] == None
    ∧ List.stripPrefix [1] [1, 2] == None
test "List.stripPrefixBy" :=
  List.stripPrefixBy [1, 2, 3] [1, 2] (==) == Some [3]
    ∧ List.stripPrefixBy [1, 2] [] (==) == Some [1, 2]
    ∧ List.stripPrefixBy [4, 5] [1] (x y => x + 3 == y) == Some [5]
    ∧ List.stripPrefixBy [1] [1, 2] (==) == None

--| One step of `List.partition`: `x` onto the kept or the dropped side of
--| `sides` (each reversed).
-- A function of its own so the recursive call is written once, as for
-- `List.filterStep`.
@[noReceiver]
def List.partitionStep (x: a) (sides: Pair (List a) (List a)): (keep: Bool) → Pair (List a) (List a)
  | True => MkPair [x, ..Pair.fst sides] (Pair.snd sides)
  | False => MkPair (Pair.fst sides) [x, ..Pair.snd sides]

--| `List.partition`'s loop: `sides` holds what has been sorted so far, each
--| side reversed.
@[noReceiver]
@[tailrec]
def List.partitionOnto (p: a → {e} Bool): (xs: List a) → (sides: Pair (List a) (List a)) → {e} Pair (List a) (List a)
  | [], sides => MkPair (List.reverse (Pair.fst sides)) (List.reverse (Pair.snd sides))
  | [x, ..xs], sides =>
    let keep := p x
    List.partitionOnto p xs (List.partitionStep x sides keep)

--| The elements that satisfy `p`, and those that don't, each in order: the
--| two `filter`s ([`List.partitionFilters`]) in one pass. `p` may perform
--| abilities: it runs once per element, in list order.
def List.partition (xs: List a) (p: a → {e} Bool): {e} Pair (List a) (List a) := List.partitionOnto p xs (MkPair [] [])

test "List.partition" :=
  List.partition [1, 5, 2, 7] (x => x > 4) == MkPair [5, 7] [1, 2]
    ∧ List.partition ([]: List Nat) (x => x > 4) == MkPair [] []

--| The value for the first pair whose key equals `key`, or `None` if there is
--| none: `[(1, "a"), (1, "b")].lookup 1` is `Some "a"`, so earlier entries win.
--| O(n); to keep both values, group or filter the pairs instead.
@[tailrec]
def List.lookup [auto eq: DecEq k]: (entries: List (Pair k v)) → (key: k) → Option v
  | [], _ => None
  | [MkPair key value, .._], key => Some value
  | [_, ..rest], key => rest.lookup key

--| `List.padRight xs width x` is `xs` followed by enough copies of `x` to make it
--| `width` long (it is `xs` itself when that is already `width` long or longer).
def List.padRight (xs: List a) (width: Nat) (x: a): List a := xs.append (List.replicate (width - xs.length) x)

--| `xs` after enough copies of `x` to make it `width` long (`xs` itself when it is already that long).
def List.padLeft (xs: List a) (width: Nat) (x: a): List a := (List.replicate (width - xs.length) x).append xs

--| `Some` of every value when every option has one, else `None`: `[]` gives
--| `Some []`, and the first `None` makes it `None` ([`List.allSomeNone`]).
def List.allSome: (options: List (Option a)) → Option (List a)
  | [] => Some []
  | [first, ..rest] => first.flatMap (value => List.allSome rest |> .map (Cons value))

theorem List.allSomeExample: List.allSome [Some 1, Some 2] = Some [1, 2] := byComputing

theorem List.allSomeNone: List.allSome [Some 1, None] = None := byComputing

--| The first `count` columns of a list of rows (`List.transpose`'s loop): column i
--| is the i-th element of each row that has one.
@[noReceiver]
def List.transposeN: (count: Nat) → (rows: List (List a)) → List (List a)
  | Zero, _ => []
  | Succ n, rows => [List.filterMap rows (.get 0), ..List.transposeN n (List.map rows (.drop 1))]

--| Swaps rows and columns: the columns of a list of rows, as many as the first
--| row is long. For rows that are all the same length, the cell at row r and
--| column c moves to row c and column r. A row that's too short just leaves
--| its column out, and a row longer than the first loses its extra cells: the
--| result has the first row's width, so `[[1], [2, 3]].transpose` is
--| `[[1, 2]]` (Haskell's `transpose` goes to the longest row instead).
def List.transpose (rows: List (List a)): List (List a) := List.transposeN (List.length (List.headOr rows [])) rows

-- `List.All`, `List.Any` and `List.Mem` are in the core
-- (core/ListOptionPair.sw): the induction principles generated for a nested
-- type state their hypotheses with them.

--| Every row has length n (the list is rectangular).
@[noReceiver]
def List.AllLength (n: Nat): (rows: List (List a)) → Prop
  | [] => Unit
  | [r, ..rs] => (List.length r = n) ∧ (List.AllLength n rs)

--| How many elements satisfy `p` (as `List.count`, but a sum, which suits proofs:
--| [`List.occurrencesCons`] steps over the first element).
def List.occurrences (xs: List a) (p: a → Bool): Nat := List.sumBy xs (Bool.toNat ∘ p)

--| `xs` and `ys` are permutations of each other: every test is passed by as
--| many elements of one as of the other. For elements with decidable equality
--| this is the usual meaning (test with `Nat.equal v` for each `v`). Counting
--| turns the proofs into arithmetic, and needs no equality on the elements.
--| Permutations are as long as each other ([`List.permLength`]).
def List.Perm (xs ys: List a): Prop := ∀ (p: a → Bool) => List.occurrences xs p = List.occurrences ys p

--| `s` is `xs` with some elements left out, the rest kept in order: each
--| element of `s` is matched with an element of `xs`, or `xs`'s first element
--| is skipped. So `s` is no longer than `xs` ([`List.subsequenceLength`]).
def List.Subsequence: (xs: List a) → (ys: List a) → Prop
  | [], _ => Unit
  | [_, .._], [] => Void
  | [x, ..xs], [y, ..ys] => ((x = y) ∧ (List.Subsequence xs ys)) ∨ (List.Subsequence [x, ..xs] ys)

--| Congruence lemmas: given callbacks that agree on every argument, a function
--| gives the same result. Their shape is fixed, since `decreasing` looks them up
--| by name (`F` + `Cong`) to follow a recursive call inside a callback:
--| `F`'s parameters in order, each callback twice, then `(x…) -> f1 x… = f2 x…`
--| for each.
-- (docs/proposals/well-founded-recursion.md, stage 3a)
theorem List.mapCong ∀ (xs: List a) (f1 f2: a → b) (ef: ∀ (x: a) => f1 x = f2 x): List.map xs f1 = List.map xs f2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Eq.trans (Eq.cong (y => [y, ..List.map xs f1]) (ef x)) (Eq.cong (ys => [f2 x, ..ys]) (List.mapCong xs f1 f2 ef))

theorem List.filterMapCong ∀ (xs: List a) (f1 f2: a → Option b)
    (ef: ∀ (x: a) => f1 x = f2 x):
    List.filterMap xs f1 = List.filterMap xs f2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ef x, List.filterMapCong xs f1 f2 ef

theorem List.findCong ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) => p1 x = p2 x):
    List.find xs p1 = List.find xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ep x, List.findCong xs p1 p2 ep

theorem List.anyCong ∀ (xs: List a) (p1 p2: a → Bool) (ep: ∀ (x: a) => p1 x = p2 x): List.any xs p1 = List.any xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ep x, List.anyCong xs p1 p2 ep

theorem List.allCong ∀ (xs: List a) (p1 p2: a → Bool) (ep: ∀ (x: a) => p1 x = p2 x): List.all xs p1 = List.all xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ep x, List.allCong xs p1 p2 ep

theorem List.foldLeftCong ∀ (xs: List a) (z: b) (f1 f2: b → a → b)
    (ef: ∀ (acc: b) (x: a) => f1 acc x = f2 acc x):
    List.foldLeft xs z f1 = List.foldLeft xs z f2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => Eq.trans (Eq.cong (t => List.foldLeft xs t f1) (ef z x)) (List.foldLeftCong xs (f2 z x) f1 f2 ef)

theorem List.sumByCong ∀ [auto add: Add b] (xs: List a) (f1 f2: a → b)
    (ef: ∀ (x: a) => f1 x = f2 x):
    List.sumBy xs f1 = List.sumBy xs f2 :=
  List.foldLeftCong xs Add.zero (acc x => acc + f1 x) (acc x => acc + f2 x) (acc x => Eq.cong (t => acc + t) (ef x))

theorem List.occurrencesCong ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) => p1 x = p2 x):
    List.occurrences xs p1 = List.occurrences xs p2 :=
  List.sumByCong xs (Bool.toNat ∘ p1) (Bool.toNat ∘ p2) (x => Eq.cong Bool.toNat (ep x))

--| Filtering with predicates that agree everywhere gives the same list.
-- Here, beside `List.foldLeftCong`: `rewrite` and `decreasing` look it up by
-- name wherever `List.filter` is loaded (crates/elab/src/congruence.rs).
-- `List.filterCongMem` is the form for a predicate that agrees only on members.
theorem List.filterCong ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) => p1 x = p2 x):
    List.filter xs p1 = List.filter xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ep x, List.filterCong xs p1 p2 ep

--| Right-folding with functions that agree everywhere gives the same result.
-- Here for `List.foldRight`, as `List.foldLeftCong` is for `List.foldLeft`.
theorem List.foldRightCong ∀ (xs: List a) (z: b) (f1 f2: a → b → b)
    (ef: ∀ (x: a) (acc: b) => f1 x acc = f2 x acc):
    List.foldRight xs z f1 = List.foldRight xs z f2 :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Eq.trans (ef x (List.foldRight rest z f1)) (Eq.cong (f2 x) (List.foldRightCong rest z f1 f2 ef))

--| Counting with predicates that agree everywhere gives the same number.
-- Here for `List.count`, a left fold ([`List.foldLeftCong`]).
theorem List.countCong ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) => p1 x = p2 x):
    List.count xs p1 = List.count xs p2 :=
  List.foldLeftCong xs 0 (n x => Nat.succIf n (p1 x)) (n x => Nat.succIf n (p2 x)) (n x =>
    Eq.cong (Nat.succIf n) (ep x))

--| `takeWhile` with predicates that agree everywhere gives the same prefix.
-- Here for `List.takeWhile`.
theorem List.takeWhileCong ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) => p1 x = p2 x):
    List.takeWhile xs p1 = List.takeWhile xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..ys] => rewrite ep x, List.takeWhileCong ys p1 p2 ep

--| `dropWhile` with predicates that agree everywhere gives the same rest.
-- Here for `List.dropWhile`.
theorem List.dropWhileCong ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) => p1 x = p2 x):
    List.dropWhile xs p1 = List.dropWhile xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..ys] => rewrite ep x, List.dropWhileCong ys p1 p2 ep

--| `findMap` with functions that agree everywhere gives the same result.
-- Here for `List.findMap`.
theorem List.findMapCong ∀ (xs: List a) (f1 f2: a → Option b)
    (ef: ∀ (x: a) => f1 x = f2 x):
    List.findMap xs f1 = List.findMap xs f2 :=
  match xs with
    | [] => byComputing
    | [x, ..ys] => rewrite ef x, List.findMapCong ys f1 f2 ef

--| `mapWithIndex` with functions that agree everywhere gives the same list.
-- Here for `List.mapWithIndex`, which is a `List.map` over `withIndex`.
theorem List.mapWithIndexCong ∀ (xs: List a) (f1 f2: Nat → a → b)
    (ef: ∀ (index: Nat) (x: a) => f1 index x = f2 index x):
    List.mapWithIndex xs f1 = List.mapWithIndex xs f2 :=
  List.mapCong xs.withIndex (pair => f1 pair.fst pair.snd) (pair => f2 pair.fst pair.snd) (pair => ef pair.fst pair.snd)

--| The loop of `partition` with predicates that agree everywhere gives the same sides.
-- Here for `List.partitionOnto`, so that `List.partitionCong` follows.
theorem List.partitionOntoCong ∀ (p1 p2: a → Bool) (xs: List a) (sides: Pair (List a) (List a))
    (ep: ∀ (x: a) => p1 x = p2 x):
    List.partitionOnto p1 xs sides = List.partitionOnto p2 xs sides :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ep x, List.partitionOntoCong p1 p2 xs (List.partitionStep x sides (p2 x)) ep

--| `partition` with predicates that agree everywhere gives the same pair of lists.
-- Here for `List.partition`.
theorem List.partitionCong ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) => p1 x = p2 x):
    List.partition xs p1 = List.partition xs p2 :=
  List.partitionOntoCong p1 p2 xs (MkPair [] []) ep

--| Decides `x ∈ xs` by `xs.contains x`, so `x ∈ xs` is a `Bool` where one is
--| expected (`if x ∈ seen`), the very test `contains` is, and `if h: x ∈ xs`
--| names the proof.
-- Its type spells out `List.Mem`: `∈` there would make the type mention the
-- instance itself.
instance List.decMem [auto eq: DecEq a] (x: a) (xs: List a): Decidable (List.Mem x xs) :=
  { holds = List.contains xs x, sound = (List.memContains xs x).forward, complete = (List.memContains xs x).backward }

--| Testing each element of `xs` with the decision of `p` is `∀ (x ∈ xs) => p x`.
theorem List.allHolds ∀ (p: a → Prop)
    (dec: (x: a) → Decidable (p x)) (xs: List a):
    xs.all (x => (dec x).holds) = True ↔ (∀ (x ∈ xs) => p x) :=
  {
    forward = h x m => (dec x).sound ((List.allReads xs (x => (dec x).holds)).forward h x m),
    backward = h => (List.allReads xs (x => (dec x).holds)).backward (x m => (dec x).complete (h x m))
  }

--| Decides `∀ (x ∈ xs) => p x` by testing each element of `xs`, where `p x` is
--| decided for every `x`: `byDecision` proves it of a list written out, and `if
--| h: ∀ (x ∈ xs) => x < 10` names its proof.
-- Above `List.decSubset`, which decides some of the same propositions: what is
-- declared later is tried first.
instance List.decAllMem [p: a → Prop] (dec: (x: a) → Decidable (p x)) (xs: List a): Decidable (∀ (x ∈ xs) => p x) := {
  holds = xs.all (x => (dec x).holds),
  sound = (List.allHolds p dec xs).forward,
  complete = (List.allHolds p dec xs).backward
}

test "List.decAllMem" :=
  [[1, 2], [1, 4], []].map ((xs: List Nat) => if h: (∀ (n ∈ xs) => n < 3) then True else False) == [True, False, True]

--| Testing for an element of `xs` that passes the decision of `p` is `∃ (x ∈ xs) => p x`.
theorem List.someHolds ∀ (p: a → Prop)
    (dec: (x: a) → Decidable (p x)) (xs: List a):
    xs.any (x => (dec x).holds) = True ↔ (∃ (x ∈ xs) => p x) :=
  {
    forward = h =>
      Exists.elim ((List.anyReads xs (x => (dec x).holds)).forward h) (x found =>
        (x, found.left, (dec x).sound found.right)),
    backward = h =>
      Exists.elim h (x found => List.anyOfMem xs (x => (dec x).holds) x ((dec x).complete found.right) found.left)
  }

--| Decides `∃ (x ∈ xs) => p x` by testing the elements of `xs` up to the first
--| that passes, where `p x` is decided for every `x`: `byDecision` proves it of a
--| list written out, and `if h: ∃ (x ∈ xs) => x < 10` names its proof.
instance List.decAnyMem [p: a → Prop] (dec: (x: a) → Decidable (p x)) (xs: List a): Decidable (∃ (x ∈ xs) => p x) := {
  holds = xs.any (x => (dec x).holds),
  sound = (List.someHolds p dec xs).forward,
  complete = (List.someHolds p dec xs).backward
}

test "List.decAnyMem" :=
  [[4, 2], [4, 5], []].map ((xs: List Nat) => if h: (∃ (n ∈ xs) => n < 3) then True else False) == [True, False, False]

--| Decides `xs ⊆ ys` on two lists by testing each element of `xs` with
--| `ys.contains`, so `if h: xs ⊆ ys` names the proof that every element of
--| `xs` is in `ys`.
-- Its type spells out what `xs ⊆ ys` is, as `List.decMem`'s does.
instance List.decSubset [auto eq: DecEq a] (xs ys: List a): Decidable (xs ⊆ ys) := {
  holds = xs.all (x => x ∈ ys),
  sound = h x m => (List.memContains ys x).forward ((List.allReads xs (y => y ∈ ys)).forward h x m),
  complete = h => (List.allReads xs (x => x ∈ ys)).backward (x m => (List.memContains ys x).backward (h x m))
}

test "List.decSubset" :=
  (if h: [1, 2] ⊆ [3, 2, 1] then True else False) ∧ (if h: [1, 4] ⊆ [3, 2, 1] then False else True)

test "list: ⊆ as a test" := [1, 2] ⊆ [3, 2, 1] ∧ [3, 2, 1] ⊇ [2] ∧ ¬([1, 4] ⊆ [3, 2, 1]) ∧ ([]: List Nat) ⊆ []

test "List.decMem" := 2 ∈ [1, 2, 3] ∧ 4 ∉ [1, 2, 3] ∧ 'a' ∉ []

test "List.decMem on a variable" := List.all [3, 1] (x => x ∈ [1, 2, 3])

--| No element of the first list is in the second.
def List.Disjoint (xs ys: List a): Prop := List.All (x => x ∉ ys) xs

--| No element occurs twice.
def List.Distinct: (xs: List a) → Prop
  | [] => Unit
  | [x, ..xs] => (x ∉ xs) ∧ (List.Distinct xs)

--| Whether no element appears twice, checking each against those after it
--| (quadratic; `List.isDistinct` is the faster test, given an `Ord`).
--| `List.Distinct` as a `Bool` ([`List.noRepeatsIff`]).
def List.noRepeats [auto eq: DecEq a]: (xs: List a) → Bool
  | [] => True
  | [x, ..xs] => x ∉ xs && List.noRepeats xs

--| `List.noRepeats xs` is `List.Distinct xs` as a `Bool`.
@[reading]
theorem List.noRepeatsIff ∀ [auto eq: DecEq a] (xs: List a): List.noRepeats xs = True ↔ List.Distinct xs :=
  match xs with
    | [] => { forward = h => Trivial, backward = h => byComputing }
    | [x, ..rest] => {
      forward = match
        | Both absent more =>
          Both
            (m =>
              Bool.falseNotTrue
                (Eq.trans (Eq.flipped (Eq.cong Bool.not ((List.memContains rest x).backward m))) absent))
            ((List.noRepeatsIff rest).forward more),
      backward = match
        | Both out more =>
          Both
            (match c: List.contains rest x with
              | True => (out c.read).impossible
              | False => byComputing)
            ((List.noRepeatsIff rest).backward more)
    }

--| Decides `List.Distinct xs` by `List.noRepeats`.
-- Its type spells out `List.Distinct`, as `List.decMem`'s does.
instance List.decDistinct [auto eq: DecEq a] (xs: List a): Decidable (List.Distinct xs) :=
  { holds = List.noRepeats xs, sound = (List.noRepeatsIff xs).forward, complete = (List.noRepeatsIff xs).backward }

test "List.decDistinct" := List.Distinct [1, 2, 3] ∧ ¬(List.Distinct [1, 2, 1]) ∧ List.Distinct ([]: List Nat)

--| The run `List.rangeFrom c s` holds the numbers from `s` up to, not
--| including, `s + c`.
theorem List.memRangeFrom ∀ (x c s: Nat) (h: x ∈ List.rangeFrom c s): s ≤ x < s + c := match c, h with
  | Zero, h => h.impossible
  | Succ c, Inl q => rewrite <- q then Both (Nat.leRefl s) (Nat.ltAddSuccSelf s c)
  | Succ c, Inr m =>
    match List.memRangeFrom x c (Succ s) m with
      | Both lo hi => Both (Nat.lessLe s x lo) (Nat.ltAddSucc s c x hi)

--| Every number from `s` up to, not including, `s + c` is in
--| the run `List.rangeFrom c s`.
theorem List.memRangeFromIntro ∀ (x c s: Nat) (lo: s ≤ x) (hi: x < s + c): x ∈ List.rangeFrom c s := match c with
  | Zero =>
    Void.impossible (Nat.lessIrrefl x (Nat.leTrans (Succ x) s x (Nat.ltCongRight x (s + 0) s (Nat.addZero s) hi) lo))
  | Succ c =>
    match e: Nat.leq (Succ s) x with
      | True => Inr (List.memRangeFromIntro x c (Succ s) e (Nat.ltSuccAdd s c x hi))
      | False => Inl (Nat.leAntisym s x lo e.read)

--| `x ∈ List.range a b` gives `a ≤ x < b`; for `arithmetic` and `auto`, which
--| take a hypothesis `x ∈ a ..< b` apart into `a ≤ x` and `x < b` with it.
--| [`List.memRange`] has both directions as one `↔`.
theorem List.memRangeBounds ∀ (x a b: Nat) (m: x ∈ List.range a b): a ≤ x < b :=
  match List.memRangeFrom x (b - a) a m with | Both lo hi => Both lo (Nat.ltOfRunSub a x b lo hi)

--| `a ≤ x < b` gives `x ∈ List.range a b`; for `arithmetic` and `auto`, which prove a goal
--| `x ∈ a ..< b` from the two bounds with it.
theorem List.memRangeOf ∀ (x a b: Nat) (h: a ≤ x < b): x ∈ List.range a b := match h with
  | Both lo hi =>
    List.memRangeFromIntro x
      (b - a)
      a
      lo
      (Nat.ltCongRight x b
        (a + (b - a))
        (Eq.flipped (Nat.addSubCancel a b (Nat.leTrans a x b lo (Nat.lessLe x b hi))))
        hi)

--| [`List.memRangeFromIntro`] taking the two bounds together, for `arithmetic`.
theorem List.memRangeFromOf ∀ (x c s: Nat) (h: s ≤ x < s + c): x ∈ List.rangeFrom c s := match h with
  | Both lo hi => List.memRangeFromIntro x c s lo hi

--| `x ∉ a ..< b` gives `x < a ∨ b ≤ x`; `arithmetic` reads such a hypothesis with it.
theorem List.notMemRange ∀ (x a b: Nat) (h: x ∉ List.range a b): x < a ∨ b ≤ x := match low: Nat.leq a x with
  | False => Inl low.read
  | True =>
    match high: Nat.leq (Succ x) b with
      | True => Void.impossible (h (List.memRangeOf x a b (Both low high)))
      | False => Inr high.read

--| A number that isn't in the run `List.rangeFrom c s` is below `s`, or `s + c` or more.
theorem List.notMemRangeFrom ∀ (x c s: Nat) (h: x ∉ List.rangeFrom c s): x < s ∨ s + c ≤ x :=
  match low: Nat.leq s x with
    | False => Inl low.read
    | True =>
      match high: Nat.leq (Succ x) (s + c) with
        | True => Void.impossible (h (List.memRangeFromOf x c s (Both low high)))
        | False => Inr high.read

--| Whether `x` is in `from ..< until`, by two comparisons. `x in from ..< until` as a `Bool`
--| is this call, so the test costs the same however long the range is
--| ([`List.inRangeIff`] ties it to the membership, [`List.containsRange`] to `contains`).
def List.inRange (x from until: Nat): Bool := from <= x && x < until

--| `List.inRange x from until` reads as the two bounds, `from ≤ x < until`
--| ([`List.inRangeIff`] says it as membership in the range).
@[reading]
theorem List.inRangeReads ∀ (x from until: Nat): List.inRange x from until ↔ (from ≤ x < until) :=
  Bool.andReads (from <= x) (x < until)

--| `List.inRange x from until` is `False` exactly when `x` is outside the bounds.
@[reading]
theorem List.inRangeReadsFalse ∀ (x from until: Nat): List.inRange x from until = False ↔ ¬(from ≤ x < until) :=
  match c: List.inRange x from until with
    | True => {
      forward = h => (Bool.trueNotFalse h).impossible,
      backward = no => Void.impossible (no (Iff.forward (List.inRangeReads x from until) c))
    }
    | False => {
      forward = h b =>
        Void.impossible (Bool.falseNotTrue (Eq.trans c.flipped (Iff.backward (List.inRangeReads x from until) b))),
      backward = no => byComputing
    }

test "List.inRange" := List.inRange 3 0 5 && !(List.inRange 5 0 5) && !(List.inRange 0 1 5) && !(List.inRange 2 5 1)

--| Mapping with a state threaded left to right (Haskell's `mapAccumL`).
--| `xs` is the main value: `xs.mapAccumLeft 0 (s x => MkPair (s + x) (s * x))`.
--| The function takes the state and an element and gives the next state and the
--| mapped element; the result is the final state and the mapped list.
--| A loop: `done` holds the mapped elements so far, newest first.
@[noReceiver]
@[tailrec]
def List.mapAccumLeftGo (f: s → a → Pair s b) (state: s) (done: List b): (xs: List a) → Pair s (List b)
  | [] => MkPair state (List.reverseOnto done [])
  | [x, ..xs] =>
    let next := f state x
    List.mapAccumLeftGo f (Pair.fst next) [Pair.snd next, ..done] xs

--| Maps with a state threaded left to right (Haskell's `mapAccumL`): the final state and the results.
def List.mapAccumLeft (xs: List a) (initial: s) (f: s → a → Pair s b): Pair s (List b) :=
  List.mapAccumLeftGo f initial [] xs

--| Splits a list of pairs into the list of firsts and the list of seconds, in
--| order; `[]` gives `([], [])`. It is two maps, O(n); [`List.zip`] puts them back together.
def List.unzip (ps: List (Pair a b)): Pair (List a) (List b) := MkPair (List.map ps Pair.fst) (List.map ps Pair.snd)

--| Dropping elements never makes a list longer.
theorem List.lengthDropLe ∀ (xs: List a) (n: Nat): List.length (List.drop xs n) ≤ List.length xs := match xs, n with
  | xs, Zero => Nat.leRefl (List.length xs)
  | [], Succ n => byComputing
  | [x, ..xs], Succ n =>
    Nat.leTrans
      (List.length (List.drop xs n))
      (List.length xs)
      (Succ (List.length xs))
      (List.lengthDropLe xs n)
      (Nat.leSucc (List.length xs))

--| Dropping at least one element of a non-empty list leaves a shorter list.
theorem List.dropConsLess ∀ (xs: List a) (n: Nat) (x: a)
    (h: n ≠ 0):
    List.length (List.drop [x, ..xs] n) < List.length [x, ..xs] :=
  match n with
    | Zero => (h byComputing).impossible
    | Succ n => Nat.leLessSucc (List.length (List.drop xs n)) (List.length xs) (List.lengthDropLe xs n)

--| Chunks of `size` elements, in order; the last chunk is shorter when `size` doesn't
--| divide the length. `size ≠ 0` is required (the `pos` argument); [`List.chunksOf`]
--| is the total version.
@[noReceiver]
def List.chunksOfPositive (size: Nat) (xs: List a) [auto pos: size ≠ 0]: List (List a)
    decreasing List.length xs
:=
  match xs with
    | [] => []
    | [y, ..ys] => [
      List.take [y, ..ys] size,
      ..List.chunksOfPositive size (List.drop [y, ..ys] size) [decreasing := List.dropConsLess ys size y pos]
    ]

--| Chunks of `size` elements, in order, the last one shorter if need be:
--| `[1, 2, 3].chunksOf 2` is `[[1, 2], [3]]`. `size = 0` gives the whole list as
--| one chunk (none for an empty list).
def List.chunksOf (xs: List a) (size: Nat): List (List a) := match size with
  | Zero =>
    match xs with
      | [] => []
      | [y, ..ys] => [[y, ..ys]]
  | Succ k => List.chunksOfPositive (Succ k) xs

--| The elements without repeats, keeping the first occurrence of each and the
--| order. `seen` is what came before. Needs only `DecEq`, so it is quadratic:
--| each element is compared with every one kept before it.
@[noReceiver]
def List.uniqueFrom [auto eq: DecEq a] (seen: List a): (xs: List a) → List a
  | [] => []
  | [x, ..xs] => if List.any seen (== x) then List.uniqueFrom seen xs else [x, ..List.uniqueFrom [x, ..seen] xs]

--| `List.unique` for a type with `==` but no ordering: the same result,
--| quadratic. `[3, 1, 3, 2, 1].uniqueDecEq` is `[3, 1, 2]`. With an ordering,
--| use `List.unique` (std/List/Distinct.sw, with the theorems about both),
--| O(n log n).
def List.uniqueDecEq [auto eq: DecEq a] (xs: List a): List a := List.uniqueFrom [] xs

test "List.mapAccumLeft" := [1, 2, 3].mapAccumLeft 0 (s x => MkPair (s + x) (s * x)) == MkPair 6 [0, 2, 9]
test "List.mapAccumLeft empty" := ([]: List Nat).mapAccumLeft 7 (s x => MkPair (s + x) x) == MkPair 7 []
test "List.unzip" := List.unzip [MkPair 1 True, MkPair 2 False] == MkPair [1, 2] [True, False]
test "List.unzip empty" := List.unzip ([]: List (Pair Nat Nat)) == MkPair [] []
test "List.chunksOf" := List.chunksOf [1, 2, 3, 4, 5] 2 == [[1, 2], [3, 4], [5]]
test "List.chunksOf exact" := List.chunksOf [1, 2, 3, 4] 2 == [[1, 2], [3, 4]]
test "List.chunksOf bigger than the list" := List.chunksOf [1, 2] 5 == [[1, 2]]
test "List.chunksOf empty" := List.chunksOf ([]: List Nat) 3 == []
test "List.chunksOf zero is one chunk" :=
  List.chunksOf [1, 2, 3] 0 == [[1, 2, 3]] ∧ List.chunksOf ([]: List Nat) 0 == []
test "List.uniqueDecEq" := [3, 1, 3, 2, 1].uniqueDecEq == [3, 1, 2]
test "List.uniqueDecEq empty" := ([]: List Nat).uniqueDecEq == []
test "List.uniqueDecEq all repeats" := [4, 4, 4].uniqueDecEq == [4]
test "List.uniqueDecEq already distinct" := [2, 5, 1].uniqueDecEq == [2, 5, 1]

--| One step of `List.maxBy`: `x` if its key is larger than `best`'s, otherwise `best`.
def List.maxByStep [auto ord: Ord b] (f: a → b) (best x: a): a := match Ord.compare (f best) (f x) with
  | Less => x
  | _ => best

--| The element with the largest key, or `None` for an empty list. When several
--| keys are largest, the FIRST of those elements wins:
--| `[(1, "a"), (3, "b"), (3, "c")].maxBy Pair.fst` is `Some (3, "b")`.
--| (Haskell's `maximumBy` and Clojure's `max-key` return the last one, so a
--| port must not assume they agree.)
def List.maxBy [auto ord: Ord b] (xs: List a) (f: a → b): Option a := match xs with
  | [] => None
  | [x, ..ys] => Some (List.foldLeft ys x (best y => List.maxByStep f best y))

--| One step of `List.minBy`: `x` if its key is smaller than `best`'s, otherwise `best`.
def List.minByStep [auto ord: Ord b] (f: a → b) (best x: a): a := match Ord.compare (f best) (f x) with
  | Greater => x
  | _ => best

--| The element with the smallest key; on a tie the FIRST one wins, as for
--| `List.maxBy`.
def List.minBy [auto ord: Ord b] (xs: List a) (f: a → b): Option a := match xs with
  | [] => None
  | [x, ..ys] => Some (List.foldLeft ys x (best y => List.minByStep f best y))

--| Whether `x`'s key is at least `best`'s: `List.maxAllBy` keeps the elements
--| for which this holds.
def List.maxAllByKeep [auto ord: Ord b] (f: a → b) (best x: a): Bool := match Ord.compare (f best) (f x) with
  | Greater => False
  | _ => True

--| Every element whose key is the largest, in list order, and `[]` for an
--| empty list: `[(1, "a"), (3, "b"), (2, "c"), (3, "d")].maxAllBy Pair.fst` is
--| `[(3, "b"), (3, "d")]`. Where `List.maxBy` quietly picks the first of a
--| tie, this shows all of them, so a caller can insist on a single winner
--| (`match xs.maxAllBy f with | [best] => …`). `List.memMaxAllBy` says which
--| elements it holds, and `List.maxByHead` that `maxBy` is its first.
def List.maxAllBy [auto ord: Ord b] (xs: List a) (f: a → b): List a := match List.maxBy xs f with
  | None => []
  | Some best => List.filter xs (x => List.maxAllByKeep f best x)

--| Whether `x`'s key is at most `best`'s: `List.minAllBy` keeps the elements
--| for which this holds.
def List.minAllByKeep [auto ord: Ord b] (f: a → b) (best x: a): Bool := match Ord.compare (f x) (f best) with
  | Greater => False
  | _ => True

--| Every element whose key is the smallest, in list order, and `[]` for an
--| empty list, as `List.maxAllBy` is for the largest:
--| `[(3, "z"), (1, "a"), (2, "c"), (1, "b")].minAllBy Pair.fst` is
--| `[(1, "a"), (1, "b")]`.
def List.minAllBy [auto ord: Ord b] (xs: List a) (f: a → b): List a := match List.minBy xs f with
  | None => []
  | Some best => List.filter xs (x => List.minAllByKeep f best x)

--| One step of `List.maxUniqueBy`: the best element so far and whether it is
--| the only one with its key, after seeing `x`. A larger key replaces the
--| best and makes it unique; an equal key keeps the (earlier) best and makes
--| it not unique; a smaller key changes nothing.
def List.maxUniqueByStep [auto ord: Ord b] (f: a → b) (state: Pair a Bool) (x: a): Pair a Bool :=
  match Ord.compare (f state.fst) (f x) with
    | Less => MkPair x True
    | Equal => MkPair state.fst False
    | Greater => state

--| The answer of `List.maxUniqueBy` from its final fold state: the best element if it is unique.
def List.maxUniqueByResult (state: Pair a Bool): Option a := match state.snd with
  | True => Some state.fst
  | False => None

--| The element whose key is strictly the largest, or `None` when the list is
--| empty or two elements tie for the largest key. It is one pass, with no
--| intermediate list. Where `List.maxBy` quietly picks the first of a tie, this
--| refuses to: `[(1, "a"), (3, "b"), (2, "c")].maxUniqueBy Pair.fst` is
--| `Some (3, "b")`, but with a second element of that key added it is `None`. It is
--| `List.maxAllBy` reduced to a single winner: `xs.maxUniqueBy f = Some x`
--| exactly when `xs.maxAllBy f = [x]` (`List.maxUniqueByAllBy`). A key held
--| by equal elements still counts as a tie: `[2, 2].maxUniqueBy (x => x)` is `None`.
def List.maxUniqueBy [auto ord: Ord b] (xs: List a) (f: a → b): Option a := match xs with
  | [] => None
  | [x, ..ys] => List.maxUniqueByResult (List.foldLeft ys (MkPair x True) (List.maxUniqueByStep f))

--| One step of `List.minUniqueBy`: the best element so far and whether it is
--| the only one with its key, after seeing `x`. A smaller key replaces the
--| best and makes it unique; an equal key keeps the (earlier) best and makes
--| it not unique; a larger key changes nothing.
def List.minUniqueByStep [auto ord: Ord b] (f: a → b) (state: Pair a Bool) (x: a): Pair a Bool :=
  match Ord.compare (f state.fst) (f x) with
    | Greater => MkPair x True
    | Equal => MkPair state.fst False
    | Less => state

--| The answer of `List.minUniqueBy` from its final fold state: the best element if it is unique.
def List.minUniqueByResult (state: Pair a Bool): Option a := match state.snd with
  | True => Some state.fst
  | False => None

--| The element whose key is strictly the smallest, or `None` when the list is
--| empty or two elements tie for the smallest key. It is one pass, with no
--| intermediate list. Where `List.minBy` quietly picks the first of a tie, this
--| refuses to: `[(3, "a"), (1, "b"), (2, "c")].minUniqueBy Pair.fst` is
--| `Some (1, "b")`, but with a second element of that key added it is `None`. It is
--| `List.minAllBy` reduced to a single winner: `xs.minUniqueBy f = Some x`
--| exactly when `xs.minAllBy f = [x]` (`List.minUniqueByAllBy`). A key held
--| by equal elements still counts as a tie: `[2, 2].minUniqueBy (x => x)` is `None`.
def List.minUniqueBy [auto ord: Ord b] (xs: List a) (f: a → b): Option a := match xs with
  | [] => None
  | [x, ..ys] => List.minUniqueByResult (List.foldLeft ys (MkPair x True) (List.minUniqueByStep f))

--| The largest value of `f` over the elements, or `None` for an empty list:
--| `[(1, "a"), (3, "b"), (2, "c")].maximumOf Pair.fst` is `Some 3`. Where
--| `List.maxBy` returns the element whose key is largest, this returns the
--| key itself; it is `(xs.map f).maximum` ([`List.maximumOfMap`]), so the
--| `List.maximum` lemmas apply to it.
def List.maximumOf [auto ord: Ord b] (xs: List a) (f: a → b): Option b := List.maximum (List.map xs f)

theorem List.maximumOfMap ∀ [auto ord: Ord b] (xs: List a) (f: a → b):
    List.maximumOf xs f = List.maximum (List.map xs f) :=
  byComputing

--| The smallest value of `f` over the elements, or `None` for an empty list:
--| `[(1, "a"), (3, "b"), (2, "c")].minimumOf Pair.fst` is `Some 1`. Where
--| `List.minBy` returns the element whose key is smallest, this returns the
--| key itself; it is `(xs.map f).minimum` ([`List.minimumOfMap`]), so the
--| `List.minimum` lemmas apply to it.
def List.minimumOf [auto ord: Ord b] (xs: List a) (f: a → b): Option b := List.minimum (List.map xs f)

theorem List.minimumOfMap ∀ [auto ord: Ord b] (xs: List a) (f: a → b):
    List.minimumOf xs f = List.minimum (List.map xs f) :=
  byComputing

--| The longest prefix of elements satisfying `p`. `p` may perform abilities:
--| it runs in list order and isn't called after the first element that fails
--| it.
def List.takeWhile (xs: List a) (p: a → {e} Bool): {e} List a := match xs with
  | [] => []
  | [x, ..ys] => if p x then [x, ..List.takeWhile ys p] else []

--| What is left after `List.takeWhile`: from the first element not satisfying `p`
--| ([`List.takeWhileDropWhile`]).
@[tailrec]
def List.dropWhile (xs: List a) (p: a → Bool): List a := match xs with
  | [] => []
  | [x, ..ys] => if p x then List.dropWhile ys p else [x, ..ys]

--| `List.span`'s loop: `taken` is the prefix so far, reversed.
@[noReceiver]
@[tailrec]
def List.spanOnto (taken: List a) (p: a → {e} Bool): (xs: List a) → {e} Pair (List a) (List a)
  | [] => MkPair (List.reverse taken) []
  | [x, ..xs] => if p x then List.spanOnto [x, ..taken] p xs else MkPair (List.reverse taken) [x, ..xs]

--| `List.takeWhile` and `List.dropWhile` together ([`List.spanTakeDrop`]), in
--| one pass. `p` may perform abilities: it runs in list order and isn't
--| called after the first element that fails it.
def List.span (xs: List a) (p: a → {e} Bool): {e} Pair (List a) (List a) := List.spanOnto [] p xs

--| The first `count` elements and the rest: `xs.splitAt 2` is `(xs.take 2, xs.drop 2)`.
def List.splitAt (xs: List a) (count: Nat): Pair (List a) (List a) := MkPair (List.take xs count) (List.drop xs count)

--| Without the element at `index`, counting from 0 (the same list if there is
--| none): `[1, 2, 3].removeAt 1` is `[1, 3]`.
def List.removeAt: (xs: List a) → (index: Nat) → List a
  | [], _ => []
  | [_, ..xs], Zero => xs
  | [x, ..xs], Succ index => [x, ..List.removeAt xs index]

--| Without the last `count` elements (all of them if there are fewer).
--| `count = 0` gives the list itself; for the first `count`, use [`List.take`].
def List.dropRight (xs: List a) (count: Nat): List a := List.take xs (List.length xs - count)

--| The last `count` elements, in order (all of them if there are fewer):
--| `[1, 2, 3, 4].takeRight 2` is `[3, 4]`. `count = 0` gives `[]`. It is what
--| [`List.dropRight`] leaves out: the two join to the list
--| ([`List.appendDropRightTakeRight`]). Lemmas: [`List.lengthTakeRight`],
--| [`List.takeRightReverse`], [`List.takeRightAll`], [`List.takeRightZero`].
def List.takeRight (xs: List a) (count: Nat): List a := List.drop xs (List.length xs - count)

--| Every suffix, longest first, ending with the empty list:
--| `[1, 2].tails` is `[[1, 2], [2], []]`: one more than the elements ([`List.lengthTails`]).
def List.tails: (xs: List a) → List (List a)
  | [] => [[]]
  | [x, ..xs] => [[x, ..xs], ..List.tails xs]

--| Every run of `size` consecutive elements, in order (sliding windows):
--| `[1, 2, 3, 4].windows 3` is `[[1, 2, 3], [2, 3, 4]]`. A list of length n
--| has n + 1 - size of them: none when it is shorter than `size`, and for
--| `size = 0`, n + 1 empty windows (one before each element and one at the
--| end). Lemmas: [`List.lengthWindows`], [`List.lengthOfMemWindows`],
--| [`List.windowsCons`], [`List.windowsShort`], [`List.windowsTails`].
def List.windows (xs: List a) (size: Nat): List (List a) := List.windowsCount size (List.length xs + 1 - size) xs

--| The first `count` windows of `size` elements of `xs`, one step apart.
@[noReceiver]
def List.windowsCount (size: Nat): (count: Nat) → (xs: List a) → List (List a)
  | Zero, _ => []
  | Succ count, xs => [List.take xs size, ..List.windowsCount size count (List.drop xs 1)]

test "List.windows" :=
  [1, 2, 3, 4].windows 3 == [[1, 2, 3], [2, 3, 4]]
    ∧ [1, 2].windows 3 == []
    ∧ [1, 2].windows 2 == [[1, 2]]
    ∧ [1, 2].windows 0 == [[], [], []]
    ∧ ([]: List Nat).windows 1 == []

--| The index of the first element satisfying `p`, counting from `start`.
@[noReceiver]
@[tailrec]
def List.findIndexFrom (start: Nat) (p: a → Bool): (xs: List a) → Option Nat
  | [] => None
  | [x, ..xs] => if p x then Some start else List.findIndexFrom (Succ start) p xs

--| The index of the first element satisfying `p`, counting from 0, or `None`
--| if none does. For the element itself use [`List.find`]; for the index of a
--| given value, [`List.indexOf`].
def List.findIndex (xs: List a) (p: a → Bool): Option Nat := List.findIndexFrom 0 p xs

--| Each element with its index, counting from `start`.
@[noReceiver]
def List.withIndexFrom (start: Nat): (xs: List a) → List (Pair Nat a)
  | [] => []
  | [x, ..xs] => [MkPair start x, ..List.withIndexFrom (Succ start) xs]

--| Pairs each element with its position, counting from 0, the position first:
--| `["a", "b"].withIndex` is `[(0, "a"), (1, "b")]`. Rust's `enumerate`
--| ([`List.withIndexRange`]).
def List.withIndex (xs: List a): List (Pair Nat a) := List.withIndexFrom 0 xs

--| `f` of each element's index and the element:
--| `["a", "b"].mapWithIndex (index x => "${index}${x}")` is `["0a", "1b"]`.
def List.mapWithIndex (xs: List a) (f: Nat → a → {e} b): {e} List b := xs.withIndex.map (pair => f pair.fst pair.snd)

--| One step of `List.findMap`: the `Some` found, or else the search of the
--| rest, which runs only then. The rest is a function of no arguments so that
--| an effectful `f` isn't called after the first `Some`.
-- A function of its own (not a `match` in `findMap`) so the backends inline
-- it and `findMap` stays a loop.
@[noReceiver]
def List.findMapStep: (first: Option b) → (rest: () → {e} Option b) → {e} Option b
  | Some y, _ => Some y
  | None, rest => rest ()

--| The first `Some` that `f` gives (Lean's `findSome?`, Scala's `collectFirst`):
--| `lines.findMap (match some | Header title => title)` is the first header's title.
--| `f` may perform abilities: it runs in list order and isn't called after the
--| first `Some`.
def List.findMap (xs: List a) (f: a → {e} Option b): {e} Option b := match xs with
  | [] => None
  | [x, ..ys] => List.findMapStep (f x) (() => List.findMap ys f)

--| Maps, then joins: `xs.flatMap f` is `List.concat (List.map xs f)`
--| ([`List.flatMapEqConcatMap`]). `f` may perform abilities, which run in list
--| order. It builds the result in one pass, without the list of lists that
--| `concat (map …)` would make. Its length is the sum of the lengths
--| ([`List.lengthFlatMap`]).
def List.flatMap: (xs: List a) → (f: a → {e} List b) → {e} List b
  | [], _ => []
  | [x, ..rest], f =>
    let ys := f x
    List.append ys (List.flatMap rest f)

--| `flatMap` is `concat` of `map`.
theorem List.flatMapEqConcatMap ∀ (f: a → List b) (xs: List a): List.flatMap xs f = List.concat (List.map xs f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Eq.cong (ys => List.append (f x) ys) (List.flatMapEqConcatMap f rest)

theorem List.flatMapCong ∀ (xs: List a) (f1 f2: a → List b)
    (ef: ∀ (x: a) => f1 x = f2 x):
    List.flatMap xs f1 = List.flatMap xs f2 :=
  calc xs.flatMap f1
    _ = (xs.map f1).concat := List.flatMapEqConcatMap f1 xs
    _ = (xs.map f2).concat := Eq.cong List.concat (List.mapCong xs f1 f2 ef)
    _ = xs.flatMap f2 := (List.flatMapEqConcatMap f2 xs).flipped

--| Every pair, the first elements in order and the second elements within each:
--| `[1, 2].cross ["a", "b"]` is `[(1, "a"), (1, "b"), (2, "a"), (2, "b")]`.
def List.cross (xs: List a) (ys: List b): List (Pair a b) := [for x in xs, y in ys => MkPair x y]

--| Every element with each later one, in order: `[1, 2, 3].pairs` is
--| `[(1, 2), (1, 3), (2, 3)]`. A list of n elements has n(n - 1)/2 of them
--| ([`List.lengthPairs`]).
def List.pairs: (xs: List a) → List (Pair a a)
  | [] => []
  | [x, ..xs] => List.append (List.map xs (y => MkPair x y)) (List.pairs xs)

test "List.maxBy" :=
  [MkPair 2 "bb", MkPair 1 "a", MkPair 3 "ccc"].maxBy Pair.fst == Some (MkPair 3 "ccc")
    ∧ ([]: List Nat).maxBy (x => x) == None
test "List.maxBy first wins a tie" := [MkPair 1 "a", MkPair 3 "b", MkPair 3 "c"].maxBy Pair.fst == Some (MkPair 3 "b")
test "List.maxAllBy" :=
  [MkPair 1 "a", MkPair 3 "b", MkPair 2 "c", MkPair 3 "d"].maxAllBy Pair.fst == [MkPair 3 "b", MkPair 3 "d"]
test "List.maxAllBy a single winner" := [MkPair 1 "a", MkPair 3 "b", MkPair 2 "c"].maxAllBy Pair.fst == [MkPair 3 "b"]
test "List.maxAllBy every element tied" :=
  [MkPair 2 "a", MkPair 2 "b"].maxAllBy Pair.fst == [MkPair 2 "a", MkPair 2 "b"]
test "List.maxAllBy empty" := ([]: List Nat).maxAllBy (x => x) == []
test "List.minAllBy" :=
  [MkPair 3 "z", MkPair 1 "a", MkPair 2 "c", MkPair 1 "b"].minAllBy Pair.fst == [MkPair 1 "a", MkPair 1 "b"]
test "List.minAllBy a single winner" := [MkPair 3 "z", MkPair 1 "a", MkPair 2 "c"].minAllBy Pair.fst == [MkPair 1 "a"]
test "List.minAllBy every element tied" :=
  [MkPair 2 "a", MkPair 2 "b"].minAllBy Pair.fst == [MkPair 2 "a", MkPair 2 "b"]
test "List.minAllBy empty" := ([]: List Nat).minAllBy (x => x) == []
test "List.minBy first wins a tie" :=
  [MkPair 3 "z", MkPair 1 "a", MkPair 1 "b"].minBy Pair.fst == Some (MkPair 1 "a")
    ∧ ([]: List Nat).minBy (x => x) == None
test "List.minUniqueBy a single winner" :=
  [MkPair 3 "z", MkPair 1 "a", MkPair 2 "c"].minUniqueBy Pair.fst == Some (MkPair 1 "a")
    ∧ [MkPair 1 "a", MkPair 3 "z", MkPair 2 "c"].minUniqueBy Pair.fst == Some (MkPair 1 "a")
    ∧ [MkPair 3 "z", MkPair 2 "c", MkPair 1 "a"].minUniqueBy Pair.fst == Some (MkPair 1 "a")
test "List.minUniqueBy ties" :=
  [MkPair 3 "z", MkPair 1 "a", MkPair 1 "b"].minUniqueBy Pair.fst == None
    ∧ [MkPair 1 "a", MkPair 3 "z", MkPair 1 "b"].minUniqueBy Pair.fst == None
    ∧ [MkPair 2 "a", MkPair 2 "b"].minUniqueBy Pair.fst == None
    ∧ [MkPair 2 "a", MkPair 3 "b", MkPair 2 "c", MkPair 1 "d"].minUniqueBy Pair.fst == Some (MkPair 1 "d")
test "List.minUniqueBy singleton and empty" :=
  [7].minUniqueBy (x => x) == Some 7 ∧ ([]: List Nat).minUniqueBy (x => x) == None ∧ [2, 2].minUniqueBy (x => x) == None
test "List.maxUniqueBy a single winner" :=
  [MkPair 1 "z", MkPair 3 "a", MkPair 2 "c"].maxUniqueBy Pair.fst == Some (MkPair 3 "a")
    ∧ [MkPair 3 "a", MkPair 1 "z", MkPair 2 "c"].maxUniqueBy Pair.fst == Some (MkPair 3 "a")
    ∧ [MkPair 1 "z", MkPair 2 "c", MkPair 3 "a"].maxUniqueBy Pair.fst == Some (MkPair 3 "a")
test "List.maxUniqueBy ties" :=
  [MkPair 1 "z", MkPair 3 "a", MkPair 3 "b"].maxUniqueBy Pair.fst == None
    ∧ [MkPair 3 "a", MkPair 1 "z", MkPair 3 "b"].maxUniqueBy Pair.fst == None
    ∧ [MkPair 2 "a", MkPair 2 "b"].maxUniqueBy Pair.fst == None
    ∧ [MkPair 2 "a", MkPair 1 "b", MkPair 2 "c", MkPair 3 "d"].maxUniqueBy Pair.fst == Some (MkPair 3 "d")
test "List.maxUniqueBy singleton and empty" :=
  [7].maxUniqueBy (x => x) == Some 7 ∧ ([]: List Nat).maxUniqueBy (x => x) == None ∧ [2, 2].maxUniqueBy (x => x) == None
test "List.maximumOf" := [2, 9, 4].maximumOf (n => n % 5) == Some 4 ∧ ([]: List Nat).maximumOf (n => n) == None
test "List.minimumOf" := [7, 9, 4].minimumOf (n => n % 5) == Some 2 ∧ ([]: List Nat).minimumOf (n => n) == None
test "List.maximumOf gives the key, not the element" :=
  [MkPair 1 "a", MkPair 3 "b", MkPair 2 "c"].maximumOf Pair.fst == Some 3
test "List.takeWhile and dropWhile" :=
  [1, 2, 5, 1].takeWhile (x => Nat.leq x 2) == [1, 2] ∧ [1, 2, 5, 1].dropWhile (x => Nat.leq x 2) == [5, 1]
test "List.takeWhile all and none" :=
  [1, 2].takeWhile (x => Nat.leq x 8) == [1, 2]
    ∧ [1, 2].dropWhile (x => Nat.leq x 8) == []
    ∧ [4].takeWhile (x => Nat.leq x 2) == []
test "List.span" :=
  List.span [1, 2, 5, 1] (x => Nat.leq x 2) == MkPair [1, 2] [5, 1]
    ∧ List.span ([]: List Nat) (x => Nat.leq x 2) == MkPair [] []
test "List.span dot" := [1, 2, 5, 1].span (x => Nat.leq x 2) == MkPair [1, 2] [5, 1]
test "List.splitAt" :=
  [1, 2, 3].splitAt 1 == MkPair [1] [2, 3] ∧ [1, 2].splitAt 5 == MkPair [1, 2] [] ∧ [1, 2].splitAt 0 == MkPair [] [1, 2]
test "List.dropRight" := [1, 2, 3, 4].dropRight 1 == [1, 2, 3] ∧ [1, 2].dropRight 5 == [] ∧ [1, 2].dropRight 0 == [1, 2]
test "List.takeRight" := [1, 2, 3, 4].takeRight 2 == [3, 4] ∧ [1, 2].takeRight 5 == [1, 2] ∧ [1, 2].takeRight 0 == []
test "List.tails" := [1, 2].tails == [[1, 2], [2], []] ∧ ([]: List Nat).tails == [[]]
test "List.findIndex" := [5, 6, 7].findIndex (x => Nat.leq 6 x) == Some 1 ∧ [5].findIndex (x => Nat.leq 10 x) == None
test "List.withIndex" := ["a", "b"].withIndex == [MkPair 0 "a", MkPair 1 "b"] ∧ ([]: List Nat).withIndex == []
test "List.mapWithIndex" :=
  ["a", "b"].mapWithIndex (index x => "${index}${x}") == ["0a", "1b"]
    ∧ ([]: List Nat).mapWithIndex (index x => index + x) == []
test "List.mapWithIndex is withIndex then map" :=
  [5, 6, 7].mapWithIndex (index x => index * x) == [5, 6, 7].withIndex.map (((index, x)) => index * x)
test "List.findMap" :=
  [1, 2, 3, 4].findMap (x => if Nat.leq 3 x then Some (x * 10) else None) == Some 30
    ∧ [1].findMap (x => (None: Option Nat)) == None
test "List.findMap is the head of filterMap" :=
  [1, 2, 3, 4].findMap (x => if Nat.leq 3 x then Some (x * 10) else None)
    == ([1, 2, 3, 4].filterMap (x => if Nat.leq 3 x then Some (x * 10) else None)).head
    ∧ [1].findMap (x => (None: Option Nat)) == ([1].filterMap (x => (None: Option Nat))).head
test "List.range, both ends" :=
  List.range 2 6 == [2, 3, 4, 5] ∧ List.range 3 4 == [3] ∧ List.range 4 3 == [] ∧ List.range 0 2 == [0, 1]
test "List.flatMap" := [1, 2, 3].flatMap (x => List.replicate x x) == [1, 2, 2, 3, 3, 3]
test "List.contains" := [1, 2, 3].contains 2 ∧ ¬([1, 2, 3].contains 4) ∧ ¬(([]: List Nat).contains 1)
test "List.pairs" :=
  [1, 2, 3].pairs == [MkPair 1 2, MkPair 1 3, MkPair 2 3]
    ∧ ([]: List Nat).pairs == []
    ∧ [1].pairs == ([]: List (Pair Nat Nat))
test "List.pairs count" := List.length (List.range 0 10).pairs == 45

--| Every choice of `size` elements, in the order they come: `[1, 2, 3, 4].combinations 3`
--| is `[[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]]`. Like [`List.pairs`], it
--| chooses by position: equal elements at different places are different
--| choices. `xs.combinations 2` is `xs.pairs` as lists of two, and
--| `xs.combinations 0` is `[[]]`. A choice is a subsequence of `xs` of length
--| `size`, and every such subsequence is a choice ([`List.memCombinations`]).
def List.combinations: (xs: List a) → (size: Nat) → List (List a)
  | _, Zero => [[]]
  | [], Succ _ => []
  | [x, ..xs], Succ k =>
    List.append (List.map (List.combinations xs k) (ys => [x, ..ys])) (List.combinations xs (Succ k))

test "List.combinations" := [1, 2, 3, 4].combinations 3 == [[1, 2, 3], [1, 2, 4], [1, 3, 4], [2, 3, 4]]
test "List.combinations of one and all" :=
  [1, 2, 3].combinations 1 == [[1], [2], [3]] ∧ [1, 2, 3].combinations 3 == [[1, 2, 3]]
test "List.combinations of none, and more than there are" :=
  [1, 2, 3].combinations 0 == [[]]
    ∧ ([]: List Nat).combinations 0 == [[]]
    ∧ [1, 2].combinations 3 == []
    ∧ ([]: List Nat).combinations 1 == []
test "List.combinations chooses by position" := [7, 7, 7].combinations 2 == [[7, 7], [7, 7], [7, 7]]
test "List.combinations 2 agrees with pairs" :=
  [1, 2, 3, 4].combinations 2 == [1, 2, 3, 4].pairs.map (p => [p.fst, p.snd])
test "List.combinations count" := List.length ((List.range 0 10).combinations 4) == 210
test "List.cross" :=
  [1, 2].cross ["a", "b"] == [MkPair 1 "a", MkPair 1 "b", MkPair 2 "a", MkPair 2 "b"] ∧ [1].cross ([]: List Nat) == []

--| Callbacks that agree on the list's elements (not everywhere, as for
--| [`List.mapCong`]) give the same result.
theorem List.mapCongMem ∀ (xs: List a) (f1 f2: a → b)
    (ef: ∀ (x: a) (m: x ∈ xs) => f1 x = f2 x):
    List.map xs f1 = List.map xs f2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ef x (Inl byComputing), List.mapCongMem xs f1 f2 (y m => ef y (Inr m))

theorem List.filterCongMem ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) (m: x ∈ xs) => p1 x = p2 x):
    List.filter xs p1 = List.filter xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ep x (Inl byComputing), List.filterCongMem xs p1 p2 (y m => ep y (Inr m))

theorem List.anyCongMem ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) (m: x ∈ xs) => p1 x = p2 x):
    List.any xs p1 = List.any xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ep x (Inl byComputing), List.anyCongMem xs p1 p2 (y m => ep y (Inr m))

theorem List.allCongMem ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) (m: x ∈ xs) => p1 x = p2 x):
    List.all xs p1 = List.all xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ep x (Inl byComputing), List.allCongMem xs p1 p2 (y m => ep y (Inr m))

--| Predicates that agree on the list's elements (not everywhere) find the same
--| first element, or both find none: `xs.find p1` is `xs.find p2` when
--| `p1 x = p2 x` for every `x ∈ xs`. The [`List.find`] counterpart of
--| [`List.allCongMem`]; use it to swap in a predicate that is only correct on
--| the values being searched.
theorem List.findCongMem ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) (m: x ∈ xs) => p1 x = p2 x):
    List.find xs p1 = List.find xs p2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ep x (Inl byComputing), List.findCongMem xs p1 p2 (y m => ep y (Inr m))

theorem List.foldLeftCongMem ∀ (xs: List a) (z: b) (f1 f2: b → a → b)
    (ef: ∀ (acc: b) (x: a) (m: x ∈ xs) => f1 acc x = f2 acc x):
    List.foldLeft xs z f1 = List.foldLeft xs z f2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Eq.trans
        (Eq.cong (t => List.foldLeft xs t f1) (ef z x (Inl byComputing)))
        (List.foldLeftCongMem xs (f2 z x) f1 f2 (acc y m => ef acc y (Inr m)))

theorem List.occurrencesCongMem ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) (m: x ∈ xs) => p1 x = p2 x):
    List.occurrences xs p1 = List.occurrences xs p2 :=
  List.foldLeftCongMem xs Add.zero (acc x => acc + Bool.toNat (p1 x)) (acc x => acc + Bool.toNat (p2 x)) (acc x m =>
    Eq.cong (t => acc + Bool.toNat t) (ep x m))

theorem List.filterMapCongMem ∀ (xs: List a) (f1 f2: a → Option b)
    (ef: ∀ (x: a) (m: x ∈ xs) => f1 x = f2 x):
    List.filterMap xs f1 = List.filterMap xs f2 :=
  match xs with
    | [] => byComputing
    | [x, ..xs] => rewrite ef x (Inl byComputing), List.filterMapCongMem xs f1 f2 (y m => ef y (Inr m))

--| A property of the accumulator that every step keeps holds at the end of a
--| `foldLeft` if it holds at the start. Use it to carry an invariant through a
--| fold, `q := acc => acc.size ≤ n`, say, when no single element matters
--| ([`List.foldLeftHits`] is the version where one element establishes it).
theorem List.foldLeftKeeps ∀ [q: b → Prop] (f: b → a → b) (xs: List a) (z: b)
    (keeps: ∀ (acc: b) (y: a) => q acc → q (f acc y)) (start: q z):
    q (xs.foldLeft z f) :=
  match xs with
    | [] => start
    | [y, ..rest] => List.foldLeftKeeps [q := q] f rest (f z y) keeps (keeps z y start)

--| Like [`List.foldLeftKeeps`], where each step may also use that the element
--| it folds in is in the list: the step's proof gets `y ∈ xs`.
theorem List.foldLeftKeepsMem ∀ [q: b → Prop] (f: b → a → b) (xs: List a) (z: b)
    (keeps: ∀ (acc: b) (y ∈ xs) => q acc → q (f acc y)) (start: q z):
    q (xs.foldLeft z f) :=
  match xs with
    | [] => start
    | [y, ..rest] =>
      List.foldLeftKeepsMem
        [q := q]
        f
        rest
        (f z y)
        (acc x later => keeps acc x (Inr later))
        (keeps z y (Inl byComputing) start)

--| A fold that every element leaves where it started gives the start back.
--| For a value that the fold keeps rather than returns unchanged, use
--| [`List.foldLeftKeeps`].
theorem List.foldLeftFixed ∀ (f: b → a → b) (start: b) (xs: List a)
    (stays: ∀ (x ∈ xs) => f start x = start):
    xs.foldLeft start f = start :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite stays x (Inl byComputing) then List.foldLeftFixed f start rest (y later => stays y (Inr later))

--| A fold that gives its first component back unchanged each step is the fold
--| without it: if `stepTrail` carries `first` along and does what `stepCopy`
--| does to the rest, then folding `stepTrail` from `(first, found, unbounded)`
--| gives `first` and the fold of `stepCopy`.
theorem List.foldLeftKeepsFirst ∀ (first: s) (values: List a) (found: b) (unbounded: c)
    (stepTrail: (s, b, c) → a → (s, b, c)) (stepCopy: (b, c) → a → (b, c))
    (each: ∀ (found: b) (unbounded: c) (value: a) => stepTrail (first, found, unbounded) value
      = (first, stepCopy (found, unbounded) value)):
    values.foldLeft (first, found, unbounded) stepTrail = (first, values.foldLeft (found, unbounded) stepCopy) :=
  match values with
    | [] => byComputing
    | [value, ..rest] =>
      rewrite each found unbounded value then
        match stepCopy (found, unbounded) value with
          | (more, alsoUnbounded) => List.foldLeftKeepsFirst first rest more alsoUnbounded stepTrail stepCopy each

--| A fold reaches a property `q` once it meets an element that sets it: if
--| every step keeps `q` and the step on `y` makes `q` true whatever the
--| accumulator was, then `q` holds at the end of the `foldLeft` whenever
--| `y ∈ xs`, even if `q` didn't hold at the start. Use it to show that a
--| fold which adds the contribution of each element, such as a set or map
--| built by inserting, has the contribution of a particular member.
theorem List.foldLeftHits ∀ [q: b → Prop] (f: b → a → b) (xs: List a) (z: b) (y: a)
    (member: y ∈ xs)
    (keeps: ∀ (acc: b) (x: a) => q acc → q (f acc x)) (hits: ∀ (acc: b) => q (f acc y)):
    q (xs.foldLeft z f) :=
  match xs with
    | [first, ..rest] =>
      match member with
        | Inl same => List.foldLeftKeeps [q := q] f rest (f z first) keeps (rewrite same then hits z)
        | Inr inRest => List.foldLeftHits [q := q] f rest (f z first) y inRest keeps hits

-- These write `List.range from until`, not `from ..< until`: a file that writes
-- a range needs `Int/Range.sw`, which every program importing `List` would
-- then load.

--| Over a run of numbers, the facts are the run's bounds. `rewrite` tries a
--| function's `…CongRange` lemma first, then `…CongMem`, then `…Cong`, and
--| rewriting inside the function has the facts as hypotheses.
theorem List.mapCongRange ∀ (f1 f2: Nat → b) (from until: Nat)
    (ef: ∀ (x: Nat) (low: from ≤ x) (high: x < until) => f1 x = f2 x):
    List.map (List.range from until) f1 = List.map (List.range from until) f2 :=
  List.mapCongMem (List.range from until) f1 f2 (x m =>
    ef x (And.left (List.memRangeBounds x from until m)) (And.right (List.memRangeBounds x from until m)))

theorem List.filterCongRange ∀ (p1 p2: Nat → Bool) (from until: Nat)
    (ep: ∀ (x: Nat) (low: from ≤ x) (high: x < until) => p1 x = p2 x):
    List.filter (List.range from until) p1 = List.filter (List.range from until) p2 :=
  List.filterCongMem (List.range from until) p1 p2 (x m =>
    ep x (And.left (List.memRangeBounds x from until m)) (And.right (List.memRangeBounds x from until m)))

theorem List.anyCongRange ∀ (p1 p2: Nat → Bool) (from until: Nat)
    (ep: ∀ (x: Nat) (low: from ≤ x) (high: x < until) => p1 x = p2 x):
    List.any (List.range from until) p1 = List.any (List.range from until) p2 :=
  List.anyCongMem (List.range from until) p1 p2 (x m =>
    ep x (And.left (List.memRangeBounds x from until m)) (And.right (List.memRangeBounds x from until m)))

theorem List.allCongRange ∀ (p1 p2: Nat → Bool) (from until: Nat)
    (ep: ∀ (x: Nat) (low: from ≤ x) (high: x < until) => p1 x = p2 x):
    List.all (List.range from until) p1 = List.all (List.range from until) p2 :=
  List.allCongMem (List.range from until) p1 p2 (x m =>
    ep x (And.left (List.memRangeBounds x from until m)) (And.right (List.memRangeBounds x from until m)))

theorem List.occurrencesCongRange ∀ (p1 p2: Nat → Bool) (from until: Nat)
    (ep: ∀ (x: Nat) (low: from ≤ x) (high: x < until) => p1 x = p2 x):
    List.occurrences (List.range from until) p1 = List.occurrences (List.range from until) p2 :=
  List.occurrencesCongMem (List.range from until) p1 p2 (x m =>
    ep x (And.left (List.memRangeBounds x from until m)) (And.right (List.memRangeBounds x from until m)))

theorem List.foldLeftCongRange ∀ (f1 f2: b → Nat → b) (z: b) (from until: Nat)
    (ef: ∀ (acc: b) (x: Nat) (low: from ≤ x) (high: x < until) => f1 acc x = f2 acc x):
    List.foldLeft (List.range from until) z f1 = List.foldLeft (List.range from until) z f2 :=
  List.foldLeftCongMem (List.range from until) z f1 f2 (acc x m =>
    ef acc x (And.left (List.memRangeBounds x from until m)) (And.right (List.memRangeBounds x from until m)))

--| `sumBy` and `count` are folds, so their congruence lemmas are the fold's.
theorem List.sumByCongRange ∀ [auto add: Add c] (f g: Nat → c) (from until: Nat)
    (h: ∀ (x: Nat) => from ≤ x → x < until → f x = g x):
    List.sumBy (List.range from until) f = List.sumBy (List.range from until) g :=
  List.foldLeftCongRange (acc x => acc + f x) (acc x => acc + g x) Add.zero from until (acc x low high =>
    Eq.cong (t => acc + t) (h x low high))

--| The same over `List.rangeFrom c s`, for the calls `rewrite` meets with the
--| range's bounds computed (a numeral start: `List.range 1 (n + 1)` is
--| `List.rangeFrom n 1`, and `(n + 1) - 1` is already `n`). Tried after
--| [`List.mapCongRange`] and its kin.
theorem List.mapCongRangeFrom ∀ (f1 f2: Nat → b) (c s: Nat)
    (ef: ∀ (x: Nat) (low: s ≤ x) (high: x < s + c) => f1 x = f2 x):
    List.map (List.rangeFrom c s) f1 = List.map (List.rangeFrom c s) f2 :=
  List.mapCongMem (List.rangeFrom c s) f1 f2 (x m =>
    ef x (List.memRangeFrom x c s m).left (List.memRangeFrom x c s m).right)

theorem List.filterCongRangeFrom ∀ (p1 p2: Nat → Bool) (c s: Nat)
    (ep: ∀ (x: Nat) (low: s ≤ x) (high: x < s + c) => p1 x = p2 x):
    List.filter (List.rangeFrom c s) p1 = List.filter (List.rangeFrom c s) p2 :=
  List.filterCongMem (List.rangeFrom c s) p1 p2 (x m =>
    ep x (List.memRangeFrom x c s m).left (List.memRangeFrom x c s m).right)

theorem List.anyCongRangeFrom ∀ (p1 p2: Nat → Bool) (c s: Nat)
    (ep: ∀ (x: Nat) (low: s ≤ x) (high: x < s + c) => p1 x = p2 x):
    List.any (List.rangeFrom c s) p1 = List.any (List.rangeFrom c s) p2 :=
  List.anyCongMem (List.rangeFrom c s) p1 p2 (x m =>
    ep x (List.memRangeFrom x c s m).left (List.memRangeFrom x c s m).right)

theorem List.allCongRangeFrom ∀ (p1 p2: Nat → Bool) (c s: Nat)
    (ep: ∀ (x: Nat) (low: s ≤ x) (high: x < s + c) => p1 x = p2 x):
    List.all (List.rangeFrom c s) p1 = List.all (List.rangeFrom c s) p2 :=
  List.allCongMem (List.rangeFrom c s) p1 p2 (x m =>
    ep x (List.memRangeFrom x c s m).left (List.memRangeFrom x c s m).right)

theorem List.occurrencesCongRangeFrom ∀ (p1 p2: Nat → Bool) (c s: Nat)
    (ep: ∀ (x: Nat) (low: s ≤ x) (high: x < s + c) => p1 x = p2 x):
    List.occurrences (List.rangeFrom c s) p1 = List.occurrences (List.rangeFrom c s) p2 :=
  List.occurrencesCongMem (List.rangeFrom c s) p1 p2 (x m =>
    ep x (List.memRangeFrom x c s m).left (List.memRangeFrom x c s m).right)

theorem List.foldLeftCongRangeFrom ∀ (f1 f2: b → Nat → b) (z: b) (c s: Nat)
    (ef: ∀ (acc: b) (x: Nat) (low: s ≤ x) (high: x < s + c) => f1 acc x = f2 acc x):
    List.foldLeft (List.rangeFrom c s) z f1 = List.foldLeft (List.rangeFrom c s) z f2 :=
  List.foldLeftCongMem (List.rangeFrom c s) z f1 f2 (acc x m =>
    ef acc x (List.memRangeFrom x c s m).left (List.memRangeFrom x c s m).right)

--| `sumBy` and `count` are folds, so their congruence lemmas are the fold's.
theorem List.sumByCongRangeFrom ∀ [auto add: Add c] (f g: Nat → c) (c s: Nat)
    (h: ∀ (x: Nat) => s ≤ x → x < s + c → f x = g x):
    List.sumBy (List.rangeFrom c s) f = List.sumBy (List.rangeFrom c s) g :=
  List.foldLeftCongRangeFrom (acc x => acc + f x) (acc x => acc + g x) Add.zero c s (acc x low high =>
    Eq.cong (t => acc + t) (h x low high))

--| Sums agree when their terms agree on the list's elements.
theorem List.sumByCongMem ∀ [auto add: Add b] (xs: List a) (f g: a → b)
    (agree: ∀ (x ∈ xs) => f x = g x):
    List.sumBy xs f = List.sumBy xs g :=
  List.foldLeftCongMem xs Add.zero (acc x => acc + f x) (acc x => acc + g x) (acc x m =>
    Eq.cong (t => acc + t) (agree x m))

--| Products agree when their factors agree on every element.
theorem List.productByCong ∀ [auto mul: Mul b] (xs: List a) (f1 f2: a → b)
    (ef: ∀ (x: a) => f1 x = f2 x):
    List.productBy xs f1 = List.productBy xs f2 :=
  List.foldLeftCong xs Mul.one (acc x => acc * f1 x) (acc x => acc * f2 x) (acc x => Eq.cong (t => acc * t) (ef x))

--| Products agree when their factors agree on the list's elements.
theorem List.productByCongMem ∀ [auto mul: Mul b] (xs: List a) (f g: a → b)
    (agree: ∀ (x ∈ xs) => f x = g x):
    List.productBy xs f = List.productBy xs g :=
  List.foldLeftCongMem xs Mul.one (acc x => acc * f x) (acc x => acc * g x) (acc x m =>
    Eq.cong (t => acc * t) (agree x m))

theorem List.countCongMem ∀ (xs: List a) (p1 p2: a → Bool)
    (ep: ∀ (x: a) (m: x ∈ xs) => p1 x = p2 x):
    List.count xs p1 = List.count xs p2 :=
  List.foldLeftCongMem xs 0 (n x => Nat.succIf n (p1 x)) (n x => Nat.succIf n (p2 x)) (acc x m =>
    Eq.cong (b => Nat.succIf acc b) (ep x m))

--| Two lists with the same head are equal only if their tails are.
theorem List.consInjective ∀ (x: a) (ys zs: List a) (p: [x, ..ys] = [x, ..zs]): ys = zs :=
  Eq.cong (xs => List.drop xs 1) p

--| `List.only` is `Some x` exactly for the list `[x]`.
theorem List.onlySome ∀ (xs: List a) (x: a): List.only xs = Some x ↔ xs = [x] := {
  forward = h =>
    match xs, h with
      | [], h => cases
      | [y], h => rewrite (Eq.cong (.getOrElse y) h)
      | [y, z, ..zs], h => cases,
  backward = h => rewrite h
}

--| `List.only` is `None` exactly when the length isn't 1.
theorem List.onlyNone ∀ (xs: List a): List.only xs = None ↔ List.length xs ≠ 1 := {
  forward = h =>
    match xs, h with
      | [], h => same => Nat.zeroNotSucc 0 same
      | [y], h => cases
      | [y, z, ..zs], h => same => Nat.succNotZero zs.length (Nat.succInjective same),
  backward = h =>
    match xs, h with
      | [], h => byComputing
      | [y], h => Void.impossible (h byComputing)
      | [y, z, ..zs], h => byComputing
}

--| Two equal non-empty lists have the same head: the complement of
--| [`List.consInjective`], which gives the tails when the heads are the same.
theorem List.consInjectiveHead ∀ [x y: a] [xs ys: List a] (p: [x, ..xs] = [y, ..ys]): x = y :=
  Eq.cong (list => (list.get 0).getOrElse x) p
