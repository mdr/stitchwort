--| How many calls `NonEmptyList`'s functions make (docs/syntax.md, "Time functions"), in a pure use:
--| as their `List` twins (List/Time.sw), with the first element handled on its own.
-- A file of its own, so that programs that never name a time function
-- don't make these.

--| `NonEmptyList.map` calls `f` once per element, `List.map` once per later
--| element and once for `[]`, and itself and its record a few times.
theorem NonEmptyList.mapTimeIs ∀ (xs: NonEmptyList a) (f: a → b) (fTime: a → Nat):
    NonEmptyList.map.time xs f fTime = xs.sumBy fTime + xs.length + 3 :=
  arithmetic [List.mapTimeIs xs.tail f fTime, List.sumByFrom xs.tail (fTime xs.head) fTime]

--| `NonEmptyList.length` counts the later elements with `List.length`.
theorem NonEmptyList.lengthTimeIs ∀ (xs: NonEmptyList a): NonEmptyList.length.time xs = xs.length + 2 :=
  arithmetic [List.lengthTimeIs xs.tail]

theorem NonEmptyList.toListTimeIs ∀ (xs: NonEmptyList a): NonEmptyList.toList.time xs = 3 := byComputing

--| `NonEmptyList.sumBy` calls `f` and `+` on the first element, then folds the rest from that sum: one call
--| more than `List.sumBy` on `toList`, not counting that `toList`.
theorem NonEmptyList.sumByTimeIs ∀ (xs: NonEmptyList a) (f fTime: a → Nat) (addTime: Nat → Nat → Nat):
    NonEmptyList.sumBy.time xs f fTime addTime = List.sumBy.time xs.toList f fTime addTime + 1 :=
  byComputing

--| Flattening plain lists of `NonEmptyList`s copies each list's elements once, with a few calls per
--| list.
theorem NonEmptyList.flatMapToListTimeAtMost ∀ (xss: List (NonEmptyList a)):
    List.flatMap.time xss NonEmptyList.toList NonEmptyList.toList.time
      ≤ xss.sumBy NonEmptyList.length + 10 * xss.length + 1 :=
  match xss with
    | [] => byComputing
    | [xs, ..rest] =>
      arithmetic [
        NonEmptyList.flatMapToListTimeAtMost rest,
        List.appendTimeIs xs.toList (rest.flatMap NonEmptyList.toList),
        NonEmptyList.toListTimeIs xs,
        List.sumByCons rest xs NonEmptyList.length
      ]

--| `NonEmptyList.flatten` copies each element once, with a few calls per list.
theorem NonEmptyList.flattenTimeAtMost ∀ (xss: NonEmptyList (NonEmptyList a)):
    NonEmptyList.flatten.time xss ≤ xss.sumBy NonEmptyList.length + 10 * xss.length + 10 :=
  arithmetic [
    NonEmptyList.flatMapToListTimeAtMost xss.tail,
    List.appendTimeIs xss.head.tail (xss.tail.flatMap NonEmptyList.toList),
    List.sumByCons xss.tail xss.head NonEmptyList.length
  ]

test "NonEmptyList.lengthTimeIs" :=
  NonEmptyList.length.time { head = 7, tail = [] } == 3 ∧ NonEmptyList.length.time { head = 4, tail = [5, 6] } == 5

--| `NonEmptyList.append` copies the later elements of the first list, as `List.append` does.
theorem NonEmptyList.appendTimeIs ∀ (xs ys: NonEmptyList a):
    NonEmptyList.append.time xs ys = xs.length + NonEmptyList.toList.time ys + 3 :=
  arithmetic [List.appendTimeIs xs.tail ys.toList]

--| `NonEmptyList.appendList` copies the later elements of the first list.
theorem NonEmptyList.appendListTimeIs ∀ (xs: NonEmptyList a) (ys: List a):
    NonEmptyList.appendList.time xs ys = xs.length + 3 :=
  arithmetic [List.appendTimeIs xs.tail ys]

--| `NonEmptyList.filter` calls `p` once per element, and itself and its step once per element, as
--| `List.filter` does, plus one call for the end of the tail.
theorem NonEmptyList.filterTimeIs ∀ (xs: NonEmptyList a) (p: a → Bool) (pTime: a → Nat):
    NonEmptyList.filter.time xs p pTime = xs.sumBy pTime + 2 * xs.length + 4 :=
  arithmetic [
    List.filterTimeIs xs.tail p pTime,
    List.filterStepTimeIs xs.head (xs.tail.filter p) (p xs.head),
    NonEmptyList.sumByHead xs pTime
  ]

--| `NonEmptyList.foldLeft` makes at most `k + 1` calls per element when each step takes at most `k`.
theorem NonEmptyList.foldLeftTimeAtMost ∀ (xs: NonEmptyList a) (initial: b) (f: b → a → b) (fTime: b → a → Nat) (k: Nat)
    (most: ∀ (acc: b) (x: a) => fTime acc x ≤ k):
    NonEmptyList.foldLeft.time xs initial f fTime ≤ (k + 1) * xs.length + 3 :=
  arithmetic [
    List.foldLeftTimeAtMost xs.tail (f initial xs.head) f fTime k most,
    most initial xs.head,
    Nat.mulSucc (k + 1) xs.tail.length
  ]

--| `NonEmptyList.count` makes at most `k + 4` calls per element when each test takes at most `k`.
theorem NonEmptyList.countTimeAtMost ∀ (xs: NonEmptyList a) (p: a → Bool) (pTime: a → Nat) (k: Nat)
    (most: ∀ (x: a) => pTime x ≤ k):
    NonEmptyList.count.time xs p pTime ≤ (k + 4) * xs.length + 4 :=
  arithmetic [
    List.countTimeAtMost xs.tail p pTime k most,
    most xs.head,
    Nat.succIfTimeAtMost (List.count xs.tail p) (p xs.head),
    Nat.mulSucc (k + 4) xs.tail.length
  ]

--| `NonEmptyList.sumBy` makes at most `k + j + 2` calls per element when `f` takes at most `k` and each addition at most `j`.
theorem NonEmptyList.sumByTimeAtMost ∀ (xs: NonEmptyList a) (f fTime: a → Nat) (addTime: Nat → Nat → Nat) (k j: Nat)
    (most: ∀ (x: a) => fTime x ≤ k)
    (mostAdd: ∀ (acc y: Nat) => addTime acc y ≤ j):
    NonEmptyList.sumBy.time xs f fTime addTime ≤ (k + j + 2) * xs.length + 4 :=
  arithmetic [
    NonEmptyList.sumByTimeIs xs f fTime addTime,
    List.sumByTimeAtMost xs.toList f fTime addTime k j most mostAdd
  ]

--| `NonEmptyList.any` makes at most `k + 1` calls per element when each test takes at most `k`, as
--| `List.any` does.
theorem NonEmptyList.anyTimeAtMost ∀ (xs: NonEmptyList a) (p: a → Bool) (pTime: a → Nat) (k: Nat)
    (most: ∀ (x: a) => pTime x ≤ k):
    NonEmptyList.any.time xs p pTime ≤ (k + 1) * xs.length + 3 :=
  let rest := List.anyTimeAtMost xs.tail p pTime k most
  match p xs.head with
    | True => arithmetic [most xs.head, Nat.mulSucc (k + 1) xs.tail.length]
    | False => arithmetic [rest, most xs.head, Nat.mulSucc (k + 1) xs.tail.length]

--| `NonEmptyList.reverseOnto` makes a few calls per element moved.
theorem NonEmptyList.reverseOntoTimeIs ∀ (acc: NonEmptyList a) (ys: List a):
    NonEmptyList.reverseOnto.time acc ys = 3 * List.length ys + 1 :=
  match ys with
    | [] => byComputing
    | [y, ..rest] => arithmetic [NonEmptyList.reverseOntoTimeIs { head = y, tail = [acc.head, ..acc.tail] } rest]

--| `NonEmptyList.reverse` takes time linear in its length.
theorem NonEmptyList.reverseTimeIs ∀ (xs: NonEmptyList a): NonEmptyList.reverse.time xs = 3 * xs.length + 1 :=
  arithmetic [NonEmptyList.reverseOntoTimeIs { head = xs.head, tail = [] } xs.tail]

--| `NonEmptyList.map` is linear in the list's length plus what its function costs in all, whatever
--| that cost is.
theorem NonEmptyList.mapTimeBound: NonEmptyList.map.time ∈ Cost.O (xs.sumBy fTime + n) where n := xs.length :=
  Cost.ofLe _ _ 1 3 (args => arithmetic [NonEmptyList.mapTimeIs args.fst args.snd.fst args.snd.snd])

--| `List.toNonEmpty` is one call, for any proof that the list is not empty.
theorem List.toNonEmptyTimeIs ∀ (xs: List a) (nonEmpty: xs ≠ []): List.toNonEmpty.time xs [nonEmpty := nonEmpty] = 1 :=
  match xs with
    | [] => Void.impossible (nonEmpty byComputing)
    | [x, ..rest] => byComputing

--| `NonEmptyList.sortBy` is `List.sortBy` on `toList` and 5 more calls: `toList`, the conversion back and
--| their own.
theorem NonEmptyList.sortByTimeIs ∀ (xs: NonEmptyList a) (cmp: a → a → Ordering) (cmpTime: a → a → Nat):
    NonEmptyList.sortBy.time xs cmp cmpTime = List.sortBy.time xs.toList cmp cmpTime + 5 :=
  arithmetic [List.toNonEmptyTimeIs (List.sortBy xs.toList cmp) (NonEmptyList.sortByNotNil xs cmp)]

--| `NonEmptyList.sortBy` makes at most `8 * (k + 2) * n * (n.log2 + 1) + 9` calls on a list of `n` elements when
--| each comparison takes at most `k`: [`List.sortByTimeAtMost`] on `toList`, with 5 more calls for the
--| conversions.
theorem NonEmptyList.sortByTimeAtMost ∀ (xs: NonEmptyList a) (cmp: a → a → Ordering) (cmpTime: a → a → Nat) (k: Nat)
    (most: ∀ (x y: a) => cmpTime x y ≤ k):
    NonEmptyList.sortBy.time xs cmp cmpTime ≤ 8 * (k + 2) * xs.length * (xs.length.log2 + 1) + 9 :=
  arithmetic [
    NonEmptyList.sortByTimeIs xs cmp cmpTime,
    List.sortByTimeAtMost xs.toList cmp cmpTime k most,
    NonEmptyList.lengthToList xs
  ]
