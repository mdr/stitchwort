--| `Array a`: a sequence with constant-time access by position when a
--| program runs. To proofs an array is its list of elements, `toList`, and
--| every operation is defined on that list, so the list lemmas carry over and
--| nothing here is an axiom. At run time (`stitchwort run`, `--native`, the
--| playground) an array is one buffer, and its operations are natives bound
--| to these definitions by content hash (crates/rt/src/natives.rs).
--|
--| **Cost.** `get`, `getOr`, `getLt`, `size`, `set` and `push` take O(1).
--| `set`, `push` and `pop` change the buffer in place when nothing else
--| holds the array; when something does (an older version kept in a
--| variable, a map, a closure), they copy it first, which is O(n) but still
--| right. `check` warns at such a change (`W-ARRAY-COPY`), and `copy` makes
--| a copy on purpose. `stitchwort run` counts those copies and says so at
--| the end of a run that made many. Keep an array unshared by passing the new version on
--| and not using the old one again. Whole-array operations (`map`,
--| `foldLeft`, …) and `toList` are O(n). Under `--js` an array is a version
--| array: the newest version holds the buffer and each older one a record of
--| the change that tells it apart, so `get`, `set`, `push` and `pop` on the
--| newest are O(1) however many versions were made. An older version is
--| rebuilt (in a loop) the first time it is read or changed, which costs the
--| number of changes since. Whole-array operations are O(n) as above.
--|
--| **Reading.** Three ways, none of which can fail: `get` gives an `Option`,
--| `getOr` takes a fallback, and `getLt` takes a proof that the index is in
--| range, found by `auto`. Out of range, `set` and `modify` leave the array
--| unchanged, as `List.set` does.
-- docs/proposals/arrays.md.

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| A sequence with constant-time access by position when run: `[3, 1, 2].toArray`.
--| To proofs it is its list of elements, and every operation is defined on that list.
type Array (a: Type) = { toList: List a }

-- Building

--| The array of a list's elements, in order: `[3, 1, 2].toArray`. O(n).
def List.toArray (xs: List a): Array a := { toList = xs }

--| The array of a list's elements, in order: `Array.fromList xs` is `xs.toArray`.
def Array.fromList (xs: List a): Array a := { toList = xs }

--| An array lists its elements in order: its `toList` field.
instance Array.instToList: ToList (Array a) a := { toList = Array.toList }

--| The array with no elements.
def Array.empty: Array a := { toList = [] }

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| `count` copies of `x`: how a table indexed by number starts, `Array.replicate (count := 10) 0`.
def Array.replicate (count: Nat) (x: a): Array a := { toList = List.replicate count x }

--| `Array.replicate`'s time, `Array.replicate.time`: `count + 1`, one step per element written, what the native that replaces it
--| costs when a program runs, trusted rather than proved (docs/syntax.md,
--| "Time functions").
@[nativeTime "Array.replicate"]
def Array.replicateTime (count: Nat) (x: a): Nat := count + 1

--| The array of `f 0`, `f 1`, …, `f (count - 1)`. `f` may perform abilities,
--| which run in index order.
def Array.tabulate (count: Nat) (f: Nat → {e} a): {e} Array a := { toList = List.map (0 ..< count) f }

--| The vector's elements as an array.
def Vec.toArray (v: Vec a n): Array a := { toList = Vec.toList v }

--| `array.toList`'s time, `Array.toList.time`: the length plus 1, a copy of
--| the elements into a list, what the native that reads the field costs when
--| a program runs, trusted rather than proved (docs/syntax.md, "Time
--| functions").
@[nativeTime "Array.toList"]
def Array.toListTime (array: Array a): Nat := List.length array.toList + 1

-- Reading

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The number of elements. O(1) when run.
def Array.size (array: Array a): Nat := List.length array.toList

--| `Array.size`'s time, `Array.size.time`: 1, what the native that replaces it
--| costs when a program runs, trusted rather than proved (docs/syntax.md,
--| "Time functions").
@[nativeTime "Array.size"]
def Array.sizeTime (array: Array a): Nat := 1

--| Whether there are no elements.
def Array.isEmpty (array: Array a): Bool := array.size == 0

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The element at `index`, counting from 0, or `None` past the end. O(1) when run.
def Array.get (array: Array a) (index: Nat): Option a := List.get array.toList index

--| `Array.get`'s time, `Array.get.time`: 1, what the native that replaces it
--| costs when a program runs, trusted rather than proved (docs/syntax.md,
--| "Time functions").
@[nativeTime "Array.get"]
def Array.getTime (array: Array a) (index: Nat): Nat := 1

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The element at `index`, or `fallback` past the end. O(1) when run.
def Array.getOr (array: Array a) (index: Nat) (fallback: a): a := List.getOr array.toList index fallback

--| `Array.getOr`'s time, `Array.getOr.time`: 1, what the native that replaces it
--| costs when a program runs, trusted rather than proved (docs/syntax.md,
--| "Time functions").
@[nativeTime "Array.getOr"]
def Array.getOrTime (array: Array a) (index: Nat) (fallback: a): Nat := 1

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The element at an index in range, with the proof found by `auto` or passed
--| by name: `array.getLt 2` when `array` is known to have more than 2
--| elements. O(1) when run.
def Array.getLt (array: Array a) (index: Nat) [auto ok: index < array.size]: a :=
  List.getLt array.toList index [ok := ok]

--| `Array.getLt`'s time, `Array.getLt.time`: 1, what the native that replaces it
--| costs when a program runs, trusted rather than proved (docs/syntax.md,
--| "Time functions").
@[nativeTime "Array.getLt"]
def Array.getLtTime (array: Array a) (index: Nat) [auto ok: index < array.size]: Nat := 1

--| The elements as a vector of the array's size.
def Array.toVec (array: Array a): Vec a array.size := Vec.fromList array.toList

-- Changing

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The array with the element at `index` replaced by `value`; past the end,
--| unchanged. O(1) when run, in place when nothing else holds the array.
def Array.set (array: Array a) (index: Nat) (value: a): Array a := { toList = List.set array.toList index value }

--| `Array.set`'s time, `Array.set.time`: `array.size + 1`, a copy of the array, what the native
--| that replaces it costs when something else holds the array, trusted
--| rather than proved. Where the call is the array's last use, a caller's
--| time charges 1 instead, the change in place (D3949; docs/syntax.md,
--| "Time functions").
@[nativeTime "Array.set"]
def Array.setTime (array: Array a) (index: Nat) (value: a): Nat := array.size + 1

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The array with `value` added at the end. Amortised O(1) when run, in
--| place when nothing else holds the array.
def Array.push (array: Array a) (value: a): Array a := { toList = List.append array.toList [value] }

--| `Array.push`'s time, `Array.push.time`: `array.size + 1`, a copy of the array, what the native
--| that replaces it costs when something else holds the array, trusted
--| rather than proved. Where the call is the array's last use, a caller's
--| time charges 1 instead, the change in place (D3949; docs/syntax.md,
--| "Time functions").
@[nativeTime "Array.push"]
def Array.pushTime (array: Array a) (value: a): Nat := array.size + 1

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The array without its last element, and that element; `None` if it is
--| empty. O(1) when run, in place when nothing else holds the array.
def Array.pop (array: Array a): Option (Array a, a) := match List.reverse array.toList with
  | [] => None
  | [x, ..rest] => Some ({ toList = List.reverse rest }, x)

--| `Array.pop`'s time, `Array.pop.time`: `array.size + 1`, a copy of the array, what the native
--| that replaces it costs when something else holds the array, trusted
--| rather than proved. Where the call is the array's last use, a caller's
--| time charges 1 instead, the change in place (D3949; docs/syntax.md,
--| "Time functions").
@[nativeTime "Array.pop"]
def Array.popTime (array: Array a): Nat := array.size + 1

--| The array with `f` applied to the element at `index`; past the end,
--| unchanged (and `f` not called). In place when nothing else holds the array.
--| `f` may perform abilities.
def Array.modify (array: Array a) (index: Nat) (f: a → {e} a): {e} Array a := match array.get index with
  | Some x => array.set index (f x)
  | None => array

--| The array with the elements at `i` and `j` exchanged; unchanged if either
--| is past the end.
def Array.swap (array: Array a) (i j: Nat): Array a := match array.get i, array.get j with
  | Some x, Some y => (array.set i y).set j x
  | _, _ => array

--| A new array with the same elements, for a copy you mean to make:
--| `array.copy.set i x` keeps `array` as it was and changes the copy. To
--| proofs it is the array itself (`Array.copyEq`). O(n) when run. A change
--| to its result is in place, so the check gives no `W-ARRAY-COPY` there,
--| where `array.set i x` with `array` still used afterwards copies the
--| array just the same, with a warning.
def Array.copy (array: Array a): Array a := { toList = array.toList }

-- The whole array: each is its list's operation, O(n).

--| `f` on each element, in order. `f` may perform abilities, such as `Fail`,
--| as in `List.map`: `array.map Range.read` fails at the first element that
--| isn't a range. With a pure `f` the row is empty and this is the plain map.
def Array.map (array: Array a) (f: a → {e} b): {e} Array b := { toList = List.map array.toList f }

--| `f` on each element and its index, in order. `f` may perform abilities,
--| which run in element order.
def Array.mapWithIndex (array: Array a) (f: Nat → a → {e} b): {e} Array b :=
  { toList = List.mapWithIndex array.toList f }

--| Left fold: `[x, y].toArray.foldLeft initial f` is `f (f initial x) y`. `f` may
--| perform abilities, which run in element order.
def Array.foldLeft (array: Array a) (initial: b) (f: b → a → {e} b): {e} b := List.foldLeft array.toList initial f

--| Whether some element satisfies `p`. `p` may perform abilities; it stops being
--| called once an element satisfies it.
def Array.any (array: Array a) (p: a → {e} Bool): {e} Bool := List.any array.toList p

--| Whether every element satisfies `p`. `p` may perform abilities; it stops being
--| called once an element fails it.
def Array.all (array: Array a) (p: a → {e} Bool): {e} Bool := List.all array.toList p

--| How many elements satisfy `p`. `p` may perform abilities, which run in element order.
def Array.count (array: Array a) (p: a → {e} Bool): {e} Nat := List.count array.toList p

--| Each element with its index: `["a", "b"].toArray.withIndex` is `[(0, "a"), (1, "b")]`.
def Array.withIndex (array: Array a): List (Nat, a) := List.withIndex array.toList

--| The sum of the elements.
def Array.sum (array: Array Nat): Nat := List.sum array.toList

--| The elements satisfying `p`, in order: `[1, 2, 3, 4].toArray.filter (x => x > 2)` is `[3, 4]`.
--| `p` may perform abilities, which run in element order.
def Array.filter (array: Array a) (p: a → {e} Bool): {e} Array a := { toList = List.filter array.toList p }

--| The first element satisfying `p`, if any. `p` may perform abilities; it stops being
--| called once an element satisfies it.
def Array.find (array: Array a) (p: a → {e} Bool): {e} Option a := List.find array.toList p

--| Right fold: `[x, y].toArray.foldRight initial f` is `f x (f y initial)`. `f` may
--| perform abilities, which run from the last element to the first.
def Array.foldRight (array: Array a) (initial: b) (f: a → b → {e} b): {e} b := List.foldRight array.toList initial f

--| The elements in the opposite order: `[1, 2, 3].toArray.reverse` is `[3, 2, 1]`.
def Array.reverse (array: Array a): Array a := { toList = List.reverse array.toList }

--| Whether some element equals `x`.
def Array.contains [auto eq: DecEq a] (array: Array a) (x: a): Bool := x ∈ array.toList

--| The first `count` elements (all of them if there are fewer).
def Array.take (array: Array a) (count: Nat): Array a := { toList = List.take array.toList count }

--| All but the first `count` elements (none if there are fewer).
def Array.drop (array: Array a) (count: Nat): Array a := { toList = List.drop array.toList count }

--| The elements of `array` followed by those of `other`: `[1].toArray.append [2, 3].toArray` is `[1, 2, 3]`.
def Array.append (array other: Array a): Array a := { toList = List.append array.toList other.toList }

-- Equality, order and printing

--| Arrays with the same list are the same array.
theorem Array.toListInjective ∀ (a b: Array t) (h: a.toList = b.toList): a = b := match a, b with
  | { toList = xs }, { toList = ys } => Eq.cong (zs => ({ toList = zs }: Array t)) h

--| `==` on arrays: they're equal exactly when their lists are.
instance Array.instDecEq [auto decEq: DecEq a]: DecEq (Array a) := {
  decide = u v =>
    if h: u.toList = v.toList then Decidable.yes (Array.toListInjective u v h)
    else Decidable.no (e => h (Eq.cong (.toList) e))
}

--| Arrays in order: lexicographic, as their lists (`List.instOrd`).
instance Array.instOrd [auto ord: Ord a]: Ord (Array a) := Ord.byKey (.toList) Array.toListInjective

--| As the expression that builds it: `[3, 1, 2].toArray`.
instance Array.instShow [auto show: Show a]: Show (Array a) :=
  Show.fromText (array => Text.append (Show.list (x => Show.toSource x) array.toList) ".toArray")

-- Lemmas

--| Lists that agree at every index are equal (past the end, both give `None`).
theorem List.extGet ∀ (xs ys: List a) (h: ∀ (i: Nat) => List.get xs i = List.get ys i): xs = ys := match xs, ys with
  | [], [] => byComputing
  | [], [y, ..ys] => Void.impossible (Option.noneNotSome y (h 0))
  | [x, ..xs], [] => Void.impossible (Option.noneNotSome x (h 0).flipped)
  | [x, ..xs], [y, ..ys] =>
    Eq.trans
      (Eq.cong (z => [z, ..xs]) (Option.someInjective (h 0)))
      (Eq.cong (Cons y) (List.extGet xs ys (i => h (Succ i))))

--| Arrays that agree at every index are equal.
theorem Array.ext ∀ (a b: Array t) (h: ∀ (i: Nat) => a.get i = b.get i): a = b :=
  Array.toListInjective a b (List.extGet a.toList b.toList h)

--| `toList` of the array of a list is the list.
theorem Array.toListFromList ∀ (xs: List a): (Array.fromList xs).toList = xs := byComputing

--| `List.toArray` and `toList` are inverse.
theorem Array.toListToArray ∀ (xs: List a): xs.toArray.toList = xs := byComputing

--| The array of an array's list is the array.
theorem Array.fromListToList ∀ (array: Array a): Array.fromList array.toList = array := match array with
  | { toList = xs } => byComputing

--| A copy is the array it copies.
theorem Array.copyEq ∀ (array: Array a): array.copy = array := match array with | { toList = xs } => byComputing

--| The size is the list's length.
theorem Array.sizeToList ∀ (array: Array a): array.size = List.length array.toList := byComputing

--| `Array.tabulate n f` has `n` elements.
theorem Array.sizeTabulate ∀ (n: Nat) (f: Nat → a): (Array.tabulate n f).size = n :=
  Eq.trans (List.lengthMap (0 ..< n) f) (List.lengthRange 0 n)

--| In range, `getOr` of a `tabulate` is the function at that index, whatever the fallback.
theorem Array.getOrTabulate ∀ (n: Nat) (f: Nat → a) (i: Nat) (d: a) (h: i < n): (Array.tabulate n f).getOr i d = f i :=
  Eq.trans (List.getOrMapRange f d n 0 i h) (Eq.cong f (Nat.addZero i))

--| `getLt` finds what `get` finds.
theorem Array.getLtGet ∀ (array: Array a) (i: Nat)
    (ok: i < array.size):
    array.get i = Some (array.getLt i [ok := ok]) :=
  List.getLtGet array.toList i ok

--| `getOr` is `get` with the fallback for `None`.
theorem Array.getOrGet ∀ (array: Array a) (i: Nat) (d: a): array.getOr i d = (array.get i).getOrElse d :=
  List.getOrGet array.toList i d

--| An index is in range exactly when `get` finds something there.
theorem Array.getPast ∀ (array: Array a) (i: Nat) (h: array.size ≤ i): array.get i = None :=
  List.getPast array.toList i h

--| `set` keeps the size, whether or not the index is in range.
theorem Array.sizeSet ∀ (array: Array a) (i: Nat) (v: a): (array.set i v).size = array.size :=
  List.lengthSet array.toList i v

--| In range, `get` after a `set` finds the new value.
theorem Array.getSet ∀ (array: Array a) (i: Nat) (v: a) (h: i < array.size): (array.set i v).get i = Some v :=
  List.getSet array.toList i v h

--| At another index, `set` changes nothing `get` finds.
theorem Array.getSetOther ∀ (array: Array a) (i: Nat) (v: a) (j: Nat) (h: j ≠ i): (array.set i v).get j = array.get j :=
  List.getSetOther array.toList i v j h

--| In range, `getOr` after a `set` finds the new value, whatever the fallback.
theorem Array.getOrSet ∀ (array: Array a) (i: Nat) (v d: a) (h: i < array.size): (array.set i v).getOr i d = v :=
  Eq.trans (Array.getOrGet (array.set i v) i d) (Eq.cong (o => Option.getOrElse o d) (Array.getSet array i v h))

--| At another index, `set` changes nothing `getOr` finds.
theorem Array.getOrSetOther ∀ (array: Array a) (i: Nat) (v: a) (j: Nat) (d: a)
    (h: j ≠ i):
    (array.set i v).getOr j d = array.getOr j d :=
  calc (array.set i v).getOr j d
    _ = ((array.set i v).get j).getOrElse d := Array.getOrGet (array.set i v) j d
    _ = (array.get j).getOrElse d := Eq.cong (o => Option.getOrElse o d) (Array.getSetOther array i v j h)
    _ = array.getOr j d := (Array.getOrGet array j d).flipped

--| Writing back what `getOr` found at an index undoes a `set` there, in range
--| or past the end.
theorem Array.setBack ∀ (cells: Array a) (i: Nat) (v d: a): (cells.set i v).set i (cells.getOr i d) = cells :=
  match cells with | { toList = xs } => Eq.cong (ys => ({ toList = ys }: Array a)) (List.setBack xs i v d)

--| If `getOr` finds something other than the fallback, the index is in range.
theorem Array.ltSizeOfGetOr ∀ (cells: Array a) (i: Nat) (d: a) (present: cells.getOr i d ≠ d): i < cells.size :=
  if inside: i < cells.size then inside
  else
    let past := Array.getPast cells i (Nat.leOfNotLt i cells.size inside)
    Void.impossible (present (rewrite Array.getOrGet cells i d, past))

--| Past the end, `set` leaves the array unchanged.
theorem Array.setPast ∀ (array: Array a) (i: Nat) (v: a) (h: array.size ≤ i): array.set i v = array :=
  Array.ext (array.set i v) array (j =>
    if same: j = i then
      Eq.trans
        (Array.getPast (array.set i v) j (rewrite Array.sizeSet array i v, same then h))
        (Eq.flipped (Array.getPast array j (rewrite same then h)))
    else Array.getSetOther array i v j same)

--| `push` adds one to the size.
theorem Array.sizePush ∀ (array: Array a) (v: a): (array.push v).size = array.size + 1 :=
  List.lengthAppend array.toList [v]

--| `push` keeps the elements that were there.
theorem Array.getPush ∀ (array: Array a) (v: a) (i: Nat) (h: i < array.size): (array.push v).get i = array.get i :=
  List.getAppendLeft array.toList [v] i h

--| After a `push`, the last element is the new one.
theorem Array.getPushLast ∀ (array: Array a) (v: a): (array.push v).get array.size = Some v :=
  rewrite List.getAppendRight array.toList [v] array.size (Nat.leRefl array.size), Nat.subSelf array.size

--| `pop` undoes `push`.
theorem Array.popPush ∀ (array: Array a) (v: a): (array.push v).pop = Some (array, v) :=
  rewrite List.reverseSnoc array.toList v, List.reverseReverse array.toList, Array.fromListToList array

--| Reading below the old size after a push reads the array.
theorem Array.getOrPush ∀ (array: Array a) (v: a) (i: Nat) (d: a)
    (h: i < array.size):
    (array.push v).getOr i d = array.getOr i d :=
  rewrite Array.getOrGet (array.push v) i d, Array.getPush array v i h, Array.getOrGet array i d

--| Reading at the old size after a push reads what was pushed.
theorem Array.getOrPushLast ∀ (array: Array a) (v d: a): (array.push v).getOr array.size d = v :=
  rewrite Array.getOrGet (array.push v) array.size d, Array.getPushLast array v

--| `modify` keeps the size.
theorem Array.sizeModify ∀ (array: Array a) (i: Nat) (f: a → a): (array.modify i f).size = array.size :=
  match h: array.get i with
    | Some x => Array.sizeSet array i (f x)
    | None => byComputing

--| In range, `getOr` after a `modify` finds `f` of the old element at the
--| modified index, and the old element elsewhere.
theorem Array.getOrModify ∀ (array: Array a) (j: Nat) (f: a → a) (i: Nat) (d: a)
    (inside: i < array.size):
    (array.modify j f).getOr i d = if j == i then f (array.getOr i d) else array.getOr i d :=
  match found: array.get j with
    | Some x =>
      match same: j == i with
        | True =>
          let e: j = i := arithmetic
          let before: array.getOr j d = x := List.getOrOfGet array.toList j d x found
          rewrite <- e, Array.getOrSet array j (f x) d (arithmetic), before
        | False => rewrite Array.getOrSetOther array j (f x) i d (e => arithmetic)
    | None =>
      match same: j == i with
        | False => byComputing
        | True =>
          let e: j = i := arithmetic
          let there := Array.getLtGet array i inside
          rewrite e, there at found then (Option.someNotNone _ found).impossible

--| `replicate` has `count` elements.
theorem Array.sizeReplicate ∀ (count: Nat) (x: a): (Array.replicate count x).size = count :=
  List.lengthReplicate x count

--| Every element of `replicate` is `x`.
theorem Array.getOrReplicate ∀ (count: Nat) (x: a) (i: Nat): (Array.replicate count x).getOr i x = x :=
  List.getOrReplicate x i count

--| `map` keeps the size.
theorem Array.sizeMap ∀ (array: Array a) (f: a → b): (array.map f).size = array.size := List.lengthMap array.toList f

--| `map` applies `f` at each index.
theorem Array.getMap ∀ (array: Array a) (f: a → b) (i: Nat): (array.map f).get i = (array.get i).map f :=
  List.getMap array.toList f i

--| `foldLeft` is the list's.
theorem Array.foldLeftToList ∀ (array: Array a) (initial: b) (f: b → a → b):
    array.foldLeft initial f = List.foldLeft array.toList initial f :=
  byComputing

--| `filter` is the list's.
theorem Array.toListFilter ∀ (array: Array a) (p: a → Bool): (array.filter p).toList = List.filter array.toList p :=
  byComputing

--| Reading a mapped array with a mapped fallback is mapping what is read,
--| at any index: past the end both sides are `f d`.
theorem Array.getOrMap ∀ (array: Array a) (i: Nat) (d: a) (f: a → b):
    (array.map f).getOr i (f d) = f (array.getOr i d) :=
  List.getOrMap array.toList i d f

--| Arrays of one size that read the same at every index inside, with some
--| fallback `d`, are equal: [`Array.ext`] without `Option`.
theorem Array.extGetOr ∀ (d: a) (first second: Array a)
    (sameSize: first.size = second.size)
    (same: ∀ (i: Nat) => i < first.size → first.getOr i d = second.getOr i d):
    first = second :=
  Array.toListInjective first second (List.extGetOr d first.toList second.toList sameSize same)

--| A fold over `items` whose every step keeps the array's size ends with
--| the size it started with.
theorem Array.sizeFoldLeftKeeps ∀ (items: List b) (start: Array a) (step: Array a → b → Array a)
    (keeps: ∀ (array: Array a) (item: b) => (step array item).size = array.size):
    (items.foldLeft start step).size = start.size :=
  match items with
    | [] => byComputing
    | [item, ..rest] => Eq.trans (Array.sizeFoldLeftKeeps rest (step start item) step keeps) (keeps start item)

--| Reversing keeps the size.
theorem Array.sizeReverse ∀ (array: Array a): array.reverse.size = array.size := List.lengthReverse array.toList

--| Appending adds the sizes.
theorem Array.sizeAppend ∀ (array other: Array a): (array.append other).size = array.size + other.size :=
  List.lengthAppend array.toList other.toList

--| The vector of an array has the array's elements.
theorem Array.toVecToList ∀ (array: Array a): Vec.toList array.toVec = array.toList := Vec.toListFromList array.toList

--| A small array for the tests below: 3, 1 and 2.
def Array.example: Array Nat := [3, 1, 2].toArray

test "array: filter, find, reverse, take, drop, append" :=
  Array.example.filter (x => x > 1) == [3, 2].toArray
    ∧ Array.example.find (x => x < 3) == Some 1
    ∧ Array.example.reverse == [2, 1, 3].toArray
    ∧ Array.example.take 2 == [3, 1].toArray
    ∧ Array.example.drop 2 == [2].toArray
    ∧ Array.example.append Array.example == [3, 1, 2, 3, 1, 2].toArray
    ∧ Array.example.contains 2
    ∧ ¬(Array.example.contains 5)
    ∧ Array.example.foldRight 0 (x acc => acc * 10 + x) == 213

test "array: get" := Array.example.get 1 == Some 1 ∧ Array.example.get 3 == None
test "array: getOr" := Array.example.getOr 0 9 == 3 ∧ Array.example.getOr 5 9 == 9
test "array: getLt" := Array.example.getLt 2 == 2
test "array: size" := Array.example.size == 3 ∧ (Array.empty: Array Nat).size == 0 ∧ (Array.empty: Array Nat).isEmpty
test "array: set" := (Array.example.set 1 7).toList == [3, 7, 2]
test "array: set past the end leaves it" := (Array.example.set 3 7).toList == [3, 1, 2]
test "array: push and pop" :=
  (Array.example.push 4).toList == [3, 1, 2, 4] ∧ Array.example.pop == Some ([3, 1].toArray, 2)
test "array: pop of empty" := (Array.empty: Array Nat).pop == None
test "array: modify" :=
  (Array.example.modify 0 (x => x * 10)).toList == [30, 1, 2] ∧ Array.example.modify 9 Succ == Array.example
test "array: swap" := (Array.example.swap 0 2).toList == [2, 1, 3] ∧ Array.example.swap 0 5 == Array.example
test "array: replicate and tabulate" :=
  (Array.replicate 3 'x').toList == ['x', 'x', 'x'] ∧ (Array.tabulate 4 (i => i * i)).toList == [0, 1, 4, 9]
test "array: tabulate size and getOr" :=
  (Array.tabulate 4 (i => i * i)).size == 4
    ∧ (Array.tabulate 4 (i => i * i)).getOr 3 99 == 9
    ∧ (Array.tabulate 4 (i => i * i)).getOr 4 99 == 99
test "array: whole-array operations" :=
  (Array.example.map Succ).toList == [4, 2, 3]
    ∧ Array.example.foldLeft 0 (+) == 6
    ∧ Array.example.sum == 6
    ∧ Array.example.count (x => x > 1) == 2
    ∧ Array.example.any (x => x == 2)
    ∧ Array.example.all (x => x > 0)
    ∧ Array.example.withIndex == [(0, 3), (1, 1), (2, 2)]
    ∧ (Array.example.mapWithIndex (i x => i + x)).toList == [3, 2, 4]
test "array: show" := Show.toText Array.example == "[3, 1, 2].toArray"
test "array: order" := [1, 2].toArray < [1, 3].toArray
