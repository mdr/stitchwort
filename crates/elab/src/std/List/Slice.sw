--| A run of a list's elements by position: [`List.slice`], the list
--| counterpart of [`Text.slice`], with its lemmas, and the lengths of
--| [`List.take`] and [`List.drop`] at any count ([`List.lengthTakeMin`],
--| [`List.lengthDropSub`]).
-- A file of its own, so that programs using `take` and `drop` don't check
-- these lemmas.

--| The elements from index `from` up to, not including, `until`, counting
--| from 0: `[10, 20, 30, 40].slice 1 3` is `[20, 30]`. It stops at the end of
--| the list, and is empty when `until ≤ from`, as [`Text.slice`] is. It has
--| `until - from` elements when `until` is within the list
--| ([`List.lengthSlice`]), and none from the end on ([`List.slicePast`]).
def List.slice (xs: List a) (from until: Nat): List a := xs.drop from |> .take (until - from)

--| Taking `n` keeps `n` elements, or the whole list when it is shorter.
theorem List.lengthTakeMin ∀ (xs: List a) (n: Nat): (xs.take n).length = Nat.min n xs.length := match xs, n with
  | xs, Zero => byComputing
  | [], Succ n => byComputing
  | [x, ..xs], Succ n => Eq.trans (Eq.cong Succ (List.lengthTakeMin xs n)) (Nat.minSucc n xs.length).flipped

--| Dropping `n` leaves `xs.length - n` elements (none when `n` is past the end).
theorem List.lengthDropSub ∀ (xs: List a) (n: Nat): (xs.drop n).length = xs.length - n := match xs, n with
  | xs, Zero => byComputing
  | [], Succ n => byComputing
  | [x, ..xs], Succ n => List.lengthDropSub xs n

--| A slice has `until - from` elements, or fewer when the list ends first.
theorem List.lengthSliceMin ∀ (xs: List a) (from until: Nat):
    (xs.slice from until).length = Nat.min (until - from) (xs.length - from) :=
  rewrite <- List.lengthDropSub xs from then List.lengthTakeMin (xs.drop from) (until - from)

--| Ending within the list, a slice has `until - from` elements (none when
--| `until ≤ from`).
theorem List.lengthSlice ∀ (xs: List a) (from until: Nat)
    (within: until ≤ xs.length):
    (xs.slice from until).length = until - from :=
  rewrite List.lengthSliceMin xs from until then Nat.minLeft (until - from) (xs.length - from) (arithmetic)

--| A slice starting at or past the end is empty.
theorem List.slicePast ∀ (xs: List a) (from until: Nat) (past: xs.length ≤ from): xs.slice from until = [] :=
  rewrite List.dropPast xs from past then List.takeNil (until - from)

--| Index `i` of a slice is index `from + i` of the list, within the slice's
--| bounds ([`List.getSlicePast`] past them).
theorem List.getSlice ∀ (xs: List a) (from until i: Nat)
    (inside: i < until - from):
    (xs.slice from until).get i = xs.get (from + i) :=
  Eq.trans (List.getTake (xs.drop from) (until - from) i inside) (List.getDrop xs from i)

--| A slice has nothing at index `until - from` or beyond.
theorem List.getSlicePast ∀ (xs: List a) (from until i: Nat)
    (past: until - from ≤ i):
    (xs.slice from until).get i = None :=
  List.getTakePast (xs.drop from) (until - from) i past

--| Every element of a slice is an element of the list.
theorem List.memSlice ∀ (xs: List a) (from until: Nat) (x: a) (m: x ∈ xs.slice from until): x ∈ xs :=
  List.memDrop xs x from (List.memTake (xs.drop from) x (until - from) m)

test "List.slice" :=
  [10, 20, 30, 40].slice 1 3 == [20, 30]
    ∧ [10, 20, 30, 40].slice 2 10 == [30, 40]
    ∧ [10, 20, 30, 40].slice 3 1 == []
    ∧ [10, 20, 30, 40].slice 5 7 == []
    ∧ [10, 20, 30, 40].slice 0 4 == [10, 20, 30, 40]

theorem List.sliceExample: [10, 20, 30, 40].slice 1 3 = [20, 30] := byComputing
