--| The `NonEmptyList` type and the functions that make one and take it back
--| to a `List`. This file depends on the core alone, so a program that only
--| builds a `NonEmptyList` (`Nat.digits`, `Text.split`) doesn't also load the
--| `List` lemmas that `NonEmptyList.sort`, `NonEmptyList.join` and the rest
--| of `NonEmptyList.sw` need.
-- docs/proposals/non-empty-lists.md

import Std (Eq)

--| A list with at least one element: the first, then the rest.
type NonEmptyList (a: Type) = { head: a, tail: List a }

--| The list of one element.
def NonEmptyList.singleton (x: a): NonEmptyList a := { head = x, tail = [] }

--| `x` in front of a list: `NonEmptyList.cons 1 [2, 3]` is `{ head = 1, tail = [2, 3] }`.
@[noReceiver]
def NonEmptyList.cons (x: a) (rest: List a): NonEmptyList a := { head = x, tail = rest }

--| The elements as a plain `List`: `[xs.head, ..xs.tail]`. It is never empty ([`NonEmptyList.toListNotNil`]).
def NonEmptyList.toList (xs: NonEmptyList a): List a := [xs.head, ..xs.tail]

--| A non-empty list lists its elements: `NonEmptyList.toList`.
instance NonEmptyList.instToList: ToList (NonEmptyList a) a := { toList = NonEmptyList.toList }

--| The list as a `NonEmptyList`, where it is known not to be empty: `auto` finds
--| the proof for a literal, in the `[x, ..rest]` arm of a match and after
--| `if h: xs ≠ [] then`. The result is the list again ([`List.toNonEmptyToList`]).
def List.toNonEmpty (xs: List a) [auto nonEmpty: xs ≠ []]: NonEmptyList a := match xs with
  | [] => Void.absurd (nonEmpty byComputing)
  | [x, ..rest] => { head = x, tail = rest }

--| The list as a `NonEmptyList`, or `None` for an empty list
--| ([`List.nonEmptyNil`], [`List.nonEmptyCons`]). It keeps the list's own head
--| and tail; to keep a proof that the list isn't empty, use [`List.toNonEmpty`].
def List.nonEmpty: (xs: List a) → Option (NonEmptyList a)
  | [] => None
  | [x, ..rest] => Some { head = x, tail = rest }

--| The elements of an optional non-empty list: none for `None`
--| ([`NonEmptyList.orEmptyNonEmpty`] and [`List.nonEmptyOrEmpty`] say it undoes [`List.nonEmpty`]).
def NonEmptyList.orEmpty (group: Option (NonEmptyList a)): List a := match group with
  | None => []
  | Some g => g.toList

--| `orEmpty` of what `nonEmpty` gives is the list again.
theorem NonEmptyList.orEmptyNonEmpty ∀ (xs: List a): NonEmptyList.orEmpty (List.nonEmpty xs) = xs := match xs with
  | [] | [_, .._] => byComputing

--| `nonEmpty` of the elements `orEmpty` gives is the optional list again.
theorem List.nonEmptyOrEmpty ∀ (group: Option (NonEmptyList a)): List.nonEmpty (NonEmptyList.orEmpty group) = group :=
  match group with
    | None => byComputing
    | Some { head, tail } => byComputing

--| The result of `List.toNonEmpty` is the list again.
theorem List.toNonEmptyToList ∀ (xs: List a) [auto nonEmpty: xs ≠ []]: (List.toNonEmpty xs).toList = xs := match xs with
  | [] => (nonEmpty byComputing).impossible
  | [x, ..rest] => byComputing

instance NonEmptyList.instShow [auto show: Show a]: Show (NonEmptyList a) :=
  Show.fromText (xs => Show.list (x => Show.toSource x) xs.toList)

theorem NonEmptyList.toListInjective ∀ (xs ys: NonEmptyList a) (same: xs.toList = ys.toList): xs = ys :=
  match xs, ys with
    | { head = x, tail = s }, { head = y, tail = t } =>
      let heads := List.consInjectiveHead same
      let tails: s = t := Eq.cong (xs => List.drop xs 1) same
      rewrite heads, tails

--| Decides equality from a decision about the elements: the lists' ([`List.decEq`]).
@[noReceiver]
def NonEmptyList.decEq (d: (x: a) → (y: a) → Decidable (x = y)) (xs ys: NonEmptyList a): Decidable (xs = ys) :=
  Decidable.elim
    (List.decEq d xs.toList ys.toList)
    (same => Decidable.yes (NonEmptyList.toListInjective xs ys same))
    (different => Decidable.no (equal => different (Eq.cong NonEmptyList.toList equal)))

instance NonEmptyList.instDecEq [auto decEq: DecEq a]: DecEq (NonEmptyList a) :=
  { decide = NonEmptyList.decEq (x y => DecEq.decide x y) }

--| Ordered as the lists are: lexicographically ([`NonEmptyList.compareToList`]).
instance NonEmptyList.instOrd [auto ord: Ord a]: Ord (NonEmptyList a) :=
  Ord.fromCompare
    (xs ys => Ord.compare xs.toList ys.toList)
    (xs ys h => NonEmptyList.toListInjective xs ys (List.instOrd.equal xs.toList ys.toList h))
    (xs ys => List.instOrd.flip xs.toList ys.toList)
    (xs ys zs => List.instOrd.trans xs.toList ys.toList zs.toList)
