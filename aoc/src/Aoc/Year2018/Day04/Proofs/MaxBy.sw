--| What `maxBy` and `maxKeyBy` find, for `Nat` keys: an element of the
--| list, or an entry of the map, whose key no other beats.

namespace Aoc.Year2018.Day04.Proofs
import Std (Eq, List, Map, Nat, Option)

--| One step of `maxBy` keeps `best` or takes `x`, and its key is at least
--| both of theirs. Local until SW-5290 lands in std.
theorem maxByStepFacts ∀ (f: a → Nat) (best x: a):
    (List.maxByStep f best x = best ∨ List.maxByStep f best x = x)
      ∧ f best ≤ f (List.maxByStep f best x)
      ∧ f x ≤ f (List.maxByStep f best x) :=
  match compared: Nat.compare (f best) (f x) with
    | Less =>
      let less := Nat.lessOfCompare (f best) (f x) compared
      (Inr byComputing, arithmetic, arithmetic)
    | Equal =>
      let same := Nat.compareEqual (f best) (f x) compared
      (Inl byComputing, arithmetic, arithmetic)
    | Greater =>
      let flipped: Nat.compare (f x) (f best) = Less := rewrite Nat.compareFlip (f best) (f x), compared
      let less := Nat.lessOfCompare (f x) (f best) flipped
      (Inl byComputing, arithmetic, arithmetic)

--| `maxBy`'s fold from `best` over `ys` ends at `best` or an element of
--| `ys`, with a key at least `best`'s and every element's. Local until
--| SW-5290 lands in std.
theorem foldMaxByFacts ∀ (f: a → Nat) (ys: List a) (best: a):
    (ys.foldLeft best (b y => List.maxByStep f b y) = best ∨ ys.foldLeft best (b y => List.maxByStep f b y) ∈ ys)
      ∧ f best ≤ f (ys.foldLeft best (b y => List.maxByStep f b y))
      ∧ ∀ (y: a) => y ∈ ys → f y ≤ f (ys.foldLeft best (b y => List.maxByStep f b y)) :=
  match ys with
    | [] => (Inl byComputing, arithmetic, (y inNil => inNil.impossible))
    | [y, ..rest] =>
      let (stepIs, bestLe, yLe) := maxByStepFacts f best y
      let (endIs, stepLe, restLe) := foldMaxByFacts f rest (List.maxByStep f best y)
      let ends := match endIs with
        | Inl atStep =>
          match stepIs with
            | Inl kept => Inl (Eq.trans atStep kept)
            | Inr took => Inr (Inl (Eq.trans atStep took).flipped)
        | Inr inRest => Inr (Inr inRest)
      (
        ends,
        arithmetic,
        (other inList =>
          match inList with
            | Inl same => rewrite <- same then arithmetic
            | Inr inRest => restLe other inRest)
      )

--| `maxBy` finds an element of the list whose key is at least every
--| element's. Local until SW-5290 lands in std.
theorem maxByFacts ∀ (f: a → Nat) (xs: List a) (best: a)
    (found: xs.maxBy f = Some best):
    best ∈ xs ∧ ∀ (y: a) => y ∈ xs → f y ≤ f best :=
  match xs with
    | [x, ..ys] =>
      let folded := Option.someInjective found
      let (endIs, xLe, ysLe) := foldMaxByFacts f ys x
      let isMember := match endIs with
        | Inl atX => Inl (Eq.trans atX.flipped folded)
        | Inr inYs => Inr (rewrite folded at inYs then inYs)
      (
        isMember,
        (y inList =>
          match inList with
            | Inl same => rewrite <- same, <- folded then xLe
            | Inr inYs => rewrite <- folded then ysLe y inYs)
      )

--| `maxBy` finds nothing only in an empty list. Local until SW-5290 lands
--| in std.
theorem maxByNone ∀ (f: a → Nat) (xs: List a) (y: a) (inList: y ∈ xs): xs.maxBy f ≠ None := match xs with
  | [x, ..ys] => Option.someNotNone _

--| `Map.maxBy` finds an entry of the map whose key under `f` is at least
--| every entry's. Local until SW-5290 lands in std.
theorem mapMaxByFacts ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (key: k) (value: v)
    (found: m.maxBy f = Some (key, value)):
    m.get key = Some value
      ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue → f other otherValue ≤ f key value :=
  let (isMember, atMost) :=
    maxByFacts (e => f e.fst e.snd) m.toList (key, value) (rewrite <- Map.maxByToList m f then found)
  (
    (Map.memToList m key value).forward isMember,
    (other otherValue there => atMost (other, otherValue) ((Map.memToList m other otherValue).backward there))
  )

--| `Map.maxBy` finds something in a map with an entry. Local until SW-5290
--| lands in std.
theorem mapMaxByNone ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (key: k) (value: v)
    (there: m.get key = Some value):
    m.maxBy f ≠ None :=
  rewrite Map.maxByToList m f then
    maxByNone (e => f e.fst e.snd) m.toList (key, value) ((Map.memToList m key value).backward there)

--| `Map.maxKeyBy` finds a key of the map whose value under `f` is at least
--| every entry's. Local until SW-5290 lands in std.
theorem maxKeyByFacts ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (key: k)
    (found: m.maxKeyBy f = Some key):
    ∃ (value: v) => m.get key = Some value
      ∧ ∀ (other: k) (otherValue: v) => m.get other = Some otherValue → f other otherValue ≤ f key value :=
  rewrite Map.maxKeyByMaxBy m f at found then
    match entry: m.maxBy f with
      | Some (entryKey, value) =>
        let same: entryKey = key := Option.someInjective found
        let (there, atMost) := mapMaxByFacts m f entryKey value entry
        rewrite <- same then (value, there, atMost)

--| `Map.maxKeyBy` finds something in a map with an entry. Local until
--| SW-5290 lands in std.
theorem maxKeyByNone ∀ [auto ord: Ord k] (m: Map k v) (f: k → v → Nat) (key: k) (value: v)
    (there: m.get key = Some value):
    m.maxKeyBy f ≠ None :=
  rewrite Map.maxKeyByMaxBy m f then
    match entry: m.maxBy f with
      | None => (mapMaxByNone m f key value there entry).impossible
      | Some found => Option.someNotNone _
