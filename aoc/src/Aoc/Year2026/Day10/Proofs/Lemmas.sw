--| Generic lemmas the part 1 proof uses: sums and products whose terms
--| may fail.

namespace Aoc.Year2026.Day10.Proofs
import Std (Eq, Exists, Fail, List, Nat, NonEmptyList, Option, Result)

--| A fold whose steps may fail: it fails as the first failing step does,
--| or folds every step's value.
theorem foldLeftToResult ∀ (f: a → {Fail} b) (step: c → b → c) (xs: List a) (acc: c):
    Fail.toResult (() => List.foldLeft xs acc (acc x => step acc (f x)))
      = Result.map (Result.traverse xs (x => Fail.toResult (() => f x))) (ys => List.foldLeft ys acc step) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite Result.traverseCons (z => Fail.toResult (() => f z)) x rest then
        match reify (() => f x) with
          | return y =>
            rewrite foldLeftToResult f step rest (step acc y),
                Result.mapMap
                  (Cons y)
                  (ys => List.foldLeft ys acc step)
                  (Result.traverse rest (z => Fail.toResult (() => f z)))
          | Fail.stop msg, _ => byComputing

--| A sum over a non-empty list whose terms may fail.
theorem sumByToResult ∀ (f: a → {Fail} Nat) (xs: NonEmptyList a):
    Fail.toResult (() => xs.sumBy f)
      = Result.map (Result.traverse xs.toList (x => Fail.toResult (() => f x))) (ys => ys.sum) :=
  foldLeftToResult f (acc y => acc + y) xs.toList 0

--| A product over a non-empty list whose terms may fail.
theorem productByToResult ∀ (f: a → {Fail} Nat) (xs: NonEmptyList a):
    Fail.toResult (() => xs.productBy f)
      = Result.map (Result.traverse xs.toList (x => Fail.toResult (() => f x))) (ys => ys.product) :=
  foldLeftToResult f (acc y => acc * y) xs.toList 1

--| Setting an element to what it already is changes nothing.
theorem setSame ∀ (xs: List a) (i: Nat) (x: a) (found: xs.get i = Some x): xs.set i x = xs := match xs, i with
  | [y, ..rest], Zero => rewrite Option.someInjective found
  | [y, ..rest], Succ i => rewrite setSame rest i x found

--| Setting an element twice keeps the second.
theorem setSet ∀ (xs: List a) (i: Nat) (v w: a): (xs.set i v).set i w = xs.set i w := match xs, i with
  | [], i => byComputing
  | [y, ..rest], Zero => byComputing
  | [y, ..rest], Succ i => rewrite setSet rest i v w

--| The pairs whose first part is at least `s`: those where it is `s`, and
--| those where it is past `s`. Proof idea: by induction, comparing each
--| pair's first part with `s`.
theorem countFromSplit ∀ (xs: List (Nat, b)) (s: Nat):
    xs.count (x => s ≤ x.fst) = xs.count (x => x.fst == s) + xs.count (x => s + 1 ≤ x.fst) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite List.countCons rest x (x => s ≤ x.fst),
          List.countCons rest x (.fst == s),
          List.countCons rest x (x => s + 1 ≤ x.fst),
          countFromSplit rest s then
        match equal: x.fst == s, atLeast: s <= x.fst, past: s < x.fst with
          | True, True, True => arithmetic
          | True, True, False => arithmetic
          | True, False, _ => arithmetic
          | False, True, True => arithmetic
          | False, True, False => arithmetic
          | False, False, True => arithmetic
          | False, False, False => arithmetic

--| Numbers each at most how many pairs have their index (counting from
--| `s`) sum to at most how many pairs have an index from `s` on. Proof
--| idea: by induction on the numbers, splitting off index `s` with
--| `countFromSplit`.
theorem sumIndexedLe ∀ (ds: List Nat) (s: Nat) (xs: List (Nat, b))
    (each: ∀ (i d: Nat) => ds.get i = Some d → d ≤ xs.count (x => x.fst == s + i)):
    ds.sum ≤ xs.count (x => s ≤ x.fst) :=
  match ds with
    | [] => byComputing
    | [d, ..rest] =>
      let first := each 0 d byComputing
      let later := sumIndexedLe rest (s + 1) xs (i e got =>
        let le := each (Succ i) e got
        let same: s + Succ i = s + 1 + i := arithmetic
        rewrite <- same then le)
      let split := countFromSplit xs s
      let zero: s + 0 = s := arithmetic
      rewrite List.sumCons d rest then (rewrite zero at first then arithmetic)

--| Summing a list's elements by their indices.
theorem sumByRangeGetOr ∀ (ds: List Nat) (s: Nat):
    (List.rangeFrom ds.length s).sumBy (i => ds.getOr (i - s) 0) = ds.sum :=
  match ds with
    | [] => byComputing
    | [d, ..rest] =>
      let shifted :=
        List.sumByCongRangeFrom
          (i => [d, ..rest].getOr (i - s) 0)
          (i => rest.getOr (i - (s + 1)) 0)
          rest.length
          (s + 1)
          (i low high =>
            let step: i - s = Succ (i - (s + 1)) := arithmetic
            rewrite step)
      let head: s - s = 0 := arithmetic
      rewrite List.sumByCons (List.rangeFrom rest.length (Succ s)) s (i => [d, ..rest].getOr (i - s) 0),
          List.sumCons d rest,
          head,
          shifted,
          sumByRangeGetOr rest (s + 1)

--| Lists related pairwise: the element at an index of the first has a
--| partner at that index of the second...
theorem all2GetLeft ∀ (r: a → b → Prop) (xs: List a) (ys: List b)
    (all: List.All2 r xs ys)
    (i: Nat) (x: a)
    (found: xs.get i = Some x):
    ∃ (y: b) => ys.get i = Some y ∧ r x y :=
  match xs, ys, i with
    | [x0, ..xs], [y0, ..ys], Zero => rewrite <- Option.someInjective found then Witness y0 (Both byComputing all.left)
    | [x0, ..xs], [y0, ..ys], Succ i => all2GetLeft r xs ys all.right i x found

--| ...and the element at an index of the second has one in the first.
theorem all2GetRight ∀ (r: a → b → Prop) (xs: List a) (ys: List b)
    (all: List.All2 r xs ys)
    (i: Nat) (y: b)
    (found: ys.get i = Some y):
    ∃ (x: a) => xs.get i = Some x ∧ r x y :=
  match xs, ys, i with
    | [x0, ..xs], [y0, ..ys], Zero => rewrite <- Option.someInjective found then Witness x0 (Both byComputing all.left)
    | [x0, ..xs], [y0, ..ys], Succ i => all2GetRight r xs ys all.right i y found
    | [], [], i => (Option.noneNotSome y found).impossible

--| Lists related pairwise are related in each pair of their zip.
theorem all2Zip ∀ (r: a → b → Prop) (xs: List a) (ys: List b)
    (all: List.All2 r xs ys):
    ∀ (pair ∈ List.zip xs ys) => r pair.fst pair.snd :=
  match xs, ys with
    | [x, ..xs], [y, ..ys] => pair member =>
      match member with
        | Inl same => rewrite <- same then all.left
        | Inr later => all2Zip r xs ys all.right pair later
    | [], ys => pair member => member.impossible

--| A `traverse` that failed failed at one of its elements.
theorem traverseErr ∀ (f: a → Result b e) (xs: List a) (error: e)
    (failed: Result.traverse xs f = Err error):
    ∃ (x ∈ xs) => ∃ (other: e) => f x = Err other :=
  match xs with
    | [x, ..rest] =>
      let stepped := Eq.trans (Result.traverseCons f x rest).flipped failed
      match first: f x with
        | Err other => (x, Inl byComputing, Witness other first)
        | Ok y =>
          let failed2: Result.map (Result.traverse rest f) (Cons y) = Err error := stepped
          match later: Result.traverse rest f with
            | Err m =>
              let (z, member, found) := traverseErr f rest m later
              (z, Inr member, found)

--| An index below a list's length has an element.
theorem getOfLt ∀ (xs: List a) (i: Nat) (below: i < xs.length): ∃ (x: a) => xs.get i = Some x := match xs, i with
  | [x, ..rest], Zero => Witness x byComputing
  | [x, ..rest], Succ i => getOfLt rest i (arithmetic)
