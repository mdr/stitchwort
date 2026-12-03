--| Facts about lists in order that the standard library doesn't have yet:
--| what `List.pairs` holds when the list is in a strict order, that such a
--| list and its pairs have no repeats, and how `List.Pairwise` passes
--| through `map` and `++`.
-- Std candidates, all of them: nothing here is about the puzzle.

namespace Aoc.Year2026.Day03.Proofs
import Std (List, Pair, Void)

--| A list in a strict order has no repeats.
theorem distinctOfPairwise ∀ (rel: a → a → Prop) (xs: List a)
    (ordered: List.Pairwise rel xs) (oneWay: ∀ (x y: a) => rel x y → rel y x → Void):
    List.Distinct xs :=
  match xs, ordered with
    | [], _ => ()
    | [x, ..rest], (first, more) =>
      let selfRelated := (repeated: x ∈ rest) => List.allMem _ x rest first repeated
      (repeated => oneWay x x (selfRelated repeated) (selfRelated repeated), distinctOfPairwise rel rest more oneWay)

--| The pairs of a list with no repeats have no repeats.
theorem distinctPairs ∀ (xs: List a) (distinct: List.Distinct xs): List.Distinct xs.pairs := match xs, distinct with
  | [], _ => ()
  | [x, ..rest], (fresh, more) =>
    List.distinctAppend
      (rest.map (y => (x, y)))
      rest.pairs
      (List.distinctMap rest more (y => (x, y)) (y z same => Pair.mkInjectiveSnd same))
      (distinctPairs rest more)
      (List.allOfMem _ _ (pair withX inRest =>
        match pair with
          | (first, second) =>
            let isX := ((List.memMapPair x first second rest).forward withX).left
            fresh (rewrite <- isX then (List.memPairs (first, second) rest inRest).left)))

--| The pairs of a list in a strict order are its elements taken two at a
--| time, the earlier first: by induction on the list, where a pair either
--| starts with the first element or is a pair of the rest.
theorem memPairsOrdered ∀ (rel: a → a → Prop) (xs: List a)
    (ordered: List.Pairwise rel xs)
    (oneWay: ∀ (x y: a) => rel x y → rel y x → Void) (first second: a):
    (first, second) ∈ xs.pairs ↔ first ∈ xs ∧ second ∈ xs ∧ rel first second :=
  match xs, ordered with
    | [], _ => { forward = .impossible, backward = ((member, _, _)) => member.impossible }
    | [x, ..rest], (afterX, more) =>
      let later := memPairsOrdered rel rest more oneWay first second
      {
        forward = member =>
          match (List.memPairsCons first second x rest).forward member with
            | Inl (isX, inRest) =>
              (Inl isX.flipped, Inr inRest, rewrite isX then List.allMem _ second rest afterX inRest)
            | Inr inPairs =>
              let (firstInRest, secondInRest, related) := later.forward inPairs
              (Inr firstInRest, Inr secondInRest, related),
        backward = ((firstIn, secondIn, related)) =>
          (List.memPairsCons first second x rest).backward
            (match firstIn, secondIn with
              | Inl firstIsX, Inl secondIsX =>
                let self: rel x x := rewrite <- firstIsX, <- secondIsX at related then related
                (oneWay x x self self).impossible
              | Inl firstIsX, Inr secondInRest => Inl (firstIsX.flipped, secondInRest)
              | Inr firstInRest, Inl secondIsX =>
                let backwards: rel second first := rewrite <- secondIsX then List.allMem _ first rest afterX firstInRest
                (oneWay first second related backwards).impossible
              | Inr firstInRest, Inr secondInRest => Inr (later.backward (firstInRest, secondInRest, related)))
      }

--| Two lists in order, each element of the first related to each of the
--| second, are in order when joined.
theorem pairwiseAppend ∀ (rel: a → a → Prop) (xs ys: List a)
    (front: List.Pairwise rel xs)
    (back: List.Pairwise rel ys) (across: ∀ (x ∈ xs) => ∀ (y ∈ ys) => rel x y):
    List.Pairwise rel (xs ++ ys) :=
  match xs, front with
    | [], _ => back
    | [x, ..rest], (first, more) => (
      List.allAppend _ rest ys first (List.allOfMem _ ys (y inBack => across x (Inl byComputing) y inBack)),
      pairwiseAppend rel rest ys more back (z inRest => across z (Inr inRest))
    )

--| Mapping a function that keeps the order keeps a list in order.
theorem pairwiseMap ∀ (before: a → a → Prop) (rel: b → b → Prop) (f: a → b) (xs: List a)
    (ordered: List.Pairwise before xs) (keeps: ∀ (x y: a) => before x y → rel (f x) (f y)):
    List.Pairwise rel (xs.map f) :=
  match xs, ordered with
    | [], _ => ()
    | [x, ..rest], (first, more) =>
      (List.allMap rest _ f (List.allImplies _ _ (y => keeps x y) rest first), pairwiseMap before rel f rest more keeps)

--| `filterMap` with a function that keeps the order, where it keeps
--| anything, keeps a list in order.
theorem pairwiseFilterMap ∀ (before: a → a → Prop) (rel: b → b → Prop) (f: a → Option b) (xs: List a)
    (ordered: List.Pairwise before xs)
    (keeps: ∀ (x y: a) (u v: b) => before x y → f x = Some u → f y = Some v → rel u v):
    List.Pairwise rel (xs.filterMap f) :=
  match xs, ordered with
    | [], _ => ()
    | [x, ..rest], (first, more) =>
      let later := pairwiseFilterMap before rel f rest more keeps
      match kept: f x with
        | None => later
        | Some u => (
          List.allOfMem _ _ (v inRest =>
            let (y, yInRest, yKept) := (List.memFilterMap f v rest).forward inRest
            keeps x y u v (List.allMem _ y rest first yInRest) kept yKept),
          later
        )

--| Each index `withIndexFrom` gives is below those after it.
theorem pairwiseWithIndexFrom ∀ (start: Nat) (xs: List a):
    List.Pairwise (entry later => entry.fst < later.fst) (List.withIndexFrom start xs) :=
  match xs with
    | [] => ()
    | [x, ..rest] => (
      List.allOfMem _ _ (later inRest => List.memWithIndexFromLe (Succ start) rest later inRest),
      pairwiseWithIndexFrom (Succ start) rest
    )
