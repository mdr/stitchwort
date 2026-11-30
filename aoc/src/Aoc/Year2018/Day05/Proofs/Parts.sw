--| Both parts are right. Part 1 gives the length of the one fully reacted
--| polymer the input reaches (`part1Correct`). Part 2 reacts the whole
--| polymer before taking a type out, which changes nothing: taking a type
--| out keeps every reaction a reaction or makes it nothing (`removingStep`),
--| so the polymer with the type taken out reaches the reacted one with it
--| taken out (`removingReaches`), and both react to the same polymer
--| (`removingAfterReacting`). So part 2 gives the shortest length the
--| puzzle asks for (`part2Correct`), and an answer for every polymer with a
--| unit (`part2None`).

namespace Aoc.Year2018.Day05.Proofs
import Aoc.Year2018.Day05 (..)
import Aoc.Year2018.Day05.Spec (..)
import Std (Bool, Eq, List, Option)

--| Part 1's answer is the length of the fully reacted polymer the input
--| reaches, whichever order the reactions happen in.
theorem part1Correct ∀ (polymer result: Polymer)
    (reaches: Reaches polymer result)
    (done: FullyReacted result):
    solvePart1 polymer = result.length :=
  rewrite reactIsTheFullyReacted polymer result reaches done

--| Taking a type out of a polymer and of the polymer after one reaction:
--| either the reacting pair was of that type, and the two are the same, or
--| it's still one reaction.
--|
--| The pair have the same type, so both stay or both go: if both go, what's
--| left is the same; if both stay, they are still neighbours.
theorem removingStep ∀ (polymer result: Polymer) (kind: Char)
    (step: Step polymer result):
    Removing polymer kind = Removing result kind ∨ Step (Removing polymer kind) (Removing result kind) :=
  let (before, after, unit, other, shape, reacts, left) := step
  let keep := (u: Unit) => u.kind != kind
  let whole: Removing (before ++ [unit, other, ..after]) kind
    = List.filter before keep ++ List.filter [unit, other, ..after] keep :=
    List.filterAppend before [unit, other, ..after] keep
  let rest: Removing (before ++ after) kind = List.filter before keep ++ List.filter after keep :=
    List.filterAppend before after keep
  rewrite shape, left, whole, rest then
    match kept: unit.kind != kind with
      | False => Inl (rewrite Eq.flipped reacts.left, kept)
      | True => Inr (
        List.filter before keep,
        List.filter after keep,
        unit,
        other,
        (rewrite Eq.flipped reacts.left, kept: List.filter before keep
          ++ [unit, ..List.filterStep other (List.filter after keep) (other.kind != kind)]
          = List.filter before keep ++ [unit, other, ..List.filter after keep]),
        reacts,
        byComputing
      )

--| Reactions one after another, with a type taken out, are reactions
--| still.
theorem removingChain ∀ (polymer: Polymer) (between: List Polymer) (result: Polymer) (kind: Char)
    (chain: Chain polymer between result):
    Reaches (Removing polymer kind) (Removing result kind) :=
  match between, polymer, chain with
    | [], polymer, same => rewrite same then ([], byComputing)
    | [next, ..rest], polymer, chain =>
      let (step, more) := chain
      let (later, laterChain) := removingChain next rest result kind more
      match removingStep polymer next kind step with
        | Inl same => rewrite same then (later, laterChain)
        | Inr one => ([Removing next kind, ..later], (one, laterChain))

--| If a polymer reaches another, it does with a type taken out of both.
theorem removingReaches ∀ (polymer result: Polymer) (kind: Char)
    (reaches: Reaches polymer result):
    Reaches (Removing polymer kind) (Removing result kind) :=
  let (between, chain) := reaches
  removingChain polymer between result kind chain

--| Taking a type out after reacting, then reacting again, gives what taking
--| it out first and reacting does.
theorem removingAfterReacting ∀ (polymer: Polymer) (kind: Char):
    react (Removing (react polymer) kind) = react (Removing polymer kind) :=
  (reachesSameReact
    (Removing polymer kind)
    (Removing (react polymer) kind)
    (removingReaches polymer (react polymer) kind (reactReaches polymer))).flipped

--| Part 2's answer is the shortest polymer the puzzle asks for.
--|
--| `solvePart2` takes the least of the lengths it computes for each type, so
--| the answer is one of them, and no more than any. Each length, from the
--| reacted polymer, is the length from the polymer itself
--| (`removingAfterReacting`), and that is the only fully reacted polymer the
--| polymer with the type taken out reaches (`reactIsTheFullyReacted`).
theorem part2Correct ∀ (polymer: Polymer) (length: Nat)
    (solved: solvePart2 polymer = Some length):
    Shortest polymer length :=
  let kinds := List.unique (polymer.map .kind)
  let lengthWithout := (kind: Char) => (react (Removing (react polymer) kind)).length
  let (least, below) := List.minimumSome (kinds.map lengthWithout) length solved
  let (kind, (kindIn, isLength)) := List.memMapElim lengthWithout length kinds least
  (
    (
      kind,
      react (Removing polymer kind),
      (List.memUnique kind (polymer.map .kind)).forward kindIn,
      reactReaches (Removing polymer kind),
      reactFullyReacted (Removing polymer kind),
      rewrite Eq.flipped (removingAfterReacting polymer kind) then isLength
    ),
    other result otherIn reaches done =>
      let same := reactIsTheFullyReacted (Removing polymer other) result reaches done
      let inList := List.memMap kinds other ((List.memUnique other (polymer.map .kind)).backward otherIn) lengthWithout
      rewrite same, Eq.flipped (removingAfterReacting polymer other) then below (lengthWithout other) inList
  )

--| Part 2 has an answer for every polymer with a unit in it.
theorem part2None ∀ (polymer: Polymer): solvePart2 polymer = None ↔ polymer = [] := {
  forward = (none =>
    match polymer, none with
      | [], _ => byComputing
      | [unit, ..rest], none =>
        let reacted := react [unit, ..rest]
        let lengthWithout := (kind: Char) => (react (Removing reacted kind)).length
        let kinds := List.unique ([unit, ..rest].map .kind)
        let kindIn := (List.memUnique unit.kind ([unit, ..rest].map .kind)).backward (Inl byComputing)
        (List.minimumNone
          (kinds.map lengthWithout)
          none
          (lengthWithout unit.kind)
          (List.memMap kinds unit.kind kindIn lengthWithout)).impossible),
  backward = (empty => rewrite empty)
}
