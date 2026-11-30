--| `react` gives a polymer the input reaches by reactions
--| (`reactReaches`), in which no reaction is left (`reactFullyReacted`).

namespace Aoc.Year2018.Day05.Proofs
import Aoc.Year2018.Day05 (..)
import Aoc.Year2018.Day05.Spec (..)
import Std (Bool, DecEq, Eq, List, Relation)

--| `reactsWith` tests what the puzzle calls reacting.
theorem reactsWithIff ∀ (unit other: Unit): unit.reactsWith other ↔ Reacts unit other := {
  forward = (reacts => (DecEq.sound (Bool.andLeft reacts), DecEq.neTrue (Bool.andRight reacts))),
  backward = (reacts =>
    let (same, opposite) := reacts
    rewrite same, DecEq.refl other.kind then DecEq.trueOfNe opposite)
}

--| Units that `reactsWith` says don't react, don't.
theorem notReacts ∀ (unit other: Unit) (calm: unit.reactsWith other = False): ¬Reacts unit other := reacts =>
  Bool.falseNotTrue (calm.flipped.trans ((reactsWithIff unit other).backward reacts))

--| The rest of a fully reacted polymer is fully reacted.
theorem fullyReactedTail ∀ (unit: Unit) (rest: Polymer) (fully: FullyReacted [unit, ..rest]): FullyReacted rest :=
  match rest, fully with
    | [], _ => Std.Unit.Trivial
    | [other, ..more], fully => fully.right

--| No reaction is left in what `react` gives.
--|
--| By induction on the polymer: the tail's result is fully reacted, so a
--| collapse leaves the rest of it, still fully reacted, and otherwise the
--| head doesn't react with its new neighbour.
theorem reactFullyReacted ∀ (polymer: Polymer): FullyReacted (react polymer) := match polymer with
  | [] => Std.Unit.Trivial
  | [unit, ..rest] =>
    let tail := reactFullyReacted rest
    match found: react rest with
      | [] => Std.Unit.Trivial
      | [next, ..remaining] =>
        match r: unit.reactsWith next with
          | True => fullyReactedTail next remaining tail
          | False => (notReacts unit next r, tail)

--| A reaction in a polymer is still one with a unit in front.
theorem stepCons ∀ (unit: Unit) (polymer result: Polymer)
    (step: Step polymer result):
    Step [unit, ..polymer] [unit, ..result] :=
  let (before, after, first, second, shape, reacts, left) := step
  ([unit, ..before], after, first, second, (rewrite shape), reacts, rewrite left)

--| The input reaches what `react` gives, by reactions.
--|
--| By induction on the polymer: the tail's reactions happen with the head
--| in front, and then, if the head reacts with its new neighbour, one more.
theorem reactReaches ∀ (polymer: Polymer): Reaches polymer (react polymer) := match polymer with
  | [] => Relation.reachesRefl Step []
  | [unit, ..rest] =>
    let lifted: Reaches [unit, ..rest] [unit, ..react rest] :=
      Relation.reachesMap Step Step (p => [unit, ..p]) (a b step => stepCons unit a b step) (reactReaches rest)
    match found: react rest with
      | [] => lifted
      | [next, ..remaining] =>
        match r: unit.reactsWith next with
          | True =>
            let last: Step [unit, next, ..remaining] remaining :=
              ([], remaining, unit, next, byComputing, (reactsWithIff unit next).forward r, byComputing)
            Relation.reachesTail Step lifted last
          | False => lifted

--| No reacting pair sits anywhere in a fully reacted polymer.
theorem fullyReactedNoPair ∀ (before after: Polymer) (unit other: Unit)
    (fully: FullyReacted (before ++ [unit, other, ..after])):
    ¬Reacts unit other :=
  match before, fully with
    | [], fully => fully.left
    | [first, ..rest], fully =>
      fullyReactedNoPair rest after unit other (fullyReactedTail first (rest ++ [unit, other, ..after]) fully)

--| "No further actions can be taken" is what `Relation` calls a normal form:
--| a fully reacted polymer is one no reaction leads on from.
--|
--| Forward, a reaction would need a reacting pair, and a fully reacted
--| polymer has none. Back, a polymer no reaction leads on from is the one
--| `react` gives for it, which is fully reacted.
theorem fullyReactedIffNormal ∀ (polymer: Polymer): FullyReacted polymer ↔ Relation.Normal Step polymer := {
  forward = (fully result step =>
    let (before, after, unit, other, shape, reacts, _) := step
    fullyReactedNoPair before after unit other (rewrite Eq.flipped shape then fully) reacts),
  backward = (normal =>
    rewrite Relation.reachesFromNormal Step normal (reactReaches polymer) then reactFullyReacted polymer)
}
