--| `react` gives a polymer the input reaches by reactions
--| (`reactReaches`), in which no reaction is left (`reactFullyReacted`); so
--| part 1 counts the units of such a polymer (`part1Correct`).

namespace Aoc.Year2018.Day05.Proofs
import Aoc.Year2018.Day05 (..)
import Aoc.Year2018.Day05.Spec (..)
import Std (Bool, DecEq, List)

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

--| A unit in front of a fully reacted polymer leaves it fully reacted, if it
--| doesn't react with the polymer's first unit.
theorem fullyReactedCons ∀ (unit: Unit) (reacted: Polymer)
    (fully: FullyReacted reacted)
    (calm: ∀ (next: Unit) (remaining: Polymer) => reacted = [next, ..remaining] → unit.reactsWith next = False):
    FullyReacted [unit, ..reacted] :=
  match reacted, fully, calm with
    | [], _, _ => Std.Unit.Trivial
    | [next, ..remaining], fully, calm => (notReacts unit next (calm next remaining byComputing), fully)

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

--| Reactions in a polymer are still reactions with a unit in front.
theorem chainCons ∀ (unit: Unit) (polymer: Polymer) (between: List Polymer) (result: Polymer)
    (chain: Chain polymer between result):
    Chain [unit, ..polymer] (between.map (p => [unit, ..p])) [unit, ..result] :=
  match between, polymer, chain with
    | [], polymer, same => rewrite same
    | [next, ..rest], polymer, chain =>
      let (step, more) := chain
      (stepCons unit polymer next step, chainCons unit next rest result more)

--| Reactions one after another.
theorem chainAppend ∀ (polymer: Polymer) (first: List Polymer) (middle: Polymer)
    (second: List Polymer) (result: Polymer)
    (one: Chain polymer first middle)
    (two: Chain middle second result):
    Chain polymer (first ++ second) result :=
  match first, polymer, one with
    | [], polymer, same => rewrite same then two
    | [next, ..rest], polymer, one =>
      let (step, more) := one
      (step, chainAppend next rest middle second result more two)

--| The input reaches what `react` gives, by reactions.
--|
--| By induction on the polymer: the tail's reactions happen with the head
--| in front, and then, if the head reacts with its new neighbour, one more.
theorem reactReaches ∀ (polymer: Polymer): Reaches polymer (react polymer) := match polymer with
  | [] => ([], byComputing)
  | [unit, ..rest] =>
    let (between, chain) := reactReaches rest
    let lifted := chainCons unit rest between (react rest) chain
    let liftedBetween := between.map (p => [unit, ..p])
    match found: react rest with
      | [] => (liftedBetween, lifted)
      | [next, ..remaining] =>
        match r: unit.reactsWith next with
          | True =>
            let last: Step [unit, next, ..remaining] remaining :=
              ([], remaining, unit, next, byComputing, (reactsWithIff unit next).forward r, byComputing)
            (
              liftedBetween ++ [remaining],
              chainAppend [unit, ..rest] liftedBetween [unit, next, ..remaining] [remaining] remaining lifted (
                last,
                byComputing
              )
            )
          | False => (liftedBetween, lifted)

--| Part 1's answer is the length of a polymer the input reaches by
--| reactions, with no reaction left.
theorem part1Correct ∀ (polymer: Polymer):
    ∃ (result: Polymer) => Reaches polymer result ∧ FullyReacted result ∧ result.length = solvePart1 polymer :=
  (react polymer, reactReaches polymer, reactFullyReacted polymer, byComputing)
