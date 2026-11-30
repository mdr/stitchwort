--| Reactions can happen in any order and still end the same: a reaction
--| doesn't change what `react` gives (`stepSameReact`), and `react` leaves a
--| fully reacted polymer as it is (`reactFullyReactedSame`). So every fully
--| reacted polymer the input reaches is `react`'s (`reactIsTheFullyReacted`),
--| there is only one (`fullyReactedUnique`), and any two ways of reacting can
--| be carried on to meet (`reachesConfluent`).

namespace Aoc.Year2018.Day05.Proofs
import Aoc.Year2018.Day05 (..)
import Aoc.Year2018.Day05.Spec (..)
import Std (Bool, DecEq, Eq, List)

--| What `react` does with a unit in front of an already reacted polymer:
--| the unit and the polymer's first unit go if they react, and otherwise the
--| unit is put back in front.
def pushUnit (unit: Unit): (reacted: Polymer) → Polymer
  | [next, ..remaining] if unit.reactsWith next => remaining
  | reacted => [unit, ..reacted]

--| `react` on a polymer with a unit in front is `pushUnit` of the rest's.
theorem reactCons ∀ (unit: Unit) (rest: Polymer): react [unit, ..rest] = pushUnit unit (react rest) := byComputing

--| Two units with the same type and polarity are the same unit.
theorem unitEq ∀ (unit other: Unit)
    (kind: unit.kind = other.kind)
    (polarity: unit.polarity = other.polarity):
    unit = other :=
  match unit, other with | { kind = k, polarity = p }, { kind = k2, polarity = p2 } => rewrite kind, polarity

--| Polarity has two values: opposite of opposite is the same.
theorem polarityBack ∀ (a b c: Polarity) (ab: a ≠ b) (bc: b ≠ c): a = c := match a, b, c with
  | Lower, Lower, _ => (ab byComputing).impossible
  | Upper, Upper, _ => (ab byComputing).impossible
  | _, Lower, Lower => (bc byComputing).impossible
  | _, Upper, Upper => (bc byComputing).impossible
  | Lower, Upper, Lower => byComputing
  | Upper, Lower, Upper => byComputing

--| `react` leaves a fully reacted polymer as it is.
theorem reactFullyReactedSame ∀ (polymer: Polymer) (done: FullyReacted polymer): react polymer = polymer :=
  match polymer, done with
    | [], _ => byComputing
    | [unit], _ => byComputing
    | [unit, other, ..rest], done =>
      let same := reactFullyReactedSame [other, ..rest] done.right
      rewrite reactCons unit [other, ..rest], same then
        match r: unit.reactsWith other with
          | True => (done.left ((reactsWithIff unit other).forward r)).impossible
          | False => byComputing

--| A unit that reacts with one that reacts with a third is the third: the
--| same type, and polarity has only two values.
theorem reactsTwice ∀ (unit other third: Unit) (first: Reacts unit other) (second: Reacts other third): unit = third :=
  unitEq unit third
    (first.left.trans second.left)
    (polarityBack unit.polarity other.polarity third.polarity first.right second.right)

--| Two units that react, in front of any polymer, react away in `react`.
--|
--| By cases on what `react` gives for the rest: if `other` reacts with its
--| first unit, that unit is `unit` again, and the fully reacted rest has
--| nothing for it to react with; otherwise `other` stays and `unit` takes it.
theorem reactPairGone ∀ (unit other: Unit) (after: Polymer)
    (reacts: Reacts unit other):
    react [unit, other, ..after] = react after :=
  let fully := reactFullyReacted after
  let pair := (reactsWithIff unit other).backward reacts
  rewrite reactCons unit [other, ..after], reactCons other after then
    match found: react after with
      | [] => rewrite pair
      | [next, ..remaining] =>
        match second: other.reactsWith next with
          | False => rewrite pair
          | True =>
            let back := reactsTwice unit other next reacts ((reactsWithIff other next).forward second)
            match remaining, fully with
              | [], _ => rewrite back
              | [more, ..rest], fully =>
                match r: unit.reactsWith more with
                  | True => (fully.left ((reactsWithIff next more).forward (rewrite Eq.flipped back then r))).impossible
                  | False => rewrite back

--| A reaction anywhere in a polymer doesn't change what `react` gives.
theorem reactStepAt ∀ (before after: Polymer) (unit other: Unit)
    (reacts: Reacts unit other):
    react (before ++ [unit, other, ..after]) = react (before ++ after) :=
  match before with
    | [] => reactPairGone unit other after reacts
    | [first, ..rest] => Eq.cong (pushUnit first) (reactStepAt rest after unit other reacts)

--| One reaction doesn't change what `react` gives.
theorem stepSameReact ∀ (polymer result: Polymer) (step: Step polymer result): react polymer = react result :=
  let (before, after, unit, other, shape, reacts, left) := step
  rewrite shape, left then reactStepAt before after unit other reacts

--| Reactions one after another don't change what `react` gives.
theorem chainSameReact ∀ (polymer: Polymer) (between: List Polymer) (result: Polymer)
    (chain: Chain polymer between result):
    react polymer = react result :=
  match between, polymer, chain with
    | [], polymer, same => rewrite same
    | [next, ..rest], polymer, chain =>
      let (step, more) := chain
      (stepSameReact polymer next step).trans (chainSameReact next rest result more)

--| A polymer and any it reaches have the same `react`.
theorem reachesSameReact ∀ (polymer result: Polymer) (reaches: Reaches polymer result): react polymer = react result :=
  let (between, chain) := reaches
  chainSameReact polymer between result chain

--| Any fully reacted polymer the input reaches is the one `react` gives.
theorem reactIsTheFullyReacted ∀ (polymer result: Polymer)
    (reaches: Reaches polymer result)
    (done: FullyReacted result):
    result = react polymer :=
  (reactFullyReactedSame result done).flipped.trans (reachesSameReact polymer result reaches).flipped

--| However the reactions happen, they end in the same polymer: a polymer
--| reaches only one fully reacted polymer.
theorem fullyReactedUnique ∀ (polymer first second: Polymer)
    (toFirst: Reaches polymer first)
    (firstDone: FullyReacted first)
    (toSecond: Reaches polymer second)
    (secondDone: FullyReacted second):
    first = second :=
  (reactIsTheFullyReacted polymer first toFirst firstDone).trans
    (reactIsTheFullyReacted polymer second toSecond secondDone).flipped

--| Reactions are confluent: two ways of reacting a polymer can always be
--| carried on until they meet, in what `react` gives.
theorem reachesConfluent ∀ (polymer first second: Polymer)
    (toFirst: Reaches polymer first)
    (toSecond: Reaches polymer second):
    ∃ (meet: Polymer) => Reaches first meet ∧ Reaches second meet :=
  let firstMeets := rewrite Eq.flipped (reachesSameReact polymer first toFirst) at reactReaches first
  let secondMeets := rewrite Eq.flipped (reachesSameReact polymer second toSecond) at reactReaches second
  (react polymer, firstMeets, secondMeets)
