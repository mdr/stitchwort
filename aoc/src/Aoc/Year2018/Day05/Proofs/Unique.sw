--| Reactions can happen in any order and still end the same: a reaction
--| doesn't change what `react` gives (`stepSameReact`), and `react` leaves a
--| polymer no reaction leads on from as it is (`reactNormalSame`); std's
--| `Relation` turns those into the results. So every fully
--| reacted polymer the input reaches is `react`'s (`reactIsTheFullyReacted`),
--| there is only one (`fullyReactedUnique`), and any two ways of reacting can
--| be carried on to meet (`reachesConfluent`).

namespace Aoc.Year2018.Day05.Proofs
import Aoc.Year2018.Day05 (..)
import Aoc.Year2018.Day05.Spec (..)
import Std (Bool, DecEq, Eq, List, Relation)

--| What `react` does with a unit in front of an already reacted polymer:
--| the unit and the polymer's first unit go if they react, and otherwise the
--| unit is put back in front.
def pushUnit (unit: Unit): (reacted: Polymer) → Polymer
  | [next, ..remaining] if unit.reactsWith next => remaining
  | reacted => [unit, ..reacted]

--| `react` on a polymer with a unit in front is `pushUnit` of the rest's.
theorem reactCons ∀ (unit: Unit) (rest: Polymer): react [unit, ..rest] = pushUnit unit (react rest) := byComputing

--| Polarity has two values: opposite of opposite is the same.
theorem polarityBack ∀ (a b c: Polarity) (ab: a ≠ b) (bc: b ≠ c): a = c := match a, b, c with
  | Lower, Lower, _ => (ab byComputing).impossible
  | Upper, Upper, _ => (ab byComputing).impossible
  | _, Lower, Lower => (bc byComputing).impossible
  | _, Upper, Upper => (bc byComputing).impossible
  | Lower, Upper, Lower => byComputing
  | Upper, Lower, Upper => byComputing

--| A unit that reacts with one that reacts with a third is the third: the
--| same type, and polarity has only two values.
theorem reactsTwice ∀ (unit other third: Unit) (first: Reacts unit other) (second: Reacts other third): unit = third :=
  Unit.ext unit third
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

--| `react` leaves a polymer no reaction leads on from as it is: it reaches
--| `react`'s result, and can't move.
theorem reactNormalSame ∀ (polymer: Polymer) (normal: Relation.Normal Step polymer): react polymer = polymer :=
  (Relation.reachesFromNormal Step normal (reactReaches polymer)).flipped

--| Any fully reacted polymer the input reaches is the one `react` gives.
theorem reactIsTheFullyReacted ∀ (polymer result: Polymer)
    (reaches: Reaches polymer result)
    (done: FullyReacted result):
    result = react polymer :=
  Relation.reachesNormalIsNf Step react stepSameReact reactNormalSame reaches
    ((fullyReactedIffNormal result).forward done)

--| However the reactions happen, they end in the same polymer: a polymer
--| reaches only one fully reacted polymer.
theorem fullyReactedUnique ∀ (polymer first second: Polymer)
    (toFirst: Reaches polymer first)
    (firstDone: FullyReacted first)
    (toSecond: Reaches polymer second)
    (secondDone: FullyReacted second):
    first = second :=
  Relation.normalFormUnique Step react stepSameReact reactNormalSame toFirst
    ((fullyReactedIffNormal first).forward firstDone)
    toSecond
    ((fullyReactedIffNormal second).forward secondDone)

--| Reactions are confluent: two ways of reacting a polymer can always be
--| carried on until they meet, in what `react` gives.
theorem reachesConfluent ∀ (polymer first second: Polymer)
    (toFirst: Reaches polymer first)
    (toSecond: Reaches polymer second):
    ∃ (meet: Polymer) => Reaches first meet ∧ Reaches second meet :=
  Relation.confluentOfNormalForm Step react stepSameReact reactReaches polymer first second toFirst toSecond
