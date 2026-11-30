--| Day 5 as the puzzle states it: "two adjacent units of the same type and
--| opposite polarity are destroyed"; part 1 asks how many units remain
--| "after all possible reactions", and part 2 for the shortest polymer left
--| after taking out one type and reacting (`Shortest`).
--|
--| The proofs (Proofs/) show that however the reactions happen they end in
--| the same polymer, the one `react` gives, and that both parts are right.

namespace Aoc.Year2018.Day05.Spec
import Aoc.Year2018.Day05 (..)
import Std (List, Relation)

--| Two units react: "r and R are units with the same type but opposite
--| polarity, whereas r and s are entirely different types and do not
--| react".
def Reacts (unit other: Unit): Prop := unit.kind = other.kind ∧ unit.polarity ≠ other.polarity

--| One reaction: two adjacent units that react are destroyed, and the units
--| either side of them become neighbours.
def Step (polymer result: Polymer): Prop :=
  ∃ (before after: Polymer) (unit other: Unit) => polymer = before ++ [unit, other, ..after]
    ∧ Reacts unit other
    ∧ result = before ++ after

--| `polymer` can become `result` by reactions, none at all included: the
--| reflexive-transitive closure of `Step`.
def Reaches (polymer result: Polymer): Prop := Relation.Reaches Step polymer result

--| No two adjacent units react: "no further actions can be taken".
def FullyReacted: (polymer: Polymer) → Prop
  | [unit, other, ..rest] => ¬Reacts unit other ∧ FullyReacted [other, ..rest]
  | _ => Std.Unit

--| The polymer with every unit of type `kind` taken out: "remove all
--| instances of it (regardless of polarity)".
def Removing (polymer: Polymer) (kind: Char): Polymer := polymer.filter (.kind != kind)

--| Part 2: `length` is "the length of the shortest polymer you can produce by
--| removing all units of exactly one type and fully reacting the result",
--| trying each type the polymer has.
def Shortest (polymer: Polymer) (length: Nat): Prop :=
  (∃ (kind: Char) (result: Polymer) => kind ∈ polymer.map .kind
    ∧ Reaches (Removing polymer kind) result
    ∧ FullyReacted result
    ∧ result.length = length)
    ∧ (∀ (kind: Char) (result: Polymer) => kind ∈ polymer.map .kind
      → Reaches (Removing polymer kind) result
      → FullyReacted result
      → length ≤ result.length)
