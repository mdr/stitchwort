--| Day 1 as the puzzle states it. The input lists container IDs; part 1
--| asks for the product of the three IDs that occur most often, part 2 for
--| the product of the three that occur least often.
--|
--| "The three" is read strictly: every other ID must occur fewer times
--| (more, for part 2) than each of them, so that the three are settled. Ties
--| among the three themselves don't matter, since they don't change the
--| product.
--|
--| The proofs (Proofs/) show that `solvePart1` and `solvePart2` give the
--| only answer this allows, and fail exactly when there is none: fewer than
--| three different IDs, or a tie that leaves the three unsettled.

namespace Aoc.Year2026.Day01.Spec
import Aoc.Year2026.Day01 (..)
import Std (List, Nat)

--| How many times `id` occurs in the list.
def occurrences (ids: List ContainerId) (id: ContainerId): Nat := ids.count (== id)

--| `answer` is the product of three different IDs from the list, each of
--| which occurs more often than every other ID in the list.
def MostCommonThree (ids: List ContainerId) (answer: Nat): Prop :=
  ∃ (a b c: ContainerId) => [a, b, c].Distinct
    ∧ (∀ (id: ContainerId) => id ∈ [a, b, c] → id ∈ ids)
    ∧ (∀ (id other: ContainerId) => id ∈ [a, b, c]
      → other ∈ ids
      → other ∉ [a, b, c]
      → occurrences ids other < occurrences ids id)
    ∧ answer = a.value * b.value * c.value

--| `answer` is the product of three different IDs from the list, each of
--| which occurs less often than every other ID in the list.
def LeastCommonThree (ids: List ContainerId) (answer: Nat): Prop :=
  ∃ (a b c: ContainerId) => [a, b, c].Distinct
    ∧ (∀ (id: ContainerId) => id ∈ [a, b, c] → id ∈ ids)
    ∧ (∀ (id other: ContainerId) => id ∈ [a, b, c]
      → other ∈ ids
      → other ∉ [a, b, c]
      → occurrences ids other > occurrences ids id)
    ∧ answer = a.value * b.value * c.value
