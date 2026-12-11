namespace Aoc.Year2026.Day05.Proofs
import Aoc.Year2026.Day05 (..)
import Aoc.Year2026.Day05.Spec (..)
import Std (InfiniteGraph, List, Nat, Set)

theorem part1Correct ∀ (buttons: List Button):
    ∃ (values: List Nat) => List.Distinct values
      ∧ (∀ (value: Nat) => value ∈ values ↔ ReachableWithin buttons 3 value)
      ∧ solvePart1 buttons = values.sum :=
  let graph := buttonGraph buttons
  let reached := graph.reachableWithin [0] 3
  (
    reached.toList,
    Set.toListDistinct reached,
    value =>
      calc (value ∈ reached.toList)
        _ ↔ (value ∈ reached) := Set.memToList reached value
        _ ↔ graph.ReachableWithin [0] 3 value := InfiniteGraph.reachableWithinIff graph [0] 3 value
        _ ↔ ReachableWithin buttons 3 value := InfiniteGraph.reachableWithinLabels buttons Button.press 0 3 value,
    calc solvePart1 buttons
      _ = reached.sumBy (key => key) := byComputing
      _ = reached.toList.sumBy (key => key) := Set.sumByToList reached (key => key)
      _ = reached.toList.sum := (List.sumIsSumBy reached.toList).flipped
  )
