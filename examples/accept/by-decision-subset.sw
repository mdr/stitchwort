-- `byDecision` on `⊆` between two lists: `List.decSubset` decides it. The
-- statement computes, for two literal lists, to a `∀` over disjunctions, which
-- no procedure's statement fits; so the search matches the goal as written
-- too, and finishes the instance's `DecEq` argument before running its test.
import Std (byDecision, List)

theorem inside: [1, 2] ⊆ [1, 2, 3] := byDecision

theorem empty: ([]: List Nat) ⊆ [1] := byDecision

theorem bigger: [3, 1] ⊇ [1] := byDecision
