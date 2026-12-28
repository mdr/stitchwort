namespace Probe

import Std (Nat, List, Fail, Result)

-- A solver that never answers.
def solve (xs: List Nat): {Fail} Nat := Fail.fail "not yet"

-- The shape of an AoC day's top theorem: "if it answers, the answer is the largest".
theorem solveCorrect ∀ (xs: List Nat) (answer: Nat)
    (solved: Fail.toResult (() => solve xs) = Ok answer):
    ∀ (x ∈ xs) => x ≤ answer :=
  match solved with | ()
