-- expect-error: E-AUTO-NONE
-- As for a `∀`: the test of an `∃` over a list is `xs.any`. (SW-9294)
import Std (List, Nat)

def small (xs: List Nat): Bool := ∃ (x ∈ xs) => x < 10
