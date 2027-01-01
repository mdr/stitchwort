-- expect-error: E-AUTO-NONE
-- Nothing decides a `∀` over a list; the note gives the test, `xs.all`. (SW-9294)
import Std (List, Nat)

def small (xs: List Nat): Nat := if ∀ (x ∈ xs) => x < 10 then 1 else 0
