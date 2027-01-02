-- expect-error: E-AUTO-NONE
-- A `∀` over a list is decided only where what it says of an element is: nothing
-- decides that two functions are equal. The note gives the test, `xs.all`
-- (SW-9294, SW-9438).
import Std (List, Nat)

def same (fs: List (Nat → Nat)) (g: Nat → Nat): Nat := if ∀ (f ∈ fs) => f = g then 1 else 0
