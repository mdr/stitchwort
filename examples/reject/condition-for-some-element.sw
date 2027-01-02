-- expect-error: E-AUTO-NONE
-- As for a `∀`: an `∃` over a list is decided only where what it says of an
-- element is. The note gives the test, `xs.any` (SW-9294, SW-9451).
import Std (List, Nat, Bool)

def among (fs: List (Nat → Nat)) (g: Nat → Nat): Bool := ∃ (f ∈ fs) => f = g
