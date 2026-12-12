-- expect-error: E-NOT-A-FUNCTION
-- A test fact isn't a function: `h` is `xs.all p`, and applying it gives
-- `E-NOT-A-FUNCTION`. The note says its reading `∀ x ∈ xs, p x` is a
-- function, so `h.read` takes the arguments (SW-3110).
import Std (Bool, List)

theorem applied ∀ (xs: List Nat) (p: Nat → Bool) (h: xs.all p) (y: Nat) (m: y ∈ xs): p y = True := h y m
