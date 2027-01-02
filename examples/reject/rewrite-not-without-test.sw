-- expect-error: E-REWRITE-RULE
-- `x ∈ xs` for a list isn't a test but an `∨` for each element, so `x ∉ xs`
-- is no rule (SW-9446).
import Std (List)

theorem noRule ∀ (xs: List Nat) (x: Nat) (absent: x ∉ xs): (if x ∈ xs then 1 else 2) = 2 := rewrite absent
