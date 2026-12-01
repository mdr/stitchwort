-- expect-error: E-ARITHMETIC
-- A false statement about a membership in a literal list fails, with the
-- element that breaks it as the counterexample (n = 3).
import Std (List, Nat)

theorem below (n: Nat) (h: n ∈ [1, 2, 3]): n < 3 := arithmetic
