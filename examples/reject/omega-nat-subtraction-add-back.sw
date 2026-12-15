-- expect-error: E-ARITHMETIC
-- Adding back what was subtracted gives the original only when the
-- subtraction did not stop at 0; no fact says `b ≤ a`.
import Std (Nat)

theorem addBack (a b: Nat): a - b + b = a := arithmetic
