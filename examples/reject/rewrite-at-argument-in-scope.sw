-- expect-error: E-REWRITE-NOTHING
-- `at` is a variable here, and `rewrite step start at closes` reads it as the
-- keyword with `closes` (which is in scope) as the hypothesis to rewrite, so
-- the rule finds nothing in it.
import Std (Nat)

theorem step ∀ (start at: Nat): start + at = at + start := Nat.addComm start at

theorem regroup ∀ (start at: Nat) (closes: 0 = 0): start + at = at + start := rewrite step start at closes
