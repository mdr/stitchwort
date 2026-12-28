-- expect-error: E-PARSE
-- A step's `_` stands in the column of the steps above it. A `_` further
-- right would be an argument of the step above, but one with a relation
-- after it is meant as a step.
import Std (Eq, Nat)

theorem chain ∀ (a b c: Nat) (ab: a = b) (bc: b = c): a = c := calc a
  _ = b := ab
    _ = c := bc
