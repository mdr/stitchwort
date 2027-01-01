-- In a tuple, `rewrite a, b` reads `b` as a second rule.
import Std (List)
theorem both ∀ (a b: Nat) (same: a = b): a = b ∧ a = a := (rewrite same, byComputing)
