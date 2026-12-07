-- A comparison being `False`, the false arm of a condition match, is
-- written with the same operators as the `True` arm: `h: (a ≤ b) = False`
-- beside `h: a ≤ b`, not `(a <= b) = False` (SW-2693).
-- A constant `Bool` beside `↔` keeps its brackets, so `a ↔ (False = True)`
-- doesn't read as `(a ↔ False) = True` (SW-3247).
import Std (Bool, Nat)

theorem conditionMatch ∀ (a b: Nat): a = a := match h: a <= b with
  | True => ?
  | False => ?

theorem iffFalse ∀ (a: Bool): a ↔ False := ?
