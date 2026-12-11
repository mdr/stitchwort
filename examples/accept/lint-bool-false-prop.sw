-- expect-warning: L-BOOL-FALSE-PROP
-- `False` and `True` are `Bool` values. Written where a proposition is
-- expected (a theorem's statement, the side of an `→` or `∧`), a `Bool` is
-- read as `False = True`, not as the empty proposition: for that, write
-- `Void`, and `Unit` for the trivially true one. The lint `bool-false-prop`
-- (a hint) says so at the statement.
import Std (Nat)

theorem noNegative ∀ (n: Nat) (h: n < 0): False := arithmetic

theorem skipFalse ∀ (p: Prop): p → False → p := h _ => h

theorem splitTrue ∀ (n: Nat) (both: n ≥ 0 ∧ True): n ≥ 0 := both.left

theorem fromHypothesis ∀ (n: Nat) (h: False): n = n := byComputing
