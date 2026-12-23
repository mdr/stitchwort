-- expect-error: E-AUTO-STUCK
-- Each side of a statement's `∧` is a proposition on its own, so the right
-- side's index isn't known to be in range. The message says to state the
-- two as separate hypotheses, or with `→` (SW-7700).
import Std (List, Nat)

theorem inRange ∀ (xs: List Nat) (i x: Nat) (h: i < xs.length ∧ xs.getLt i = x): i < xs.length := h.left
