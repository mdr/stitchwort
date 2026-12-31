-- expect-error: E-REWRITE-NOTHING
-- The rule's function isn't known: the message shows its left side with that
-- function under the rule's own name for it, `x y => _f x y` (SW-4517).
import Std (Nat)

theorem etaTwo ∀ (f: Nat → Nat → Nat): (x y => f x y) = f := byComputing

theorem nothing ∀ (n: Nat): n * 2 = 2 * n := rewrite etaTwo _
