-- expect-error: E-ALGEBRA
-- At `Mod 7` every hypothesis of `algebra [..]` must be an equation in `Mod 7`
-- too, not one between `Nat`s.
import Std (Mod)

theorem otherType ∀ (a b: Mod 7) (x y: Nat) (h: x = y): a + b = b + a := algebra [h]
