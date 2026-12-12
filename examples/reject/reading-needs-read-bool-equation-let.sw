-- expect-error: E-TYPE-MISMATCH
-- A test fact taken as a `Bool` equation isn't its reading, even through a
-- `let`: `Eq.flipped e` gives `True = (x == y)`, where the goal is `y = x`.
-- The note names `e` and says `e.read` is `x = y` (SW-3110).
import Std (Bool, Eq, Nat)

theorem viaLet ∀ (x y: Nat) (same: (x == y) = True): y = x :=
  let e := same
  Eq.flipped e
