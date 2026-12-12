-- expect-error: E-TYPE-MISMATCH
-- A test fact taken as a `Bool` equation isn't its reading: `useEq same`
-- makes the type parameter `Bool`, giving `True = (x == y)`, where the goal
-- is `y = x`. The note says `same` is a test fact and that `same.read` is
-- `x = y` (SW-3110).
import Std (Bool, Eq, Nat)

theorem useEq ∀ [a: Type] [u v: a] (e: u = v): v = u := Eq.flipped e

theorem viaLemma ∀ (x y: Nat) (same: (x == y) = True): y = x := useEq same
