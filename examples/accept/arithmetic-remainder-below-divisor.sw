-- `arithmetic` and how large a remainder by an unknown is: `a % b < b` where
-- `b` isn't 0, whichever way a fact, or `b` itself, says so.
import Std (Nat)

theorem notZero ∀ (a b: Nat) (h: b ≠ 0): a % b < b := arithmetic

theorem positive ∀ (a b: Nat) (h: 0 < b): a % b < b := arithmetic

theorem oneMore ∀ (a b: Nat): a % (b + 1) < b + 1 := arithmetic

theorem atMost ∀ (a b: Nat) (h: b ≠ 0): a % b + 1 ≤ b := arithmetic

theorem withRoom ∀ (a b: Nat) (h: b > 3): a % b < b + 2 := arithmetic

-- A wheel of `size` places, turned by `by`.
type Wheel (size: Nat) = { place: Nat, on: place < size }

def Wheel.turn (wheel: Wheel size) (by: Nat): Wheel size :=
  { place = (wheel.place + by) % size, on = (let on := wheel.on; arithmetic) }
