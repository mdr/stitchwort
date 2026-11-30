-- A tuple builds a test fact through its reading, as it takes one apart
-- and as `Both` builds it: `(a && b && c) = True` reads as
-- `a = True ∧ (b && c) = True`, so `(pa, pb, pc)` nests the same way
-- (SW-5214; docs/proposals/proof-tuples.md §4.2).
import Std (Bool, Eq, List, Nat)

theorem two ∀ (x y: Nat) (hx: x < 5) (hy: y < 5): (x < 5 && y < 5) = True := (hx, hy)

theorem three ∀ (x y z: Nat) (hx: x < 5) (hy: y < 5) (hz: z < 5): (x < 5 && y < 5 && z < 5) = True := (hx, hy, hz)

theorem four ∀ (x y z w: Nat)
    (hx: x < 5)
    (hy: y < 5)
    (hz: z < 5)
    (hw: w < 5):
    (x < 5 && y < 5 && z < 5 && w < 5) = True :=
  (hx, hy, hz, hw)

-- The last part may stand for the rest of the chain.
theorem lastRest ∀ (x y z: Nat) (hx: x < 5) (rest: (y < 5 && z < 5) = True): (x < 5 && y < 5 && z < 5) = True :=
  (hx, rest)

-- Inside a proposition's `∧`, and taken apart again.
theorem inProp ∀ (x y z: Nat) (hx: x < 5) (hy: y < 5) (hz: z < 5): z < 5 ∧ (x < 5 && y < 5) = True := (hz, (hx, hy))

theorem roundTrip ∀ (x y z: Nat) (h: (x < 5 && y < 5 && z < 5) = True): (x < 5 && y < 5 && z < 5) = True :=
  let (a, b, c) := h
  (a, b, c)

-- The same proof as the nested `Both`.
theorem sameAsBoth ∀ (x y z: Nat) (hx: x < 5) (hy: y < 5) (hz: z < 5): (x < 5 && y < 5 && z < 5) = True :=
  Both hx (Both hy hz)
