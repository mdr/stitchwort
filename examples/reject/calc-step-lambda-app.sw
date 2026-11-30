-- expect-error: E-CALC-STEP
-- A lambda in a `calc` line's predicate is shown with its body, not applied:
-- `r.corner.y <= y`, not `(x => x <= y) r.corner.y` (SW-5234).
import Std (Bool, List, Nat)

type Point = { x: Nat, y: Nat }
type Rect = { corner: Point }

theorem bad ∀ (xs: List Rect) (y: Nat): List.all xs (r => r.corner.y <= y) = False := calc List.all xs
  (r => r.corner.y <= y)
  _ = False
