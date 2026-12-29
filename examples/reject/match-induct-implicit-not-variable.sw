-- expect-error: E-MATCH-MOTIVE
-- An implicit argument in the motive's places must be a variable, as an
-- explicit one must; only a proof may be any term (SW-9095).
import Std (Nat)

def climb [left: Nat] (from: Nat): Nat
    decreasing left
:=
  if h: 0 < left then climb [left := left - 1] (from + 1) else from

theorem climbs ∀ (from: Nat): from ≤ climb [left := 3] from := match induct (climb [left := 3] from) with
  | eqIfTrue left from h ih => arithmetic
  | eqIfFalse left from notH => arithmetic
