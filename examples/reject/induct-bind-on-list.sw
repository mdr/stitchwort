-- expect-error: E-NO-INDUCT
-- A `<-` on a `List` runs the rest on every element, so it doesn't continue
-- or stop one way: `repeat` gets no `eq.continues…` or `eq.stops`, and so
-- no `repeat.induct`; the note says why (SW-6707). (An arm that starts with
-- one keeps its own equation `f.eq2` and its case in `f.induct`.)
import Std (List, Nat)

def repeat (xs: List Nat) (fuel: Nat): List Nat
    decreasing fuel
:=
  let x <- xs
  if smaller: fuel - 1 < fuel then [x, ..repeat xs (fuel - 1)] else []

theorem repeatSame ∀ (xs: List Nat) (fuel: Nat): repeat xs fuel = repeat xs fuel := match induct (repeat xs fuel) with
  | eqStops => byComputing
