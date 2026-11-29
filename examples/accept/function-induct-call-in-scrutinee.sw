-- `settle.induct`, for a `decreasing` definition that calls itself in a
-- `match`'s scrutinee as well as in an alternative. The scrutinee's call
-- is made before either alternative is chosen, so both cases below it
-- have its induction hypothesis `ih: motive rest (settle rest)`, after the
-- premise that says what it returned (`settle rest = None`). The `Some`
-- alternative's own call is the same call, so that case has one `ih`, not
-- two (SW-5170).
import Std (Eq, List, Nat, Option)

def settle (xs: List Nat): Option Nat
    decreasing xs.length
:=
  match xs with
    | [] => None
    | [_, ..rest] =>
      if shorter: rest.length < xs.length then
        match settle rest with
          | None => None
          | Some _ => settle rest
      else None

theorem settleNone ∀ (xs: List Nat): settle xs = None :=
  settle.induct
    (xs result => result = None)
    byComputing
    (x rest shorter none ih => byComputing)
    (x rest shorter n some ih => ih)
    (x rest notShorter => byComputing)
    xs
