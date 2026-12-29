-- expect-error: E-NO-INDUCT
-- A recursive definition whose `f.induct` can't be made gets none; the error says why.
import Std (List, Nat, Option)

def pick: List (Option (Option a)) → Nat
  | [] => 0
  | [x, ..rest] =>
    match x with
      | Some None => 0
      | _ => 1 + pick rest

theorem pickLe ∀ (xs: List (Option (Option a))): pick xs ≥ 0 := match induct (pick xs) with
  | eq1 => arithmetic
  | eq2Alt1 rest => arithmetic
  | eq2Alt2 x rest notAlt1 ih => arithmetic
