-- Definitions that call themselves only in a lifted `match`'s scrutinee.
-- The call is made before an alternative is chosen, so each case of
-- `f.induct` has its induction hypothesis, after the premise that says
-- what it returned (SW-5170): `sizeLength` uses both. A `match` on
-- several expressions (`bits`) gives each case its equation's premises
-- (SW-5171): the catch-all's says that the first alternative didn't match,
-- which `bitsSome` uses with `ih`. A proof can still split on the
-- scrutinee, as `countSome` does.
import Std (Eq, List, Nat, Option, Void)

def count: List Nat → Option Nat
  | [] => None
  | [x, ..rest] =>
    match count rest with
      | None => Some x
      | Some n => Some (n + 1)

def size: List Nat → Option Nat
  | [] => Some 0
  | [_, ..rest] =>
    match size rest with
      | None => None
      | Some n => Some (n + 1)

def bits: List Nat → Option (List Nat)
  | [] => Some []
  | [x, ..rest] =>
    match List.head [x], bits rest with
      | Some b, Some more => Some [b, ..more]
      | _, _ => None

theorem countSome ∀ (x: Nat) (rest: List Nat): count [x, ..rest] ≠ None := match count rest with
  | None => Option.someNotNone x
  | Some n => Option.someNotNone (n + 1)

theorem sizeLength ∀ (xs: List Nat): size xs = Some xs.length := match induct (size xs) with
  | eq1 => byComputing
  | eq2None _ rest none ih => Option.someNotNone rest.length (ih.flipped.trans none) |> Void.impossible
  | eq2Some _ rest n some ih =>
    let same: n = rest.length := Option.someInjective (some.flipped.trans ih)
    rewrite same

theorem bitsSome ∀ (xs: List Nat): bits xs ≠ None := match induct (bits xs) with
  | eq1 => Option.someNotNone []
  | eq2Alt1 _ _ b more _ _ => Option.someNotNone [b, ..more]
  | eq2Alt2 x rest notAlt1 ih =>
    match more: bits rest with
      | None => Void.impossible (ih more)
      | Some found => Void.impossible (notAlt1 x found byComputing more)
