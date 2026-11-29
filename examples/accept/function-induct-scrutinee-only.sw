-- A definition that calls itself only in a lifted `match`'s scrutinee,
-- of one expression (`count`) or of several (`bits`). Its equations are
-- made, with the call in each alternative's hypothesis; `f.induct` isn't
-- yet, and `stitchwort doc count` says why under "Not generated" (SW-2877).
-- A proof can still split on the scrutinee, as `count` does.
import Std (Eq, List, Nat, Option)

def count: List Nat → Option Nat
  | [] => None
  | [x, ..rest] =>
    match count rest with
      | None => Some x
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
