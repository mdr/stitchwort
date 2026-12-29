-- expect-error: E-NO-INDUCT
-- A recursive definition whose `f.induct` can't be made gets none; the error says why.
import Std (Char, List, Nat)

def pick (d: Nat): List Char → Nat
  | Nil => d
  | Cons x rest =>
    match x with
      | 'a' => d
      | _ => pick d rest

theorem pickLe (d: Nat) (xs: List Char): pick d xs ≥ 0 :=
  match induct (pick d xs) with
    | eq1 d => arithmetic
