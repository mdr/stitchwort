-- expect-error: E-NO-INDUCT
-- A number literal above 64 in a `match` in tail position on something other
-- than the parameters: no `f.induct`, and the error says so.
import Std (Nat, Option)

def upTo (read: Nat → Option Nat) (fuel: Nat): Nat := match fuel with
  | 0 => 0
  | Succ k =>
    match read k with
      | Some 65 => upTo read k
      | _ => upTo read k

theorem upToZero ∀ (read: Nat → Option Nat) (fuel: Nat): upTo read fuel = 0 := match induct (upTo read fuel) with
  | eq1 => byComputing
