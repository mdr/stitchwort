-- `f.induct` beside a number literal above 64 (SW-9118). A `match` in tail
-- position on something other than the parameters may have one up to 64; the
-- definition's own arms, and a `match` inside an operation, any.
import Std (List, Nat, Option, auto)

def upTo (read: Nat → Option Nat) (fuel: Nat): Nat := match fuel with
  | 0 => 0
  | Succ k =>
    match read k with
      | Some 64 => upTo read k
      | _ => upTo read k

theorem upToZero ∀ (read: Nat → Option Nat) (fuel: Nat): upTo read fuel = 0 := match induct (upTo read fuel) with
  | eq1 => byComputing
  | eq2Alt1 k isAlt1 ih => auto
  | eq2Alt2 k notAlt1 ih => auto

def own (code: Nat) (xs: List Nat): Nat := match code, xs with
  | 100, [_, ..rest] => own 0 rest
  | m, [_, ..rest] => own m rest
  | _, [] => 0

theorem ownZero ∀ (code: Nat) (xs: List Nat): own code xs = 0 := match induct (own code xs) with
  | eq1 first rest ih => ih
  | eq2 m first rest notArm1 ih => auto
  | eq3 m => auto

def inside (code fuel: Nat): Nat := match fuel with
  | 0 => 0
  | Succ k =>
    0
      + (match code % 200 with
        | 100 => inside 1 k
        | _ => inside code k)

theorem insideZero ∀ (code fuel: Nat): inside code fuel = 0 := match induct (inside code fuel) with
  | eq1 code => byComputing
  | eq2 code k ih1 ih2 =>
    match code % 200 with
      | 100 => ih1 byComputing
      | _ => ih2
