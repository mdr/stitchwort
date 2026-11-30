-- A definition whose arms end `_ => False` but whose result is a `Prop`
-- isn't offered `matches`, which can only decide a `Bool` (SW-5356).
import Std (Nat, List)

def Both (xs: List Nat) (p: Nat → Prop): Prop := match xs with
  | [] => True
  | [only] => p only
  | _ => False

def Event.isHeld: (event: List Nat) → Prop
  | [] => True
  | [_] => True
  | _ => False
