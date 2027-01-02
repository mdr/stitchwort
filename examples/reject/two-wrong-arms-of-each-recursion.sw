-- expect-error: E-TYPE-MISMATCH
-- Every wrong arm is told, whichever way the function recurs: one with
-- `decreasing`, or a partial one, told of its first alone (SW-9420).
import Std (Nat)

def byArms (n: Nat): Nat := match n with
  | 0 => "zero"
  | 1 => "one"
  | Succ (Succ k) => Succ (byArms k)

def byMeasure (n: Nat): Nat
    decreasing n
:=
  match n with
    | 0 => "zero"
    | 1 => "one"
    | Succ (Succ k) => Succ (byMeasure k)

def byHope (n: Nat): {Partial} Nat := match n with
  | 0 => "zero"
  | 1 => "one"
  | Succ (Succ k) => byHope (n + k)
