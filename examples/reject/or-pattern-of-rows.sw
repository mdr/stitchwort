-- expect-error: E-PARSE
-- A `|` inside an arm is between patterns for one value, not between rows:
-- the error gives the arms to write.
import Std (List, Nat)

def both (xs: List Nat) (ys: List Nat): Nat :=
  match xs, ys with
    | [], _ | _, [] => 0
    | [x, .._], [y, .._] => x + y

def either: List Nat → List Nat → Nat := match
  | [], _ | _, [] => 0
  | [x, .._], [y, .._] => x + y
