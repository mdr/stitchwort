-- The inner `match` on one line takes the next case of the outer `match induct`
-- as an arm of its own (SW-9416).
-- expect-error: E-PARSE
import Std (List, Nat)

def count (xs: List Nat): Nat := match xs with
  | [] => 0
  | [_, ..rest] => count rest + 1

theorem counted ∀ (xs: List Nat) (n: Nat): count xs + n = xs.length + n := match induct (count xs) with
  | eq1 => match n with | Zero => byComputing | Succ m => byComputing
  | eq2 x rest ih => arithmetic
