-- expect-error: E-REFL
-- A `match` on a call the goal hasn't got, where it has the same call with
-- one other argument: the error of the arm shows the call the goal
-- has, and no warning beside it says again that it isn't there (SW-8742).
import Std (Nat, Option, List)

--| The first of `rows` that is `n`, looked for from one end or the other.
def look (rows: List Nat) (fromLeft: Bool) (n: Nat): Option Nat :=
  if fromLeft then rows.find (row => row == n) else rows.reverse.find (row => row == n)

def pick (rows: List Nat) (n: Nat): Nat := match look rows True n with
  | None => 0
  | Some row =>
    match look rows False row with
      | None => 0
      | Some _ => 0

theorem pickIsZero ∀ (rows: List Nat) (n: Nat): pick rows n = 0 := match first: look rows True n with
  | None => byComputing
  | Some row =>
    match second: look rows True row with
      | None => byComputing
      | Some _ => byComputing
