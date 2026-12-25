-- expect-error: E-UNSOLVED
-- A `_` in what a named `match` is on, where no call in the goal fits.
import Std (Nat, Option, List)

--| The first of `rows` that is `n`, looked for from one end or the other.
def look (rows: List Nat) (fromLeft: Bool) (n: Nat): Option Nat :=
  if fromLeft then rows.find (row => row == n) else rows.reverse.find (row => row == n)

theorem anyNumber ∀ (rows: List Nat) (n m: Nat): (look rows True n).isSome = True := match found: look rows _ m with
  | None => byComputing
  | Some _ => byComputing
