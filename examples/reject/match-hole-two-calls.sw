-- expect-error: E-UNSOLVED
-- A `_` in what a named `match` is on is worked out from the goal, but not
-- where the goal has two calls that fit: the error shows both.
import Std (Nat, Option, List)

--| The first of `rows` that is `n`, looked for from one end or the other.
def look (rows: List Nat) (fromLeft: Bool) (n: Nat): Option Nat :=
  if fromLeft then rows.find (row => row == n) else rows.reverse.find (row => row == n)

theorem eitherEnd ∀ (rows: List Nat) (n: Nat): (look rows True n).isSome = (look rows False n).isSome :=
  match found: look rows _ n with
    | None => byComputing
    | Some _ => byComputing
