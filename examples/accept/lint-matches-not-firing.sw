-- The lint `matches` stays quiet where the `x |> matches |` form can't
-- express the definition (SW-6539): a result with an ability row, since
-- `matches` gives a pure `Bool`.
import Std (Nat, List, Bool, Fail)

def headIsBig (found: List Nat): {Fail} Bool := match found with
  | [n, .._] =>
    Fail.ensure (n < 9) "too big"
    n == 3
  | _ => False
