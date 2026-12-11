-- The lint `matches` stays quiet where the `x |> matches |` form can't
-- express the definition (SW-6539): a result with an ability row, since
-- `matches` gives a pure `Bool`, and an alternative whose result is a
-- proposition that mentions nothing its pattern binds, which `matches`
-- can't decide.
import Std (Nat, List, Bool, Fail)

def lastIsBig (limit: Nat) (found: List Nat): Bool := match found with
  | [] => limit != 7
  | [n, .._] => n == 3
  | _ => False

def headIsBig (found: List Nat): {Fail} Bool := match found with
  | [n, .._] =>
    Fail.ensure (n < 9) "too big"
    n == 3
  | _ => False
