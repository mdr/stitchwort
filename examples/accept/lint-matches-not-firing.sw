-- The lint `matches` stays quiet where the `x |> matches |` form can't
-- express the definition (SW-6539): a result with an ability row, since
-- `matches` gives a pure `Bool`.
import Std (Nat, List, Bool, Fail)

def headIsBig (found: List Nat): {Fail} Bool := match found with
  | [n, .._] =>
    Fail.ensure (n < 9) "too big"
    n == 3
  | _ => False

-- A definition whose whole body is one `match` keeps it (SW-6839): the form
-- `x |> matches |` changes the definition's equations, which proofs unfold.
type Event = | BeginsShift (guard: Nat) | FallsAsleep | WakesUp

type Record = { time: Nat, event: Event }

def Record.asleep (record: Record): Bool := match record.event with
  | FallsAsleep => True
  | _ => False

-- The same for a definition whose whole body is a lambda that only matches:
-- `matches |` would restate its equations.
def Record.sleeps: Record → Bool := record =>
  match record.event with
    | FallsAsleep => True
    | _ => False
