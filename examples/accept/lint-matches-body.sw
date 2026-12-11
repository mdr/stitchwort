-- expect-warning: L-MATCHES
-- A definition whose whole body is `match x with` and a last `_ => False`,
-- `x` a parameter or a field of one, is `x |> matches | p`: the lint
-- `matches` says so, and its fix writes it (convertible, not the same term).
import Std (Nat, Bool)

type Event = | BeginsShift (guard: Nat) | FallsAsleep | WakesUp

type Record = { time: Nat, event: Event }

def Record.asleep (record: Record): Bool := match record.event with
  | FallsAsleep => True
  | _ => False

-- A comparison that mentions nothing its pattern binds is the `Bool` test
-- in `matches` too (SW-6545).
def lastIsBig (limit: Nat) (found: List Nat): Bool := match found with
  | [] => limit != 7
  | [n, m, .._] => n == m
  | _ => False

-- A body that opens with a bracketed operand has its fix too (SW-6551).
def Record.longShift (record: Record): Bool := match record.event with
  | BeginsShift guard => (guard > 9 || guard == 0) && guard != 5
  | _ => False
