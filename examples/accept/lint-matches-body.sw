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
