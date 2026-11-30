-- expect-warning: L-MATCH-SOME
-- A definition whose whole body is `match x with | p => Some e | _ => None`,
-- `x` a parameter or a field of one, is `x |> match some | p => e`: the lint
-- `match-some` says so, and its fix writes it. That is another term (the
-- `match` becomes a function applied to `x`), so its class is convertible:
-- `stitchwort lint --fix` applies it after a trial.
import Std (Nat, Option)

type Event = | BeginsShift (guard: Nat) | FallsAsleep | WakesUp

type Record = { time: Nat, event: Event }

def Record.fellAsleep (record: Record): Option Nat := match record.event with
  | FallsAsleep => Some record.time
  | _ => None

def firstGuard (event: Event): Option Nat := match event with
  | BeginsShift guard => Some guard
  | _ => None
