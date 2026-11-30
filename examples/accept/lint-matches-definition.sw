-- expect-warning: L-MATCHES
-- A definition's own arms with a last `_ => False` are `:= matches | p`: the
-- lint `matches` says so, and its fix writes it, leaving out each `=> True`
-- (the same term).
import Std (Nat, Bool)

type Event = | BeginsShift (guard: Nat) | FallsAsleep | WakesUp

def Event.isSleep: (event: Event) → Bool
  | FallsAsleep => True
  | WakesUp => True
  | _ => False

def Event.isLate: Event → Bool
  | BeginsShift guard => guard > 9
  | _ => False
