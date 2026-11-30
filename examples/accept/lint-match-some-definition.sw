-- expect-warning: L-MATCH-SOME
-- A definition's own arms, `| p => Some e` and a last `_ => None`, say the
-- same as `:= match some | p => e`: the lint `match-some` says so, and its
-- fix writes it (the same term, so every hash is kept). The parameter's name
-- in `(event: Event) →` is dropped.
import Std (Nat, Option)

type Event = | BeginsShift (guard: Nat) | FallsAsleep | WakesUp

def Event.shiftGuard: (event: Event) → Option Nat
  | BeginsShift guard => Some guard
  | _ => None

def Event.sleepOrWake: Event → Option Nat
  | FallsAsleep => Some 1
  | WakesUp => Some 2
  | _ => None
