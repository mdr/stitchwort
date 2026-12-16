-- The clause-lambda lints fire on a definition's own arms, or on a body that
-- only matches, only where `:= match some |` or `x |> match some |` could
-- write them: none fires here. An arm with a guard, a last alternative that
-- isn't exactly `_ => None`, arms over several arguments, a recursive
-- definition and a definition already written as a clause lambda are all
-- left alone.
import Std (Nat, Option, List)

type Event = | BeginsShift (guard: Nat) | FallsAsleep | WakesUp

type Record = { time: Nat, event: Event }

def guarded: Event → Option Nat
  | BeginsShift guard if guard > 3 => Some guard
  | _ => None

def otherwise: Event → Option Nat
  | BeginsShift guard => Some guard
  | FallsAsleep => Some 0
  | WakesUp => Some 1

def other: Event → Option Nat
  | BeginsShift guard => Some guard
  | _ => Some 0

def two: Event → Nat → Option Nat
  | BeginsShift guard, n => Some (guard + n)
  | _, _ => None

def twoBody (event: Event) (n: Nat): Option Nat := match event, n with
  | BeginsShift guard, 1 => Some guard
  | _, _ => None

def firstAwake: List Event → Option Nat
  | [WakesUp, .._] => Some 1
  | [_, ..rest] => firstAwake rest
  | [] => None

def written: Event → Option Nat := match some | BeginsShift guard => guard

def writtenBody (event: Event): Option Nat := event |> match some | BeginsShift guard => guard

def morePlus (record: Record): Option Nat := match record.event with
  | BeginsShift guard => Some (guard + record.time)
  | _ => Some 0

-- A definition whose whole body is a lambda that only matches keeps it
-- (SW-7042): `match some |` and `match |` would restate its equations.
def sleepsAt: Event → Option Nat := event =>
  match event with
    | BeginsShift guard => Some guard
    | _ => None

def shiftSize: Event → Nat := event =>
  match event with
    | BeginsShift guard => guard
    | _ => 0
