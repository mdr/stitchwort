-- SW-7451: elaborating a plain `Bool` or `Nat` match whose goal mentions a
-- call that steps at once computes the call. Time each with
-- `stitchwort check --no-cache --timings=all`.
namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

type Big (k: Nat) = | MkBig (n: Nat)

def base (k: Nat): Big k := MkBig 0

def g (b: Bool): Big ((tower 5 5) % 7) := match b with
  | True => base ((tower 5 5) % 7)
  | False => base ((tower 5 5) % 7)

def h (m: Nat): Big ((tower 5 5) % 7) := match m with
  | 0 => base ((tower 5 5) % 7)
  | Succ k => base ((tower 5 5) % 7)
