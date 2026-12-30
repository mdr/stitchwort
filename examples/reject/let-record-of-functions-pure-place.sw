-- expect-error: E-ABILITY
-- The record's abilities are what its fields perform, so a place that performs
-- nothing can't use it (SW-8227).
import Std (Effect, Fail, Nat)

type Host (r: Effect.Effects) = { get: Nat → {r} Nat, twice: Nat → {r} Nat }

def use (h: Host r) (n: Nat): {r} Nat := h.twice (h.get n)

def small (n: Nat): {Fail} Nat := if n > 9 then Fail.fail "big" else n

def quiet (n: Nat): Nat :=
  let h := { get = small, twice = small }
  use h n
