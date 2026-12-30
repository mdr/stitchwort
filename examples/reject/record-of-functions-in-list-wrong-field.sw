-- expect-error: E-TYPE-MISMATCH
-- Beside `record-of-functions-in-list.sw`: a field of the item isn't what a
-- `Host`'s is, whatever its abilities (SW-9170).
import Std (Effect, Fail, List, Nat)

type Host (r: Effect.Effects) = { get: Nat → {r} Nat, twice: Nat → {r} Nat }

def use (h: Host r) (n: Nat): {r} Nat := h.twice (h.get n)

def small (n: Nat): {Fail} Nat := if n > 9 then Fail.fail "big" else n

def one (n: Nat): {Fail} List Nat :=
  let hosts := [{ get = small, twice = k => "no" }]
  hosts.map (host => use host n)
