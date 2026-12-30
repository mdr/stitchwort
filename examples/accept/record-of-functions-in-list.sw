-- A record of functions with no type written, as an item of a list: read as the
-- one record type that has its fields, as after a `let`, with the abilities
-- its functions have (SW-9170).
import Std (Effect, Fail, List, Nat)

type Host (r: Effect.Effects) = { get: Nat → {r} Nat, twice: Nat → {r} Nat }

def use (h: Host r) (n: Nat): {r} Nat := h.twice (h.get n)

def small (n: Nat): {Fail} Nat := if n > 9 then Fail.fail "big" else n

def one (n: Nat): {Fail} List Nat :=
  let hosts := [{ get = small, twice = small }]
  hosts.map (host => use host n)

def two (n: Nat): {Fail} List Nat :=
  let hosts := [{ get = small, twice = small }, { get = k => k, twice = k => small (2 * k) }]
  hosts.map (host => use host n)

def noAbility (n: Nat): List Nat :=
  let hosts := [{ get = k => k, twice = k => 2 * k }]
  hosts.map (host => use host n)

test "each item is a host" := Fail.toOption (() => two 3) == Some [3, 6] && noAbility 4 == [8]
