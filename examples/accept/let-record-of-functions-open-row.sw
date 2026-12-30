-- A record of functions in a `let` with no type written is read at the one
-- record type with its fields, and its abilities are what its fields perform
-- (SW-8227).
import Std (Effect, Fail, Nat)

type Host (r: Effect.Effects) = { get: Nat → {r} Nat, twice: Nat → {r} Nat }

def use (h: Host r) (n: Nat): {r} Nat := h.twice (h.get n)

def small (n: Nat): {Fail} Nat := if n > 9 then Fail.fail "big" else n

def byName (n: Nat): {Fail} Nat :=
  let h := { get = small, twice = small }
  use h n

def byLambda (n: Nat): {Fail} Nat :=
  let h := { get = k => small k, twice = k => k + k }
  use h n

def pure (n: Nat): Nat :=
  let h := { get = k => k, twice = k => k + k }
  use h n

test "by name" := Fail.orElse 0 (() => byName 3) == 3
test "by a lambda" := Fail.orElse 0 (() => byLambda 4) == 8
test "that fails" := Fail.orElse 0 (() => byLambda 12) == 0
test "pure" := pure 12 == 24
