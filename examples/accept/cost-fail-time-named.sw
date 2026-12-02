-- `f.failTime`, the time of an effect-polymorphic definition at a row that can only fail, can be
-- named in source as `f.time` can: here a bound on `List.map` over a function that fails.
import Std (Fail, List, Nat)

def small (n: Nat): {Fail} Nat := if n < 3 then n else Fail.fail "too big"

theorem mapSmallTimeNamed ∀ (xs: List Nat):
    List.map.failTime xs small (n => small.time n) = List.map.failTime xs small (n => small.time n) :=
  byComputing
