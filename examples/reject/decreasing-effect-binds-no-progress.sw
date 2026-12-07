-- expect-error: E-DECREASING
-- Two recursive calls in sequence in a function with an ability: the second
-- passes the same set, so the measure doesn't go down, and following the
-- call through `Effect.bindCong` still reports it.
import Std (Fail, Nat, Set)

def walk (unvisited: Set Nat) (n: Nat): {Fail} Nat
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    let a := walk (unvisited.remove n) (n + 1)
    let b := walk unvisited (n + 2)
    a + b
  else Fail.fail "loop"
