-- `decreasing` under `Option.flatMap` finds `Option.flatMapCong`, as under
-- `Option.map` it finds `Option.mapCong`. Here a `let m <- Some n` puts the
-- recursive call in `Option.flatMap`'s callback.
import Std (Nat, Option, Set)

def walk (s: Set Nat) (n: Nat): Option Nat
    decreasing s.size
:=
  if present: n ∈ s then
    let m <- Some n
    walk (s.remove n) m [decreasing := Set.removeSmaller s n present]
  else Some n

test "walk" := walk [1, 2, 3].toSet 2 == Some 2
