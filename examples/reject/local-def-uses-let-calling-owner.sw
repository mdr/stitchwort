-- expect-error: E-LOCAL-DEFINITION
-- `weight` uses a `let` that calls `total`, so it can't be finished before
-- `total` is, and the `match` needs it finished.

import Std (List, Nat)

def total (xs: List Nat) (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k =>
    let m := total xs k
    def weight (x: Nat): Nat := x + m
    match xs.minBy weight with
      | None => 0
      | Some chosen => chosen
