-- A `let` that matches on a call of the function being defined isn't
-- finished before the function is, and nor is a local definition that uses
-- it. Another one beside them can be, which the `match` at the end needs: it
-- passes `weight` to a function in its expression.

import Std (List, Nat, Option)

def f (xs: List Nat) (n: Nat): Nat := match n with
  | 0 => 1
  | Succ k =>
    let a := match f xs k with
      | 0 => 1
      | Succ j => j
    def scaled (x: Nat): Nat := x * a
    def weight (x: Nat): Nat := x
    match xs.minBy weight with
      | None => scaled 0
      | Some chosen => scaled chosen

theorem fRuns: [f [5, 3] 0, f [5, 3] 1, f [5, 3] 2] = [1, 0, 3] := byComputing
