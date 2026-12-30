-- expect-error: E-LOCAL-DEFINITION
-- `weight` calls nothing that isn't finished: it uses `twice`, which needs
-- `rest`, whose value calls `total`. The note names both, since they are what
-- to change (SW-7330).

import Std (List, Nat)

def total (xs: List Nat) (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k =>
    let rest := match xs with
      | [] => 0
      | _ => total xs k
    let twice := rest + rest
    def weight (x: Nat): Nat := x + twice
    match xs.minBy weight with
      | None => 0
      | Some chosen => chosen
