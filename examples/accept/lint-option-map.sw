-- expect-warning: L-OPTION-MAP
-- A `match` on an `Option` whose alternatives are `None => None` and `Some
-- x => e` is `.map`, when `e` is `Some e'`, and `.flatMap` otherwise
-- (`Option.map` and `Option.flatMap` are defined by exactly those
-- alternatives). The lint `option-map` is a hint: a `match` is sometimes
-- the clearer reading.
import Std (Nat, Option)

def bump (found: Option Nat) (step: Nat): Option Nat :=
  let amount := step * 2
  match found with
    | None => None
    | Some n => Some (n + amount)

def half (found: Option Nat) (limit: Nat): Option Nat :=
  let top := limit + 1
  match found with
    | Some n => if n % 2 == 0 && n < top then Some (n / 2) else None
    | None => None

-- A definition whose whole body is the `match` is left alone: `.map` would
-- drop the definition's equations, which proofs rewrite with.
def bumpWhole (found: Option Nat): Option Nat := match found with
  | None => None
  | Some n => Some (n + 1)
