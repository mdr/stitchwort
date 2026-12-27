-- A `match` whose alternatives have types that name what was matched: `seat 0`
-- is a `kind 0`, and `seat (Succ k)` a `kind (Succ k)`. The `Option _` that
-- `count` takes comes to be `Option (kind n)`. The checker first looks for one
-- type that doesn't depend on `n`, which the second alternative refuses, and
-- then for one that does.

import Std (Nat, Option)

def count [a: Type] (found: Option a): Nat := match found with
  | None => 0
  | Some _ => 1

def seats [kind: Nat → Type] (seat: (n: Nat) → kind n) (n: Nat): Nat :=
  count
    (match n with
      | 0 => Some (seat 0)
      | Succ k => Some (seat (Succ k)))

test "one is found at every number" := seats (n => n) 0 == 1 && seats (n => n) 5 == 1
