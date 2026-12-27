-- The type of a `match` in a local function depends on the function's own
-- parameter, `row`: the items of the list are of the type `kind row`, which is
-- `kind 0` in one alternative and `kind (Succ k)` in the other.

import Std (List, Nat)

def size [a: Type] (items: List a): Nat := items.length

def rows [kind: Nat → Type] (seat: (n: Nat) → kind n) (n: Nat): Nat :=
  let inRow := (row: Nat) =>
    size
      (match row with
        | 0 => [seat 0]
        | Succ k => [seat (Succ k), seat (Succ k)])
  inRow n

test "the first row has one seat and the others two" := rows (n => n) 0 == 1 && rows (n => n) 3 == 2
