-- A `match` followed by a function on what it finds and a law about that
-- function. Both name the type that depends on `n`, but they come after the
-- `match`, whose alternatives already need it: `seat 0` is a `kind 0`, and
-- `seat (Succ k)` a `kind (Succ k)`.

import Std (Nat, Option)

def weigh [a: Type] (found: Option a) (weight: a → Nat) (_law: ∀ (x: a) => 0 < weight x): Nat := match found with
  | None => 0
  | Some value => weight value

def weighSeat [kind: Nat → Type] (seat: (n: Nat) → kind n) (weight: (n: Nat) → kind n → Nat)
    (positive: ∀ (n: Nat) (x: kind n) => 0 < weight n x) (n: Nat):
    Nat :=
  weigh
    (match n with
      | 0 => Some (seat 0)
      | Succ k => Some (seat (Succ k)))
    (weight n)
    (positive n)

test "a seat weighs one more than its number" := weighSeat (n => n) (_ x => x + 1) (_ x => arithmetic) 4 == 5
