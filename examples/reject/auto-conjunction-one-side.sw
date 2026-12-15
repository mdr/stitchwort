-- expect-error: E-AUTO-STUCK
-- `auto` proves `xs.head = Some a` from the named `match`'s equation, but
-- nothing says `ys.head = Some b`, so the error names that side, not the
-- whole conjunction.

import Std (Nat, List, Option)

def both (xs ys: List Nat) (a b: Nat) [auto h: xs.head = Some a ∧ ys.head = Some b]: Nat := a + b

def bad (xs ys: List Nat) (b: Nat): Nat := match first: xs.head with
  | Some a => both xs ys a b
  | None => 0
