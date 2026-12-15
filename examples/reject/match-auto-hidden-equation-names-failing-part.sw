-- expect-error: E-AUTO-STUCK
-- The `[auto]` argument is a conjunction. In the `Some first` arm, the
-- unnamed `match`'s equation, `xs.head = Some first`, proves its left side;
-- the right side, `first = first + 1`, is false. Without the equation the
-- error is about the whole conjunction; checked again with it, the error
-- names the side that is still unproved, and that is the one reported.
import Std (List, Option)

def after (xs: List Nat) (x: Nat) [auto isAfter: xs.head = Some x ∧ x = x + 1]: Nat := x

def viaMatch (xs: List Nat): Nat :=
  match xs.head with
    | Some first => after xs first
    | None => 0
