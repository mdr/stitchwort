-- expect-error: E-AUTO-STUCK
-- The `True` arm of a `match` on `p || q` knows only that one of them holds.
import Std (List, Nat)

def sized (xs: List Nat) (i skip: Nat): Nat := match i < xs.length || skip == 3 with
  | True => xs.getLt i
  | False => 0
