-- expect-error: E-NONEXHAUSTIVE
-- A missing case on a `Vec` is written in brackets, as on a list.
import Std (Vec)

def firstTwo: Vec Nat (Succ n) → Nat
  | [x] => x
