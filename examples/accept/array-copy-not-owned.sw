-- expect-warning: W-ARRAY-COPY
-- An array that is the result of a call that may share it (here a list's
-- element): this definition doesn't own it, so changing it copies
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, List, Nat)

def firstCell (arrays: List (Array Nat)) (i: Nat): Nat := (arrays.headOr (Array.replicate 1 0)).set i 1 |> .size
