-- expect-warning: W-ARRAY-COPY
-- An array out of a list: changing it is in place while nothing else holds the
-- list, so `firstCell` isn't warned of. `firstOfSame` makes a list of one
-- array twice over, which it can't know to be unshared, and each call copies
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, List, Nat)

def firstCell (arrays: List (Array Nat)) (i: Nat): Nat := (arrays.headOr (Array.replicate 1 0)).set i 1 |> .size

def firstOfSame (i: Nat): Nat := firstCell (List.replicate 2 (Array.replicate 4 0)) i
