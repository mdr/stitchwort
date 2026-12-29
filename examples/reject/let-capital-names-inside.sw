-- expect-error: E-UNKNOWN-NAME
-- Several names that start with a capital in one pattern are one mistake, and
-- one error, which points to each.
import Std (Nat)

def total (pair: (Nat, Nat)): Nat :=
  let (Width, Height) := pair
  Width + Height
