-- expect-warning: W-ARRAY-COPY
-- A second `match` on a variable already matched in the same arm: `a` and
-- `b` are the same array, so one of the two pushes copies (`run --machine
-- --profile` counts one copy). The inner `match` is lifted to a helper whose
-- scrutinee is `Some a`, not `o`, so the helper's call uses `a` twice and
-- warns there; no case tree matches one variable twice, which is what lets
-- the analysis take a field matched out of an unshared value as unshared
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat, Option)

def bothPushed (o: Option (Array Nat)): Nat := match o with
  | Some a =>
    match o with
      | Some b => (a.push 1).size + (b.push 2).size
      | None => 0
  | None => 0
