-- expect-warning: W-ARRAY-COPY
-- The array is used again inside an arm of the `match` on its change: the
-- second label points at that use, not at the start of the definition
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

def sizeAfterPop (array: Array Nat): Nat := match array.pop with
  | Some (rest, _) => rest.size + array.size
  | None => 0
