-- expect-warning: W-ARRAY-COPY
-- A lambda that captured the array may run after the change, so the change
-- copies (docs/codes/W-ARRAY-COPY.md). The second label points at the capture.
import Std (Array, List, Nat)

def captured (array: Array Nat) (xs: List Nat): Nat :=
  (array.set 0 1).size + xs.foldLeft 0 (total x => total + array.getOr x 0)
