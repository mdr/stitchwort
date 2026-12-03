-- expect-error: E-CANNOT-INFER
-- Nothing says which type's comparison is meant.
import Std (Nat, Ord)

def same: Bool := Ord.compare.cost == Ord.compare.cost
