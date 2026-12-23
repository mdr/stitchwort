-- expect-error: E-MARK-FIELD
-- A proof field isn't written, and reading a value checks its fact again:
-- one that can't be decided is refused where it is written.
import Std (List, Nat, SafeNat)

def allSmall (items: List SafeNat): Prop := ∀ (i: Nat) => i < items.length → True

@[json]
type Batch = { items: List SafeNat, small: allSmall items }
