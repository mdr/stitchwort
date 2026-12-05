-- expect-error: E-INSTANCE-NONE
-- `Map.union` keeps the first map's value where both have a key, so the
-- order matters, and `∪` promises it doesn't: maps have no `Union`
-- instance (D3931). The note says why and what to write.
import Std (Map)

def prices (a b: Map Text Nat): Map Text Nat := a ∪ b
