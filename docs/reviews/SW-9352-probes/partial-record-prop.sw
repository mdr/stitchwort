-- A proposition written as a record can't be handed over with its last
-- argument missing; written as a `def` it can.
import Std (List, Nat)
type Near (one other: Nat): Prop = { close: other ≤ one + 1 }
def NearToo (one other: Nat): Prop := other ≤ one + 1
theorem fine ∀ (xs: List Nat) (all: List.All (NearToo 3) xs): List.All (NearToo 3) xs := all
theorem refused ∀ (xs: List Nat) (all: List.All (Near 3) xs): List.All (Near 3) xs := all
