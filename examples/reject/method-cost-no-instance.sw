-- expect-error: E-INSTANCE-NONE
-- A type with no order has no comparison to cost.
import Std (Nat, Ord)

type Step = { run: Nat → Nat }

theorem stepCost ∀ (a b: Step): Ord.compare.cost a b = 0 := byComputing
