-- expect-error: E-UNKNOWN-FIELD
-- `.cost` is for an interface's method; a function's calls are its `.time`.
import Std (Nat)

theorem addCost ∀ (a b: Nat): Nat.add.cost a b = 1 := byComputing
