-- expect-error: E-TYPE-MISMATCH
-- Two `new` types over the same base are different types.
import Std (Nat)

type GuardId = new Nat
type BadgeId = new Nat

def same (g: GuardId) (b: BadgeId): Bool := g == b
