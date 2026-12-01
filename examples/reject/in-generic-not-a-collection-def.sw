-- expect-error: E-TYPE-MISMATCH
-- As in-generic-not-a-collection.sw, in a definition's body.
import Std (Nat, byDecision)

def bad (key: Nat): Prop := key ∈ byDecision
