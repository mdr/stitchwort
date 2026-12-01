-- expect-error: E-TYPE-MISMATCH
-- A generic value on the right of `in` whose type, past its implicit
-- parameters, is no collection: `byDecision` proves any `p`. The error
-- names its type as inferred, implicit parameters and all.
import Std (Nat, byDecision)

theorem bad ∀ (key: Nat): key ∈ byDecision
