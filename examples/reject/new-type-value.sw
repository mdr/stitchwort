-- expect-error: E-TYPE-MISMATCH
-- Nor does a `new` type become its base: the note says to take `.value`.
import Std (Nat)

type GuardId = new Nat

def plain (id: GuardId): Nat := id
