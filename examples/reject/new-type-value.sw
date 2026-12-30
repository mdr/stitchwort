-- expect-error: E-TYPE-MISMATCH
-- Nor does a `new` type become its base: the note says to take `.value`.
import Std (Nat)

type GuardId = new Nat

def plain (id: GuardId): Nat := id

-- Also where the base goes by another name (SW-9206).
def Count: Type := Nat

def counted (id: GuardId): Count := id

def named (count: Count): GuardId := count
