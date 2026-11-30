-- expect-error: E-TYPE-MISMATCH
-- A variable of the base type never becomes the `new` type: the note says
-- to wrap it in the constructor (docs/proposals/microtypes-2.md).
import Std (Nat)

type GuardId = new Nat with literals

def lookup (id: GuardId): Nat := id.value

def wanted (n: Nat): Nat := lookup n
