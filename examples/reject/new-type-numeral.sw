-- expect-error: E-TYPE-MISMATCH
-- A `new` type is built with its constructor: a bare numeral isn't one, and
-- the note names the constructor (docs/proposals/microtypes-2.md, D3829).
import Std (Nat)

type GuardId = new Nat

def lookup (id: GuardId): Nat := id.value

def wanted: Nat := lookup 10
