-- expect-error: E-TYPE-MISMATCH
-- A `Nat` where a `SafeNat` is expected, as a list's length for a field of JSON:
-- the message names the two ways from one to the other (SW-8724). `told`, which
-- takes one, checks.
import Std (Json, List, Nat, SafeNat, Text)

@[json]
type Report = { kept: SafeNat }

def told (names: List Text): Report := { kept = SafeNat.capped names.length }

def report (names: List Text): Report := { kept = names.length }
