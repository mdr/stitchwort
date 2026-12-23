-- expect-error: E-MARK-FIELD
-- A plain `Nat` can be any size, and JSON readers lose digits past 2^53: the
-- field says how it is written, or is a `SafeNat`.
import Std (Nat, Text)

@[json]
type Parcel = { postcode: Text, grams: Nat }
