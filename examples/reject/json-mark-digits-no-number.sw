-- expect-error: E-MARK-FIELD
-- `@[json.digits]` on a field whose type has no plain number to write: a
-- `SafeNat` has its form, and a map's keys are text whatever they are.
import Std (List, Map, Nat, SafeNat, Text)

@[json]
type Parcel = {
  @[json.digits] weights: List SafeNat,
  @[json.digits] labels: Map Nat Text
}
