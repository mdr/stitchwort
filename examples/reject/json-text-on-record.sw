-- expect-error: E-ATTRIBUTE
-- `json.text` is for a field or a `new` type, whose one value it is about.
import Std (Json, Nat)

@[json, json.text]
type Parcel = { grams: Nat }
