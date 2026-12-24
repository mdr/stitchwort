-- expect-error: E-INSTANCE-OVERLAP
-- A marked type has its instance from the mark, so one by hand is a second.
import Std (Json, SafeNat)

@[json]
type Parcel = { grams: SafeNat }

instance Parcel.json: Json.Codec Parcel := { described = Json.Codec.described }
