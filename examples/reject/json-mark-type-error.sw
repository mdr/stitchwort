-- expect-error: E-UNKNOWN-NAME
-- A marked type with an error of its own: the error is reported once, and
-- neither the mark nor a marked type that holds this one adds another.
import Std (Json, SafeNat)

@[json]
type Parcel = { grams: SafeNatural }

@[json]
type Batch = { parcel: Parcel }
