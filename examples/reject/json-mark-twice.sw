-- expect-error: E-DUPLICATE
-- Two marked types of one name: the name is the one error.
import Std (Json, SafeNat)

@[json]
type Parcel = { grams: SafeNat }

@[json]
type Parcel = { weight: SafeNat }
