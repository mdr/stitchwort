-- expect-error: E-MARK-FIELD
-- A field that doesn't convert is one error, at the field: a type that
-- holds the marked type and code that converts it wait for it.
import Std (Json, SafeNat, Text)

type Weight = { grams: SafeNat }

@[json]
type Parcel = { weight: Weight }

@[json]
type Batch = { parcel: Parcel }

def written (batch: Batch): Text := Json.encodeText batch
