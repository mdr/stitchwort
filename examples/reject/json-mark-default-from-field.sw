-- expect-error: E-MARK-FIELD
-- A field's default is part of the type's JSON form, the same for every
-- value, so it can't be worked out from another field.
import Std (SafeNat)

@[json]
type Span = { start: SafeNat, end: SafeNat := start }
