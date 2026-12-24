-- expect-error: E-MARK-FIELD
-- A data field whose type depends on another field has no fixed form:
-- what `slot` may be follows from `size`, which only a value has.
import Std (Fin, SafeNat)

@[json]
type Shelf = { size: SafeNat, slot: Fin size.value }
