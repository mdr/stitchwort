-- expect-error: E-MARK-FIELD
-- A plain number inside a field's type is refused as one alone is, and the
-- note says what to write: the bounded type, or an attribute on the field.
import Std (Int, List)

@[json]
type Ledger = { entries: List Int }
