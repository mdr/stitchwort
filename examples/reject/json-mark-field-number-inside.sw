-- expect-error: E-MARK-FIELD
-- `@[json.text]` and `@[json.digits]` are for a field that is the number
-- itself. Inside a list only the bounded type is a way out, and the note
-- says so.
import Std (Int, List)

@[json]
type Ledger = { entries: List Int }
