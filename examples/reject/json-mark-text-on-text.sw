-- expect-error: E-MARK-FIELD
-- `json.text` says how a `Nat` or an `Int` is written, nothing else.
import Std (Text)

@[json]
type Parcel = { @[json.text] postcode: Text }
