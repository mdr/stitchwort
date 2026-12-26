-- expect-error: E-MARK-FIELD
-- The field of a `json.other` holds the word that was read, a `Text`.
import Std (SafeNat, Text)

@[json]
type Status = | Paid | @[json.other] Other (code: SafeNat)

@[json, json.tag "type"]
type Source = | Card (last4: Text) | @[json.other] Other (sources: List Source)
