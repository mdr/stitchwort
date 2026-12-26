-- expect-error: E-CASES
-- Not every value of a type with a `json.other` is read back.
import Std (Json, Text)

@[json]
type Reason = | Completed | @[json.other] Other (word: Text)

theorem Reason.faithful: Json.IsFaithful Reason := { whole = byComputing, fits = (scope => cases), back = cases }
