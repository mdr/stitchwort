-- expect-error: E-UNKNOWN-FIELD
-- The value that `json.as` names is looked up as any name is.
import Std (Instant, Json)

@[json]
type Event = { @[json.as Json.secnds] created: Instant }
