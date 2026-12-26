-- expect-error: E-ATTRIBUTE
-- The value is named, not written as text.
import Std (Instant, Json)

@[json]
type Event = { @[json.as "Json.seconds"] created: Instant }

@[json]
type Named = { @[json.name created] at: Instant }
