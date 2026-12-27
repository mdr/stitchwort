-- expect-error: E-MARK-FIELD
-- `json.as` names a codec for the field's type or one it holds, and
-- `json.either` is for a whole number.
import Std (Instant, Json, List, Map, SafeNat, Text)

def later: Instant := Instant.ofSeconds 1

def shifted (codec: Json.Codec a): Json.Codec a := codec

@[json]
type Event = {
  @[json.as Json.seconds] title: Text,
  @[json.as Json.seconds] keyed: Map Text SafeNat,
  @[json.as later] at: Instant,
  @[json.as shifted] moved: Instant,
  @[json.as Json.text, json.digits] both: Nat,
  @[json.either] name: Text,
  @[json.either, json.text] small: SafeNat,
  @[json.either] plain: List Nat,
  @[json.as Json.seconds] fine: Instant
}
