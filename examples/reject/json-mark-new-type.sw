-- expect-error: E-MARK-FIELD
-- How a `new` type's value is written is said before the type, not before a
-- field that holds one; and a plain `Nat` in one is refused as in a field.
import Std (Instant, Json, List, Nat, Option, SafeNat, Text)

@[json]
type OrderId = new SafeNat

@[json, json.digits]
type TicketId = new Nat

@[json]
type Created = new Instant

@[json]
type PlainId = new Nat

@[json, json.either]
type Name = new Text

@[json]
type Order = {
  @[json.either] id: OrderId,
  @[json.text] tickets: List TicketId,
  @[json.text, json.either] ticket: Option TicketId,
  @[json.as Json.seconds] created: Created
}
