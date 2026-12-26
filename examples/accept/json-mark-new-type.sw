-- What says how a field's value is written goes before a `new` type, whose
-- field has no name: `@[json, json.either] type OrderId = new SafeNat`. The
-- type is then written so wherever it is held.
import Std (Instant, Int, Json, List, Map, Nat, Option, Result, SafeNat, Text)

@[json, json.either]
type OrderId = new SafeNat

@[json, json.text, json.either]
type TicketId = new Nat

@[json, json.digits]
type Cents = new Int

@[json, json.as Json.seconds]
type Created = new Instant

@[json, json.text]
type Counts = new List Nat

@[json]
type Order = {
  id: OrderId,
  tickets: List TicketId,
  total: Cents,
  created: Option Created,
  counts: Counts
}

def Order.first: Order := {
  id = OrderId 7,
  tickets = [TicketId 9007199254740993, TicketId 1],
  total = Cents (-5),
  created = Some (Created (Instant.ofSeconds 3)),
  counts = Counts [1, 2]
}

test "each is written in its type's form, and read in either where it says so" :=
  let written :=
    "{\"id\":7,\"tickets\":[\"9007199254740993\",\"1\"],\"total\":-5,\"created\":3,\"counts\":[\"1\",\"2\"]}"
  Json.encodeText Order.first == written
    ∧ Json.decodeText written == Ok Order.first
    ∧ Json.decodeText
        "{\"id\":\"7\",\"tickets\":[9007199254740993,\"1\"],\"total\":-5,\"created\":3,\"counts\":[\"1\",\"2\"]}"
      == Ok Order.first

test "the form" :=
  Json.outline Order
    == "{id: (SafeNat | \"SafeNat\"), tickets: [\"Nat\" | Nat], total: Int, created?: Int(seconds since 1970), counts: [\"Nat\"]}"

theorem OrderId.faithful: Json.IsFaithful OrderId := {
  whole = byComputing,
  fits = (scope => match | OrderId value => value.fits),
  back = match | OrderId value => rewrite SafeNat.ofNatOfValue value
}
