-- expect-error: E-MARK-FIELD
-- A number mark on a field that holds a `new` type: the type says how it is
-- written. One with a codec by hand says so in that instance, since a mark on
-- it would be a second one; for one without, it goes on the type (SW-8703).
import Std (Json, List, Nat, SafeNat, Text)

@[json]
type Order = {
  @[json.text] id: OrderId,
  @[json.text] tickets: List OrderId,
  @[json.text] batch: BatchId
}

@[json]
type Seat = { @[json.either] row: Row }

type OrderId = new Nat

instance OrderId.json: Json.Codec OrderId := Json.Codec.via (.value.toText) (text =>
  match text.toNat with
    | Some id => Ok (OrderId id)
    | None => Err "an order's id is a whole number")

@[json, json.digits]
type BatchId = new Nat

type Row = new SafeNat

instance Row.json: Json.Codec Row := Json.Codec.via (.value.toNat.toText) (_ => Err "rows aren't read")
