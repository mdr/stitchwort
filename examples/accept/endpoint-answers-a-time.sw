-- A service whose answer holds a time, and the proof that a call to it gets
-- what its handler gave, for every time that JSON can write
-- (`Http.Endpoint.callServedOne`).
import Std (Http, Instant, Json, Text)

@[json]
type Order = { item: Text, placed: Instant }

theorem Order.readBack ∀ (order: Order) (inRange: order.placed.inTextRange):
    Json.decodeText (Json.encodeText order) = Ok order :=
  let read: Instant.read order.placed.text = Some order.placed := Instant.readText order.placed inRange.read
  Json.textReadBack order (Json.decodeEncode order byComputing (rewrite read)) byComputing byComputing byComputing

def Shop.order: Http.Endpoint Nat Order :=
  Http.Endpoint.on Http.Method.Get (Http.Path.from "orders" |> .hole (Http.Hole.nat "id")) Order

theorem Shop.orderServed ∀ (handler: Nat → Order) (id: Nat)
    (to: Http.Origin) (inRange: (handler id).placed.inTextRange):
    Http.Client.answeredBy (Http.Routes.answer [Http.Route.serving Shop.order (id => handler id)]) (() =>
      Shop.order.call to id)
      = Ok (handler id) :=
  Http.Endpoint.callServedOne Shop.order handler to id [] []
    {
      addressed = (rewrite Http.Hole.natIsSegment id),
      method = byComputing,
      reads = (rewrite Http.Hole.natReadShow "id" id)
    }
    ()
    (asked => Http.Client.readsResponded _ (handler id) asked (Order.readBack (handler id) inRange))
