-- `Http.Endpoint.callServed` with its condition on the one answer that the
-- handler gave, not on every answer (../json-read-back.md), so that a type
-- with a time can be answered.
import Std (Date, DecEq, Http, Instant, Json, List, Nat, Option, Result, SafeNat, Text)
import Std.Http.Fit (Fits)

theorem callServedOne ∀ [a b: Type] (endpoint: Http.Endpoint a b) (handler: a → b) (to: Http.Origin)
    (holes: a) (before after: Http.Routes _)
    [auto reachable: Http.Routes.hidden (before ++ [Http.Route.serving endpoint (given => handler given), ..after])
      = []]
    (arrives: Http.Endpoint.Arrives a b endpoint holes)
    (passed: List.All
      (other => Http.Route.Passes other (Http.Request.printed endpoint.method endpoint.path holes))
      before)
    (back: ∀ (asked: Text) => endpoint.read asked (endpoint.write (handler holes)) = Ok (handler holes)):
    Http.Client.answeredBy
      (Http.Routes.answer (before ++ [Http.Route.serving endpoint (given => handler given), ..after]))
      (() => endpoint.call to holes)
      = Ok (handler holes) :=
  let request := Http.Request.printed endpoint.method endpoint.path holes
  let route: Http.Route _ := Http.Route.serving endpoint (given => handler given)
  let runs: route.run request = Fits (() => endpoint.write (handler holes)) := rewrite arrives.reads
  let own: (route.method.name == request.method.name) = True :=
    rewrite arrives.method then DecEq.refl endpoint.method.name
  let taken :=
    Http.Routes.takingFound _ request.method route
      (Http.Routes.findPassed before after route request own (rewrite runs) passed)
  rewrite Http.Endpoint.callReads endpoint to holes _ arrives.addressed, taken, runs then back _

@[json]
type Order = {
  item: Text,
  quantity: SafeNat,
  placed: Instant,
  reference: Option Text
}

theorem Order.readBack ∀ (order: Order) (inRange: order.placed.inTextRange):
    Json.decodeText (Json.encodeText order) = Ok order :=
  let read: Instant.read order.placed.text = Some order.placed := Instant.readText order.placed inRange.read
  let reference := Json.faithfulOption Json.faithfulText
  let inner := Std.Described.Scope.empty.inside (Json.shapeOf Order)
  Json.textReadBack order
    (Json.decodeEncode order
      (rewrite order.quantity.fits, reference.fits inner order.reference)
      (rewrite SafeNat.ofNatOfValue order.quantity, read, reference.back order.reference))
    byComputing
    byComputing
    byComputing

def Shop.order: Http.Endpoint Nat Order :=
  Http.Endpoint.on Http.Method.Get (Http.Path.from "orders" |> .hole (Http.Hole.nat "id")) Order

theorem Shop.orderServed ∀ (handler: Nat → Order) (id: Nat)
    (to: Http.Origin) (inRange: (handler id).placed.inTextRange):
    Http.Client.answeredBy (Http.Routes.answer [Http.Route.serving Shop.order (id => handler id)]) (() =>
      Shop.order.call to id)
      = Ok (handler id) :=
  callServedOne Shop.order handler to id [] []
    {
      addressed = (rewrite Http.Hole.natIsSegment id),
      method = byComputing,
      reads = (rewrite Http.Hole.natReadShow "id" id)
    }
    ()
    (asked => Http.Client.readsResponded _ (handler id) asked (Order.readBack (handler id) inRange))
