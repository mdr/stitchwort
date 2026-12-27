namespace Stripe

import Std (Clock, Duration, Env, Http, Instant, Json, List, Map, Nat, Option, Result, SafeNat, Secret, Text, id)
import Std.Http (Client, Hole, Origin, Path, Problem, Request, Response, Status, Unfinished)
import Std.Http.Method (Get, Post)
import Common (Money, alongside, formRequest, orNull)

@[json]
type EventId = new Text
@[json]
type ChargeId = new Text

--| A customer is its id, or the whole customer where the call asked for it to be expanded.
type CustomerId = new Text

@[json]
type HasId = { id: Text }

instance CustomerId.json: Json.Codec CustomerId := Json.Codec.via (customer => Json.JText customer.value) (json =>
  match json with
    | Json.JText id => Ok (CustomerId id)
    | _ => (Json.decode json: Result HasId Json.Error).map (found => CustomerId found.id) |> .mapError (.message))

def maybeCustomer: Json.Codec (Option CustomerId) := orNull

@[json, json.names "snake_case"]
type Outcome = | Succeeded | Pending | Failed | @[json.other] Other (word: Text)

@[json, json.names "snake_case"]
type Charge = {
  id: ChargeId,
  @[json.digits] amount: Nat,
  @[json.digits] amountRefunded: Nat,
  currency: Text,
  @[json.as maybeCustomer] customer: Option CustomerId := None,
  failureCode: Option Text,
  status: Outcome,
  metadata: Map Text Text
}

def Charge.money (charge: Charge): Money := { minor = charge.amount, currency = charge.currency }

@[json, json.names "snake_case"]
type Reason =
  | Fraudulent
  | Duplicate
  | ProductNotReceived
  | @[json.other] Other (word: Text)

@[json]
type Dispute = {
  id: Text,
  charge: ChargeId,
  @[json.digits] amount: Nat,
  currency: Text,
  reason: Reason
}

--| Stripe puts what an event is about in `data.object`.
@[json]
type Held (a: Type) = { object: a }

def Held.codec [auto inner: Json.Codec a]: Json.Codec a :=
  Json.Codec.via (object => { object }: a → Held a) (held => Ok held.object)
def heldCharge: Json.Codec Charge := Held.codec
def heldDispute: Json.Codec Dispute := Held.codec

--| What happened. Stripe adds kinds of event all the time.
@[json, json.tag "type"]
type News =
  | @[json.name "charge.failed"] ChargeFailed { @[json.name "data", json.as heldCharge] charge: Charge }
  | @[json.name "charge.refunded"] ChargeRefunded { @[json.name "data", json.as heldCharge] charge: Charge }
  | @[json.name "charge.dispute.created"] DisputeOpened { @[json.name "data", json.as heldDispute] dispute: Dispute }
  | @[json.other] Unknown (kind: Text)

@[json]
type EventHead = { id: EventId, @[json.as Json.seconds] created: Instant }

type Event = { id: EventId, at: Instant, news: News }

instance Event.json: Json.Codec Event :=
  alongside (event => (({ id = event.id, created = event.at }: EventHead), event.news)) (head news =>
    { id = head.id, at = head.created, news })

@[json]
type StripePage (a: Type) = { data: List a, @[json.name "has_more"] more: Bool }

--| Stripe's cursor is the id of the last thing on the page.
def StripePage.next (page: StripePage a) (idOf: a → Text): Option Text :=
  if page.more then page.data.last.map idOf else None

@[json, json.names "snake_case"]
type StripeErrorBody = {
  @[json.name "type"] kind: Text,
  code: Option Text,
  message: Option Text,
  param: Option Text
}
@[json]
type StripeError = { error: StripeErrorBody }

@[json]
type Refund = {
  id: Text,
  @[json.digits] amount: Nat,
  status: Outcome,
  reason: Option Reason
}

type Refunded = | Done (refund: Refund) | Declined (why: StripeErrorBody)

def events: Path (Option Nat, Option Text) :=
  Path.from "v1" |> .at "events" |> .query (Hole.nat "limit") |> .query (Hole.text "starting_after")

def eventsNewestFirst (api: Origin): {Client} Result (List Event) (Unfinished Event) :=
  Client.pages
    (most := 20)
    (cursor => Client.call Get api events (Some 100, cursor) (StripePage Event))
    (.data)
    (.next (.id.value))

--| Gives a charge's money back. `key` names this refund: asked twice with one key, it is made once.
def refund (api: Origin) (charge: ChargeId) (case key: Text): {Client} Result Refunded Problem :=
  let form := formRequest [("charge", charge.value), ("reason", "duplicate"), ("metadata[case]", case)]
  match Client.call Post api
    (Path.from "v1" |> .at "refunds" |> .request)
    form
    Refund
    (headers := [("idempotency-key", key)]) with
    | Ok refund => Ok (Done refund)
    | Err problem if problem.isOutage => Err problem
    | Err problem => (problem.refusedAs StripeError).map (body => Declined body.error)

def customerIn (text: Text): Option (Option CustomerId) :=
  ((Json.decodeText text: Result Charge Json.Error).map (.customer)).toOption

test "a customer is null, missing, an id or an object" :=
  let charge := (customer: Text) =>
    customerIn
      "{\"id\":\"ch\",\"amount\":1,\"amount_refunded\":0,\"currency\":\"usd\",\"status\":\"new\",\"metadata\":{}${customer}}"
  ["", ",\"customer\":null", ",\"customer\":\"c\"", ",\"customer\":{\"id\":\"c\",\"object\":\"customer\"}"].map charge
    == [Some None, Some None, Some (Some (CustomerId "c")), Some (Some (CustomerId "c"))]
