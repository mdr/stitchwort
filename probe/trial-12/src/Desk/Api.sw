-- The desk's own API, for its server and its clients.
namespace Desk.Api

import Std (Http, Instant, Json, List, Nat, Option, Result, SafeNat, Text)
import Std.Http (Endpoint, Hole, Path, Status)
import Std.Http.Method (Get, Post)

@[json]
type RefundView = {
  id: Text,
  payment: Text,
  @[json.digits] pence: Nat,
  customer: Option Text,
  status: Text,
  created: Instant
}

--| `request` is a number of the caller's own: asked twice with one number, it is one refund.
@[json]
type NewAsk = { request: Text, payment: Text, pence: SafeNat }

@[json]
type AskView = { request: Text, standing: Text, refund: Option Text }

--| The number was used before, for another payment or amount.
@[json]
type Clash = { request: Text, payment: Text, @[json.digits] pence: Nat }

--| `kept` refunds are in the table now, `bad` ones didn't read, `sent` requests were answered by the company.
@[json]
type Report = { @[json.digits] sent: Nat, @[json.digits] kept: Nat, @[json.digits] bad: Nat, whole: Bool }

def Paths.refunds: Path (Option Text) := Path.from "refunds" |> .query (Hole.text "status")

def Api.refunds: Endpoint (Option Text) (List RefundView) := Endpoint.on Get Paths.refunds (List RefundView)

def Api.refund: Endpoint Text RefundView :=
  Endpoint.on Get (Path.from "refunds" |> .hole (Hole.text "id")) RefundView

def Api.ask: Endpoint NewAsk (Result AskView Clash) :=
  Endpoint.on Post (Path.from "refunds" |> .body NewAsk) AskView (status := Status.accepted)
    |> .refusing Status.conflict Clash

def Api.sync: Endpoint () Report := Endpoint.fixed Post (Path.from "sync") Report
