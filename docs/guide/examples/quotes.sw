-- Chapter 12: a service. POST /quotes prices a parcel, GET /zones/{id} gives
-- a zone's rate.
import Std (Fail, Http, IO, Nat, Option, Result, SafeNat, Text, Throw)
import Std.Http (ApiError, Hole, Path, Route, Status)
import Std.Http.Method (Get, Post)

-- begin types
@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { @[json.digits] pence: Nat }

@[json]
type ZoneRate = { name: Text, @[json.digits] pencePer100g: Nat }
-- end types

-- begin rules
--| A weight a courier will take: over nothing, and at most 30 kg.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

def Weight.parse (grams: Nat): Option Weight := if h: 0 < grams ∧ grams ≤ 30000 then Some { grams, ok = h } else None

type Zone = | Mainland | Highlands | Offshore

def Zone.of (postcode: Text): Option Zone := match postcode with
  | "EH" ++ _ => Some Mainland
  | "IV" ++ _ => Some Highlands
  | "ZE" ++ _ => Some Offshore
  | _ => None

def Zone.numbered: Nat → Option Zone := match some
  | 1 => Mainland
  | 2 => Highlands
  | 3 => Offshore

def Zone.name: Zone → Text
  | Mainland => "Mainland"
  | Highlands => "Highlands"
  | Offshore => "Offshore"

--| Pence for each whole 100 g.
def Zone.rate: Zone → Nat
  | Mainland => 4
  | Highlands => 7
  | Offshore => 15

--| The price in pence: a fixed 250 and the zone's rate for each 100 g.
def Tariff.pence (zone: Zone) (weight: Weight): Nat := 250 + zone.rate * (weight.grams / 100)
-- end rules

-- begin handlers
def quote (ask: Ask): {Throw ApiError} Quote :=
  let Some weight := Weight.parse ask.grams.toNat
    else Http.refuse Status.unprocessable "weight_refused" "a parcel weighs between 1 g and 30 kg"
  let Some zone := Zone.of ask.postcode else Http.refuse Status.unprocessable "no_delivery" "we don't deliver there"
  { pence = Tariff.pence zone weight }

def zoneRate (id: Nat): {Throw ApiError} ZoneRate :=
  let Some zone := Zone.numbered id else Http.refuse Status.notFound "no_such_zone" "zones are numbered 1 to 3"
  { name = zone.name, pencePer100g = zone.rate }
-- end handlers

-- begin routes
def Paths.zone: Path Nat := Path.from "zones" |> .hole (Hole.nat "id")

def routes: Http.Routes e := [
  Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask)),
  Route.on Get Paths.zone (id => Http.ok (zoneRate id))
]
-- end routes

-- begin main
def main(): {IO, Fail, Partial} () := Http.serve (port := 8080) routes
-- end main

-- begin tests
test "a quote" :=
  routes.answer (Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 1000 }: Ask))
    == Http.ok ({ pence = 320 }: Quote)

test "a zone by its number" :=
  routes.answer (Http.Test.get "/zones/2") == Http.ok ({ name = "Highlands", pencePer100g = 7 }: ZoneRate)

test "each way of going wrong has its status" :=
  [
    Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 5000000 }: Ask),
    Http.Test.post "/quotes" ({ postcode = "ROCKALL", grams = 10 }: Ask),
    Http.Test.postText "/quotes" "{\"postcode\":\"IV27 4AA\",\"grams\":\"heavy\"}",
    Http.Test.postText "/quotes" "{\"postcode\":",
    Http.Test.get "/zones/9",
    Http.Test.get "/zones/seven",
    Http.Test.get "/nowhere",
    Http.Test.get "/quotes"
  ].map
    (request => (routes.answer request).status.code)
    == [422, 422, 400, 400, 404, 404, 404, 405]

test "the routes, listed" := routes.describe == ["POST /quotes body: Ask", "GET /zones/{id: Nat}"]

test "a link to a zone" := Paths.zone.link 2 == "/zones/2"
-- end tests

-- begin bytes
--| What the server writes back for these bytes of a request.
def answered (request: Text): Option Text := (Http.Test.overBytes routes.answer request.utf8).toText

--| The request `curl` sends for a POST of `body` to `/quotes`.
def posted (body: Text): Text :=
  "POST /quotes HTTP/1.1\r\nHost: localhost:8080\r\nConnection: close\r\nContent-Length: ${body.utf8.length}\r\n\r\n${body}"

test "a zone, as bytes" :=
  answered "GET /zones/2 HTTP/1.1\r\nHost: localhost:8080\r\nConnection: close\r\n\r\n"
    == Some
        "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 37\r\nconnection: close\r\n\r\n{\"name\":\"Highlands\",\"pencePer100g\":7}"
-- end bytes

test "a quote, as bytes" :=
  answered (posted "{\"postcode\":\"IV27 4AA\",\"grams\":1000}")
    == Some
        "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 13\r\nconnection: close\r\n\r\n{\"pence\":320}"

test "a refusal, as bytes" :=
  answered (posted "{\"postcode\":\"IV27 4AA\",\"grams\":0}")
    == Some
        "HTTP/1.1 422 Unprocessable Content\r\ncontent-type: application/json\r\ncontent-length: 75\r\nconnection: close\r\n\r\n{\"code\":\"weight_refused\",\"message\":\"a parcel weighs between 1 g and 30 kg\"}"

test "a body that isn't an Ask, as bytes" :=
  answered (posted "{\"postcode\":\"IV27 4AA\"}")
    == Some
        "HTTP/1.1 400 Bad Request\r\ncontent-type: application/json\r\ncontent-length: 55\r\nconnection: close\r\n\r\n{\"code\":\"bad_body\",\"message\":\"missing field \\\"grams\\\"\"}"

test "the wrong method, as bytes" :=
  answered "DELETE /quotes HTTP/1.1\r\nHost: localhost:8080\r\nConnection: close\r\n\r\n"
    == Some
        "HTTP/1.1 405 Method Not Allowed\r\ncontent-type: application/json\r\nallow: POST\r\ncontent-length: 94\r\nconnection: close\r\n\r\n{\"code\":\"method_not_allowed\",\"message\":\"this address takes POST\",\"details\":{\"allow\":[\"POST\"]}}"

-- begin never-over
--| No quote is over £47.50, whatever is asked for.
theorem Tariff.neverOver ∀ (zone: Zone) (weight: Weight): Tariff.pence zone weight ≤ 4750 :=
  let ok := weight.ok
  match zone with
    | Mainland => arithmetic
    | Highlands => arithmetic
    | Offshore => arithmetic
-- end never-over

-- begin answered-never-over
--| Whatever is asked, a quote that is given is at most £47.50.
theorem quoteNeverOver ∀ (ask: Ask) (given: Quote)
    (answered: Throw.toResult (() => quote ask) = Ok given):
    given.pence ≤ 4750 :=
  match Weight.parse ask.grams.toNat with
    | Some weight =>
      match Zone.of ask.postcode with
        | Some zone => rewrite <- Result.okInjective answered then Tariff.neverOver zone weight
-- end answered-never-over

-- begin described
test "the service, described for other tools" :=
  let document := Http.OpenApi.document "Quotes" "1" routes
  Http.OpenApi.operations document == ["POST /quotes", "GET /zones/{id}", "HEAD /zones/{id}"]
    ∧ Http.OpenApi.undefined document == []
-- end described
