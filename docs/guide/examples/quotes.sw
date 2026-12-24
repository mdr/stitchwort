-- Chapter 12: a service. POST /quotes prices a parcel, GET /zones/{id} gives
-- a zone's rate and what a kilogram costs there, or `?grams=` of your choosing.
import Std (Env, Fail, Http, IO, Json, Nat, Option, Result, SafeNat, Text, Throw)
import Std.Http (ApiError, Hole, Path, Route, Status)
import Std.Http.Method (Get, Post)

-- begin types
@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { @[json.digits] pence: Nat }

@[json]
type ZoneRate = {
  name: Text,
  @[json.digits] pencePer100g: Nat,
  @[json.digits] grams: Nat,
  @[json.digits] pence: Nat
}

@[json]
type Limits = { minGrams: SafeNat, maxGrams: SafeNat }
-- end types

-- begin rules
--| A weight a courier will take: over nothing, and at most 30 kg.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

def Weight.parse (grams: Nat): Option Weight := if h: 0 < grams ∧ grams ≤ 30000 then Some { grams, ok = h } else None

--| The parcel a zone's price is shown for when none is asked about.
def Weight.kilo: Weight := { grams = 1000 }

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
def weighed (grams: Nat): {Throw ApiError} Weight :=
  let Some weight := Weight.parse grams
    else Http.refuseWith Status.unprocessable "weight_refused" "a parcel weighs between 1 g and 30 kg"
      (Json.encode ({ minGrams = 1, maxGrams = 30000 }: Limits))
  weight

def quote (ask: Ask): {Throw ApiError} Quote :=
  let weight := weighed ask.grams.toNat
  let Some zone := Zone.of ask.postcode else Http.refuse Status.unprocessable "no_delivery" "we don't deliver there"
  if zone == Offshore ∧ weight.grams > 10000 then
    Http.refuse Status.unprocessable "too_heavy_offshore" "the boat takes parcels of up to 10 kg"
  { pence = Tariff.pence zone weight }

def zoneRate (id: Nat) (grams: Option Nat): {Throw ApiError} ZoneRate :=
  let Some zone := Zone.numbered id else Http.refuse Status.notFound "no_such_zone" "zones are numbered 1 to 3"
  let weight := match grams with
    | Some grams => weighed grams
    | None => Weight.kilo
  { name = zone.name, pencePer100g = zone.rate, grams = weight.grams, pence = Tariff.pence zone weight }
-- end handlers

-- begin routes
def Paths.zone: Path (Nat, Option Nat) := Path.from "zones" |> .hole (Hole.nat "id") |> .query (Hole.nat "grams")

def routes: Http.Routes e := [
  Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask)),
  Route.on Get Paths.zone ((id, grams) => Http.ok (zoneRate id grams))
]
-- end routes

-- begin main
--| The port to listen on: the environment's `PORT`, or 8080 without one.
def port (): {Env, Fail} Nat :=
  let text := Env.getOr "PORT" "8080"
  (text.toNat.filter (n => n ≤ 65535)).orFail "PORT: expected a number up to 65535, got '${text}'"

def main(): {IO, Fail, Partial} () := Env.real (() => Http.serve (port := port ()) routes)
-- end main

-- begin tests
test "a quote" :=
  routes.answer (Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 1000 }: Ask))
    == Http.ok ({ pence = 320 }: Quote)

test "a zone by its number" :=
  routes.answer (Http.Test.get "/zones/2")
    == Http.ok ({ name = "Highlands", pencePer100g = 7, grams = 1000, pence = 320 }: ZoneRate)

test "a zone and a weight" :=
  routes.answer (Http.Test.get "/zones/3?grams=250")
    == Http.ok ({ name = "Offshore", pencePer100g = 15, grams = 250, pence = 280 }: ZoneRate)

test "each way of going wrong has its status" :=
  [
    Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 5000000 }: Ask),
    Http.Test.post "/quotes" ({ postcode = "ROCKALL", grams = 10 }: Ask),
    Http.Test.post "/quotes" ({ postcode = "ZE1 0AA", grams = 12000 }: Ask),
    Http.Test.postText "/quotes" "{\"postcode\":\"IV27 4AA\",\"grams\":\"heavy\"}",
    Http.Test.postText "/quotes" "{\"postcode\":",
    Http.Test.get "/zones/9",
    Http.Test.get "/zones/seven",
    Http.Test.get "/zones/2?grams=0",
    Http.Test.get "/zones/2?grams=heavy",
    Http.Test.get "/nowhere",
    Http.Test.get "/quotes"
  ].map
    (request => (routes.answer request).status.code)
    == [422, 422, 422, 400, 400, 404, 404, 422, 400, 404, 405]

test "the routes, listed" := routes.describe == ["POST /quotes body: Ask", "GET /zones/{id: Nat} ?grams: Nat"]

test "links to a zone" :=
  [Paths.zone.link (2, None), Paths.zone.link (2, Some 250)] == ["/zones/2", "/zones/2?grams=250"]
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
        "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 62\r\nconnection: close\r\n\r\n{\"name\":\"Highlands\",\"pencePer100g\":7,\"grams\":1000,\"pence\":320}"
-- end bytes

test "a quote, as bytes" :=
  answered (posted "{\"postcode\":\"IV27 4AA\",\"grams\":1000}")
    == Some
        "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 13\r\nconnection: close\r\n\r\n{\"pence\":320}"

test "a refusal, as bytes" :=
  answered (posted "{\"postcode\":\"IV27 4AA\",\"grams\":0}")
    == Some
        "HTTP/1.1 422 Unprocessable Content\r\ncontent-type: application/json\r\ncontent-length: 117\r\nconnection: close\r\n\r\n{\"code\":\"weight_refused\",\"message\":\"a parcel weighs between 1 g and 30 kg\",\"details\":{\"minGrams\":1,\"maxGrams\":30000}}"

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
theorem Tariff.neverOver ∀ (zone: Zone) (weight: Weight): Tariff.pence zone weight ≤ 4750 := match zone with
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
        | Some zone =>
          match zone == Offshore ∧ weight.grams > 10000 with
            | False => rewrite <- Result.okInjective answered then Tariff.neverOver zone weight
-- end answered-never-over

-- begin every-answer
--| Whatever is asked, the answer says it is JSON: each route's, a
--| refusal's, and the 404 and 405 for an address or a method the service
--| doesn't have.
theorem everyAnswerIsJson ∀ (request: Http.Request):
    (routes.answer request).headers.get "content-type" = Some "application/json" :=
  Http.Routes.everyAnswer routes request
    (answer => (answer ()).headers.get "content-type" = Some "application/json")
    byComputing
    (allowed => byComputing)
    (
      Http.Route.onKeeps _ _ _ _ _
        (ask =>
          match reify (() => quote ask) with
            | return _ => byComputing
            | Throw.raise refusal, _ => byComputing)
        (error refused => byComputing),
      Http.Route.onKeeps _ _ _ _ _
        (found =>
          match reify (() => zoneRate found.fst found.snd) with
            | return _ => byComputing
            | Throw.raise refusal, _ => byComputing)
        (error refused => byComputing),
      ()
    )
-- end every-answer

-- begin described
test "the service, described for other tools" :=
  let document := Http.OpenApi.document "Quotes" "1" routes
  Http.OpenApi.operations document == ["POST /quotes", "GET /zones/{id}", "HEAD /zones/{id}"]
    ∧ Http.OpenApi.undefined document == []
-- end described

test "the port comes from PORT, and a bad one says so" :=
  [[], [("PORT", "9000")], [("PORT", "http")]].map (variables => Fail.toResult (() => Env.fixed variables port))
    == [Ok 8080, Ok 9000, Err "PORT: expected a number up to 65535, got 'http'"]
