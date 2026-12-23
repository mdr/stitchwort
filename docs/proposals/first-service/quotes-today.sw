-- The first service as it runs today: POST /quotes with JSON, GET /zones/{id},
-- its tests, and a `main` that serves requests. Three parts: stand-ins for
-- what the library will give, stand-ins for what the `@[json]` mark will
-- write, and the service. `Std.Json` is the real library. Standard input
-- stands for the socket: one request a line, `POST /quotes {…}`.
namespace Quotes

import Std (Described, Empty, IO, Fail, Json, List, Nat, Option, Result, SafeNat, Text)
import Std.Described.Data (DCase)
import Std.Described.Shape (SRecord)

-- Part 1. Stand-ins for `Std.Http`

type Method = | Get | Post

--| Stand-in: the library's body is `Bytes`, its status a `Status`.
type Request = { method: Method, path: List Text, body: Text }

type Response = { status: Nat, body: Text }

--| A refusal, as every client sees one: a status, and a body of `code`,
--| `message` and `details`.
type ApiError = { status: Nat, code: Text, message: Text, details: Json }

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

def Http.refuse (status: Nat) (code message: Text): {Throw ApiError} a :=
  throw { status, code, message, details = JObject [] }

def ApiError.toResponse (error: ApiError): Response := {
  status = error.status,
  body = (JObject [("code", JText error.code), ("message", JText error.message), ("details", error.details)]).toText
}

--| A successful answer: 200 and the value as JSON.
def Http.ok [auto codec: Json.Codec a] (value: a): Response := { status = 200, body = Json.encodeText value }

--| The request's body as an `a`, or a 400 saying where it went wrong.
def Request.json (request: Request) (a: Type) [auto codec: Json.Codec a]: {Throw ApiError} a :=
  match Json.decodeText [a := a] request.body with
    | Ok value => value
    | Err why => Http.refuse 400 "bad_body" why.message

--| A path segment as a number, or the 404 a path that names nothing gets.
def Http.natSegment (segment: Text): {Throw ApiError} Nat := match segment.toNat with
  | Some n => n
  | None => Http.refuse 404 "no_such_route" "nothing here"

--| One request to its answer: a refusal becomes its response, and a failure
--| nobody meant becomes a 500 that doesn't say why. What `Http.serve` runs
--| for each request, and what a test calls.
def Http.answer (respond: Request → {Throw ApiError, Fail | e} Response) (request: Request): {e} Response :=
  Fail.recover (_ => { status = 500, body = "{\"code\":\"internal\",\"message\":\"something went wrong\"}" }) (() =>
    handle respond request with
      | return response => response
      | Throw.raise error, _ => error.toResponse)

def Http.Test.get (path: Text): Request :=
  { method = Get, path = (path.split '/').filter (segment => segment != ""), body = "" }

def Http.Test.post [auto codec: Json.Codec a] (path: Text) (value: a): Request :=
  { method = Post, path = (path.split '/').filter (segment => segment != ""), body = Json.encodeText value }

--| A line of standard input as a request: `POST /quotes {"grams":1}`.
def Http.readLine (line: Text): Option Request := match line with
  | "GET " ++ path => Some (Http.Test.get path)
  | "POST " ++ rest =>
    (rest.splitOnce " ").map (cut => { method = Post, path = (Http.Test.get cut.fst).path, body = cut.snd })
  | _ => None

--| The loop: a request in, its answer out, until the input ends.
def Http.serve (respond: Request → {Throw ApiError, Fail | e} Response): {IO, Partial | e} () :=
  match IO.readLine () with
    | None => ()
    | Some line =>
      let response := match Http.readLine line with
        | Some request => Http.answer respond request
        | None => { status = 400, body = "{\"code\":\"bad_request\"}" }
      IO.print "${response.status} ${response.body}"
      Http.serve respond

-- Part 2. Stand-ins for `@[json]`: one mark each when SW-7692 lands

type Ask = { postcode: Text, grams: SafeNat }

instance Ask.json: Json.Codec Ask := {
  described = {
    shape = SRecord "Ask" [
      { name = "postcode", shape = Json.shapeOf Text },
      { name = "grams", shape = Json.shapeOf SafeNat }
    ],
    toData = ask => DCase 0 [Json.dataOf ask.postcode, Json.dataOf ask.grams],
    fromData = match
      | DCase 0 [postcode, grams] =>
        (Json.valueOf postcode).flatMap (postcode => (Json.valueOf grams).map (grams => { postcode, grams }))
      | _ => Described.notA "Ask"
  }
}

--| `pence` is written with all its digits: `@[json.digits]` when marked.
type Quote = { pence: Nat }

instance Quote.json: Json.Codec Quote := {
  described = {
    shape = SRecord "Quote" [{ name = "pence", shape = Json.digits.described.shape }],
    toData = quote => DCase 0 [Json.digits.described.toData quote.pence],
    fromData = match
      | DCase 0 [pence] => (Json.digits.described.fromData pence).map (pence => { pence })
      | _ => Described.notA "Quote"
  }
}

type ZoneRate = { name: Text, pencePer100g: Nat }

instance ZoneRate.json: Json.Codec ZoneRate := {
  described = {
    shape = SRecord "ZoneRate" [
      { name = "name", shape = Json.shapeOf Text },
      { name = "pencePer100g", shape = Json.digits.described.shape }
    ],
    toData = rate => DCase 0 [Json.dataOf rate.name, Json.digits.described.toData rate.pencePer100g],
    fromData = match
      | DCase 0 [name, pencePer100g] => (Json.valueOf name).flatMap (name =>
        (Json.digits.described.fromData pencePer100g).map (pencePer100g => { name, pencePer100g }))
      | _ => Described.notA "ZoneRate"
  }
}

-- Part 3. The service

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

--| No quote is over £47.50, whatever is asked for.
theorem Tariff.neverOver ∀ (zone: Zone) (weight: Weight): Tariff.pence zone weight ≤ 4750 :=
  let ok := weight.ok
  match zone with
    | Mainland => arithmetic
    | Highlands => arithmetic
    | Offshore => arithmetic

def quote (ask: Ask): {Throw ApiError} Quote :=
  let Some weight := Weight.parse ask.grams.toNat
    else Http.refuse 422 "weight_refused" "a parcel weighs between 1 g and 30 kg"
  let Some zone := Zone.of ask.postcode else Http.refuse 422 "no_delivery" "we don't deliver there"
  { pence = Tariff.pence zone weight }

def zoneRate (id: Nat): {Throw ApiError} ZoneRate :=
  let Some zone := Zone.numbered id else Http.refuse 404 "no_such_zone" "zones are numbered 1 to 3"
  { name = zone.name, pencePer100g = zone.rate }

--| Stand-in for the route list: a `match`, so no 405 and no listing.
def routes (request: Request): {Throw ApiError} Response := match (request.method, request.path) with
  | (Post, ["quotes"]) => Http.ok (quote (request.json Ask))
  | (Get, ["zones", id]) => Http.ok (zoneRate (Http.natSegment id))
  | _ => Http.refuse 404 "no_such_route" "nothing here"

def main(): {IO, Partial} () := Http.serve routes

-- Tests

test "a quote" :=
  let answer := Http.answer routes (Http.Test.post "/quotes" { postcode = "IV27 4AA", grams = 1000 })
  (answer.status, answer.body) == (200, "{\"pence\":320}")

test "a zone by its number" :=
  (Http.answer routes (Http.Test.get "/zones/2")).body == "{\"name\":\"Highlands\",\"pencePer100g\":7}"

test "each way of going wrong has its status" :=
  [
    Http.Test.post "/quotes" { postcode = "IV27 4AA", grams = 5000000 },
    Http.Test.post "/quotes" { postcode = "ROCKALL", grams = 10 },
    { method = Post, path = ["quotes"], body = "{\"postcode\":\"IV27 4AA\",\"grams\":\"heavy\"}" },
    { method = Post, path = ["quotes"], body = "{\"postcode\":" },
    Http.Test.get "/zones/9",
    Http.Test.get "/zones/seven",
    Http.Test.get "/nowhere"
  ].map
    (request => (Http.answer routes request).status)
    == [422, 422, 400, 400, 404, 404, 404]

test "a bad body says where" :=
  (Http.answer routes {
    method = Post,
    path = ["quotes"],
    body = "{\"postcode\":\"IV27 4AA\",\"grams\":\"heavy\"}"
  }).body
    == "{\"code\":\"bad_body\",\"message\":\"grams: expected a whole number, found \\\"heavy\\\"\",\"details\":{}}"
