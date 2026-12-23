-- The first service as it runs today: POST /quotes with JSON, GET /zones/{id},
-- its tests, and a `main` that serves requests. `Std.Http`, `Std.Json` and
-- `Throw` are the real library. Two parts are stand-ins: the loop, where
-- standard input stands for the socket (one request a line, `POST /quotes
-- {…}`), and the codecs the `@[json]` mark will write.
namespace Quotes

import Std (Bytes, Described, Fail, Http, IO, Json, List, Nat, Option, Result, SafeNat, Text, Throw)
import Std.Described.Data (DCase)
import Std.Described.Shape (SRecord)
import Std.Http (ApiError, Request, Response, Status)
import Std.Http.Method (Get, Post)

-- Part 1. Stand-ins for the socket and the route table

--| A line of standard input as a request: `POST /quotes {"grams":1}`.
def readLine (line: Text): Option Request := match line with
  | "GET " ++ target => Some (Http.Test.get target)
  | "POST " ++ rest => (rest.splitOnce " ").map (cut => Http.Test.postText cut.fst cut.snd)
  | _ => None

--| The loop: a request in, its answer out, until the input ends. The reason
--| for a 500 goes to the output, never into the answer.
def serve (respond: Request → {Throw ApiError, Fail | e} Response): {IO, Partial | e} () := match IO.readLine () with
  | None => ()
  | Some line =>
    match readLine line with
      | None => IO.print "400"
      | Some request =>
        let outcome := Http.outcome respond request
        match outcome.failure with
          | Some why => IO.print "failed: ${why}"
          | None => ()
        IO.print "${outcome.response.status} ${outcome.response.body.toTextLossy}"
    serve respond

--| A path segment as a number, or the 404 a path that names nothing gets.
def natSegment (segment: Text): {Throw ApiError} Nat := match segment.toNat with
  | Some n => n
  | None => Http.refuse Status.notFound "no_such_route" "nothing here"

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
    else Http.refuse Status.unprocessable "weight_refused" "a parcel weighs between 1 g and 30 kg"
  let Some zone := Zone.of ask.postcode else Http.refuse Status.unprocessable "no_delivery" "we don't deliver there"
  { pence = Tariff.pence zone weight }

def zoneRate (id: Nat): {Throw ApiError} ZoneRate :=
  let Some zone := Zone.numbered id else Http.refuse Status.notFound "no_such_zone" "zones are numbered 1 to 3"
  { name = zone.name, pencePer100g = zone.rate }

--| Stand-in for the route list: a `match`, so no 405 and no listing.
def routes (request: Request): {Throw ApiError} Response := match (request.method, request.path) with
  | (Post, ["quotes"]) => Http.ok (quote (request.json Ask))
  | (Get, ["zones", id]) => Http.ok (zoneRate (natSegment id))
  | _ => Http.refuse Status.notFound "no_such_route" "nothing here"

def main(): {IO, Partial} () := serve routes

-- Tests

test "a quote" :=
  Http.answer routes (Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 1000 }: Ask))
    == Http.ok ({ pence = 320 }: Quote)

test "a zone by its number" :=
  Http.answer routes (Http.Test.get "/zones/2") == Http.ok ({ name = "Highlands", pencePer100g = 7 }: ZoneRate)

test "each way of going wrong has its status" :=
  [
    Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 5000000 }: Ask),
    Http.Test.post "/quotes" ({ postcode = "ROCKALL", grams = 10 }: Ask),
    Http.Test.postText "/quotes" "{\"postcode\":\"IV27 4AA\",\"grams\":\"heavy\"}",
    Http.Test.postText "/quotes" "{\"postcode\":",
    Http.Test.get "/zones/9",
    Http.Test.get "/zones/seven",
    Http.Test.get "/nowhere"
  ].map
    (request => (Http.answer routes request).status.code)
    == [422, 422, 400, 400, 404, 404, 404]

test "a bad body says where" :=
  (Http.answer routes (Http.Test.postText "/quotes" "{\"postcode\":\"IV27 4AA\",\"grams\":\"heavy\"}")).body.toText
    == Some "{\"code\":\"bad_body\",\"message\":\"grams: expected a whole number, found \\\"heavy\\\"\",\"details\":{}}"
