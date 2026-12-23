# 12. Write a service

This chapter builds a small HTTP service from start to finish: it takes JSON, applies some rules, and answers JSON. It uses what chapters 3 to 10 taught and adds nothing new to the language. The whole program is [examples/quotes.sw](examples/quotes.sw), about 80 lines without its tests; every piece below is quoted from it.

The service prices parcels. `POST /quotes` takes a postcode and a weight and answers a price; `GET /zones/2` answers a delivery zone's rate.

## The types that cross the wire

<!-- snippet: quotes.sw#types -->
```stitchwort
@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { @[json.digits] pence: Nat }

@[json]
type ZoneRate = { name: Text, @[json.digits] pencePer100g: Nat }
```

`@[json]` gives a type its JSON form, written from the declaration: a record is an object with a key for each field. There is no conversion code to write, and a body that isn't an `Ask` is refused before your code runs, with a message that names the field.

Numbers need one decision each. A JSON number read by JavaScript is a float, exact only up to 2^53, so a plain `Nat` field doesn't compile until you say what you mean. `SafeNat` is a number that fits (what a client should send you); `@[json.digits]` writes a `Nat` of any size with all its digits (fine for what you send, when you know it is small).

## The rules

The rules are ordinary functions and types, with no HTTP in them.

<!-- snippet: quotes.sw#rules -->
```stitchwort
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
```

A `Weight` carries the proof that it is in range (chapter 10, "Dependent types"), and `Weight.parse` is where a number becomes one. So `Tariff.pence` can't be handed a weight nobody checked: there is no such value.

## Refusing

<!-- snippet: quotes.sw#handlers -->
```stitchwort
def quote (ask: Ask): {Throw ApiError} Quote :=
  let Some weight := Weight.parse ask.grams.toNat
    else Http.refuse Status.unprocessable "weight_refused" "a parcel weighs between 1 g and 30 kg"
  let Some zone := Zone.of ask.postcode else Http.refuse Status.unprocessable "no_delivery" "we don't deliver there"
  { pence = Tariff.pence zone weight }

def zoneRate (id: Nat): {Throw ApiError} ZoneRate :=
  let Some zone := Zone.numbered id else Http.refuse Status.notFound "no_such_zone" "zones are numbered 1 to 3"
  { name = zone.name, pencePer100g = zone.rate }
```

A handler answers or refuses. `Http.refuse status code message` stops with an `ApiError` (it is a `Throw`, from chapter 8), and the function's type says so: `{Throw ApiError} Quote`. `let Some weight := … else …` takes the value when there is one and otherwise runs the `else`, which must leave.

Every refusal, yours or the library's, reaches the client in one shape: the status, and a body of `code`, `message` and `details`. Clients can rely on `code`; `message` is for a person.

## The routes

<!-- snippet: quotes.sw#routes -->
```stitchwort
def Paths.zone: Path Nat := Path.from "zones" |> .hole (Hole.nat "id")

def routes: Http.Routes e := [
  Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask)),
  Route.on Get Paths.zone (id => Http.ok (zoneRate id))
]
```

A route is a method, a path and a handler. A path's type says what its holes hold (`Path Nat`), and the handler takes exactly that; `.body Ask` reads the body as an `Ask`. The list is a value: `routes.describe` lists it, and `Paths.zone.link 2` is `/zones/2`, made from the same path the route reads, so a link can't go stale.

The library answers what no route does: 404 for an address no route has, 405 (with `allow`) for a method the address doesn't take, 400 for a body or a query that doesn't read.

The `e` in `Http.Routes e` stands for whatever else your handlers perform; these perform nothing else, so it is left open.

## Tests, with no network

<!-- snippet: quotes.sw#tests -->
```stitchwort
test "a quote" :=
  Http.answer routes.respond (Http.Test.post "/quotes" ({ postcode = "IV27 4AA", grams = 1000 }: Ask))
    == Http.ok ({ pence = 320 }: Quote)

test "a zone by its number" :=
  Http.answer routes.respond (Http.Test.get "/zones/2") == Http.ok ({ name = "Highlands", pencePer100g = 7 }: ZoneRate)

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
    (request => (Http.answer routes.respond request).status.code)
    == [422, 422, 400, 400, 404, 404, 404, 405]

test "the routes, listed" := routes.describe == ["POST /quotes body: Ask", "GET /zones/{id: Nat}"]

test "a link to a zone" := Paths.zone.link 2 == "/zones/2"
```

`Http.answer routes.respond request` runs one request through the routes, in memory. It always gives a response: a refusal becomes its status and body, and a handler that fails (`Fail`) becomes a 500 that doesn't say why. Run them with `stitchwort test quotes.sw`; nothing listens and nothing is mocked.

## `main`

<!-- snippet: quotes.sw#main -->
```stitchwort
def main(): {IO, Fail, Partial} () := Http.serve (port := 8080) routes
```

That is the server. `Http.serve` listens, then reads one request at a time, answers it as `Http.answer` does, and closes the connection. It won't compile if a route can never answer because an earlier one takes all its addresses. `Fail` is in the row because the port may be taken; `Partial` because the loop doesn't end.

```sh
$ stitchwort run quotes.sw
listening on 127.0.0.1:8080
```

*Until the socket operations land (SW-7709), `main` stops at once with `error: can't listen on port 8080: this build has no sockets yet (SW-7709)`. The tests and everything else in this chapter work today.*

It listens on this machine only. In a container, where the caller is another machine, write `Http.serve (port := 8080) routes (reach := Net.Interface.Everywhere)` (and `import Std (Net)`).

In another terminal:

```sh
$ curl -i localhost:8080/zones/2
HTTP/1.1 200 OK
content-type: application/json
content-length: 37
connection: close

{"name":"Highlands","pencePer100g":7}

$ curl -i localhost:8080/quotes -d '{"postcode":"IV27 4AA","grams":1000}'
HTTP/1.1 200 OK
content-type: application/json
content-length: 13
connection: close

{"pence":320}

$ curl -i localhost:8080/quotes -d '{"postcode":"IV27 4AA","grams":5000000}'
HTTP/1.1 422 Unprocessable Content
content-type: application/json
content-length: 88
connection: close

{"code":"weight_refused","message":"a parcel weighs between 1 g and 30 kg","details":{}}

$ curl -i localhost:8080/quotes -d '{"postcode":"IV27 4AA"}'
HTTP/1.1 400 Bad Request
content-type: application/json
content-length: 68
connection: close

{"code":"bad_body","message":"missing field \"grams\"","details":{}}

$ curl -i -X DELETE localhost:8080/quotes
HTTP/1.1 405 Method Not Allowed
content-type: application/json
allow: POST
content-length: 94
connection: close

{"code":"method_not_allowed","message":"this address takes POST","details":{"allow":["POST"]}}
```

Those answers are held by tests too. `Http.Test.overBytes` takes the bytes of a request and gives the bytes of the answer, through the same reader and writer the server uses:

<!-- snippet: quotes.sw#bytes -->
```stitchwort
--| What the server writes back for these bytes of a request.
def answered (request: Text): Option Text := (Http.Test.overBytes (Http.answer routes.respond) request.utf8).toText

--| The request `curl` sends for a POST of `body` to `/quotes`.
def posted (body: Text): Text :=
  "POST /quotes HTTP/1.1\r\nHost: localhost:8080\r\nConnection: close\r\nContent-Length: ${body.utf8.length}\r\n\r\n${body}"

test "a zone, as bytes" :=
  answered "GET /zones/2 HTTP/1.1\r\nHost: localhost:8080\r\nConnection: close\r\n\r\n"
    == Some
        "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 37\r\nconnection: close\r\n\r\n{\"name\":\"Highlands\",\"pencePer100g\":7}"

test "a quote, as bytes" :=
  answered (posted "{\"postcode\":\"IV27 4AA\",\"grams\":1000}")
    == Some
        "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: 13\r\nconnection: close\r\n\r\n{\"pence\":320}"

test "a refusal, as bytes" :=
  answered (posted "{\"postcode\":\"IV27 4AA\",\"grams\":5000000}")
    == Some
        "HTTP/1.1 422 Unprocessable Content\r\ncontent-type: application/json\r\ncontent-length: 88\r\nconnection: close\r\n\r\n{\"code\":\"weight_refused\",\"message\":\"a parcel weighs between 1 g and 30 kg\",\"details\":{}}"

test "a body that isn't an Ask, as bytes" :=
  answered (posted "{\"postcode\":\"IV27 4AA\"}")
    == Some
        "HTTP/1.1 400 Bad Request\r\ncontent-type: application/json\r\ncontent-length: 68\r\nconnection: close\r\n\r\n{\"code\":\"bad_body\",\"message\":\"missing field \\\"grams\\\"\",\"details\":{}}"

test "the wrong method, as bytes" :=
  answered "DELETE /quotes HTTP/1.1\r\nHost: localhost:8080\r\nConnection: close\r\n\r\n"
    == Some
        "HTTP/1.1 405 Method Not Allowed\r\ncontent-type: application/json\r\nallow: POST\r\ncontent-length: 94\r\nconnection: close\r\n\r\n{\"code\":\"method_not_allowed\",\"message\":\"this address takes POST\",\"details\":{\"allow\":[\"POST\"]}}"
```

The reader is strict. A request whose end two programs could read differently (two lengths, a length beside `Transfer-Encoding`, a line that ends without a carriage return) is refused with a 400, so the service can sit behind a proxy without the two disagreeing about where a request stops.

The server prints one line when it starts, and one for each 500: the method, the path and the failure's message, which the client isn't told. This service has no handler that fails, so it never prints the second.

## One thing proved

A test checks the requests you thought of. A theorem covers all of them.

<!-- snippet: quotes.sw#never-over -->
```stitchwort
--| No quote is over £47.50, whatever is asked for.
theorem Tariff.neverOver ∀ (zone: Zone) (weight: Weight): Tariff.pence zone weight ≤ 4750 :=
  let ok := weight.ok
  match zone with
    | Mainland => arithmetic
    | Highlands => arithmetic
    | Offshore => arithmetic
```

For every zone and every weight that can exist, the price is at most £47.50. `weight.ok` is the weight's own proof that it is at most 30 kg; `arithmetic` does the rest for each zone. Change a rate so that it breaks and the file stops compiling.

That was about the rule. The same can be said of the handler, refusals and all:

<!-- snippet: quotes.sw#answered-never-over -->
```stitchwort
--| Whatever is asked, a quote that is given is at most £47.50.
theorem quoteNeverOver ∀ (ask: Ask) (given: Quote)
    (answered: Throw.toResult (() => quote ask) = Ok given):
    given.pence ≤ 4750 :=
  match Weight.parse ask.grams.toNat with
    | Some weight =>
      match Zone.of ask.postcode with
        | Some zone => rewrite <- Result.okInjective answered then Tariff.neverOver zone weight
```

`Throw.toResult` runs the handler and gives `Ok` with its quote or `Err` with its refusal, so the statement reads: whenever `quote` answers, the answer is at most £47.50. The proof follows the handler's two decisions. Where it refused, `answered` would say that an `Err` equals an `Ok`, and the compiler drops those cases itself; where it answered, the quote is `Tariff.pence zone weight`, and the first theorem finishes it. Chapter 10 has the tools.

## What it can't do yet

- No database and no HTTP client: a handler can compute, and that is all.
- One connection at a time. A slow request holds up the next.
- No keep-alive: each connection carries one request, then closes.
- No sign-in and no logging built in. The two printed lines above are all the server says.
- No TLS: put it behind a proxy that has it.
