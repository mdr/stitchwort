# 12. Write a service

A service here is a list of routes and one line of `main`. This chapter starts with the shortest one that runs, then builds a real one from start to finish: it takes JSON, applies some rules, answers JSON, and is tested without a network. It uses what chapters 3 to 10 taught and adds nothing new to the language.

## The shortest service

<!-- snippet: hello-service.sw#whole -->
```stitchwort
import Std (Fail, Http, IO)
import Std.Http (Hole, Path, Route)
import Std.Http.Method (Get)

def routes: Http.Routes e :=
  [Route.on Get (Path.from "hello" |> .hole (Hole.text "name")) (name => Http.ok "hello, ${name}")]

def main(): {IO, Fail, Partial} () := Http.serve routes

test "a greeting" := routes.answer (Http.Test.get "/hello/ada") == Http.ok "hello, ada"
```

That is the whole file, [examples/hello-service.sw](examples/hello-service.sw). One route: a `GET` of `/hello/` and a name answers a greeting. `main` serves the routes, and the test asks the routes the same question without a server.

```sh
$ stitchwort test hello-service.sw
  ✓ a greeting  ran
1 test(s): 1 passed, 0 failed
$ stitchwort run hello-service.sw
listening on 127.0.0.1:8080
```

and from another terminal:

```sh
$ curl localhost:8080/hello/ada
"hello, ada"
```

The answer is JSON, so the text arrives in quotes. The rest of the chapter is a service with more to it, and what each of these parts does.

## A service that prices parcels

`POST /quotes` takes a postcode and a weight and answers a price; `GET /zones/2` answers a delivery zone's rate and what a kilogram costs there, and `GET /zones/2?grams=250` what 250 g does. The whole program is [examples/quotes.sw](examples/quotes.sw), about 80 lines without its tests; every piece below is quoted from it.

### The types that cross the wire

<!-- snippet: quotes.sw#types -->
```stitchwort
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
```

`@[json]` gives a type its JSON form, written from the declaration: a record is an object with a key for each field. There is no conversion code to write, and a body that isn't an `Ask` is refused before your code runs, with a message that names the field. A `PATCH`, whose fields may each be left out, `null` or a value, has types of its own: see [A change to some of the fields](14-a-service-with-a-database.md#a-change-to-some-of-the-fields).

Numbers need one decision each. A JSON number read by JavaScript is a float, exact only up to 2^53, so a plain `Nat` field doesn't compile until you say what you mean. `SafeNat` is a number that fits (what a client should send you); `@[json.digits]` writes a `Nat` of any size with all its digits (fine for what you send, when you know it is small). The mark is the same on an `Int`. For how many there are of something, `SafeNat.capped rows.length` is a `SafeNat` with nothing to prove. A number that isn't a field has no mark, so there you name the codec: `Http.ok [codec := Json.digits] n` for a `Nat`, `Json.intDigits` for an `Int`.

A moment and a day need none: an `Instant` field is written `"2026-12-24T14:08:01Z"` and a `Date` field `"2026-12-24"`, and a body with anything else there is refused with a message such as `arriveBy: expected a day such as "2026-12-24", found "tomorrow"`. [`order-placed-at.sw`](../../examples/accept/order-placed-at.sw) is a small service with both.

**One of a few words.** `@[json]` on a type whose constructors all have no fields writes the constructor's name, `"Mechanic"`, or the word that `@[json.name "mechanic"]` before the constructor gives. That is all JSON needs, a map's keys included: `Map Role SafeNat` is an object with the words as its keys, `{"Mechanic":3,"Owner":1}`. If a query parameter or a database column uses the words too, say once what each value's word is, and leave the mark off ([examples/crew.sw](examples/crew.sw)):

<!-- snippet: crew.sw#role -->
```stitchwort
--| What somebody may do in the workshop.
type Role = | Owner | Mechanic | Visitor

--| The word for each role.
def Role.spelling: Spelling Role :=
  Spelling.of (match
    | Owner => "owner"
    | Mechanic => "mechanic"
    | Visitor => "visitor")
```

`Spelling.of` takes a function from the type to its words. A role left out is a missing case of the `match`, and two roles with one word are an error that names the word, so reading always gives back what was written. Nothing converts by itself: `instance Role.json` asks for the JSON form. Without that line, the error about a field of type `Role` shows it, and the spelling too if there is none.

<!-- snippet: crew.sw#json -->
```stitchwort
instance Role.json: Json.Codec Role := Role.spelling.json

@[json]
type Invitation = { name: Text, role: Role }

test "a role is its word in JSON, and another word is refused" :=
  Json.encodeText ({ name = "ada", role = Mechanic }: Invitation) == "{\"name\":\"ada\",\"role\":\"mechanic\"}"
    ∧ (Json.decodeText "{\"name\":\"ada\",\"role\":\"boss\"}": Result Invitation Json.Error).mapError (.message)
      == Err "role: expected \"owner\", \"mechanic\" or \"visitor\", found \"boss\""
```

A map by role, `Map Role SafeNat`, needs one more line here, since the mark isn't there to give it: `instance Role.jsonKey: Json.Key Role := Role.spelling.jsonKey`. An OpenAPI document then lists the words as the map's `propertyNames`.

The same spelling is a query parameter or a segment of the address, with `Hole.spelled`. (For words that somebody else may add to there is `Hole.openSpelled`: [chapter 14](14-a-service-with-a-database.md#a-column-of-a-few-words).) `/members?role=boss` is a 400 with the message `role: expected "owner", "mechanic" or "visitor", got 'boss'`:

<!-- snippet: crew.sw#query -->
```stitchwort
def Paths.members: Path (Option Role) := Path.from "members" |> .query (Hole.spelled "role" Role.spelling)

def membersWith (role: Option Role): {Sql Crew, Fail} List Member :=
  let all := Members.table.all
  let wanted := match role with
    | None => all
    | Some role => all |> .where .role (Sql.is role)
  (wanted |> .orderBy .id).fetch
```

[Chapter 14](14-a-service-with-a-database.md#a-column-of-a-few-words) makes it a column too.

### The rules

The rules are ordinary functions and types, with no HTTP in them.

<!-- snippet: quotes.sw#rules -->
```stitchwort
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
```

A `Weight` carries the proof that it is in range (chapter 10, "Dependent types"), and `Weight.parse` is where a number becomes one. So `Tariff.pence` can't be handed a weight nobody checked: there is no such value. `Weight.kilo` is a weight written down: its `ok` is left out, because with the numbers known the compiler decides `0 < 1000 ∧ 1000 ≤ 30000` itself (and `{ grams = 0 }` doesn't compile).

### Refusing

<!-- snippet: quotes.sw#handlers -->
```stitchwort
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
```

A handler answers or refuses. `Http.refuse status code message` stops with an `ApiError` (it is a `Throw`, from chapter 8), and the function's type says so: `{Throw ApiError} Quote`. `let Some zone := … else …` takes the value when there is one and otherwise runs the `else`, which must leave; an `if` whose branch refuses needs no `else`. `Http.refuseWith` is `Http.refuse` with details for a program to read: any JSON, here a marked type's, from `Json.encode`. Either takes headers after the rest, as pairs of a name and a value: `(headers := [("retry-after", "${seconds}")])`. An `ApiError` you have built takes them with `error.withHeaders [("retry-after", "5")]`. The names are checked when the program is compiled, and a value with a line end in it is left out.

Every refusal, yours or the library's, reaches the client in one shape: the status, and a body of `code` and `message` (and `details`, when the refusal has any). Clients can rely on `code`; `message` is for a person.

### The routes

<!-- snippet: quotes.sw#routes -->
```stitchwort
def Paths.zone: Path (Nat, Option Nat) := Path.from "zones" |> .hole (Hole.nat "id") |> .query (Hole.nat "grams")

def routes: Http.Routes e := [
  Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask)),
  Route.on Get Paths.zone ((id, grams) => Http.ok (zoneRate id grams))
]
```

A route is a method, a path and a handler. A path's type says what its holes hold, in order, and the handler takes exactly that: `.hole` is a segment of the address, `.query` a query parameter, which may be absent and so is an `Option`, and `.body Ask` reads the body as an `Ask`. The list is a value: `routes.describe` lists it, and `Paths.zone.link (2, Some 250)` is `/zones/2?grams=250`, made from the same path the route reads, so a link can't go stale. [Chapter 8](08-abilities.md#routes) has the rest: fixed paths, holes of your own types, the request's headers, routes nested under a prefix.

Each hole after the first makes a pair, so the values of three nest to the left: `((id, grams), day)`. For a third parameter, or two of one type that could change places, let the path hold a record of yours. `Path.of` takes the function that makes the record from the holes in order, each hole names its field, and `.path` ends it. (For numbers of two different things, such as a job's and a mechanic's, there is also [a type for each](14-a-service-with-a-database.md#two-numbers-that-could-change-places).)

<!-- snippet: asks.sw#asks -->
```stitchwort
type ParcelsAsk = {
  zone: Nat,
  postcode: Option Text,
  limit: Option Nat,
  skip: Option Nat
}

def Paths.parcels: Path ParcelsAsk :=
  Path.of (zone postcode limit skip => { zone, postcode, limit, skip })
    |> .at "zones"
    |> .hole .zone (Hole.nat "id")
    |> .at "parcels"
    |> .query .postcode (Hole.text "postcode")
    |> .query .limit (Hole.nat "limit")
    |> .query .skip (Hole.nat "skip")
    |> .path

def routes: Http.Routes e :=
  [Route.on Get Paths.parcels (ask => Http.ok "zone ${ask.zone}, ${ask.limit.getOrElse 20} at most")]
```

The handler takes the record, and a link is written from one:

<!-- snippet: asks.sw#asks-link -->
```stitchwort
test "the next page" :=
  let ask: ParcelsAsk := { zone = 2, postcode = None, limit = Some 50, skip = None }
  Paths.parcels.link { ask | skip = Some 50 } == "/zones/2/parcels?limit=50&skip=50"
```

A hole left out, or read as another type than its field's, doesn't compile, and neither do two fields that change places between the function and the holes. `.body .field` reads the body into a field, and `.with .field path` puts in what another path holds.

**A parameter given several times.** `.query` reads one value: of `?stage=booked&stage=lost` it takes the first. For all of them write `.queryAll`, with the same holes. Its value is a list, in the order they were sent, and the empty list when there are none ([examples/parcels-csv.sw](examples/parcels-csv.sw)):

<!-- snippet: parcels-csv.sw#stages -->
```stitchwort
--| The stages asked for; none is all of them.
def Paths.export: Path (List Stage) := Path.from "parcels.csv" |> .queryAll (Hole.spelled "stage" Stage.spelling)

def wanted (stages: List Stage): List Parcel := if stages.isEmpty then parcels else parcels.filter (.stage ∈ stages)

test "a link repeats the parameter" :=
  Paths.export.link [Booked, Lost] == "/parcels.csv?stage=booked&stage=lost" ∧ Paths.export.link [] == "/parcels.csv"
```

One that isn't a stage is a 400, whatever the others are. In a path that holds a record it is `.queryAll .stages (Hole.spelled "stage" Stage.spelling)`, and the field is a `List Stage`.

The library answers what no route does: 404 for an address no route has, 405 (with an `allow` header, and the methods in `details`) for a method the address doesn't take, 400 for a body or a query that doesn't read.

These handlers only answer and refuse, and the `e` in `Http.Routes e` is left as it is: it can't be filled in with an ability (`Http.Routes {Log}` isn't something you can write). Handlers that perform an ability of their own are written as a function instead, and served with `Http.serveWith`: see "Handlers that do more" below.

### Tests, with no network

<!-- snippet: quotes.sw#tests -->
```stitchwort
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
```

`routes.answer request` runs one request through the routes, in memory. It always gives a response: a refusal becomes its status and body, and a handler that fails (`Fail`) becomes a 500 that doesn't say why. Run them with `stitchwort test quotes.sw`; nothing listens and nothing is mocked.

### An answer that isn't JSON

`Http.okText` takes a content type and a text, and sends the text as it is. `Csv.text` makes the text for a table: a list of rows, each a list of texts, with quotes round a cell where it needs them. For a PDF or an image, `Http.okBytes "application/pdf" bytes` sends bytes as they are.

<!-- snippet: parcels-csv.sw#csv -->
```stitchwort
def Parcel.row (parcel: Parcel): List Text :=
  ["${parcel.id}", Stage.spelling.word parcel.stage, Csv.notFormula parcel.note]

def routes: Http.Routes e := [
  Route.on Get Paths.export (stages =>
    Http.okText "text/csv; charset=utf-8" (Csv.text [["id", "stage", "note"], ..(wanted stages).map .row]))
    |> .answers "text/csv; charset=utf-8"
]
```

<!-- snippet: parcels-csv.sw#csv-test -->
```stitchwort
test "the parcels as CSV" :=
  let answer := routes.answer (Http.Test.get "/parcels.csv?stage=booked&stage=delivered")
  answer.body.toText
    == Some
        "id,stage,note\r\n1,delivered,\"left with \"\"Jo\"\", next door\"\r\n2,booked,\"'=HYPERLINK(\"\"http://a.example\"\")\"\r\n"
```

A spreadsheet runs a cell that begins with `=`, `+`, `-` or `@` as a formula, and a formula that a stranger wrote in a note can send the rest of the sheet to them. `Csv.text` can't know what a cell is, so it leaves it alone. `Csv.notFormula` puts a `'` in front of such a cell. Use it for text that others wrote, in a file that people will open, and not for numbers: `-5` would be `'-5`. [OWASP](https://owasp.org/www-community/attacks/CSV_Injection) says that no way is safe in every spreadsheet.

`Csv.read` reads a file back into rows, or says which row isn't CSV.

`.answers` is for the [description](#describing-the-service-to-other-tools) of the service: it says the content type there, and `.answersBytes` says it of an answer that is bytes. It is your word, and nothing compares it with what the handler sends.

## Running it

<!-- snippet: quotes.sw#main -->
```stitchwort
--| The port to listen on: the environment's `PORT`, or 8080 without one.
def port (): {Env, Fail} Nat :=
  let text := Env.getOr "PORT" "8080"
  (text.toNat.filter (n => n ≤ 65535)).orFail "PORT: expected a number up to 65535, got '${text}'"

def main(): {IO, Fail, Partial} () := Env.real (() => Http.serve (port := port ()) routes)
```

That is the server. The port comes from outside, since whoever deploys a service chooses it: `port` reads the environment variable `PORT` and falls back to 8080; `Env.real` gives `main` the real environment (a test gives a list, `Env.fixed [("PORT", "9000")]`). A `PORT` that isn't a port stops the service before it listens, saying why: `PORT=http stitchwort run quotes.sw` prints `error: PORT: expected a number up to 65535, got 'http'`. Other settings are read the same way, each in a line or two; there is no settings framework to learn. `Http.serve` listens, then takes one connection at a time: it reads a request, answers it as `routes.answer` does, and closes the connection. It won't compile if a route can never answer because an earlier one takes all its addresses. `Fail` is in the row because the port may be taken; `Partial` because the loop runs until it is told to stop.

```sh
$ stitchwort run quotes.sw
listening on 127.0.0.1:8080
```

It listens on this machine only. In a container, where the caller is another machine, write `Http.serve (port := port ()) routes (reach := Net.Interface.Everywhere)` (and `import Std (Net)`).

In another terminal:

```sh
$ curl -i localhost:8080/zones/2
HTTP/1.1 200 OK
content-type: application/json
date: Wed, 23 Dec 2026 23:50:00 GMT
content-length: 62
connection: close

{"name":"Highlands","pencePer100g":7,"grams":1000,"pence":320}

$ curl -i localhost:8080/quotes -d '{"postcode":"IV27 4AA","grams":1000}'
HTTP/1.1 200 OK
content-type: application/json
date: Wed, 23 Dec 2026 23:50:00 GMT
content-length: 13
connection: close

{"pence":320}

$ curl -i localhost:8080/quotes -d '{"postcode":"IV27 4AA","grams":0}'
HTTP/1.1 422 Unprocessable Content
content-type: application/json
date: Wed, 23 Dec 2026 23:50:00 GMT
content-length: 117
connection: close

{"code":"weight_refused","message":"a parcel weighs between 1 g and 30 kg","details":{"minGrams":1,"maxGrams":30000}}

$ curl -i localhost:8080/quotes -d '{"postcode":"IV27 4AA"}'
HTTP/1.1 400 Bad Request
content-type: application/json
date: Wed, 23 Dec 2026 23:50:00 GMT
content-length: 55
connection: close

{"code":"bad_body","message":"missing field \"grams\""}
```

To ship it, build an executable (chapter 11): one file, with nothing to install beside it.

```sh
$ stitchwort build quotes.sw
$ ./quotes &
[1] 4711
listening on 127.0.0.1:8080
$ curl localhost:8080/quotes -d '{"postcode":"IV27 4AA","grams":1000}'
{"pence":320}
$ kill 4711
stopped
$ wait 4711; echo $?
0
```

`kill` sends SIGTERM, as a container's runtime does when it stops a service, and Ctrl-C sends SIGINT. The hang-up and quit signals (SIGHUP and SIGQUIT) stop it cleanly as well. On the first of any of these the server takes no more connections, finishes the request in hand, prints `stopped` and returns, so `main` ends and the program exits with status 0. A second signal, or 8 seconds, ends it at once (one that comes within a fifth of a second of the first is taken for the same request).

The answers `curl` showed are held by tests too, byte for byte: the example file ends with one for each, through `Http.Test.overBytes`, which runs a request's bytes through the same reader and writer the server uses (chapter 8). The reader is strict: a request whose end two programs could read differently is refused with a 400, so the service can sit behind a proxy.

A request's body may be 1 MiB; a longer one is a 413. A service that takes bigger ones says so: `Http.serve (port := port ()) routes (settings := { limits = { body = 10 * 1048576 } })`. With a body over 1 MiB `curl` asks before it sends (`Expect: 100-continue`), as other clients may. The server answers that itself: `100 Continue`, or the 413 at once, with none of the body sent. No handler hears of it.

The server prints one line when it starts, and one for each 500: the method, the path and the failure's message, which the client isn't told. This service has no handler that fails, so it never prints the second. What it refuses before any route is looked at, it says nothing of: a body too long, a request that isn't well formed or didn't arrive in time. To have those in the log, give `unread`: `Http.serve routes (unread := refused => IO.print refused.line)` prints `413 POST /quotes: the body is over 1048576 bytes`. It gets the status, the reason and, where the request's first line could be read, the method and the path (`refused.asked`), never the query or a header.

## A line for each request

For a log of every request, answer them in a function of your own ([examples/request-log.sw](examples/request-log.sw)):

<!-- snippet: request-log.sw#logged -->
```stitchwort
--| Answers by the routes, and prints a line saying what was asked, how it
--| ended and how long it took.
def logged (request: Http.Request): {Clock, IO} Response :=
  let start := Clock.elapsed ()
  let outcome := Http.outcome routes.respond request
  IO.print "${Clock.now ()} ${outcome.line request ((Clock.elapsed ()).since start)}"
  outcome.response

def main(): {IO, Fail, Partial} () :=
  Clock.real (() => Http.serveWith logged (unread := refused => IO.print "${Clock.now ()} ${refused.line}"))
```

`Http.outcome` answers a request as the server would, and keeps what the client isn't told: `failure`, `refusal` and `code`. `outcome.line` puts it in a line, with the status, the method, the path and the time it took. `Http.serveWith` is the server for a service that is a function; the next section has more about it.

```sh
$ stitchwort run request-log.sw
listening on 127.0.0.1:8080
2026-12-26T09:41:54.942532Z 200 GET /zones/2 in 0 ms
2026-12-26T09:41:54.968890Z 404 GET /zones/9 in 0 ms: no_such_zone
2026-12-26T09:41:55.004868Z 500 GET /zones/3 in 0 ms: the rate table has no zone 3
2026-12-26T09:41:55.030638Z 400: the path has an empty segment
```

The last is `unread`'s, for a request that never reached the service. The first was asked as `/zones/2?token=abc`: the query, the headers and the bodies are never in the line, nor is a refusal's message, which may quote them. The path is, so if a path of yours holds a secret, such as a link to reset a password, write the line yourself: `outcome` is a record.

The time comes from `Clock.elapsed`, since the time of day can be set while a request runs. A test stops the clock and collects what is printed:

<!-- snippet: request-log.sw#logged-test -->
```stitchwort
test "a line for each request, with why one was refused or failed" :=
  let morning := Instant.ofSeconds 1798275600
  let (lines, _) := IO.simulate [] (() =>
    Clock.fixed morning (() =>
      [Http.Test.get "/zones/2?token=s3cret", Http.Test.get "/zones/9", Http.Test.get "/zones/3"].map (request =>
        (logged request).status.code)))
  lines
    == ["2026-12-26T09:00:00Z 200 GET /zones/2 in 0 ms", "2026-12-26T09:00:00Z 404 GET /zones/9 in 0 ms: no_such_zone",
      "2026-12-26T09:00:00Z 500 GET /zones/3 in 0 ms: the rate table has no zone 3"]
```

## Handlers that do more

A handler may perform any ability, and the service's type says which. Here the handlers write a log, through an ability of the program's own (chapter 8):

<!-- snippet: logging-service.sw#log -->
```stitchwort
ability Log where
  log: Text → {Log} ()

--| The lines a computation logs, beside its result.
def Log.toList (prog: () → {Log | e} r): {e} (List Text, r) :=
  handle prog() with
    | return x => ([], x)
    | Log.log line, k =>
      let (lines, result) := k ()
      ([line, ..lines], result)
```

<!-- snippet: logging-service.sw#respond -->
```stitchwort
def Paths.zone: Path Nat := Path.from "zones" |> .hole (Hole.nat "id")

def respond (request: Http.Request): {Throw ApiError, Fail, Log} Response :=
  Http.Routes.respond
    [
      Route.on Get Paths.zone (id =>
        Log.log "asked for zone ${id}"
        Http.ok "zone ${id}")
    ]
    request

test "what a request logs" :=
  Log.toList (() => Http.answer respond (Http.Test.get "/zones/2")) == (["asked for zone 2"], Http.ok "zone 2")
```

The routes are written inside a function from a request to a response, and `Log` goes on that function's arrow beside the two abilities every service has: `Throw ApiError` for refusals and `Fail`. `Http.Routes.respond routes request` finds the route and runs its handler. A test handles `Log` round `Http.answer`, here by collecting the lines, so it can check what a request logged as well as what it was answered.

The function is the only place for `Log`. A named list can't hold these routes: in `def routes: Http.Routes e := […]` the handler that logs is refused where it stands ("expected `Route e`, but this has type `Route {Log | _}`"), and there is no `Http.Routes {Log}` to write in its place, since a row of abilities can't be a type's argument. Abilities go on a function's arrow, so the routes go inside a function.

`main` handles `Log` too, round the server, with a handler that prints:

<!-- snippet: logging-service.sw#main -->
```stitchwort
--| Runs a computation, printing each line it logs.
def Log.print (prog: () → {Log, IO | e} r): {IO | e} r :=
  handle prog() with
    | return x => x
    | Log.log line, k =>
      IO.print line
      k ()

def main(): {IO, Fail, Partial} () := Log.print (() => Http.serveWith respond)
```

`Http.serveWith respond` is the server of `Http.serve` for a service written as a function, which is the form to use when handlers perform an ability of your own; `Http.serve routes` is for a plain list. Its handlers may also perform `IO` directly: with `IO` on `respond`'s arrow, a handler can call `IO.print` and nothing needs handling. The example is [examples/logging-service.sw](examples/logging-service.sw):

```sh
$ stitchwort run logging-service.sw
listening on 127.0.0.1:8080
asked for zone 2
```

The second line appeared when another terminal ran `curl localhost:8080/zones/2`, which was answered `"zone 2"`.

## One thing proved

A test checks the requests you thought of. A theorem covers all of them.

<!-- snippet: quotes.sw#never-over -->
```stitchwort
--| No quote is over £47.50, whatever is asked for.
theorem Tariff.neverOver ∀ (zone: Zone) (weight: Weight): Tariff.pence zone weight ≤ 4750 := match zone with
  | Mainland => arithmetic
  | Highlands => arithmetic
  | Offshore => arithmetic
```

For every zone and every weight that can exist, the price is at most £47.50. A `Weight` in scope brings its own proof that it is at most 30 kg, the `ok` field, and `arithmetic` reads it and does the rest for each zone. Change a rate so that it breaks and the file stops compiling.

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
        | Some zone =>
          match zone == Offshore ∧ weight.grams > 10000 with
            | False => rewrite <- Result.okInjective answered then Tariff.neverOver zone weight
```

`Throw.toResult` runs the handler and gives `Ok` with its quote or `Err` with its refusal, so the statement reads: whenever `quote` answers, the answer is at most £47.50. The proof follows the handler's three decisions, one `match` inside the other as the handler makes them, each with only the arm in which it went on: a weight, a zone, and `False` for the `if`. The postcode is only looked at once the weight is accepted, so there is nothing to decide about it until then, and a single `match` on both wouldn't find the second. Where it refused, `answered` would say that an `Err` equals an `Ok`, and the compiler drops those arms itself; where it answered, the quote is `Tariff.pence zone weight`, and the first theorem finishes it. (When you split with `if heavy: … then … else …` instead, the refusing branch is still yours to close, and `cases` closes it.) Chapter 10 has the tools.

Both theorems are about one function. A fact about the service says something of every route at once, and of the answers no route gives:

<!-- snippet: quotes.sw#every-answer -->
```stitchwort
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
        (error bad => byComputing),
      Http.Route.onKeeps _ _ _ _ _
        (found =>
          match reify (() => zoneRate found.fst found.snd) with
            | return _ => byComputing
            | Throw.raise refusal, _ => byComputing)
        (error bad => byComputing),
      ()
    )
```

`Http.Routes.everyAnswer` walks the list of routes as it is written. It takes the routes, the request, and the property as a function of the answer (a thunk, `answer ()`, because routes may perform abilities). Then come the proofs: that the property holds of the library's 404, of its 405 whatever methods it lists, and one proof for each route in order, with `()` to end them. `Http.Route.onKeeps` is the proof for a route made with `Route.on` (`Http.Route.fixedKeeps` for `Route.fixed`): its first function is given whatever the path's holes held and proves the property of the handler's answer, and its second proves it of the 400 for a query or a body that doesn't read. Inside the first, the goal is about `Http.ok (quote ask)` as the service runs it, and `match reify` says the two things `quote` can do: return, or refuse. Add a route and the theorem stops compiling until the new route has its proof.

Where a theorem is about some requests only, a route whose method can't be the request's is dismissed in a line: with `looking: request.method = Get` in scope, a `Post` route's proof is `Http.Route.skips _ _ _ (rewrite looking)`.

A theorem that depends on what a refusal's status is has it: `bad` says the refusal is a 400, all a path refuses with. [examples/notes.sw](examples/notes.sw) is a service with a query parameter, bodies and routes under a prefix, and this says that nothing but a POST is ever answered 201:

<!-- snippet: notes.sw#only-post-creates -->
```stitchwort
--| Nothing but a POST is ever answered 201: whatever the address, the
--| query and the body, and under `/admin` too. Each route has its proof, in
--| the list's order. The creating route may use that the request is a
--| POST (`own`); every other answer is some other status, so `made`, which
--| says it was 201, can't hold; a query or a body that doesn't read is a
--| 400 (`bad`); and `/notes/{id}` has nothing to refuse with.
theorem onlyPostCreates ∀ (request: Http.Request)
    (created: (routes.answer request).status.code = 201):
    request.method.name = "POST" :=
  Http.Routes.everyAnswer routes request
    (answer => (answer ()).status.code = 201 → request.method.name = "POST")
    (wrong => arithmetic)
    (allowed wrong => arithmetic)
    (
      Http.Route.ownKeeps _ _ _ (own => Http.Route.onKeeps _ _ _ _ _ (note made => own) (error bad made => arithmetic)),
      Http.Route.onKeeps _ _ _ _ _ (tag made => arithmetic) (error bad made => arithmetic),
      Http.Route.onQuietKeeps _ _ _ _ _ (Http.FixedPath.holeQuiet _ _) (id made =>
        match shelf.get id with | None => arithmetic),
      Http.Route.onKeeps _ _ _ _ _ (pair made => arithmetic) (error bad made => arithmetic),
      Http.Routes.underKeeps admin "admin" _ _ (rest => (Http.Route.fixedKeeps _ _ _ _ _ (made => arithmetic), ()))
    )
    created
```

One proof for each route again. The first route is the one that creates, so it needs to know that the request is a POST: `Http.Route.ownKeeps` gives that as `own`. For the others `made` says that the answer was a 201, which it can't be, and `arithmetic` sees it from the two numbers. The list under `/admin` has its own proofs, in `Http.Routes.underKeeps`.

A service whose handlers keep state can have such a fact too, stated round the handlers that run it: [chapter 13](13-a-service-that-remembers.md) ends with one.

## Describing the service to other tools

The routes are a list of values, so a function can read them. `Http.OpenApi.document` reads them into an [OpenAPI 3.1](https://spec.openapis.org/oas/v3.1.0.html) document, the description that documentation pages and client generators take:

<!-- snippet: quotes.sw#described -->
```stitchwort
test "the service, described for other tools" :=
  let document := Http.OpenApi.document "Quotes" "1" routes
  Http.OpenApi.operations document == ["POST /quotes", "GET /zones/{id}", "HEAD /zones/{id}"]
    ∧ Http.OpenApi.undefined document == []
```

The document is a `Json`: `document.toText` writes it, to a file from a small program of its own, or from a route if you want the service to answer with it. Nothing serves it unless you say so, and a service that never calls the function doesn't load it.

It says what the routes know: each address and method (with `HEAD` beside `GET`), `id` as a whole number because its hole is `Hole.nat`, the body of `POST /quotes` as an object with a `postcode` and `grams` up to 9007199254740991 because `Ask` is marked `@[json]` and `grams` is a `SafeNat`, and the refusals the library gives itself (400 for a body that doesn't read, 500 for a handler that fails). It doesn't say what a handler answers or refuses with: `quote`'s `Quote` has become a `Response` by the time the route sees it. A route made from an [`Endpoint`](#one-definition-for-both-sides) does say it: the answer's status and type, and those of a refusal that has a type. A route for text can say its content type, with [`.answers`](#an-answer-that-isnt-json). `Http.OpenApi.undefined` lists the types the document refers to and doesn't define, which is none.

Nor does it say which operations need a token, since only a handler knows. `Http.OpenApi.securedBy` adds that, and [chapter 14](14-a-service-with-a-database.md#saying-which-routes-need-a-token) shows it with a test that it is true.

Two body types that share a short name but differ in content (an `Ask` in each of two namespaces) each get their own entry in the document: the first keeps the name and the later one is `Ask2` wherever it is referred to. `Http.OpenApi.renamed routes` lists them.

## What it can touch

Before running somebody's service, or your own a year on, you can ask what it is able to do to the machine. `stitchwort audit` checks a file's theorems, and for a file with a `main`, or a project's program, it also lists what the program trusts that no proof covers:

<!-- output: audit quotes.sw --no-search -->
```
What `main` trusts beyond the kernel (each explained by `--trust`):
  it may not end: the type of `main` says `Partial`, so nothing shows that it does
  outside itself, it can do 15 things:
    IO.print, clock.now, clock.elapsed, clock.pause, env.get, net.listen, net.accept, net.receive,
    net.send, net.finish, net.close, net.stopListening, stop.heed, stop.doing, stop.asked
  56 definitions run as the runtime's own code, not as written:
    Bytes.append, Bytes.concat, Bytes.decEq, Bytes.drop, Bytes.find, Bytes.get, Bytes.length,
    Bytes.slice, Bytes.startsWith, Bytes.take, Bytes.toText, Effect.bind, Effect.bindD,
    Effect.foldComp, Effect.foldD, Effect.lift, Effect.mapSig, Effect.now, Effect.pfix,
    Effect.runPure, Effect.translate, Int.add, Int.decEq, Int.div, Int.less, Int.modNat, Int.mul,
    Int.natAbs, Int.neg, Int.sub, Int.toText, Nat.add, Nat.divFuel, Nat.equal, Nat.leq, Nat.mul,
    Nat.sub, Nat.toInt, Nat.toText, Text.append, Text.compare, Text.contains, Text.decEq, Text.drop,
    Text.fromList, Text.join, Text.joinWith, Text.length, Text.repeat, Text.splitList, Text.take,
    Text.toInt, Text.toList, Text.toNat, Text.trim, Text.utf8
audited 3 theorems and 37 generated lemmas: 0 failed, 0 with warnings, 40 passed
```

The first line is there because the type of `main` says `Partial` ([chapter 7](07-recursion.md)): a service runs until it is stopped. A program whose `main` doesn't say so gets no such line.

The first list is every operation the program can perform outside itself. It prints, reads the clock, reads the environment (`env.get`, for `PORT`), and listens on a port. There is no `net.connect`: `Http.serve` runs on a network that only listens (`Net.listenOnly`), so this service can't call another machine, and a service that does (its `main` puts `Net.real` round the server, for a database client say) shows `net.connect` here. There is no `file.read` either, so this service can't read a file, whatever a request says: the list is found from the code `main` reaches, not from a run. `--trust` explains each one, as in `net.listen  starts listening for connections on a port (in \`Net.onHost\`)`.

The second list is the natives: definitions of numbers, text and bytes that the runtime runs as its own code, for speed. Your proofs are about the definitions as written; that the runtime's code agrees with them is tested, not proved, which is why they are named here.

## Calling an HTTP API

`Http.Client` calls another service, or somebody else's API: its other side needn't be written in Stitchwort. You write the calls and test them with no network, and a handler in `main` [sends them](#sending-the-calls). **It speaks `http` only, so far**: a call to an `https` address is not sent.

A call is made from three things: where the API is (an `Origin`, checked when compiled), a path with holes, which is the same `Path` that routes are made from, and the type the answer is read as:

<!-- snippet: issue-tracker.sw#repo -->
```stitchwort
def tracker: Origin := Origin.of "https://api.tracker.example/v2"

@[json]
type Owner = { login: Text }

@[json]
type Repo = {
  @[json.name "full_name"] fullName: Text,
  owner: Owner,
  description: Option Text,
  @[json.name "stargazers_count"] stars: SafeNat
}

def Tracker.repo: Path (Text, Option Text) :=
  Path.from "repos" |> .hole (Hole.text "name") |> .query (Hole.text "fields")

def repo (name: Text): {Client} Result Repo Problem := Client.call Get tracker Tracker.repo (name, Some "brief") Repo
```

`repo "wort"` is `GET https://api.tracker.example/v2/repos/wort?fields=brief`. `Path.from` and `.at` take one segment each. For an address that ends in a slash, add `.slash`: `Path.from "repos" |> .slash` is `/repos/`.

Every call has a time limit, five seconds unless you say otherwise: `(within := Duration.ofSeconds 30)` after the type. It is sent once. What comes back is an `Ok` of a `Repo`, or a `Problem`, whose cases a `match` must cover:

- `BadCall`: this call can't be sent, whoever is there. A hole holds something no address can, such as an empty text, a header's value or the token has a line end in it, or the origin is an `https` one. It's a mistake on your side, and it wasn't sent.
- `NotSent`: the network didn't reach the other side, so nothing happened there.
- `NoAnswer`: it was sent, and no whole answer came. The other side may have acted on it.
- `Refused`: an answer that isn't a 2xx, with all of the response.
- `Misread`: an answer came and isn't what you said it would be: not your type, too long, or not HTTP. It has the status, if there was one. The other side may have acted on the call.

A caller with nothing to decide writes `Client.callOrFail` instead, which gives the `Repo` or fails. `problem.describe` is one line for a log. It leaves out headers, the values in a query and the values in the answer's body, so a token doesn't end up in it. The names of your own type do show: `missing field "stargazers_count"`. It does have the address's path, so a token that an API wants there would show. To see the values too while you find out what an API sends, match on `Misread misread` and print `misread.inFull`: the reader's whole message and the start of the body.

A path with no holes goes to `Client.callFixed`, as it does to `Route.fixed`: `Client.callFixed Get tracker (Path.from "health") Health`.

An API has its own shape for a refusal, and `refusedWith` reads it as a type of yours (`refusedAs` does, whatever the status; `problem.code` is for services that refuse as this chapter's do):

<!-- snippet: issue-tracker.sw#open -->
```stitchwort
@[json]
type Draft = { title: Text, labels: List Text }

@[json]
type Issue = { number: SafeNat, title: Text }

@[json]
type Invalid = { message: Text, errors: List Text }

type Opened = | Created (issue: Issue) | Rejected (why: Invalid)

def Tracker.open: Path (Text, Draft) := Path.from "repos" |> .hole (Hole.text "name") |> .at "issues" |> .body Draft

def openIssue (name: Text) (draft: Draft): {Client} Result Opened Problem :=
  match Client.call Post tracker Tracker.open (name, draft) Issue with
    | Ok issue => Ok (Created issue)
    | Err problem => (problem.refusedWith Status.unprocessable Invalid).map Rejected
```

Some APIs take a form and not JSON, `content-type: application/x-www-form-urlencoded`. Then the path ends in `.form` where it would have `.body Draft`, and holds the form's fields, pairs of a name and a value:

<!-- snippet: issue-tracker.sw#form -->
```stitchwort
@[json]
type Watcher = { id: SafeNat }

def Tracker.watch: Path (Text, List (Text, Text)) :=
  Path.from "repos" |> .hole (Hole.text "name") |> .at "watchers" |> .form

--| Has the tracker write to `email` about a repo, for one of our teams.
def watch (name email team: Text): {Client} Result Watcher Problem :=
  Client.call Post tracker Tracker.watch (name, [("email", email), ("metadata[team]", team)]) Watcher
```

A name such as `metadata[team]` is a name like any other, and one given twice is sent twice. A route takes a form in the same way: `.form` gives its handler the pairs.

For a list that comes in pages, `Client.pages` follows a cursor from each page to the next, for at most as many pages as you allow. What it gives when it can't get to the end holds the items it did read.

<!-- snippet: issue-tracker.sw#pages -->
```stitchwort
@[json]
type IssuePage = {
  items: List Issue,
  @[json.name "next_cursor"] next: Option Text
}

def Tracker.issues: Path (Text, Option Text) :=
  Path.from "repos" |> .hole (Hole.text "name") |> .at "issues" |> .query (Hole.text "cursor")

def issues (name: Text): {Client} Result (List Issue) (Unfinished Issue) :=
  Client.pages (most := 10) (cursor => Client.call Get tracker Tracker.issues (name, cursor) IssuePage) (.items) (.next)
```

Some APIs put the next page's address in a `link` header instead. `Client.linkedPages` follows those, and is told the page's type and where its items are, as `Client.pages` is. Here a page is a bare list, so it is its own items: `id` gives back what it is given (`import Std (id)`). For a page such as `{"data": [ … ]}` write the page's type and `(.data)`.

<!-- snippet: issue-tracker.sw#linked -->
```stitchwort
@[json]
type Comment = { id: SafeNat, body: Text }

def Tracker.comments: Path Text := Path.from "repos" |> .hole (Hole.text "name") |> .at "comments"

--| Every comment, from pages that are bare lists.
def comments (name: Text): {Client} Result (List Comment) (Unfinished Comment) :=
  Client.linkedPages (most := 10) tracker Tracker.comments name (List Comment) id

--| The same, in eight seconds for all the pages together.
def commentsSoon (name: Text): {Client, Clock} Result (List Comment) (Unfinished Comment) :=
  Client.allWithin (Duration.ofSeconds 8) (() => comments name)
```

The time limit is for each page, so ten pages may take ten times as long. `Client.allWithin` is one limit for all the calls inside it, whatever makes them. A call gets what is left, and when nothing is left it is `NotSent`.

One item that isn't as the manual said makes the whole page a `Misread`. If you'd rather have the others, say so in the type: a `Json.Tried Comment` is `Good` with the comment, or `Bad` with the reason. `Json.sift` parts them, and gives each bad one's place in the whole list. There is no way to the comments that doesn't also give you those that are missing.

<!-- snippet: issue-tracker.sw#tried -->
```stitchwort
--| Every comment that reads, and those that don't.
def commentsTried (name: Text): {Client} Result (Json.Sifted Comment) (Unfinished (Json.Tried Comment)) :=
  (Client.linkedPages (most := 10) tracker Tracker.comments name (List (Json.Tried Comment)) id).map Json.sift
```

`item.describe` is a line for a log, `[1]: missing field "body"`, without the values. This also does for a field of your own page type: `items: List (Json.Tried Issue)`.

**A value written in a way of its own**, such as money as text, needs a type of yours with a codec by hand. `Json.Codec.via` takes two functions, one to a type that has a codec, here `Text`, and one back, which gives `Err` and the reason for what it can't read. A field of the type then needs no mark:

<!-- snippet: issue-tracker.sw#by-hand -->
```stitchwort
--| What an issue is worth to whoever closes it. The tracker writes pounds, as text: `"24.50"`.
type Bounty = { pence: Nat }

instance Bounty.json: Json.Codec Bounty :=
  Json.Codec.via (bounty => (bounty.pence.toRat / 100).toDecimalText 2) (text =>
    match (Rat.ofText text).map (pounds => pounds * 100) with
      | Some pence if pence.isInteger ∧ 0 ≤ pence => Ok { pence = pence.num.natAbs }
      | _ => Err "expected an amount such as \"24.50\"")

@[json]
type Reward = { issue: SafeNat, bounty: Bounty }

test "an amount in pounds, as pence" :=
  let reward: Reward := { issue = 7, bounty = { pence = 2450 } }
  Json.encodeText reward == "{\"issue\":7,\"bounty\":\"24.50\"}"
    ∧ (Json.decodeText "{\"issue\":7,\"bounty\":\"24.5\"}").toOption == Some reward
    ∧ (Json.decodeText "{\"issue\":7,\"bounty\":\"lots\"}": Result Reward Json.Error).toOption == None
```

When the value may be one of two shapes, an id or the whole object, `Json.Codec.viaExplained` is given the `Json` to `match` on: [`json-by-hand.sw`](../../examples/accept/json-by-hand.sw) has that one, and [chapter 6](06-namespaces-and-library.md) says what a log shows of the reason.

In a change that you send, a field left out and a field that is `null` often mean two things: leave the due date, or clear it. `Json.Patch Date` as the field's type has both, `LeftOut` and `Null`, beside `Value day`, and tells them apart in an answer too. An `Option` can't.

A token goes round the calls and not into each: `Client.signedIn tracker token (() => …)` adds it to every call inside that goes to `tracker`, and to no other. `token` is a `Secret`, from `Secret.fromEnv` say. A token that you have to ask for, or that runs out, is [below](#signing-in-for-a-token). The token goes as `authorization: Bearer …`. For an API that wants a key in a header of its own, name the header: `Client.signedIn tracker key (header := "x-api-key") (() => …)`.

An older API may want a user name and a password, by HTTP Basic: `Client.signedInBasic tracker (Secret.of "ada") (password := password) (() => …)`. Some take their key as the user name, with no password: `Client.signedInBasic tracker key (() => …)`. Both are `Secret`s, and neither is ever printed.

### Signing in for a token

Many APIs give you an id and a secret, and want them changed for a token that lasts an hour or so. The usual way is OAuth 2's *client credentials* ([RFC 6749, section 4.4](https://www.rfc-editor.org/rfc/rfc6749#section-4.4)): a `POST` of a form, answered with the token and how many seconds it lasts. The example, [examples/token.sw](examples/token.sw), is a service that asks a carrier how many parcels wait at a depot:

<!-- snippet: token.sw#account -->
```stitchwort
--| What the API's owner gave us: an id and a secret, and where they are changed for a token.
type Account = { login: Origin, id: Secret, secret: Secret }

--| The answer to a sign-in. How long the token lasts is in seconds, and may be left out.
@[json, json.names "snake_case"]
type Granted = { accessToken: Text, tokenType: Text, expiresIn: Option SafeNat }

--| Changes the id and the secret for a token (RFC 6749, section 4.4).
def Account.token (account: Account) (): {Client} Result Http.Token Problem :=
  let granted <- Client.signedInBasic account.login account.id (password := account.secret) (() =>
    Client.call Post account.login
      (Path.from "oauth" |> .at "token" |> .form)
      [("grant_type", "client_credentials")]
      Granted)
  if granted.tokenType.toAsciiLower == "bearer" then
    Ok {
      secret = Secret.of granted.accessToken,
      lasts = granted.expiresIn.map (seconds => Duration.ofSeconds seconds.toNat)
    }
  else Err (Problem.BadCall "its token isn't a bearer token" "signing in")
```

`Client.signedInBy` takes that function in place of a token:

<!-- snippet: token.sw@main -->
```stitchwort
def main (): {IO, Fail, Partial} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let carrier := Origin.fromEnv "CARRIER_URL"
      let account := Account.fromEnv ()
      Client.overNet (() => Client.signedInBy carrier account.token (() => Http.serveWith (respond carrier))))))
```

It signs in at the first call, puts the token on every call to `carrier`, and keeps it. It signs in again shortly before the token's time is over, 30 seconds or a tenth of that time if that is less, and also when the carrier answers 401, whatever the clock says. That call is then sent once more. Where the API doesn't say how long a token lasts, leave out `lasts`, and only a 401 has it renewed.

**Put it round the whole program**, as here round the server. The token lives as long as what is inside: put round the calls of one request, it would sign in for each request. In [chapter 16](16-somebody-elses-api.md#the-worker) it goes where the worker's `Client.signedIn` is.

If signing in fails, the call isn't sent. What it comes to says why, `there is no token for it: POST http://…/oauth/token: refused, 401`, and `problem.isOutage` is true if it is of the sign-in: a login server that is down is worth another try, and a wrong secret isn't. Neither the secret nor the token is ever in the words.

- **Where the id and the secret go.** The RFC has every such server take them by HTTP Basic, as above, and advises against the other way, `client_id` and `client_secret` in the form. Some APIs want that all the same: then leave out `signedInBasic` and add the two to the list. By the RFC they are written as a form writes them before they go into Basic, which matters only if yours have characters that a form escapes, such as `+`, `/` or `=`.
- **The type of the token.** The RFC forbids using a token of a type that you don't know, so `Account.token` looks.
- **A test on a stopped clock** sees the hour go by, with `Clock.pause`:

<!-- snippet: token.sw#tests -->
```stitchwort
def carrier: Origin := Origin.of "http://carrier.internal/v1"

def account: Account :=
  { login = Origin.of "http://login.internal", id = Secret.of "s6BhdRkqt3", secret = Secret.of "gX1fBat3bV" }

--| The carrier and its sign-in, as its manual shows them. Each request it gets is emitted, as a line.
def Carrier.fake (request: Request): {Emit Text} Response :=
  Emit.emit (Text.join request.path '/')
  let ours := request.headers.get "authorization"
  if request.path == ["oauth", "token"] then
    -- The header is the RFC's own example.
    if ours == Some "Basic czZCaGRSa3F0MzpnWDFmQmF0M2JW"
      ∧ request.body.toText == Some "grant_type=client_credentials" then
      Http.okText "application/json"
          "{\"access_token\":\"2YotnFZFEjr1zCsicMWpAA\",\"token_type\":\"Bearer\",\"expires_in\":3600}"
    else Response.empty Status.unauthorized
  else if ours == Some "Bearer 2YotnFZFEjr1zCsicMWpAA" then
    Http.okText "application/json" "{\"name\":\"leith\",\"parcels\":12}"
  else Response.empty Status.unauthorized

--| Asks our service after each of these pauses, and gives the requests that the carrier got, and our answers.
def asked (account: Account) (pauses: List Duration): (List Text, List Text) := Emit.toListIn (() =>
  Client.answeredBy Carrier.fake (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Client.signedInBy carrier account.token (() =>
        pauses.map (pause =>
          Clock.pause pause
          (Http.answer (respond carrier) (Http.Test.get "/waiting/leith")).body.toTextLossy)))))

test "two requests, and one sign-in" :=
  let atOnce := Duration.ofSeconds 0
  asked account [atOnce, atOnce] == (["oauth/token", "depots/leith", "depots/leith"], ["12", "12"])

test "an hour later the token is fetched again, before the call and not after a 401" :=
  (asked account [Duration.ofSeconds 0, Duration.ofHours 1]).fst
    == ["oauth/token", "depots/leith", "oauth/token", "depots/leith"]

test "a wrong secret: no call to the carrier" :=
  (asked { account | secret = Secret.of "wrong" } [Duration.ofSeconds 0]).fst == ["oauth/token"]
```

### Headers

Many APIs want a header that isn't a secret. One that every call must have goes round the calls, as a token does, and one for a single call goes in the call:

<!-- snippet: issue-tracker.sw#headers -->
```stitchwort
--| Runs `prog` with what the tracker's manual asks of every call: the version of its API, and who is calling.
def Tracker.calling (prog: () → {Client | e} a): {Client | e} a :=
  Client.withHeaders tracker [("x-api-version", "2026-10-01"), ("user-agent", "wort-desk (ops@wort.example)")] prog

--| Opens an issue once, however often it is asked with the same key.
def openOnce (name: Text) (draft: Draft) (key: Text): {Client} Result Issue Problem :=
  Client.call Post tracker Tracker.open (name, draft) Issue (headers := [("idempotency-key", key)])
```

A call's own header takes the place of one with the same name from `withHeaders`, and of the `content-type` that a body brings. The names are checked when the program is compiled. `host`, `content-length` and a few others are the client's own to write, so naming one doesn't compile. `authorization`, `cookie` and `x-api-key` don't either: a secret goes through `signedIn`, which takes a `Secret` and keeps it out of logs. A value may be known only when the program runs. If it has a line end in it, the call is a `BadCall`, so check a value that your own caller gave you before it goes in a header.

An API's key may be in a header whose name the compiler doesn't know for a secret's, such as `x-carrier-key`. That compiles, but use `signedIn` with `(header := "x-carrier-key")` for it all the same: having to write `key.reveal` is the warning. Leaving out `signedIn` compiles too, and the API answers 401.

A request says `user-agent: stitchwort` unless you give another. Some public APIs ask for your program's name there, and an address to write to.

An answer's headers come with `Client.callWhole`, which gives the whole response. With `(headers := [("if-none-match", tag)])`, an answer that hasn't changed is a 304, which is a `Refused` like every status that isn't a 2xx.

### Waiting for a rate limit

An API that you call too often refuses, for a while. Nothing waits for it unless you say so, with `Client.waiting` round the calls and a rule for how long:

<!-- snippet: issue-tracker.sw#limit -->
```stitchwort
--| The tracker's limit, from its manual: a `retry-after`, or else no calls left until a second of 1970's count.
def Tracker.limit: RateLimit :=
  RateLimit.retryAfter.or (RateLimit.resetAt (left := "x-ratelimit-remaining") (reset := "x-ratelimit-reset"))

--| Every comment, waiting where the tracker says to.
def commentsPatiently (name: Text): {Client, Clock} Result (List Comment) (Unfinished Comment) :=
  Client.waiting tracker Tracker.limit (() => comments name)
```

`RateLimit.retryAfter` goes by the `retry-after` header of a 429 or a 403. `RateLimit.resetAt` is for an API that sends the time when it will answer again, in seconds since 1970, as GitHub does. `RateLimit.after (Duration.ofSeconds 2)` waits that long after any 429, for an API that names no time, and `.or` puts one rule after another. For anything else, a rule is a function of the answer and the time now: `{ wait = response now => … }`.

Only the refused call is sent again, so pages go on from where they were. It has these limits:

- **Three more times for each call**, or `(most := 5)`.
- **A minute for each wait**, or `(longest := Duration.ofMinutes 10)`.
- **Two minutes for one call**, with all its waits and sendings, or `(total := Duration.ofMinutes 20)`. For a longer `longest`, raise this too.

The `within` of a call is still for each sending, so it needn't be raised. No wait is shorter than a second. One that doesn't fit isn't begun: you have the refusal at once, as a `Refused`.

For all the pages together, put `Client.allWithin` outside: `Client.allWithin (Duration.ofMinutes 5) (() => commentsPatiently name)`. Then nothing goes past the five minutes, waits included. The other way round, with `allWithin` inside, a call that waits can go past them.

A 4xx says that nothing was done, so any call may be sent again after it. After a 5xx that isn't sure, so only a call that may be done twice is, by its method: a `GET`, `PUT` or `DELETE`, and never a `POST`. After no answer at all, none is.

The program does nothing else while it waits. In a service that means its other callers, so keep this for programs that run by themselves, and for a service's rounds between requests ([chapter 16](16-somebody-elses-api.md#the-worker)).

### Testing the calls

`Client.answeredBy` answers the calls in memory from any function from a request to a response. If the other side is a service of yours, that is its own routes. If it isn't, write a few on the paths the calls use:

<!-- snippet: issue-tracker.sw#fake -->
```stitchwort
--| The tracker as the tests have it: a few routes, on the paths the calls use.
def Tracker.fake: Http.Routes e := [
  Route.on Get Tracker.repo (asked =>
    Http.ok ({ fullName = asked.fst, owner = { login = "ada" }, description = None, stars = 3 }: Repo)),
  Route.on Post Tracker.open (asked =>
    if asked.snd.title == "" then
      Http.respond Status.unprocessable ({ message = "Validation Failed", errors = ["title"] }: Invalid)
    else Http.created ({ number = 7, title = asked.snd.title }: Issue)),
  Route.on Get Tracker.issues (asked =>
    match asked.snd with
      | None => Http.ok ({ items = [{ number = 1, title = "a" }], next = Some "p2" }: IssuePage)
      | Some _ => Http.ok ({ items = [{ number = 2, title = "b" }], next = None }: IssuePage))
]
```

<!-- snippet: issue-tracker.sw#tests -->
```stitchwort
--| Answers 401 unless the request carries the token `new`.
def Tracker.guarded (request: Request): Response :=
  if request.bearer.any (.same (Secret.of "new")) then Tracker.fake.answer request
  else Http.Response.empty Status.unauthorized

test "a repo, as our type" :=
  (Client.answeredBy Tracker.fake.answer (() => repo "wort")).map (.owner.login) |> .toOption == Some "ada"

test "201 and 422 are two types" :=
  let opened := (title: Text) =>
    match Client.answeredBy Tracker.fake.answer (() => openIssue "wort" { title, labels = [] }) with
      | Ok (Created issue) => "created ${issue.number.toNat}"
      | Ok (Rejected why) => "rejected: ${why.message}"
      | Err problem => problem.describe
  opened "It rains" == "created 7" ∧ opened "" == "rejected: Validation Failed"

test "every page, in order" :=
  (Client.answeredBy Tracker.fake.answer (() => issues "wort")).map (.map (.title)) |> .toOption == Some ["a", "b"]

test "pages that name the next in a header" :=
  let paged := (request: Request) =>
    if request.query == [] then
      (Http.okText "application/json" "[{\"id\":1,\"body\":\"a\"}]").withHeader "link"
          "<https://api.tracker.example/v2/repos/wort/comments?page=2>; rel=\"next\""
    else Http.okText "application/json" "[{\"id\":2,\"body\":\"b\"}]"
  let read := Clock.fixed (Instant.ofSeconds 0) (() => Client.answeredBy paged (() => commentsSoon "wort"))
  read.map (.map (.body)) |> .toOption == Some ["a", "b"]

test "an old token is renewed and the call made again" :=
  let old: Http.Token := { secret = Secret.of "old" }
  let signed := () =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Client.signedInBy tracker (() => Ok { secret = Secret.of "new" }) (first := Some old) (() => repo "wort"))
  (Client.answeredBy Tracker.guarded signed).map (.stars.toNat) |> .toOption == Some 3

test "every call has the version, and the one that opens an issue its key" :=
  let picky := (request: Request) =>
    if ["x-api-version", "idempotency-key"].all (name => (request.headers.get name).isSome) then
      Tracker.fake.answer request
    else Http.Response.empty Status.badRequest
  let opened := () => Tracker.calling (() => openOnce "wort" { title = "It rains", labels = [] } "k-1")
  (Client.answeredBy picky opened).map (.number.toNat) |> .toOption == Some 7

test "a key in a header of its own" :=
  let keyed := (request: Request) =>
    if request.headers.get "x-api-key" == Some "k3y" then Tracker.fake.answer request
    else Http.Response.empty Status.unauthorized
  let asked := () => Client.signedIn tracker (Secret.of "k3y") (header := "x-api-key") (() => repo "wort")
  (Client.answeredBy keyed asked).isOk

test "a wrong answer says where" :=
  let wrong := (_: Request) =>
    Http.okText "application/json" "{\"full_name\":\"wort\",\"owner\":\"ada\",\"stargazers_count\":3}"
  match Client.answeredBy wrong (() => repo "wort") with
    | Err (Misread misread) =>
      misread.describe.endsWith "owner: expected an object, found \"***\""
        ∧ misread.inFull.contains "owner: expected an object, found \"ada\"; it starts "
    | _ => False
```

Such a fake can't find a name you have misspelt. It writes its answers from your types, so a wrong name in `Repo` is wrong on both sides and the test passes. If the field is an `Option` the program doesn't notice either: it reads a missing key as `None`, for ever. So test each type once on an answer that isn't made from it, copied from the API's manual or from a real call. `Json.unread` lists the keys in it that your type has no field for (and where a `Json.Codec` by hand reads free-form `Json`, it says that it can't tell, `owner (read by hand)`; a `Json.Tried` is one of these, and its doc shows how to ask of the items):

<!-- snippet: issue-tracker.sw#manual -->
```stitchwort
--| A repo as the tracker's manual shows it, copied and not written from our types.
def Tracker.shown: Text :=
  "{\"full_name\": \"wort\", \"owner\": {\"login\": \"ada\", \"id\": 9}, \"description\": \"a plant\", \"stargazers_count\": 3, \"forks_count\": 0}"

test "what we read of the manual's repo, and the keys we leave" :=
  let recorded := (_: Request) => Http.okText "application/json" Tracker.shown
  (Client.answeredBy recorded (() => repo "wort")).map (.description) |> .toOption == Some (Some "a plant")
    ∧ Json.unread Repo Tracker.shown == Ok ["owner.id", "forks_count"]

test "a refusal as the manual shows it" :=
  let shown :=
    "{\"message\": \"Validation Failed\", \"errors\": [\"title\"], \"documentation_url\": \"https://docs.tracker.example\"}"
  let recorded := (_: Request) => Response.ofText Status.unprocessable "application/json" shown
  match Client.answeredBy recorded (() => openIssue "wort" { title = "", labels = [] }) with
    | Ok (Rejected why) => why.errors == ["title"]
    | _ => False
```

If `description` were spelt `descripton` in the type, the list would have `description` in it. A key inside a record is `owner.id`, and one inside a list's items `items[].id`.

`Client.given` is for answers in an order: a function from how many calls came before, and the call. With `Clock.fixed` no time passes in a test but what is waited for, so it can say how long that was:

<!-- snippet: issue-tracker.sw#limited -->
```stitchwort
test "a page refused for the limit is waited for, and the pages go on from there" :=
  let none := (Response.empty Status.forbidden).withHeader "x-ratelimit-remaining" "0"
  let answers: Client.Answers := count _ =>
    match count with
      | 0 =>
        Ok
          ((Http.okText "application/json" "[{\"id\":1,\"body\":\"a\"}]").withHeader "link"
              "</v2/repos/wort/comments?page=2>; rel=next")
      | 1 => Ok (none.withHeader "x-ratelimit-reset" "1030")
      | _ => Ok (Http.okText "application/json" "[{\"id\":2,\"body\":\"b\"}]")
  let (read, waited) := Clock.fixed (Instant.ofSeconds 1000) (() =>
    let read := Client.given answers (() => commentsPatiently "wort")
    (read, Clock.elapsed ()))
  read.map (.map (.body)) |> .toOption == Some ["a", "b"] ∧ waited == Duration.ofSeconds 30
```

`Client.failing` is the other side being down:

<!-- snippet: issue-tracker.sw#down -->
```stitchwort
test "the tracker is down, and what a log is told of it" :=
  match Client.failing (Unanswered.NotSent "connection refused") (() => repo "wort") with
    | Err problem =>
      problem.describe == "GET https://api.tracker.example/v2/repos/wort?fields=***: not sent: connection refused"
    | Ok _ => False
```

A call can't be made inside a database transaction: it would hold the transaction open for as long as the other side takes, and couldn't be taken back. The compiler refuses it (`E-ABILITY`), and says to make the call before or after. The example is [examples/issue-tracker.sw](examples/issue-tracker.sw).

### Sending the calls

`Client.overNet` sends the calls. Here it is in a service: a shop that tells its own callers what a delivery costs, and asks this chapter's parcel service for the price.

<!-- snippet: shop.sw#asking -->
```stitchwort
@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { @[json.digits] pence: Nat }

def Parcels.quotes: Path Ask := Path.from "quotes" |> .body Ask

--| What the parcel service at `parcels` asks for a kilogram sent there.
def quoted (parcels: Origin) (postcode: Text): {Client} Result Quote Problem :=
  Client.call Post parcels Parcels.quotes { postcode, grams = 1000 } Quote (within := Duration.ofSeconds 2)
```

<!-- snippet: shop.sw#respond -->
```stitchwort
@[json]
type Delivery = { postcode: Text, @[json.digits] pence: Nat }

def Paths.delivery: Path Text := Path.from "delivery" |> .hole (Hole.text "postcode")

def delivery (parcels: Origin) (postcode: Text): {Client, Throw ApiError, Fail} Delivery :=
  match quoted parcels postcode with
    | Ok quote => { postcode, pence = quote.pence }
    | Err problem =>
      if problem.code == Some "no_delivery" then
        Http.refuse Status.unprocessable "no_delivery" "we don't deliver to ${postcode}"
      failed problem

def respond (parcels: Origin) (request: Request): {Client, Throw ApiError, Fail} Response :=
  Http.Routes.respond [Route.on Get Paths.delivery (postcode => Http.ok (delivery parcels postcode))] request
```

This handler only asks a question. If a call takes money, or changes anything on the other side, don't make it in a handler like this: a time limit that runs out leaves you not knowing whether it happened. [Chapter 16](16-somebody-elses-api.md) shows what to do instead.

The parcel service's "we don't deliver there" becomes an answer of the shop's own. For everything else there is `failed`, which sorts the problems once for the whole service:

<!-- snippet: shop.sw#failed -->
```stitchwort
--| The shop's answer to a problem that it has no better answer for. An outage is a 503. The rest is a mistake, ours or
--| theirs, that asking again won't mend: a 500. The caller is told neither reason, and the log is told both.
def failed (problem: Problem): {Throw ApiError, Fail} a :=
  if problem.isOutage then
    let error: ApiError := {
      status = Status.serviceUnavailable,
      code = "no_price",
      message = "we can't say what delivery costs just now",
      details = Json.JNull,
      reason = Some problem.describe
    }
    Throw.throw (error.withHeaders [("retry-after", "5")])
  problem.fail
```

`problem.isOutage` is whether asking again later may go better: the other side can't be reached or is silent, or it answered 408, 429 or a 5xx (but for 501 and 505, which mean that it can't do this at all). A 503 tells the shop's caller to try again later, so it is only for an outage. If the shop has asked for something that isn't there, or reads the wrong type, trying again won't help: `problem.fail` makes that a 500. Neither answer says why. The server prints the reason of both.

`problem.retryAfter (Clock.now ())` is how long the other side asked to be left alone, if it did: its `retry-after` header, which is a number of seconds or a date. The number is theirs, so put a limit to it before you wait that long: `Ord.min wait (Duration.ofHours 1)`. To wait on the spot and send the call again, there is [`Client.waiting`](#waiting-for-a-rate-limit). And after an outage you don't know that nothing was done. Send a call that changes something again only if doing it twice does no harm, as with an `idempotency-key`.

<!-- snippet: shop.sw#main -->
```stitchwort
def main(): {IO, Fail, Partial} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let parcels := Origin.fromEnv "PARCELS_URL"
      let port := ((Env.getOr "PORT" "8081").toNat).orFail "PORT: expected a number"
      Client.overNet (() => Http.serveWith (port := port) (respond parcels)))))
```

`Net.real` and `Clock.real` are outermost, and everything that needs the network or the clock uses those. `Client.overNet` goes round the server, so that a call made in a route leaves the server and is sent out there. In a program that is no service it goes round whatever makes the calls: `Net.real (() => Clock.real (() => Client.overNet program))`.

With both services running:

```sh
$ PORT=8080 stitchwort run quotes.sw
$ PARCELS_URL=http://localhost:8080 stitchwort run shop.sw
$ curl localhost:8081/delivery/IV27
{"postcode":"IV27","pence":320}
```

Stop the parcel service and ask again: the answer is a 503, and the shop prints `503 GET /delivery/IV27: no_price: POST http://localhost:8080/quotes: not sent: connection refused`.

What to know of a call that is sent:

- **It has one time limit**, for finding the machine, connecting (2 seconds of it at most), sending and receiving. A server that sends a byte now and then is cut off at the limit too. The service answers nobody else meanwhile, so keep the limit short, and well under the 8 seconds that a clean stop allows ([chapter 16](16-somebody-elses-api.md#why-the-route-doesnt-call) has a way round).
- **It has a connection of its own**, closed afterwards. It is sent once, unless `Client.signedInBy` gets a new token after a 401 and sends it again, or [`Client.waiting`](#waiting-for-a-rate-limit) does after a refusal.
- **An answer can come before the whole request has gone.** A server that refuses a long body from its headers alone, with a 413 say, is heard at once: from a status of 300 or over, no more of the request is sent. After a success the rest is still sent.
- **`NotSent` means that nothing can have arrived**, because the network didn't get there. If any of the request may have, it is `NoAnswer`.
- **The answer's body has a limit**, 1 MiB. For another, `(mostBody := 8 * 1048576)` after the type, beside `within`. A longer answer is a `Misread`.
- **An answer that isn't clearly one answer is refused**, as a `Misread`: two lengths that disagree, say, or a body that is compressed.
- **An `https` origin can't be called yet.** `Origin.fromEnv` refuses one when the program starts. A call to one written in the program is a `BadCall`.
- **Over `http` anybody on the way can read it**, a token included.

A service with a database has one handler more, and still one network and one clock. This one asks for the price and then saves the order, with a `failed` like the shop's:

<!-- snippet: shop-orders.sw#order -->
```stitchwort
--| Asks for the price first, and then saves the order: the number it got.
def order (parcels: Origin) (ask: Ask): {Client, Sql Shop, Throw ApiError, Fail} Nat :=
  match Client.call Post parcels (Path.from "quotes" |> .body Ask) ask Quote (within := Duration.ofSeconds 2) with
    | Err problem => failed problem
    | Ok quote =>
      match (Orders.table.add (id => { id, postcode = ask.postcode, pence = quote.pence })).save with
        | Ok id => id
        | Err _ => Http.refuse Status.conflict "not_saved" "the order was not saved"
```

<!-- snippet: shop-orders.sw#main -->
```stitchwort
def main(): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let parcels := Origin.fromEnv "PARCELS_URL"
        let database := Postgres.Settings.fromEnv "SHOP_DB"
        Sql.overPostgres database Schema.current (tables := [Orders.table.described]) (() =>
          Client.overNet (() => Http.serveWith (respond parcels)))))))
```

`Sql.overPostgres` is [chapter 14](14-a-service-with-a-database.md)'s. It and `Client.overNet` can go either way round. `stitchwort audit` lists `net.connect` for both services, since each `main` puts `Net.real` on, and `entropy.bytes` for this one, whose database sign-in needs randomness.

A test runs the whole shop on a scripted network, where the parcel service refuses the connection, says nothing or hangs up half-way: [Testing both sides](#testing-both-sides-with-no-network), below, shows how. The examples, with their tests, are [examples/shop.sw](examples/shop.sw) and [examples/shop-orders.sw](examples/shop-orders.sw).

## One definition for both sides

An `Http.Endpoint` is one call of an API as a value: the method, the path, the type of the answer and its status. A service can make its route from it, and a program can make its call from it. Which of the two you use depends on whose the two sides are:

- **Both are yours.** Put the endpoint in a file that both programs use. When one side changes the definition, the other doesn't compile until it follows.
- **You only call.** The API is somebody else's. `Client.call` with a path and a type, as in the last section, is all you need. An endpoint is worth having when several places make the same call, or when a test needs a pretend server.
- **You only serve.** Your callers are written in something else. `Route.on`, as in the rest of this chapter, is all you need. With an endpoint, the compiler checks that the handler answers what you said, and the OpenAPI document tells your callers what that is.

### Both sides

An address service says which zone a postcode is in, and a parcel service asks it. This is what they share:

<!-- snippet: both-sides.sw#shared -->
```stitchwort
@[json]
type Zone = { zone: SafeNat }

@[json]
type NoZone = { postcode: Text }

def Addresses.zone: Endpoint Text (Result Zone NoZone) :=
  Endpoint.on Get (Path.from "postcodes" |> .hole (Hole.text "postcode") |> .at "zone") Zone
    |> .refusing Status.unprocessable NoZone
```

`Endpoint Text (Result Zone NoZone)` is a call that is given a `Text` and answered with a `Zone`, or refused with a `NoZone`. Leave out the `.refusing` line for a call with one answer, and the type is `Endpoint Text Zone`. The status is 200 unless you say otherwise, `(status := Status.created)` after the type. `Endpoint.noContent` is for an answer with no body, and `Endpoint.fixed` for a path with no holes.

The service gives the endpoint a handler with `Route.serving`. The handler returns the value itself, not a response, and the route stands in the list with any others:

<!-- snippet: both-sides.sw#service -->
```stitchwort
def Addresses.routes: Http.Routes e := [
  Route.fixed Get (Path.from "health") (() => Http.ok "up"),
  Route.serving Addresses.zone (postcode => if postcode.startsWith "IV" then Ok { zone = 4 } else Err { postcode })
]
```

The parcel service calls it with `.call`, an origin and what the holes hold:

<!-- snippet: both-sides.sw#caller -->
```stitchwort
def addresses: Origin := Origin.of "http://addresses:8080"

def deliverable (postcode: Text): {Client} Text := match Addresses.zone.call addresses postcode with
  | Ok (Ok found) => "zone ${found.zone}"
  | Ok (Err missing) => "not delivered to ${missing.postcode}"
  | Err problem => "no zone: ${problem}"
```

The outer `Ok` says that an answer came that the endpoint describes, and the inner `Result` is that answer. Everything else is a `Problem`, the same five as before, and that includes a refusal with a status the endpoint doesn't name. A test puts the two together, with no network:

<!-- snippet: both-sides.sw#together -->
```stitchwort
test "the parcel service against the address service's own routes" :=
  let asked := (postcode: Text) => Client.answeredBy Addresses.routes.answer (() => deliverable postcode)
  [asked "IV27 4AA", asked "XX1"] == ["zone 4", "not delivered to XX1"]
```

If the handler gave a `Text` here, or the caller read `found.area`, neither would compile, and the message names the type or the field. `Http.Endpoint.callServed` is the general fact, proved in the library: a call to a service that serves the endpoint gets back what its handler gave, for types whose JSON reads back. An answer that holds a time has `Http.Endpoint.callServedOne`, since only the years 1 to 9999 read back.

Two services are built and started at different times, though, and are only as equal as their builds. If the address service was built last week from an older definition, it still answers in the old shape, and the parcel service gets a `Misread` when it runs.

A handler still refuses with `Http.refuse` for what isn't part of the agreement, such as a missing token. The library itself refuses with 400, 404 and 405, so give a refusal of your own another status, such as 409 or 422. A path with `.request` in it can't be an endpoint, since a caller couldn't know what the handler looks at. Use `Route.on` there.

### Only the client

The tracker belongs to somebody else. Nothing about an endpoint assumes that Stitchwort is on the other side, and the test's pretend tracker is made from the same value as the call:

<!-- snippet: both-sides.sw#caller-only -->
```stitchwort
@[json]
type Repo = { name: Text, stars: SafeNat }

def Tracker.repo: Endpoint Text Repo := Endpoint.on Get (Path.from "repos" |> .hole (Hole.text "name")) Repo

def stars (name: Text): {Client} Result SafeNat Problem :=
  (Tracker.repo.call (Origin.of "https://api.tracker.example/v2") name).map (.stars)

def Tracker.pretend: Http.Routes e := [Route.serving Tracker.repo (name => { name, stars = 3 })]

test "the tracker isn't ours, and its endpoint gives the pretend one its route" :=
  (Client.answeredBy Tracker.pretend.answer (() => stars "wort")).toOption == Some 3
```

### Only the service

A shop's callers may be written in anything. Its document has a 201 with a `Receipt` in it, because the endpoint says so:

<!-- snippet: both-sides.sw#service-only -->
```stitchwort
@[json]
type Order = { item: Text, count: SafeNat }

@[json]
type Receipt = { number: SafeNat }

def Shop.order: Endpoint Order Receipt :=
  Endpoint.on Post (Path.from "orders" |> .body Order) Receipt (status := Status.created)

def Shop.routes: Http.Routes e := [Route.serving Shop.order (order => { number = order.count })]

test "whoever calls the shop, its document says what is answered" :=
  let document := Http.OpenApi.document "Shop" "1" Shop.routes
  let answers :=
    (document.field "paths").flatMap (.field "/orders") |> .flatMap (.field "post") |> .flatMap (.field "responses")
  (answers.flatMap (.field "201")).isSome
```

The example is [examples/both-sides.sw](examples/both-sides.sw).

## A service that speaks another protocol

Not everything speaks HTTP. A service that asks another machine for something in another protocol makes the connection itself, with `Net.connect` (chapter 8), and says so in `main`. This one answers how many of an item are in stock by asking a warehouse service, which takes a line and answers with one. The asking is an ability of the program's own, `Stock`, with a handler that performs it over the network:

<!-- snippet: calling-service.sw#stock -->
```stitchwort
ability Stock where
  count: Text → {Stock} Result Nat Net.Error

def warehouse: Net.Address := { host = "warehouse.internal", port = 4000 }

--| How long the warehouse has to take the connection, and then to answer.
def limit: Duration := Duration.ofSeconds 2

-- Receives until a whole line has come, for at most `turns` pieces.
def line (socket: Socket) (sofar: Bytes): (turns: Nat) → {Net} Option Text
  | 0 => None
  | Succ turns =>
    match Net.receive (socket, limit) with
      | Ok (Arrived bytes) =>
        let all := sofar.append bytes
        match all.toTextLossy.stripSuffix "\n" with
          | Some whole => Some whole
          | None => line socket all turns
      | _ => None

--| Asks the warehouse how many of `item` it has: one line there, one back.
def counted (item: Text): {Net} Result Nat Net.Error := match Net.connect (warehouse, limit) with
  | Err error => Err error
  | Ok socket =>
    let _ := Net.send (socket, ["COUNT ${item}\n".utf8], limit)
    let answer := line socket Bytes.empty 10
    Net.close socket
    match answer.flatMap .toNat with
      | Some count => Ok count
      | None => Err (Net.Error.Other "the warehouse didn't answer with a number")

--| Runs a computation, asking the warehouse over the network for each count.
def Stock.overNet (prog: () → {Stock, Net | e} r): {Net | e} r :=
  handle prog() with
    | return x => x
    | Stock.count item, k => k (counted item)
```

The routes know only `Stock`. A warehouse that can't be reached is not the caller's fault and not a broken service, so the handler turns it into a 503:

<!-- snippet: calling-service.sw#respond -->
```stitchwort
def Paths.item: Path Text := Path.from "stock" |> .hole (Hole.text "item")

def respond (request: Http.Request): {Throw ApiError, Fail, Stock} Response :=
  Http.Routes.respond
    [
      Route.on Get Paths.item (item =>
        match Stock.count item with
          | Ok count => Http.ok "${count} in stock"
          | Err _ => Http.refuse Status.serviceUnavailable "warehouse_down" "the warehouse isn't answering")
    ]
    request
```

`main` puts the pieces round the server, the real network outermost:

<!-- snippet: calling-service.sw#main -->
```stitchwort
def main(): {IO, Fail, Partial} () := Net.real (() => Stock.overNet (() => Http.serveWith respond))
```

`Stock.overNet` is round `Http.serveWith`, so each `Stock.count` leaves the server and is answered out there, where `Net.connect` reaches `Net.real`. A route could connect by itself instead, with `Net` in the row of the function that `Http.serveWith` is given: `main` needs `Net.real` round the server all the same. With an ability of its own, the rest of the service says `Stock` and not `Net`, and a test can answer `Stock.count` with no network at all.

Keep the connect's limit well under the server's stop time (8 seconds unless `settings` says otherwise): a clean stop waits for the request in hand, and a connect gives up only when the stop's time is, so with a longer limit a stop takes all of its time whenever the warehouse is unreachable at that moment, and leaves none for the answer.

### Testing both sides, with no network

The scripted network plays the caller and the warehouse at once. Its peers are met in order, one at each `accept` and one at each `connect`, so a script lists a caller of the service and then the warehouse that the caller's request makes the service call. `Http.Test.scripted peers service` runs a whole service on that network and on a clock that moves only when the program waits, and `Http.Test.serve respond` is `Http.serveWith respond` for it: the same loop, its lines kept instead of printed. So the test wraps the server as `main` does, and reads what the run left (`statuses`, the first line each caller was sent; `callers` and `called`, the two kinds of peer; `lines`; `ended`; `elapsed`):

<!-- snippet: calling-service.sw#tests -->
```stitchwort
--| What a run of the service left behind: the first line of what each
--| caller was sent, what the warehouse was sent, the machine it was
--| connected to, and the seconds the run took on the test's clock. The
--| server gives each caller a second after its answer to hang up, so a
--| run takes a second for each caller besides what the warehouse costs.
type Ran = {
  answered: List Text,
  asked: List Text,
  called: List Text,
  seconds: Nat
}

--| The whole service on a scripted network: the server's loop, with the
--| warehouse asked over the same network. `peers` are met in order, one at
--| each `accept` and each `connect`: a caller of the service, then the
--| warehouse it calls for that caller's request.
def served (faults: Net.Faults) (peers: List (List Net.Step)): {Partial} Ran :=
  let ran := Http.Test.scripted peers (faults := faults) (() => Stock.overNet (() => Http.Test.serve respond))
  {
    answered = ran.statuses,
    asked = ran.called.map .heard,
    called = ran.called.filterMap (.connectedTo.map .host),
    seconds = ran.elapsed.toMillis / 1000
  }

def caller: List Net.Step := [Says "GET /stock/nails HTTP/1.1\r\nHost: shop\r\n\r\n".utf8]

test "a caller is answered from what the warehouse said" :=
  served Net.Faults.none [caller, [Says "12\n".utf8]]
    == { answered = ["HTTP/1.1 200 OK"], asked = ["COUNT nails\n"], called = ["warehouse.internal"], seconds = 1 }

test "a warehouse that is down is a 503, and the next caller is still served" :=
  served { Net.Faults.none | connect = [Net.Error.Refused] } [caller, caller, [Says "7\n".utf8]]
    == {
      answered = ["HTTP/1.1 503 Service Unavailable", "HTTP/1.1 200 OK"],
      asked = ["COUNT nails\n"],
      called = ["warehouse.internal"],
      seconds = 2
    }

test "a warehouse that never takes the connection costs the caller the connect's two seconds, and no more" :=
  served { Net.Faults.none | connect = [Net.Error.TimedOut] } [caller]
    == { answered = ["HTTP/1.1 503 Service Unavailable"], asked = [], called = [], seconds = 2 + 1 }

test "the routes alone, with the warehouse played by a handler" :=
  let stocked := (prog: () → {Stock} Response) =>
    handle prog() with
      | return x => x
      | Stock.count _, k => k (Ok 3)
  stocked (() => Http.answer respond (Http.Test.get "/stock/nails")) == Http.ok "3 in stock"
```

The second test has the first connect refused (`Net.Faults`' `connect`) and shows the service still serving afterwards; the third has it time out, and the clock shows what that cost: the connect's two seconds and the second the server gives every caller to hang up. `connectedTo` tells the warehouse's connection from a caller's, and holds the address the service asked for. The last test needs no network at all: a handler that plays the warehouse is enough to test the routes. The example is [examples/calling-service.sw](examples/calling-service.sw).

Its trust report differs from the parcel service's in the one place it should:

<!-- output: audit calling-service.sw --no-search -->
```
What `main` trusts beyond the kernel (each explained by `--trust`):
  it may not end: the type of `main` says `Partial`, so nothing shows that it does
  outside itself, it can do 15 things:
    IO.print, clock.now, clock.elapsed, clock.pause, net.listen, net.accept, net.connect,
    net.receive, net.send, net.finish, net.close, net.stopListening, stop.heed, stop.doing,
    stop.asked
  50 definitions run as the runtime's own code, not as written:
    Bytes.append, Bytes.concat, Bytes.decEq, Bytes.drop, Bytes.find, Bytes.get, Bytes.length,
    Bytes.slice, Bytes.startsWith, Bytes.take, Bytes.toText, Bytes.toTextLossy, Effect.bind,
    Effect.bindD, Effect.foldComp, Effect.foldD, Effect.lift, Effect.mapSig, Effect.now, Effect.pfix,
    Effect.runPure, Effect.translate, Int.add, Int.decEq, Int.div, Int.modNat, Int.mul, Int.natAbs,
    Int.toText, Nat.add, Nat.divFuel, Nat.equal, Nat.leq, Nat.mul, Nat.sub, Nat.toInt, Nat.toText,
    Text.append, Text.contains, Text.decEq, Text.drop, Text.fromList, Text.join, Text.joinWith,
    Text.splitList, Text.take, Text.toList, Text.toNat, Text.trim, Text.utf8
audited 0 theorems and 1 generated lemma: 0 failed, 0 with warnings, 1 passed
```

`net.connect` is in the list because `main` puts `Net.real` on, and it is the only way to get it there: of two services, the report shows which one can reach out. (`env.get` has gone only because this service reads no `PORT`.) The list doesn't say where it connects; that is in the code, here the one address `warehouse`.

## What it can't do yet

- The HTTP client has no `https` yet, keeps no connection for the next call and makes one call at a time. A service can keep state between requests and save it to a file, as [chapter 13](13-a-service-that-remembers.md) does, or keep it in PostgreSQL, as [chapter 14](14-a-service-with-a-database.md) does.
- One connection at a time. A slow request holds up the next.
- No keep-alive: each connection carries one request, then closes.
- No log unless you ask: the server prints a line when it starts and one for each 500. [A line for each request](#a-line-for-each-request) is a function of yours, as above.
- A handler in a list given to `Http.serve` can't call `IO.print`, which the server performs itself (`E-DUPLICATE`), and a list with a name can't hold a handler that performs any ability of its own. Write the service as a function and serve it with `Http.serveWith`, as the logging service does.
- No accounts and no sessions. For a caller who signs in with a token there are two functions, and [chapter 14](14-a-service-with-a-database.md#signing-in) shows the rest.
- No TLS: put it behind a proxy that has it.
