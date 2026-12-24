# The first service, end to end: do the papers fit, and what is the least to build (SW-7699)

**Status:** a review paper, 23 December 2026 (Fable). It reads the fourteen
service papers of the last two days against each other and against what is
built, and proposes nothing new of its own except where two papers have to
be reconciled. Nothing here is decided: the decisions are D4166, D4168 to
D4171, D4173 to D4176, D4178 and D4179. How a route is written is with Matt
as D4183; this paper writes routes the way routing.md recommends (pipes) and
nothing else below depends on that.

**The chapter is written** (SW-7745, 23 Dec 2026): the guide's chapter 12,
"Write a service", and quotes-today.sw is now its program,
[guide/examples/quotes.sw](../guide/examples/quotes.sw), with `@[json]` types and
no hand-written codecs: §0's file, in 76 lines without its tests.

**Step 6 is built** (SW-7710, 23 Dec 2026), against step 5's design
(net.md) and a stand-in for it (`Net/Net.sw`, deleted when SW-7709 lands):
`Http.serve (port := 8080) routes` in `Http/Serve.sw`, its loop tested
against scripted callers, and [guide/examples/quotes.sw](../guide/examples/quotes.sw)
is §0's program but for the hand-written codecs. Until the sockets land its
`main` stops at once, saying it can't listen. The loop needed two things
net.md didn't have, a pause and a time that never goes back, both asked of
`Clock` (`Clock.pause`, `Clock.elapsed`), and `Net.real` with `IO` inside
its row.

**Step 4 is built** (SW-7708, 23 Dec 2026): `Http.read`, `Http.Reader`,
`Http.Limits`, `Response.toBytes` and `Http.Test.overBytes` are in std
(`Http/Wire.sw`). Beyond §3's row it reads chunked bodies (without
extensions or trailers), since http.md §2.3's chunk rows needed it;
`Expect` is refused with 417. The reader keeps its place (SW-7735):
the head is read once, a body by length is counted, chunks are read once
each, and a refused or closed reader reads nothing more. That its
answers are `Http.read`'s of the bytes so far, however they are cut, is
proved (SW-7763, `Http.Reader.readingsAgree` in `Http/ReaderLaw.sw`).

**Since** (23 Dec 2026): the build order of §3 is tickets SW-7705 to
SW-7710, and `Throw` (step 1) is in std. For the first version the
orchestrator takes §7's three recommendations (one error body, a line when
listening and one with the reason of a 500, an open handler row) as its own
choices, easy to change; they are not decisions of Matt's, and whether
logging and sign-in belong to the framework stays undecided (D4181). The
edits of §8 are made (SW-7711). One correction from building `Throw`: a row
holds `Throw` at one error type only, so a layer with its own error type
converts the layer under it at the call, with `Throw.mapError`.

Step 2, the HTTP values, is in std too (SW-7706, `Std.Http`), and
[guide/examples/quotes.sw](../guide/examples/quotes.sw) is rewritten
over it: 173 lines where it was 220, with 28 lines of stand-in left for the
library (the loop over standard input and a path segment read as a number)
where there were 73, and the 47 of hand-written codecs that the mark
replaces. The figures on the first page are the earlier file's. How it came
out against this paper: every name is under `Http.` and an import shortens
them; `Http.answer` gives the response and `Http.outcome` the response with
a failure's reason beside it, which is how the reason reaches whoever
prints it without ever being in the answer; `Response` is still an ordinary
record (§5.4 is a rule in its documentation, not yet a hidden type).

Labels: **[run]** I ran it today, with tonight's compiler and this branch's
standard library (samples in [first-service/](first-service/)); **[read]**
from a paper or this repository, with the place; **[guess]** an estimate or
a design claim with nothing run behind it. Sizes are agent hours.

Step 3, the routes, is in std (SW-7707, `Http.Routes`), and
quotes-today.sw's route list is the library's: 405 and the listing work,
and the only stand-ins left are the loop over standard input and the
codecs. Against the first page's file: a route reads `Route.on Post
(Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask))`, with no
`Path.root |>` and no `_` for the request; the list's type is `Http.Routes
e`, not `Http.Routes {Throw ApiError}`, which doesn't parse; and a test
calls `Http.answer routes.respond request`.

## 0. The page that stands alone

**The answer.** The papers agree about the service and disagree about the
library around it. Service code (types, the computation, refusals as thrown
errors, tests that call a function) reads the same in all of them. The
runner's name, what it takes, the handler's ability row, the type of a body,
the type of a status, who turns an error into an answer, what a test calls
and how a socket read is limited are each written two to five ways (§1, 17
rows). None of the disagreements is deep: for each there is a version that
the first service needs and the others can give way to.

**The whole first service**, as it would read with everything built. Two
routes, a proof, three tests, `main`. It is
[first-service/quotes.sw.txt](first-service/quotes.sw.txt), not checked: it
needs `Std.Http`, which doesn't exist.

```
namespace Quotes

import Std (Http, Json, SafeNat)
import Http (ApiError, Path, Route, Status)

@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { @[json.digits] pence: Nat }

@[json]
type ZoneRate = { name: Text, @[json.digits] pencePer100g: Nat }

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
  let Some zone := Zone.of ask.postcode
    else Http.refuse Status.unprocessable "no_delivery" "we don't deliver there"
  { pence = Tariff.pence zone weight }

def zoneRate (id: Nat): {Throw ApiError} ZoneRate :=
  let Some zone := Zone.numbered id else Http.refuse Status.notFound "no_such_zone" "zones are numbered 1 to 3"
  { name = zone.name, pencePer100g = zone.rate }

def routes: Http.Routes {Throw ApiError} := [
  Route.on Post (Path.root |> .at "quotes" |> .body Ask) (ask _ => Http.ok (quote ask)),
  Route.on Get (Path.root |> .at "zones" |> .hole (Hole.nat "id")) (id _ => Http.ok (zoneRate id))
]

def main(): {IO, Fail, Partial} () := Http.serve (port := 8080) routes

test "a quote" :=
  Http.answer routes (Http.Test.post "/quotes" { postcode = "IV27 4AA", grams = 1000 })
    == Http.ok ({ pence = 320 }: Quote)

test "a zone by its number" :=
  Http.answer routes (Http.Test.get "/zones/2") == Http.ok ({ name = "Highlands", pencePer100g = 7 }: ZoneRate)

test "each way of going wrong has its status" :=
  [
      Http.Test.post "/quotes" { postcode = "IV27 4AA", grams = 5000000 },
      Http.Test.post "/quotes" { postcode = "ROCKALL", grams = 10 },
      Http.Test.postText "/quotes" "{\"postcode\":\"IV27 4AA\",\"grams\":\"heavy\"}",
      Http.Test.postText "/quotes" "{\"postcode\":",
      Http.Test.get "/zones/9",
      Http.Test.get "/zones/seven",
      Http.Test.get "/nowhere",
      Http.Test.get "/quotes"
    ].map (request => (Http.answer routes request).status.code)
    == [422, 422, 400, 400, 404, 404, 404, 405]
```

**It runs today, with stand-ins.**
[guide/examples/quotes.sw](../guide/examples/quotes.sw) is the same
service: 220 lines, of which 73 stand in for `Std.Http`, 47 for the three
`@[json]` marks (codecs by hand over the real `Std.Json`), and 89 are the
service and its tests, the same as above except that the routes are a
`match`. Standard input stands for the socket, a request a line. Its four
tests pass, and **[run]**:

```
$ stitchwort run quotes-today.sw < requests.txt
200 {"pence":320}
200 {"name":"Highlands","pencePer100g":7}
422 {"code":"weight_refused","message":"a parcel weighs between 1 g and 30 kg"}
404 {"code":"no_such_route","message":"nothing here"}
400 {"code":"bad_body","message":"line 1, column 13: expected a value, found the end"}
400 {"code":"bad_request"}
```

Built as an executable, a million requests through its loop took 15 s (15
µs each, JSON read and written, pipes not sockets) and never held more than
23 MB, so the loop as written doesn't grow **[run]**. A 1 MB body is
answered in about 130 ms and holds 143 MB while it is read **[run]**.

**What an author writes that isn't about quotes** (§2): 2 import lines, 5
marks, `.toNat` once, `Path.root |>` and an unused `_` on each route, and
`main`. The marks and `main` stay. Three small things could go and are
passed to whoever builds routes. Nothing else is there: no logging, no
sign-in, no settings, no handler stack.

**The least to build** (§3): six steps, about 10 to 16 hours **[guess]**,
after the four lanes already running (bytes, the host door, the mark, kept
output). In order: `Throw` in std; HTTP values with `Http.answer` and the
test helpers; routes; the reader and printer; listening sockets; the loop.
Routes, the reader and the sockets can run side by side. After step 2 the
service above (with `match` routes) checks and its tests pass with no
stand-ins; after step 6 `curl` reaches it.

**What is left out** (§4): everything in the papers about logging, sign-in,
secrets, settings records, time limits on requests, transactions,
concurrency in any form, keep-alive and many connections, the HTTP client,
Postgres, TLS, checked text, links and nested routes, and the proofs about
the reader. All of it can be added without changing the file above, given
four things the first version must fix now (§5).

**Questions for Matt** (§6): three. Whether the framework has one error
body, used for its own 400s and 404s too; whether it prints anything
itself; and whether a handler's row is open, so an application puts its own
abilities' handlers where it likes.

## 1. Where the papers disagree

"Gives way" names the version to drop. Rows 1 to 12 touch the first
service; 13 to 17 are about later work and are listed so they aren't built
twice.

| # | What | One paper | Another | Gives way, and why |
|---|---|---|---|---|
| 1 | The runner's name and what it is given | `Http.serve (port := settings.port) (request => …)` (microservices.md §1.1); `Http.serve Http.Config.fromEnvironment routes.respond` (http.md §0); `Http.serve (port := 8080) (requestBudget := Steps 50000000) respond` (concurrency.md §2.1) | `Service.run config (request => …)` (host-abilities.md §5.2); `Service.run config (routes config)`, "the wrapping, in the framework's order" (request-pipeline.md §0) | `Service.run`, for the first version. It is defined as a fixed stack (log, request id, database connection) and none of that stack is in the first service. `Http.serve` takes a port and the routes. If a fixed stack is wanted later it is a function over `Http.serve`, and its name can be `Service.run` then |
| 2 | Who owns the loop | "a server the *host* owns (`stitchwort serve Parcels.respond`, a Rust HTTP library in the runtime…)" (microservices.md §0) | "`Http.serve`: accept, read with deadlines, `Expect`, respond, close" in Stitchwort over `Net` (http.md §11) | microservices.md. D4174 decided it: connections first, protocols in Stitchwort |
| 3 | A handler's ability row | `respond: Request → {Clock, Log, Sql, Http.Client, Fail} Response` (host-abilities.md §5.2); `Request → {Sql, Http.Client, Log, Clock, Task} Response` (concurrency.md §2.1); `{Log, Fail, Throw ApiError}` (request-pipeline.md §0); no row at all, `List (Route (Request → Response))` (routing.md §0) | "`respond: Request → {e} Response`, for whatever row `e` the framework's runner handles" and "the route list is generic in its row" (http.md §4.5, §10) | The fixed lists: each names abilities the first version doesn't have, and a fixed list makes the framework own logging and the database by its type. The row is `{Throw ApiError, Fail \| e}` with `e` open (§5.1, question 3). routing.md's samples need the row added to `Route`'s handler type |
| 4 | `main`'s row | `{IO, Fail} ()` (microservices.md §1.1); `{IO} ()`, "`main` is `{IO}` and nothing more" (concurrency.md §0, §2.1) | `{IO, Fail, Partial} ()` (http.md §0, host-abilities.md §0) | The first two. The loop doesn't end, so `Partial`; a port in use has to stop `main`, so `Fail`. Today's stand-in loop is `{IO, Partial}` **[run]** |
| 5 | A request's body | `body: Json`, read as `Ask.fromJson request.body` (request-pipeline.md §0, layered.sw) or `Json.decode request.body` (deriving-from-shape.md §5.5) | `body: Bytes` and `Request.json (request) (as: Type) [Json as]: {Http.Stop} as` (http.md §4.4) | `body: Json`. A request whose body isn't JSON couldn't be a `Request`, and SW-7668's ticket already notes "a request must keep its raw body for webhook checks". `request.json Ask` (or the route's `.body Ask`) is the one place bytes become text and text becomes a value |
| 6 | A response | built as a record: `{ status = 201, body = Json.encode (…) }` (deriving-from-shape.md §5.5, request-pipeline.md §0) | "handlers should build responses with `Http.ok` and friends, and the record's fields should be read-only outside the library" (http.md §4.6) | The record literal. http.md's reason holds: a streamed body later is a second constructor, and only literals break |
| 7 | A status | `status: Nat`, `status = 422` (request-pipeline.md, deriving-from-shape.md §5.5, in `ApiError` too) | `type Http.Status = { code: Nat, final: 200 ≤ code ∧ code ≤ 599 }`, `Status.of 422` (http.md §4.2) | `Nat`. `ApiError.status` becomes a `Status` |
| 8 | Ending a request with a refusal | `Http.stop (Http.badGateway "…")` and `{Http.Stop}`, carrying a whole response (microservices.md §1.1, http.md §0) | `throw notFound` and `{Throw ApiError}`, carrying status, code, message, details (request-pipeline.md §0; http.md §5.1 uses this one too) | `Http.Stop`. http.md §4.5 gives way itself: "by whatever name it chooses". Carrying an `ApiError` and not a response is what lets every refusal have one body shape |
| 9 | Where an error becomes an answer | "Layers 5 and 6 are the only places an ending becomes an answer" (request-pipeline.md §7) | the router answers by itself, in its own words: `BadRequest why => { status = 400, body = why }`, `405 "allow: …"`, `404 "nothing here"` (routing/src/Routing/Base.sw); the reader's refusals go through a hook, "`refused: Http.Refusal → Response`" (http.md §4.5) | The router and the hook. The router throws `ApiError`s; the reader's refusals are made by the same `ApiError.toResponse`. Then a client sees one shape whoever refused it. Question 1 |
| 10 | JSON names | `[Json a]`, `deriving Json`, `Json.nat.refine`, `JNumber grams` with a `Nat` (microservices.md, http.md, request-pipeline.md, concurrency.md) | as built: `Json.Codec a`, `Json.decodeText: Text → Result a Json.Error`, `Json.encodeText`, `JNumber` of a `Json.Number` (`crates/elab/src/std/Json`) | The papers. The library is on `main` |
| 11 | What a test calls | `routes.respond (Http.Test.post "/quotes" …)` with `{Http.Stop}` still in its row (http.md §0); `Http.Test.answers (inMemory respond) […]` (microservices.md §1.1); a helper each service writes, `answers […]` (request-pipeline/pipeline.sw, layered.sw) | `Service.answer`, "layers 2, 3, 5, 6" as one function (request-pipeline.md §8, stage 2) | The first three. A test calls `Http.answer routes request`: exactly what the loop runs for each request, errors already answers. It is 6 lines and works today **[run]**. It is request-pipeline.md's `Service.answer` without the logging layers |
| 12 | Settings | `Config.fromEnvironment Settings` with `deriving Config` (microservices.md); `Http.Config.fromEnvironment` (http.md); `Service.fromEnvironment ()` (host-abilities.md); `Config.fromEnvironment ()` over a hand-written `Config.read` (request-pipeline.md §4); `Settings.secret: Text → {Settings} Secret`, an ability (service-crypto.md §4) | `Env` in std, being built (SW-7670) | All five, for now: the first service has one setting, and it is `port := 8080`. A service that wants `PORT` reads `Env` itself. When a settings reader is built it needs one name; I'd take request-pipeline.md's (`Config.read` over a map, every complaint at once) because it ran |
| 13 | Reading from a socket | `receive: Socket → {Net} Result (Option Bytes) Text -- waits`, `send: (Socket, Bytes)`, no `close` (host-abilities.md §5.1) | `receive: (Socket, Duration) → {Net} Result Net.Received Text`, `send: (Socket, List Bytes)`, and `close` among the five needed (http.md §10) | host-abilities.md. Without a time limit on a read, one silent client holds a one-at-a-time server for ever. This is the step-5 lane's brief, so it needs settling before that lane starts |
| 14 | How a server waits | blocking host calls through `IO.host` (host-abilities.md §4.4, and what SW-7670 builds) | `Net.await: (List Socket, List Listener, Duration)` (http.md §10); `IO.start`, `IO.next`, `IO.abandon`, and "the plain blocking `IO` operations stay for scripts. In a server they would stall every request" (concurrency.md §7.3) | Neither of the second pair is built for the first service: it waits only for its one client, with a time limit (row 13). http.md §10 already says `await` would become a wrapper over `IO.next`. Which of the two comes is the concurrency decision |
| 15 | May a handler be `Partial` | the loop is `{Net, IO, Fail, Partial}` and nothing says the handler isn't (host-abilities.md §5.2, running-a-service.md §3.2) | "a request that might not finish (`Partial`) can't be parked at all" (parking-experiment.md §0) | No conflict if the first version keeps `Partial` out of a handler's row. With the open row of §5.1 the checker already refuses a `Partial` handler (`E-PARTIAL`) **[run]**. Adding it later is easy; taking it away isn't |
| 16 | What happens before listening | "reads the settings, reaches the database, and only then listens" (running-a-service.md §3.3, from host-abilities.md §5.2) | no database in the first version (http.md, Matt's build order) | The database step, until there is one. "Listening is ready" stays true |
| 17 | Later work written twice | `type Secret = new Text` with `Secret.is` (request-pipeline.md); `Caller.who: () → {Caller} Identity`; `ability Sql where query: (Text, List SqlValue) → …` (host-abilities.md §5.1); SQLite first (microservices.md §6.1); `Log.info "…" { id, pence }`, `Log.info ("…", […])`, `Log.info "…" […]` | `abstract type Secret` with `Secret.sameAs: Secret → Bytes → Bool`; `Caller.who: () → {Caller} Verified Identity` (service-crypto.md §4); `execute: Statement → {Sql} Result (List Row) Error` (postgres.md §5); Postgres over `Net` (D4174) | The left column in each case, when the work is scheduled: the right-hand papers are the later and closer look. `Log` has three call shapes and no later paper; it waits for the decision on whether logging is the framework's at all |

Two more that are spelling, not design. Library names are written bare in
some places and under `Http.` in others (`Route.on`, `Path.root`,
`Status.ok` beside `Http.Request`, `Http.ok`, all in http.md §0): pick
`Http.` for all and let `import Http (…)` shorten them. And `Hole.nat "id"`
(routing.md) against `ParcelId.hole` (http.md) is the same thing.

## 2. The smallest honest service, line by line

The target is on the first page. Every line an author writes that isn't
about quotes, and whether it could go:

| Line | Could it go? |
|---|---|
| `import Std (Http, Json, SafeNat)` and `import Http (ApiError, Path, Route, Status)` | The second could, if the names it brings were defaults of `Http` or written `Http.Route`. Small; for whoever builds step 2 |
| `@[json]`, three times | No: D4170 |
| `@[json.digits]`, twice | No: D4176. I first wrote `pence: SafeNat`, which needed a conversion at each number sent (`(SafeNat.ofNat n).orFail …`) and put `Fail` in both handlers' rows **[run]**. The mark is the cheaper of the two for a number going out |
| `ask.grams.toNat` | Only by making `Weight` itself the field's type, so the decoder checks the range (deriving-from-shape.md's rebuilt proofs). Then a bad weight is a 400 from the decoder, not the service's own 422 with its code. The author's choice; nothing to build |
| `{Throw ApiError}` on the two functions, `Http.refuse status code message` | These are about quotes: they say how a quote is refused |
| `Path.root \|>` on each route | Yes: let `Path.at "quotes"` start a path. For D4183's builder |
| `_` for the request neither handler uses | Yes: a handler should be given the request only if it asks (routing.md's sample handlers all end `→ Request → Response`, and none of those I read uses the request **[read: routing/src/Routing/Base.sw]**). For D4183's builder |
| `Http.ok (…)` on each route | Keep: it is where the status is said |
| `def main(): {IO, Fail, Partial} () := Http.serve (port := 8080) routes` | No. It is one line. The row is three words a newcomer copies |
| `({ pence = 320 }: Quote)` in tests | The `: Ask` on requests is already unnecessary **[run]**; `: Quote` probably is too, not run |

What is *not* in the file is the finding. request-pipeline.md's version of
this service has a `Config` record and its reader, `Secret`, `Caller`,
`signedIn`, a `Log` ability with levels, `withFields`, `accessLog`, two
error layers and `calling`: about 150 lines an author reads or writes
before the first quote **[read: request-pipeline/pipeline.sw]**. None of it
is needed to answer `curl`, and Matt hasn't decided that sign-in or logging
belong to the framework. The file above needs none of them and none of them
is ruled out by it (§5).

What the stand-ins cost today, for scale **[run]**: `Std.Http`'s part is 73
lines (the two records, `Throw`, `ApiError`, `Http.refuse`, `Http.ok`,
`request.json`, `Http.answer`, two test helpers, the loop). A codec by hand
is 12 to 15 lines a type.

## 3. The least to build

Already on `main`: `Std.Json` and `Described` (SW-7668), `Fail.closing`.
Being built: `Bytes` (SW-7669), `IO.host` with `Clock` and `Env` (SW-7670),
the `@[json]` mark (SW-7692), output kept when a program is stopped
(SW-7695). The first service needs all of those except `Clock`, `Env` and
`Fail.closing`.

Sizes are **[guess]**, from the papers' own figures cut to the part that is
needed; SW-7668 took 25 minutes against an estimate of 90.

| # | Step | Needs | Size | Beside | Then someone can |
|---|---|---|---|---|---|
| 1 | **`Throw e` in std**: the ability, `throw`, a handler to `Result`. Twelve lines and docs; five papers assume it | nothing | 0.3 h | anything | write typed refusals without declaring the ability in each file |
| 2 | **HTTP values**: `Method`, `Status`, `Headers` (get, with a checked `withHeader`), `Request`, `Response`, `ApiError`, `Http.refuse`, `Http.ok` and three or four friends, `request.json`, `response.json`, `Http.answer`, `Http.Test.get`, `post`, `postText` | 1, `Bytes`, questions 1 and 3 | 1.5 to 2.5 h | 5 | delete Part 1 of quotes-today.sw: the service with `match` routes checks, its tests pass, and it runs in the playground |
| 3 | **Routes**, as D4183 is answered: paths, holes, a body on the path, `Http.Routes e`, 404 and 405 thrown as `ApiError`s, the listing. routing.md's sample already runs; this adds the row and the errors | 2, D4183 | 1.5 to 2.5 h | 4, 5 | check the first page's file as written, and print its routes |
| 4 | **The reader and printer**: bytes to a `Request` and a `Response` to bytes, strict (D4179), with the size limits; bodies by `Content-Length`; `Http.Test.overBytes`. http.md's reader.sw is the experiment to start from | 2 | 2.5 to 4 h | 3, 5 | feed what `curl` really sends to the service in a test and read the answer's bytes |
| 5 | **Listening sockets**: handles; `listen`, `accept`, `receive` with a time limit, `send`, `close` as host operations; `Net` with a scripted fake; a loopback test on each runner that has sockets | `IO.host`, `Bytes`, row 13 settled | 3 to 5 h | 2, 3, 4 | reach a Stitchwort echo program with `nc` |
| 6 | **`Http.serve`**: listen, then accept, read with the deadline, `Http.answer`, write, close, again. One connection at a time, closed after each answer | 4, 5 | 1 to 2 h | | `curl -d '{"postcode":"IV27 4AA","grams":1000}' localhost:8080/quotes` |

About 10 to 16 hours in all. With three lanes: 1 then 2 while 5 starts;
then 3 and 4 beside the rest of 5; then 6.

Straight after, each on its own and in any order: stopping cleanly on
SIGTERM (running-a-service.md stage C, 3 to 5 h); a guide chapter, "Write a
service", with this file as its example (1 to 2 h; the rule for a
user-visible library); many connections on one thread with keep-alive
(http.md stage 4, 4 to 6 h), which is what makes it fit to be reached by
more than one client at a time.

## 4. The cut list

Proposed in the papers, not needed by the first service, and so left out of
steps 1 to 6. "Free later" means adding it changes no line of the service on
the first page.

| Left out | From | Later |
|---|---|---|
| `Log` (levels, fields, `withFields`, sinks), request ids, the access line, the fixed order of layers, `Service.run` | request-pipeline.md §2, §6, stages 1, 2, 5 | free, if the row is open (§5.1); whether it is the framework's is undecided |
| `Caller`, `signedIn`, the proxy secret, roles; `Secret`; tokens, webhooks, password hashing, `Entropy`, all host cryptography | request-pipeline.md §3, service-crypto.md | free |
| A settings record and its reader, `@[config]`, a settings file | microservices.md, request-pipeline.md §4 | free; `Env` is there for a service that wants one variable |
| `calling`, an error type for each service, D4163 | request-pipeline.md §1 | free: a service with layers adds them itself |
| The `early` and `refused` hooks | http.md §4.5 | `refused` goes for good (row 9); `early` with sign-in |
| Keep-alive, pipelining, many connections, `Net.await`, the connection table, chunked request bodies, `Expect: 100-continue` beyond refusing it | http.md §2.4, §3.3, stage 4 | the first thing after; the loop is rewritten then (it is 1 to 2 hours), nothing else is |
| Automatic `HEAD` and `OPTIONS`; typed query holes; links printed from paths; `Routes.under`, `behindSignIn`; the unreachable-route theorem; an OpenAPI listing | http.md §5.4, routing.md | free, and part of D4183's answer |
| The proofs about the reader | http.md §2.5, stage P | free; (c) is true by the type from step 2 |
| `Task`, the scheduler, parking, `IO.start`, `next`, `abandon`, `limited`, workers, the time limit on a request | concurrency.md, parking-experiment.md | undecided; §5.3 is what keeps it possible |
| `closing`-style `with…` functions for sockets, the host's sweep of what a request left open | scopes.md | the first handler holds nothing; the loop closes its one socket itself |
| `Net.connect`, the HTTP client, Postgres, `Sql`, transactions, TLS, `@[row]` | http.md stages 5 and 6, postgres.md, host-abilities.md stage 5 | later by Matt's order; free |
| Checked text literals | checked-text.md | free; wanted by Postgres, not by this |
| `Files.onDisk` | host-abilities.md stage 2 | unrelated to the service |
| `Stopping`, a container check, `build --target`, the frames ceiling | running-a-service.md stages B to E | `Stopping` straight after step 6; the rest on demand |
| `Float`, `SafeNat.ofBounded`, checked arithmetic on `SafeNat` | json-numbers.md | on demand |

## 5. What the first version must fix now

Four things that would be costly to change once services are written, and
that no single paper owns.

### 5.1 The handler's row is open

`Http.serve (port := …) (routes: Http.Routes {Throw ApiError, Fail | e}):
{IO, Fail, Partial | e} ()`, and `Http.answer` the same without `IO`. An
application's own abilities are in `e`, and it handles them where it
chooses: around one request, inside its handler, or around the whole
server. Both check today against the stand-in **[run]**:

```
def mainOutside(): {IO, Partial} () := Clock.fixed 7 (() => Http.serve stamped)
def mainInside(): {IO, Partial} () := Http.serve (request => Clock.fixed 7 (() => stamped request))
```

That is how logging, a clock, a database and sign-in each arrive later
without the framework's type knowing them, and it is why the first
framework can leave them all out. A fixed row (row 3) can't be widened
without touching every service. A handler with `Partial` in its row is
refused against this signature **[run]**, which is what parking needs (row
15).

### 5.2 One body for every refusal, whoever makes it

The framework itself answers at least seven ways without the service being
asked: the reader's 400, 413 and 408, no such path (404), wrong method
(405), a body that isn't the route's type (400), and a failure nobody
mapped (500). Three papers each make some of these, in three shapes (row
9). Clients come to depend on the shape, so it should be one from the
start: `ApiError`'s `{"code", "message", "details"}`, with the codes the
framework uses listed in its documentation. Nobody has written that list.
Question 1.

### 5.3 Handlers never touch the socket, and get the whole body

Both are already http.md's design; they are here because they are what
keeps every concurrency model open. A handler is a function from a request
value to a response value, so whether the loop under it takes one
connection at a time, holds a table of them, or parks requests, no service
changes. The first loop being one-at-a-time is then a property of step 6
alone, 1 to 2 hours to replace.

### 5.4 Responses are built by functions

Row 6. The `Response` record's fields are not written by services, so that
a streamed body can be added.

## 6. What nobody has covered

Only what would stop the first service or be costly later.

1. **What the framework prints.** A 500 hides its reason from the client
   by design (request-pipeline.md §1). With no `Log`, the reason goes
   nowhere, and a service that answers 500 with no trace can't be run by
   anyone. The papers go from "nothing" straight to a `Log` ability with
   levels and sinks. The gap is the smallest thing between: `Http.serve`
   prints one plain line when it listens and one for each 500, with the
   reason. It needs SW-7695 (a built program holding its output), which is
   in hand. Question 2.
2. **The list of answers the framework makes itself**, with their codes
   (§5.2).
3. **`Content-Type` on the way in.** http.md's own example is `curl -s
   localhost:8080/quotes -d '{…}'`, and `curl -d` sends
   `application/x-www-form-urlencoded` unless told otherwise **[read: the
   manual page of curl 8.14.1, `-d, --data`]**. No paper says whether
   `request.json` looks at the header. If it does, the papers' first
   example is refused. I'd not look, in the first version, and say so in
   the reader's documentation.
4. **Reading JSON from bytes.** `Std.Json` reads `Text` by turning it into
   a list of characters; a body arrives as `Bytes`. So a body passes
   through four forms before it is a value **[read]**, and holds about 140 bytes of memory
   for each byte of JSON while it is read (143 MB for 1 MB) **[run]**. For
   the first service that is fine at any body size it will see. It becomes
   a limit on how many connections can be mid-body at once, so the default
   body limit (http.md says 1 MB) is worth choosing with this number in
   view; 64 KB would be safer until the reader works on bytes. A ticket,
   not a blocker.
5. **Whether a long-lived process is sound.** No Stitchwort program has
   run for days. What I could check: a million requests through the built
   loop, memory flat at 23 MB **[run]**. What I couldn't: the same over
   real sockets and handles, and whether the step limit adds up over a
   process's life (running-a-service.md finding 4, in SW-7695). Step 6's
   lane should run a soak of a few million requests on Overmind before the
   milestone is called done.

Not gaps, though they look like it: the playground can't listen
(host-abilities.md says how it refuses); CORS headers for a browser client
(a route can set them by hand, or a proxy); a health check (a route).

## 7. Questions for Matt

**1. Does the framework have one error body, used for its own answers
too?** [rec: yes, `{"code": …, "message": …, "details": …}`]. Example: a
request for `/nowhere` gets `404 {"code":"no_such_route","message":"nothing
here"}`, the same shape as the service's own `422
{"code":"weight_refused",…}`. The other way is that the framework's own
answers are bare statuses or plain text and each service wraps them if it
cares. If yes, step 2 builds `ApiError` and steps 3, 4 and 6 throw it; if
no, step 2 is a little smaller and `Http.refuse` carries a whole response.

**2. Does the first framework print anything itself?** [rec: two things
only: a line when it listens, and a line with the reason for each 500;
plain text on standard output, no `Log` ability yet]. Example: `listening
on 8080`, then `500 POST /quotes: no zone for 'XX' in the rate table`. The
alternatives are nothing (a 500 leaves no trace), or request-pipeline.md's
`Log` and access line from the start (2 to 4 hours more, and it makes
logging the framework's, which you haven't decided). If yes, step 6 has two
`IO.print`s; a `Log` ability later replaces them.

**3. Is a handler's row open?** [rec: yes]. Example: a service that needs
the time puts `Clock.real` round one handler, or round `Http.serve` itself
(§5.1); the framework's type never mentions `Clock`. The other
way is host-abilities.md's: the framework names what a handler may use
(`{Clock, Log, Sql, Http.Client, Fail}`) and puts the real handlers on
itself, so an author writes none, and can use nothing the framework didn't
foresee. If yes, step 2's signatures are §5.1's; if no, the framework's
list has to be chosen before step 2, and with it whether logging is in.

## 8. Edits each paper needs

Not made here.

| Paper | Edit (made as a note at each paper's head, SW-7711) |
|---|---|
| microservices.md | A note at the top: §0's "a server the host owns", §6.1's milestone B and SQLite first are superseded by D4174 and Matt's build order; §1.1's names (`deriving Json`, `Http.Stop`, `Http.Test.answers`, `Config.fromEnvironment Settings`) by rows 5, 8, 10, 11, 12. `layered.sw` is still the target for the layered shape |
| http.md | §0 and §4.4: `Http.Stop` → `Throw ApiError`; `[Json a]` → `Json.Codec`; the test calls `Http.answer`; `Http.Config.fromEnvironment` → `port :=`. §4.5: drop the `refused` hook (row 9). §11 stage 2: `Http.answer` and `ApiError` are in it. Say whether `request.json` reads `Content-Type` (§6.3). The body limit against §6.4 |
| host-abilities.md | §5.1's `Net`: take http.md §10's `receive` with a time limit, `send` of pieces, and `close` (row 13). §5.2: `Service.run`'s fixed row and its database connection are one possible later wrapper, not the first runner (rows 1, 3, 16); keep the reason a listen failed (running-a-service.md finding 5) |
| request-pipeline.md | §0: the first version is `Http.answer` (layers 5 and 6) under `Http.serve`; the other layers and `Service.run` are later and undecided. `status: Nat` → `Status`; `body: Json` → `Bytes` read by `request.json`. §8: stage 2 splits into `Http.answer` (now) and the logging layers (later). `Secret` and `Caller` defer to service-crypto.md's |
| routing.md | `Route`'s handler type carries a row. `Routes.respond`'s own 400, 404 and 405 become thrown `ApiError`s. Note the two findings of §2 (`Path.root`, the unused request) under D4183 |
| deriving-from-shape.md | §5.5: `request.body` is `Bytes`; `Json.decode request.body` → `request.json Booking`; `status: Nat` → `Status`; responses through `Http.ok` |
| concurrency.md | §2.1: `main` is `{IO, Fail, Partial}`; `Http.serve`'s row is open, with `Task` one more ability in it. §7.3: say that the first server uses blocking reads with time limits, and what replaces them |
| parking-experiment.md | none; row 15 records its limit as a rule for step 2 |
| running-a-service.md | §3.3: no database before listening in the first version. §3.2: `Service.loop` → `Http.serve`'s loop |
| scopes.md, checked-text.md, json-numbers.md | none |
| postgres.md, service-crypto.md | none now; they win row 17 when their work is scheduled |

## 9. What I couldn't verify

- The first page's file doesn't check: `Std.Http`, the mark and the route
  form don't exist. Its service part and tests are quotes-today.sw's, which
  do.
- `@[json.digits]` written on a field inside a record is how I read D4176;
  SW-7692 is building it and may spell it otherwise.
- I read each paper's first page, its types, its recommendation and its
  stages, not every section: about a third of the 9,500 lines. A
  disagreement inside a section I skipped is not in §1.
- Sizes in §3 are guesses. The 15 µs a request is over pipes with the
  stand-in loop, not sockets.
- The probes behind §5.1 are in
  [first-service/row-probes.sw.txt](first-service/row-probes.sw.txt):
  appended to quotes-today.sw they check, except the last, which is
  refused as §5.1 says.
