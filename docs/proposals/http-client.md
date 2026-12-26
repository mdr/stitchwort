# Calling other services: the HTTP client (SW-7771)

**Status:** a design, for Matt's decisions. Written 23 December 2026;
corrected 24 December (SW-7858) after it was tried as a program,
[SW-7855](../reviews/SW-7855-http-client-probe.md) ("the probe"; its tests
are marked **[run, probe]**); brought up to date late on 24 December, after
the database library was built. The client itself is not built. **The page
to read first is [http-client-page.md](http-client-page.md)**: the program,
its test, the two questions and the cost. This note is the detail behind it.

**What changed in the last revision**, and why:

| | Was | Is | Because |
|---|---|---|---|
| A failed call | a value every author turned into a status with a function `down`; a question to Matt about logging its reason | `problem.fail`: a `Fail`, so a 500 with the reason in the log; still a value for the author who can answer without the other service (§1.2, §5.3) | it is what a broken database is (`Sql.overPostgres`), and `Fail` is already logged and never sent. The old question 3 is gone |
| Naming the outside | `Http.Client.real`, with a `Net.real` and a `Clock.real` of its own inside | `Http.Client.overNet` only, under the `Net.real` and `Clock.real` that `main` has (§2) | it is how `Sql.overPostgres` is typed, a service with both has one network, and `stitchwort audit` shows `net.connect` because `main` says `Net.real` |
| Where the client's handler goes | round the server by advice | round the server by necessity: `Http.serveWith` runs on `Net.listenOnly`, which refuses a `connect` (§2) | built, SW-7989 |
| Retries | once more after any `NotSent` | none until connections are kept (§6.2) | the database's handler connects once, with no waiting and no loop; a refused connection is refused again a millisecond later |
| An origin from the environment | `Http.Origin.parse` | `Http.Origin.fromEnv "ADDRESSES_URL"`, a `Fail` that names the variable (§7.1) | `Postgres.Settings.fromEnv` |
| `Net.connect`, scripted peers | stage 2, 3 hours | built (SW-7964, SW-7989: 42 and 52 minutes); §7.1 and §9 are shortened to what differs | |
| A handler that also writes to a database | not considered | §13: a call inside a transaction doesn't compile, today; a call between a read and a write gets the existing warning | tried: [with-database.sw](http-client/with-database.sw), [in-transaction.sw.txt](http-client/in-transaction.sw.txt) |
| What can be proved | not considered | §14, with a theorem that checks today: [any-answer.sw](http-client/any-answer.sw) | |
| TLS | "when a service first needs it"; sizes guessed | asked now, since it also decides whether a hosted database can be used; sources read again (§7.2) | hosted PostgreSQL mostly requires TLS |
| Stages | seven, 21 hours guessed | four lanes and a review, about 2 hours of agent time for plain `http://` (§9) | the database stages' actual times |
| §0, the page that stands alone | here | [http-client-page.md](http-client-page.md) | one page, kept short |

Shorter than before: §0 (gone), §6.3, §7.1 and the stages. New: §7.2's
sources, §13 and §14.

Taken as decided: D4166 (`main` has `IO`, `Fail` and `Partial` only), D4168
(no user-defined host code), D4173, D4174 (network connections first),
D4179 (strict HTTP), D4186 (an ability is a property of an arrow, never a
type's argument), D4187, and Matt on D4181: "I think we don't want to have
the framework do too much". Not decided, and assumed absent: concurrency.

**[run]** tried on the compiler and library of the day (23 December:
`c205f434f1`; the last revision: `b9ad40258c`); **[read]** from the code or
papers named; **[web]** looked up that day, with the page; **[guess]** an
estimate, not measured. The programs are in [http-client/](http-client/):
`zones.sw` (the first sketch, with the `down` function this revision
removes; its six tests still pass), `capture.sw`, and the three named in
the table.

## 1. The handler, and what its type says

Both styles, for the same call. Each was run with a stand-in ability
`Client` of the shape in §3 **[run: with-database.sw]**.

### 1.1 The client used directly

```
def quote (addresses: Http.Origin) (ask: Ask): {Http.Client, Fail, Throw ApiError} Quote :=
  match Addresses.zone.call addresses ask.postcode with
    | Ok zone => price zone ask.grams
    | Err Unaddressed | Err (Refused _ (Some "no_such_postcode")) =>
      Http.refuse Status.unprocessable "unknown_postcode" "we don't deliver there"
    | Err problem => problem.fail addresses
```

The type says: this may make HTTP calls. It doesn't say to whom or for
what. A test of `quote` needs a fake that speaks HTTP (§8), and the
address `addresses` is threaded through the service's code.

### 1.2 An ability of the domain, handled into the client

```
ability Zones where
  find: Postcode → {Zones} Option Zone

def Zones.overHttp (addresses: Http.Origin) (prog: () → {Zones, Fail | e} a): {Http.Client, Fail | e} a :=
  handle prog() with
    | return result => result
    | Zones.find postcode, resume =>
      match Addresses.zone.call addresses postcode with
        | Ok zone => resume (Some zone)
        | Err Unaddressed | Err (Refused _ (Some "no_such_postcode")) => resume None
        | Err problem => problem.fail addresses
```

`quote: Ask → {Zones, Throw ApiError} Quote` then says it needs zones and
may refuse, and doesn't say HTTP.

**A failed call is a `Fail`, unless the author has something better.**
The typed call returns `Result Zone Http.Problem` (§3), so nothing is
hidden; `problem.fail origin` is the one line for "I can't answer without
it": a `Fail` whose text names the origin and the reason, which the server
answers with a 500 and prints, and never sends (`500 POST /quotes:
addresses:8080: not sent: Refused`) **[run: with-database.sw's third
test]**. This is the database library's rule, applied: what a program
decides about is a value (`Sql.Clash`; here a refusal's `code`), and a
dependency that is broken is a `Fail` where the program asked. An author
who can answer without the other service (a default zone, a cached one)
matches on the problem; one who wants a 503 of their own throws it, in a
handler whose row names their `Throw`.

The draft before this one had `Zones.overHttp` take a function `down:
Http.Problem → err` and throw its result. It cost each author a function
and a `Throw err` threaded through the handler's type, and a refusal isn't
logged, so whoever was on call saw 503s with no cause **[run, probe]**. A
503 is the better status for "a service I need is down". SW-8300 (a transaction out of tries answers a bare 500: say 503) is
settling how a failure says so for the database; whatever it lands,
`problem.fail` uses for `NotSent` and `NoAnswer`. Until then a 500 is
honest and is what a database that is down gives.

**Why it matches the refusal's `code` and not its status.** A first draft
read every 404 as "no such postcode". A service that hasn't that route
answers 404 too (the library's own is `no_such_route`), so a wrong address
in the configuration told customers "we don't deliver there" **[run,
probe]**.

| | Direct | Domain ability |
|---|---|---|
| The service function's type says | "calls something over HTTP" | "needs zones" |
| Where "the address service is down" is decided | at each call | once, in `Zones.overHttp` |
| A unit test's fake | an HTTP answer | a table: `Zones.fixed [("IV27 4AA", 4)]` |
| A theorem's "any answer" (§14) | any function from a request to a response | any function from a postcode to a zone |
| Swapping HTTP for a database table or a cache | every caller | one handler |
| Extra code | none | the ability and its handler, about 10 lines |

I'd teach the domain ability, and keep the direct call for inside its
handler. The guide's chapter 12 already teaches the move with `Stock` over
a hand-written protocol, and chapter 14 with `Sql`.

**Where each handler sits.** `Zones.overHttp` may fail, so it is *inside*
the route, where `Http.outcome` turns a failure into a 500; round the
server, a failure would end the server. `Http.Client.overNet` is *outside*
the server (§2). `main` is then the database chapter's with one line more:

```
def respond (request: Http.Request): {Zones, Sql Book, Throw ApiError, Fail} Response :=
  Http.Routes.respond [Route.on Post (Path.from "quotes" |> .body Ask) quoted] request

def main(): {IO, Fail, Partial} () := Net.real (() => Entropy.system (() => Clock.real (() => Env.real (() =>
  let addresses := Http.Origin.fromEnv "ADDRESSES_URL"
  Sql.overPostgres settings Schema.current (tables := Tables.all) (() =>
    Http.Client.overNet (() =>
      Http.serveWith (request => Zones.overHttp addresses (() => respond request))))))))
```

With the stand-in for the client this checks, and its tests pass **[run:
with-database.sw]**. A service's own ability goes on an arrow (D4186), so
it is a function served with `Http.serveWith`; what a function loses is
`describe`, which wants the list.

## 2. One network for the server and the client (SW-7738)

**The rule.** A row has each ability at most once, and a row variable
can't stand for a row that has an ability already named beside it
(`E-DUPLICATE`) **[run]**. So a route handler can't name `Net` under a
server that names it. It is not a capture problem: a library's handler
round the caller's code doesn't take the caller's operations
(`capture.sw` prints 11) **[run]**.

**What was built since (SW-7989) [read: Serve.sw, Net.sw].** `Http.serve`
and `Http.serveWith` run on `Net.listenOnly`: a `Net.connect` performed
directly in a route's handler is answered `Err (Other "this network only
listens …")`, and `stitchwort audit` lists `net.connect` only for a
program whose `main` puts `Net.real` on. "Code that calls out performs an
ability of its own, whose handler, round [the server] and under
`Net.real`, does the connecting." The guide's chapter 12 shows it with
`Stock.overNet`. **Corrected 26 Dec 2026 (SW-8652) [run]:** a route's
handler with `Net` in its row does connect, on the `Net.real` in `main`:
its operations are the caller's (`e`), and pass the server's network by.
Without `Net.real` in `main` it doesn't compile, so the audit's list still
says which services call out.

**So the client's handler is that ability's, typed as `Sql.overPostgres`
is:** it takes a program that may also use the network and the clock, and
`main` supplies both, once.

```
def Http.Client.overNet (prog: () → {Http.Client, Net, Clock | e} a): {Net, Clock | e} a
```

There is no `Http.Client.real` with a `Net.real` inside it, as the earlier
drafts had. A service with a database already has `Net.real` and
`Clock.real` in `main`; a second pair inside the client would be two
networks to reason about, and the audit's "this program can call out"
would no longer be read off `main`. In a test, the server and the client
are over one scripted network, `Http.Test.scripted peers (() =>
Http.Client.overNet (() => Http.Test.serve respond))`, as chapter 12's
`Stock` is **[read]**. One `Net` for both is also the right meaning: a
service has one network, 1,024 handles in all.

The handler holds the kept connection between requests (§6.3), which is
the other reason it is outside the server.

## 3. The client, as std would write it

```
--| Where a service is: `Http.Origin.of "http://addresses:8080"` (checked when compiled), or
--| `Http.Origin.fromEnv "ADDRESSES_URL"`. No path, no query, no user name.
type Http.Origin = { secure: Bool, host: Text, port: Nat }

--| One call. `within` is for the whole of it: finding the name, connecting, sending,
--| and reading the answer to its last byte. At most a day; zero fails at once.
type Http.Call = {
  to: Http.Origin,
  request: Http.Request,
  within: Duration := Duration.ofSeconds 5,
  limits: Http.Limits := Http.Limits.default,     -- the answer's head and body; 1 MiB of body
  repeatable: Option Bool := None                 -- None: by the method; with kept connections (§6.2)
}

--| Why a call got no response.
type Http.Client.Error =
  | NotSent (why: Text)      -- the other side never heard us: no such name, refused, no connection in time
  | NoAnswer (why: Text)     -- sent, wholly or partly, and then: time ran out, or the connection was lost
  | BadAnswer (why: Text)    -- an answer came that we don't read: not HTTP as we read it, or over a limit

ability Http.Client where
  send: Http.Call → {Http.Client} Result Http.Response Http.Client.Error
```

`Http.Request` and `Http.Response` are the server's own types, as http.md
§10 planned. The request's `host` header is written from the origin, never
from `request.headers` (so the header and the connection can't disagree),
and the framing headers are the printer's, as on the server
(`Http.Request.toBytes` exists and already drops them **[read]**).

Over `send` sit the typed calls, which are ordinary functions:

```
--| What went wrong with a typed call.
type Http.Problem =
  | Unaddressed                                       -- not sent: what a hole holds can't be written in an address
  | Failed (error: Http.Client.Error)                 -- no response
  | Refused (status: Http.Status) (code: Option Text) -- a response, not 2xx; its `code`, if the body has our shape
  | Misread (why: Text)                               -- 2xx, and the body isn't the type promised

def Http.Client.get (to: Http.Origin) (path: Http.Path a) (holes: a) (b: Type) [auto codec: Json.Codec b]:
    {Http.Client} Result b Http.Problem
def Http.Client.post …                                     -- the same, with a body to send

--| What the problem is, for a log: "not sent: Refused", "no answer: nothing in 5s".
def Http.Problem.describe (problem: Http.Problem): Text
--| Gives up on the request: a `Fail` that names the origin and the problem.
def Http.Problem.fail (problem: Http.Problem) (origin: Http.Origin): {Fail} a
```

and, with §4's `Endpoint`, `Addresses.zone.call addresses postcode`. They
return the problem and never throw it; `problem.fail` is the one line for
an author with nothing better to do with it (§1.2).

`Unaddressed` was missing from an earlier draft. An empty text, `.` and
`..` have no address (`Http.Request.to` gives `None`), and such a text
often comes from our own caller: counted with the failures, a customer's
empty postcode was a 503 **[run, probe]**. It is the caller's mistake, and
nothing was sent.

What other libraries do, for comparison:

| | A request is | Sending | A non-2xx answer | Time limit unless set |
|---|---|---|---|---|
| sttp | "just a description: a data object; nothing is sent over the network until the `send(backend)` method is invoked" | a backend, passed in | `Left`, when the response is read `asJson` | connect 30 s, read 1 min |
| http4s | a value | `Client[F]`: `run(req): Resource[F, Response[F]]` | a response | connect 10 s, request 45 s |
| reqwest | a builder | a `Client` | a response; an error only after `error_for_status` | none: "Default is no timeout" |
| Go | a value | `http.Client` | a response | none: "A Timeout of zero means no timeout" |
| here | a value, `Http.Call` | the ability's handler | a response; `Refused` in a typed call | 5 s, the whole call |

Sources **[web]**: sttp
[requests](https://github.com/softwaremill/sttp/blob/master/docs/requests/basics.md),
[JSON](https://github.com/softwaremill/sttp/blob/master/docs/other/json.md),
[timeouts](https://github.com/softwaremill/sttp/blob/master/docs/conf/timeouts.md);
http4s
[Client.scala](https://github.com/http4s/http4s/blob/main/client/shared/src/main/scala/org/http4s/client/Client.scala),
[defaults](https://github.com/http4s/http4s/blob/main/client/shared/src/main/scala/org/http4s/client/package.scala);
reqwest
[client.rs](https://github.com/seanmonstar/reqwest/blob/master/src/async_impl/client.rs),
[response.rs](https://github.com/seanmonstar/reqwest/blob/master/src/async_impl/response.rs);
Go [client.go](https://github.com/golang/go/blob/master/src/net/http/client.go).
The ability with a handler is sttp's "description, then a backend" with
the backend chosen by where the code runs, not passed along.

## 4. One definition for both sides of an API

The aim: the address service publishes a small module, and both the
address service's routes and the parcel service's calls are made from it,
so that a change to one side that the other hasn't followed doesn't
compile.

```
-- Addresses/Api.sw: all there is to share
@[json]
type Zone = { zone: SafeNat }

def Addresses.zone: Http.Endpoint Postcode Zone :=
  Http.Endpoint.get (Path.from "postcodes" |> .hole Postcode.hole |> .at "zone") Zone

-- The address service
def routes: Http.Routes e := [Route.serving Addresses.zone (postcode => zoneOf postcode)]

-- The parcel service
Addresses.zone.call addresses postcode          -- {Http.Client} Result Zone Http.Problem
```

**What fits today [read, run].**

- `Http.Path a` already goes both ways: `read` for the server, `print` for
  a link. `Paths.zone.link postcode` prints the address the route reads,
  with each piece percent-encoded, and `Path.address` gives `None` for a
  hole that has no address (an empty text, `.`, `..`).
- `Http.Hole a` has `read` and `show`, with `Hole.as` and `Hole.refine`
  for the service's own types. Query holes print too.
- A `@[json]` type's `Json.Codec` writes and reads, so a body type serves
  both sides as it is.
- Every refusal has one body (`Http.ApiError`: `code`, `message`,
  `details`), so a client can read any refusal of any Stitchwort service.
  `Http.Request` and `Http.Response` have nothing server-only in them.
- A path prints into a request, body and all: `Http.Request.to method path
  holes` is the request a route on the path answers, for holes known only
  at run time, and `Http.Test.to` is the same for a test (SW-7789, built
  since this was first written).

**What doesn't.**

| Gap | Today | What is needed |
|---|---|---|
| A route doesn't know what it answers with | a handler returns `Http.Response`; the type of a 200's body is in no value | `Http.Endpoint a b` holds the method, the path and `b`'s codec; `Route.serving` takes a handler `a → {…} b` and writes the 200 (or the endpoint's own success status) |
| `.request` prints only part of what it holds | the held request's headers and body, by design; its query is left out, as `Http.Request.to`'s doc says, so a call would lose it **[run, probe]** | an endpoint is made only from a path with no `.request`: a field of the path says so, checked when compiled, as `Http.Routes.hidden` is |
| Reading a refusal back | `ApiError.toResponse` only | its `code`, for `Refused`; small |
| Headers both sides agree on (a token) | not in `Path` | a header hole, later; until then the client adds headers to the call and the server reads them with `.request`, outside the shared definition |
| The refusals a route may make | nowhere: a `code` is a text, and the client matches it as one (§1.2) | later, if wanted: an endpoint lists its codes. Not proposed now |

So the path and the types fit; the endpoint, which ties a path to an
answer, is the missing value. The probe has it, both sides, in 37 lines:
a handler that answers with another type and a client that reads a field
no longer there are both refused when compiled **[run, probe]**. It is
about 2 hours with its tests and the `.request` check **[guess]**, changes nothing that exists (`Route.on` stays, for routes
that answer with more than a typed 200), and can be built before any
network code. tapir is the same idea in Scala: "describe HTTP APIs, expose
them as a server, consume as a client"
([README](https://github.com/softwaremill/tapir/blob/master/README.md))
**[web]**; servant is it in Haskell (http.md §9).

**What sharing a definition does not give.** Two services are built and
deployed apart, so "one definition" is one definition *at the version each
was built with*. A field added on one side is a compile error on the other
only when the other is rebuilt against the new module. The recorded
answers of §8.3 are what catch the rest.

## 5. Every way a call fails

### 5.1 The cases

| Case | What happened | Did the other side act? | Whose fault, usually | Repeat it? |
|---|---|---|---|---|
| `Unaddressed` | a hole holds a text no address can have, such as an empty one | no: nothing was sent | our own caller, usually | no |
| `Failed (NotSent …)` | no such name; connection refused; no connection within the time; the address has no route | no | deployment: wrong address, service down | yes, any method |
| `Failed (NoAnswer …)` | sent, wholly or partly; then the time ran out or the connection was lost | **perhaps** | the other side slow or restarting; the network | only a call that is safe twice |
| `Failed (BadAnswer …)` | a response that isn't HTTP as we read it, or is over a limit, or doesn't say where it ends | yes | the other side, or something between | no: it will say the same again |
| `Refused status code` with 4xx | the other side read our request and said no | no, by convention | us: a wrong request; or a real "no" (404, 409) | no |
| `Refused status code` with 5xx | the other side failed | perhaps | the other side | the author's choice (§5.2) |
| `Refused status _` with 3xx | a redirect, which we don't follow (§7.3) | no | deployment | no |
| `Misread why` | 2xx, and the body isn't the JSON, or the type, promised | yes | the two sides disagree about the API | no |

**An error against a refusal.** `Failed` is the client's: there is no
response. `Refused` is the other side's decision, delivered intact: there
is a response, its status and, if the body has our shape, its `code`.
Which 404 it is, only the `code` says (§1.2). `Misread` is neither: a contract broken. sttp draws the first
line the same way: "it's safe to assume that the request hasn't been sent
in case of connect exceptions. With read exceptions, the target host might
or might not have received and processed the request"
([exceptions](https://github.com/softwaremill/sttp/blob/master/docs/responses/exceptions.md))
**[web]**; reqwest has ten predicates on one error type (`is_timeout`,
`is_connect`, `is_status`, `is_decode`, …,
[error.rs](https://github.com/seanmonstar/reqwest/blob/master/src/error.rs))
**[web]**, which a caller must remember to ask. Ours is a sum, so a
`match` that forgets a case is told.

The *reason* inside each case is a text, for a log. The cases are what a
program branches on; I don't think a program should branch on "refused"
against "no route to host".

### 5.2 What the author must decide

The library decides nothing here, on purpose:

1. **What each case means for our own caller.** The address service's 404
   is not our 404: for a quote it is "we don't deliver there" (422). Its
   401 is certainly not our 401. So there is no function that turns an
   `Http.Problem` into an `ApiError` by copying the status. There is
   `problem.describe: Text` for a log line, and `problem.fail` for the
   problem nobody has an answer to: a 500 with the reason printed and
   not sent, as any failure nobody meant (first-service.md §6).
2. **Whether the service can answer without the other one.** A default
   zone, a cached answer, or 503. Only the domain knows.
3. **Whether a call may be made twice** when its method doesn't say
   (`repeatable := Some True` on a `POST` the other side makes safe, with
   a key).
4. **How long this call is worth.** 5 s is a default, not a
   recommendation: a quote that is itself wanted in 1 s gives its zone
   lookup less.

### 5.3 Who logs the reason

The server prints a reason only for a `Fail`. So `problem.fail` is logged
and a refusal the author throws is not: an earlier draft, which made every
outage a thrown 503, gave our callers 503s and our log nothing **[run,
probe]**, and asked Matt for a refusal that carries a reason. With the
failure a `Fail` (§1.2) there is nothing to ask. An author who throws a
503 of their own for an outage gives the refusal a `reason` (SW-8300): the
server prints it when the status is 500 or more, and never sends it.

## 6. Time limits, retries, and the reused connection

### 6.1 Time: always a limit

Go's default client has none, and its packaged functions "use a Client
without timeouts, so are dangerous to use on the open Internet"; the
failure is silent: "a mistake can have no consequences for a long time,
until the network glitches and the process hangs"
([Cloudflare](https://blog.cloudflare.com/the-complete-guide-to-golang-net-http-timeouts/))
**[web]**. Go's transport does bound the dial (30 s) and the TLS handshake
(10 s), and nothing after them: no `ResponseHeaderTimeout` is set
([transport.go](https://github.com/golang/go/blob/master/src/net/http/transport.go))
**[web]**. reqwest's total and connect limits both default to none
**[web]**.

Here:

- `within` is a `Duration`, not an `Option`: there is no value that means
  "for ever". It covers the whole call, and it is one deadline, not a
  limit per step: the handler notes `Clock.elapsed` at the start and gives
  each `connect`, `send` and `receive` what is left, which is what net.md
  says a whole-request limit is. So a server that sends a byte every four
  seconds is cut off at 5 s, not kept for ever.
- Connecting gets at most 2 s of it: a dead address shouldn't cost a
  caller the whole limit.
- At most a day, since `Net`'s limits are.

**Why 5 s and not sttp's minute.** The server answers one request at a
time. While a handler waits for the address service, the parcel service
serves nobody. Every second of a call's limit is a second the whole
service can be stopped by one slow dependency. Two more consequences of
one-at-a-time that the guide must say plainly:

- **A cycle waits out the limit.** If the address service, to answer,
  calls the parcel service, both sit until the first limit passes. So does
  a service that calls itself.
- **A clean stop waits for the call.** `Net.stopCleanly` doesn't interrupt
  a `receive` (net.md); a call in flight when SIGTERM comes runs to its
  limit. 5 s is inside the 8 s the server allows itself; a longer `within`
  may not be.

When concurrency is decided, `within` stays as it is. With concurrency.md
§4's `Task.within`, the two agree: whichever ends first ends the call, and
a dropped call's socket is closed by the runner.

**Not proposed:** passing our caller's remaining patience on to the other
service (a deadline header). It is the right end state for chains of
services and needs the server to know its own request's deadline first.

### 6.2 Retries: only where nothing can happen twice

RFC 9110 §9.2.2 **[web]**: idempotent methods (`GET`, `HEAD`, `PUT`,
`DELETE`, `OPTIONS`) "can be repeated automatically if a communication
failure occurs before the client is able to read the server's response",
and "a client SHOULD NOT automatically retry a request with a
non-idempotent method unless it has some means to know that the request
semantics are actually idempotent".

What others retry by themselves **[web]**:

| | Retries without being asked | When |
|---|---|---|
| Go | yes | "only … if the connection has already been used successfully and if the request is idempotent and either has no body or has its GetBody defined"; idempotent by method, or by an `Idempotency-Key` header ([transport.go](https://github.com/golang/go/blob/master/src/net/http/transport.go)) |
| http4s Ember | yes, up to 2 | idempotent, and the connection was closed or reset ([ClientHelpers](https://github.com/http4s/http4s/blob/main/ember-client/shared/src/main/scala/org/http4s/ember/client/internal/ClientHelpers.scala)) |
| http4s `Retry` middleware | when put on | idempotent or `Idempotency-Key`; an error, or 408, 500, 502, 503, 504; `recklesslyRetriable` is "a dangerous assumption" ([Retry.scala](https://github.com/http4s/http4s/blob/main/client/shared/src/main/scala/org/http4s/client/middleware/Retry.scala)) |
| Finagle | yes | "exceptions that occurred before the bytes were written to the wire and protocol level NACKs", out of a budget of "approximately 20% of the total requests … on top of 10 retries per second" ([Clients](https://github.com/twitter/finagle/blob/develop/doc/src/sphinx/Clients.rst)) |
| resilience4j | when put on | 3 attempts, 500 ms apart, on any exception, unless told otherwise ([RetryConfig](https://github.com/resilience4j/resilience4j/blob/master/resilience4j-retry/src/main/java/io/github/resilience4j/retry/RetryConfig.java)) |

The rule here, and all of it is the handler's, not the author's:

| After | The call is tried once more if |
|---|---|
| `NotSent` on a new connection | never: a connection refused, or a name not found, will be the same a millisecond later, and the database's handler doesn't loop either |
| a *kept* connection that was lost before any byte of an answer (§6.3) | the call is repeatable: by its method, or `repeatable := Some True` |
| `NoAnswer` otherwise (a time-out, a new connection lost) | never |
| `BadAnswer`, any response | never |

So until connections are kept (later than lane 3) there are no retries at
all, and `repeatable` waits with them. When there is one, it is one more
try, not three, and inside the same `within`: a retry never makes a call
longer than its limit. That bounds the extra load on a struggling
service at twice, which is what Finagle's budget is for ("attenuating the
amplifying effects of many clients … retrying requests multiple times",
[RetryBudget.scala](https://github.com/twitter/finagle/blob/develop/finagle-core/src/main/scala/com/twitter/finagle/service/RetryBudget.scala))
**[web]**. Never retrying a time-out is the important line: a service
that is slow because it is overloaded gets, from every client that
retries time-outs, more load exactly then.

Retrying a 503, with or without `retry-after`, is the author's (§5.2), as
a plain loop round the call: `Clock.pause`, call again. No policy type is
proposed until two services have written that loop.

**Built (SW-8694, 26 December 2026)**, for rate limits only, in
`std/Http/RateLimit.sw`: `Client.waiting origin rule (() => …)`, where a
rule goes from an answer and the time now to how long to wait, if at all.
The condition above was two programs with the loop. Trial 11's
([review](../reviews/SW-8692-trial-11-real-apis.md)), a client of three real
APIs, was such a second case: it wrote the loop, with a type for the
rule, and as a handler, because a plain loop round the call can't wait in
the middle of `Client.linkedPages`. The table above still holds for what
the client does unasked. `Client.waiting` sends again only what was
answered: after a 4xx any call, after a 5xx an idempotent one, after
`NotSent` and `NoAnswer` none. And `within` stays each sending's, with a
`total` of its own for a call with its waits.

### 6.3 The kept connection (later)

Not in the first lanes. **Today it buys nothing between two Stitchwort
services**: `Http.serve` answers one request a connection and says
`connection: close` **[read: Serve.sw]**. It starts to pay when the
server keeps connections (http.md stage 4), the other side is something
else, or TLS makes each new connection dear.

The design, for then: with one request at a time there is never a second
call in flight, so the whole pool is at most one idle connection for each
origin, at most 8 origins, kept in the handler's state. A connection is
kept only after a response read to its end with no `connection: close`
and no bytes left over; before reuse it is dropped if older than 30 s
(http4s keeps an idle one 30 s, Go and reqwest 90 s **[web]**) or if a
`receive` with a limit of zero finds it closed or talking; after any
error or time-out it is closed, since where the next response starts is
exactly what is in doubt. The retry of §6.2 covers a connection that died
between the look and the send.

## 7. Reaching the other side: names, TLS, and reading what comes back

### 7.1 Names

Built (SW-7964, SW-7989) **[read: Net.sw]**: `Net.connect ({ host, port },
limit)` takes a name or an address and one time limit for all of it. The
system looks the name up, as for every program on the machine; the lookup
runs on a helper thread that the connect stops waiting for at its limit
(at most 32 under way at once). A name with several addresses has each
tried in the system's order, the time shared among them. Nothing is
remembered: a name is looked up at each connect, so a service that moved
is found at the next connection. Listening is still IPv4 only.

**Where an origin comes from.** `Http.Origin.of "http://addresses:8080"`
for a literal, checked when compiled; `Http.Origin.fromEnv
"ADDRESSES_URL"` for one from the environment, a `Fail` that names the
variable, as `Postgres.Settings.fromEnv` is. Neither takes a path. An
origin built from text in a *request* is how a service is made to call an
address inside its own network on a stranger's behalf; nothing here does
that by itself, and the docs say so.

### 7.2 TLS: three choices, and what was read on 24 December

A call to a public API (a payment provider, a postcode API) must be
`https://`. So must most connections to a hosted PostgreSQL: Amazon RDS
turns `rds.force_ssl` on by default from PostgreSQL 15
([RDS](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/PostgreSQL.Concepts.General.SSL.html)),
"Azure Database for PostgreSQL requires all client connections to use
Transport Layer Security"
([Azure](https://learn.microsoft.com/en-us/azure/postgresql/flexible-server/concepts-networking-ssl-tls)),
and "Neon rejects connections that do not use SSL/TLS"
([Neon](https://neon.com/docs/connect/connect-securely)); Google Cloud
SQL's default still allows both
([Cloud SQL](https://docs.cloud.google.com/sql/docs/postgres/configure-ssl-instance))
**[web]**. Chapter 14 says of its own connection "there is no TLS yet". So
this is one question for both, and the host code is shared: a Postgres
connection starts TLS with one message first ("the frontend initially
sends an SSLRequest message rather than a StartupMessage. The server then
responds with a single byte containing `S` or `N`",
[protocol flow](https://www.postgresql.org/docs/current/protocol-flow.html))
**[web]**, which `Std.Postgres` would write itself before asking the host
to secure the socket.

| | A. rustls in the runtime | B. A proxy beside the service | C. TLS in Stitchwort |
|---|---|---|---|
| What the author writes | `https://…` in the origin | `http://localhost:9001`, and the proxy's configuration says where that goes | `https://…` |
| New host code of ours | `net.connect` gains a secure form; a handle is a plain socket or a TLS session; `receive`, `send`, `finish` and `close` go through it; the handshake inside the connect limit. About 200 lines of Rust and their tests **[guess]** | none | none |
| Code we take on trust | rustls (0.23.49 now; "implements TLS1.2 and TLS1.3", and won't speak "SSL1, SSL2, SSL3, TLS1 or TLS1.1") and a provider of cryptography. Audited once, by Cure53 in 2020, by its maintainer's account; no later audit found | the proxy (Envoy, stunnel, a mesh), which the deployer already trusts or doesn't run | our own: a handshake state machine, X.509 reading and chain checking, and a dozen primitives in a language that can't promise constant time |
| Which certificates are believed | rustls-platform-verifier: on macOS the system's own checking (`Security.framework`), on Linux "the system CA bundle", found once at start, with `SSL_CERT_FILE` looked at first; a small container with no bundle must carry one. A list built in (webpki-roots) is "suitable for use in applications that can always be recompiled and instantly deployed", which a deployed service isn't | the proxy's | the same question, and ours to implement |
| Our update duty | a rebuild of the runtime, and of every service, when rustls or the provider has a security fix | none | all of it |
| Works on a laptop against a public API, and a hosted database | yes | only with a proxy set up | yes |
| Size | not measured, and no published figure found; lane 4 measures it | nothing in ours; one more process a service | months, and then an audit nobody has offered |

**The provider, which lane 4's measurement settles [web].** rustls ships
two. aws-lc-rs is the default and the one "the Rustls team recommends …
for its complete feature set"; it "can be harder to build on" some
platforms, and is a C library: for an ordinary (non-FIPS) build on Linux
and macOS it needs a C compiler and nothing else: CMake "Never required",
Go "Never required", bindgen "Never required (universal pre-generated
bindings are provided)". ring "is easier to build on a variety of
platforms, but has a more limited feature set", needs "a C (but not C++)
toolchain", and its own README says "We don't recommend that third
parties depend upon it"; an advisory in 2025 that it was unmaintained was
withdrawn. Without any C there are graviola ("no C compiler, assembler or
other tooling needed", but "This project is very new, so exercise due
caution") and rustls-rustcrypto ("DO NOT USE THIS IN PRODUCTION"). The
workspace already compiles C (`libmimalloc-sys`, and `blake3` and the
standalone crate build with `cc`) and the runtime already links trusted
Rust hashing for the database's sign-in (`sha2`, `hmac`) **[read:
Cargo.lock, crates/rt/Cargo.toml]**, so this would not be the first of
either kind. So: aws-lc-rs unless the Nix build of the standalone
runtime objects, then ring.

**What the machine offers instead [web].** Nothing that helps. Apple:
"Don't use Secure Transport for your TLS implementation. It's been
deprecated since 2019 and doesn't support TLS 1.3", and "BSD Sockets does
not support TLS directly … add your own TLS implementation", using
"Apple's trust evaluation infrastructure" for the certificates, which is
what the platform verifier does. Its replacement, Network framework,
brings its own connections, not a layer over ours. Linux ships no TLS
library of its own: the `native-tls` crate uses "OpenSSL … on all other
platforms", and the kernel's TLS is the record layer only ("only the
symmetric encryption is handled in the kernel"), after a handshake some
library has done. So "the host's library" on Linux means linking
OpenSSL, a larger C dependency than aws-lc-rs and a different one on
each machine.

A fourth choice, between A and C: the TLS state machine in Stitchwort
over primitives from the host. It moves the certificate checking, where
the application-level breaks are, into code we write, and still needs the
C library. I wouldn't.

**Recommendation (question 1): A, measured now.** The earlier drafts put
TLS off until "a service first has to call a public address". Two things
changed. The database is built, and a hosted one needs the same host
code. And the client's first lanes are about two hours, so "later" is the
day after tomorrow. Plain `http://` is still built first, since it needs
no decision; an `https://` origin is refused where it is read, before the
service listens, with a message that says a proxy does it today. Never C.

Whatever is chosen, three things have no switch: certificates are
checked, the name is checked, and nothing older than TLS 1.2 is spoken
(service-crypto.md §1.6).

Sources **[web]**, all fetched 24 December 2026: rustls
[docs](https://docs.rs/rustls/latest/rustls/),
[README](https://github.com/rustls/rustls/blob/main/README.md),
[providers](https://github.com/rustls/rustls/blob/main/PROVIDERS.md),
[what it doesn't implement](https://docs.rs/rustls/latest/rustls/manual/_04_features/index.html),
[the 2020 audit](https://jbp.io/2020/06/14/rustls-audit/); aws-lc-rs
[requirements](https://aws.github.io/aws-lc-rs/requirements/index.html);
ring [BUILDING](https://github.com/briansmith/ring/blob/main/BUILDING.md),
[README](https://github.com/briansmith/ring/blob/main/README.md),
[RUSTSEC-2025-0007](https://rustsec.org/advisories/RUSTSEC-2025-0007.html);
[graviola](https://github.com/ctz/graviola);
[rustls-rustcrypto](https://github.com/RustCrypto/rustls-rustcrypto);
[rustls-platform-verifier](https://github.com/rustls/rustls-platform-verifier),
[webpki-roots](https://github.com/rustls/webpki-roots),
[rustls-native-certs](https://github.com/rustls/rustls-native-certs);
[native-tls](https://github.com/sfackler/rust-native-tls); Apple
[TN3151](https://developer.apple.com/documentation/technotes/tn3151-choosing-the-right-networking-api);
[kernel TLS](https://docs.kernel.org/networking/tls.html).

### 7.3 Reading a response, strictly

**Reused from the request reader [read: Wire.sw].** The header line reader
(`Http.Wire.header`: no folded lines, no blank before the colon, no
control bytes), the chunk reader (`Http.Wire.chunks`: sizes of 1 to 8
hexadecimal digits, no extensions, no trailers, the body limit kept as it
goes), the rule that a length beside an encoding or two lengths that
differ is refused (`Http.Wire.framing`), `Http.Limits`, and the feeding
machinery of `Http.Reader` (pieces joined once, never looking twice at a
byte). The printer for requests exists (`Http.Request.toBytes`).

**Not reused.** `Http.Wire.head` is the request line, the target and the
`Host` rules; a response has a status line. And `Http.Refusal` carries a
status to answer with, which means nothing here: the response reader's
refusals are a reason only, and become `BadAnswer`.

**New, because a response ends differently (RFC 9112 §6.3).**

| Rule | Reading |
|---|---|
| The status line | `HTTP/1.1` or `HTTP/1.0`, one space, three digits, one space, anything without a control byte. 200 to 599 is an `Http.Status` |
| 1xx | an interim response: read and dropped, at most 4 of them, their bytes counted against the head limit. We never send `Expect`, so a `100` is a surprise but a legal one |
| The answer to `HEAD`; 204; 304 | no body, whatever the headers say. So the reader is told the request's method |
| `content-length` or `chunked` | as for a request |
| Neither, and a status that has a body | **refused** here, and read until the connection closes as built (the note in §9): "the response doesn't say where it ends". The RFC lets such a body run until the connection closes, and then a connection cut short looks the same as a whole answer |
| Any other `transfer-encoding`, any `content-encoding` but `identity` | refused. We send `accept-encoding: identity` and never unpack: an unpacked body has no limit worth the name |
| Bytes after the response | the response stands; the connection is closed, never reused |

The close-delimited refusal is D4179 applied, and it will refuse some real
servers: HTTP/1.0 ones, and a few that stream without chunking. If it
bites, the relaxation is a field of `Http.Limits`, and the body then also
needs `connection: close` or HTTP/1.0 to be believed.

**A hostile or broken server, and what stops it.**

| It does | Stopped by |
|---|---|
| Sends headers for ever | 32 KiB of head, 100 lines: `BadAnswer` |
| Promises a 10 GB body, or sends chunks for ever | `limits.body`, 1 MiB unless the call says more; a length over it is refused before a byte of body is read |
| Sends a byte every few seconds | the one deadline (§6.1), not a limit per read |
| Accepts and says nothing | the deadline: `NoAnswer` |
| Answers before we asked, or twice | the zero-wait look before reuse; bytes after a response close the connection |
| Redirects us to `http://169.254.169.254/…` | redirects are not followed. A 3xx is `Refused`; a caller who wants its `location` uses `send` and reads the response. Go and reqwest both follow 10 by default **[web]**; following one re-sends our headers to wherever the other side says |
| Puts a line end in a header to forge another | it can't reach a handler: `Http.Header` holds no line end, on either side |
| Sends JSON nested 100,000 deep | `Json.maxDepth` **[read]** |
| Sends a 2xx with the wrong shape | `Misread`: decoding is exact, as for a request's body |
| Sends an `ApiError` body with a `message` of its choosing | it is data. The guide says: log it, don't pass it to our caller |

**Worth a test both ways.** Both printers and one reader exist; with the
response reader there are two of each, and each reader must read what the
other side's printer writes: `readResponse (response.toBytes …)` gives
back `response`'s status and body (and the framing headers the printer
adds, so not the same value **[run, probe]**), as `Http.read (request.toBytes)` gives the request
**[read: stated in `Http.Request.toBytes`'s doc, tested]**. And the
however-cut tests of the request reader (`agreesHoweverCut`) apply
unchanged.

## 8. Tests

Four fakes, from the cheapest. None opens a socket.

### 8.1 The domain's fake

`Zones.fixed [("IV27 4AA", 4)]`. Most of a service's tests use this, and
know nothing of HTTP **[run]**.

### 8.2 The other service's own routes, in memory

Beside a database the two fakes nest: `Sql.onModel
empty Kept (() => Http.Client.answeredBy Addresses.routes.answer (() =>
…))` **[run: with-database.sw]**, and `Http.Client.failing (NotSent
"Refused")` is an outage.

```
test "a quote, with the real address service" :=
  Http.Client.answeredBy Addresses.routes.answer (() =>
    Zones.overHttp addresses (() => Http.answer respond (ask "IV27 4AA")))
    == Http.ok ({ pence = 500 }: Quote)
```

A service is a function from a request to a response, and so is what a
client needs. `Http.Client.answeredBy` is six lines: it answers `send`
with the function **[run: the test passes, as does the address service's
404 becoming our 422]**. http4s has the same: `Client.fromHttpApp`,
"Useful for generating pre-determined responses for requests in testing"
**[web]**. Two more forms:

- `Http.Client.answeredThroughBytes`: the request is printed, read by the
  server's reader, answered, printed and read by the client's reader. The
  same test then covers both wire directions (`Http.Test.overBytes` is
  half of it already).
- `Http.Client.served [(addresses, Addresses.routes.answer), (rates, …)]`
  for several origins; a call to an origin not listed is `NotSent`.

This needs the address service's code where the parcel service's tests
are: fine in one repository, and the reason §8.3 exists for the rest. It
is also a real way to *run* small systems: two services in one process,
with `answeredBy` in `main`, and no network between them.

### 8.3 Recorded answers

```
def Addresses.recorded: List Http.Exchange := [
  { request = Addresses.zone.request "IV27 4AA", answer = Ok (Http.ok ({ zone = 4 }: Zone)) },
  { request = Addresses.zone.request "XX1 1XX", answer = Ok (Http.ApiError.toResponse …) }
]

test "a quote, replayed" :=
  Http.Client.replaying Addresses.recorded (() => …) == (Http.ok …, [])     -- and the exchanges not used
```

`replaying` answers each call from the list and gives back what was never
asked for, as `Net.scripted` gives back its callers; a call not in the
list fails the test. An `answer` may be an `Err`, so "the address service
times out" is one line. `Http.Client.recording` wraps any handler of the
client, the real one included, and returns the exchanges as a value, to be
printed and pasted. WireMock's record and playback is this with a server:
it "can create stub mappings from requests it has received"
([record-playback](https://wiremock.org/docs/record-playback/)) **[web]**.

**The list is also the other side's test.** Pact's point is that a fake
written by the consumer drifts unless the provider is held to it: "each
request is sent to the provider, and the actual response it generates is
compared with the minimal expected response described in the consumer
test" ([how Pact works](https://docs.pact.io/getting_started/how_pact_works))
**[web]**. Here that is one test in the address service, with no tool:

```
test "what the parcel service expects of us" :=
  Parcels.Expects.ofAddresses.all (exchange => Ok (routes.answer exchange.request) == exchange.answer)
```

### 8.4 The client itself, against a scripted network

The client's own code (the deadline, the reader, later the reuse) is
tested as the server is, and the harness is built **[read: Net.sw,
Serve.sw]**: `Http.Test.scripted peers` runs a whole service against
callers and the peers it connects to, each a list of `Net.Step`s, on a
clock that moves only when the program waits; `Net.answering` peers
answer what they hear, and `Net.Faults.connect` refuses or times out a
connect. So a peer can answer a byte at a time, stall, hang up half-way
through a body, or never accept. This is
WireMock's fault list (`EMPTY_RESPONSE`, `MALFORMED_RESPONSE_CHUNK`,
`CONNECTION_RESET_BY_PEER`, a response "dribbled" in chunks,
[faults](https://wiremock.org/docs/simulating-faults/)) **[web]** with no
port and no waiting. And one test in the
`running` suite, on real sockets on loopback: the parcel service calls the
address service, both Stitchwort.

## 9. What is built, and the lanes

**Built since this was first written [read]:** `Net.connect` by name with
one time limit, its errors (`NoSuchName`, `Refused`, `TimedOut`), the
lookup's helper thread and its cap of 32 (SW-7964, SW-7989); scripted
peers that answer what they hear (`Net.answering`, `Net.expecting`,
`Net.Faults.connect`), and `Http.Test.scripted`, which runs a whole
service against callers and peers on a test's clock (SW-8032);
`Net.listenOnly`; `Http.Request.to` and `Http.Test.to` (SW-7789). So the
old stage 2 is done, and the old stage 4's tests have their harness.

**Times to judge by [read: the board].** The database's stages, in agent
minutes against their estimates: `Net.connect` 42 (75); the Postgres wire
protocol 30 (75); a connection with transactions 22 (90); the `Sql` ability
and its real handler 34 a stage (60); password sign-in with trusted Rust
hashing 84 (100); the review of the handler 10 (40). The whole of it went
from `Net.connect` to "complete for a normal service" between 09:59 and
11:42 on 24 December, and then took as long again in fixes from three
newcomer trials.

| Lane | What is built | Tests it carries | Model, review | Agent time **[guess, from the above]** |
|---|---|---|---|---|
| 1. The client without a network | `Http.Origin` (`of`, checked when compiled; `fromEnv`), `Http.Call`, `Http.Client` and `Http.Client.Error`; `Http.Problem`, `describe`, `fail`; the typed call (by `Http.Endpoint` and `Route.serving` if the second question is yes, else `get` and `post` on a path); `answeredBy`, `served`, `failing`, `replaying` | with-database.sw's three tests and zones.sw's six, as std tests on the real names; an endpoint whose two sides disagree, in `examples/reject`; a `.request` path refused as an endpoint | Opus (std core's neighbour, user-visible names); the orchestrator reads each signature against §3 | 40 min |
| 2. The response reader | the status line, the rules of §7.3, over `Http.Wire`'s header, chunk and framing readers; `Http.Response.toBytes` read back | each row of §7.3's two tables as a test on bytes; answers recorded from `curl -i` against three real servers; the however-cut test (`agreesHoweverCut`) on responses | Opus; **reviewed by a fresh Opus agent** as the request reader was: it reads bytes from strangers | 35 min |
| 3. The real client | `Http.Client.overNet`: one connection a call, the one deadline (§6.1), `connection: close`, no retry; `Net.Error` to `NotSent` or `NoAnswer`; the guide's chapter 12 section rewritten on it, `docs/syntax.md`, the example and its audit output | on `Http.Test.scripted`: an answer in pieces, a peer that stalls (cut off at the limit on the test's clock, not later), one that hangs up half-way, a refused connect, a body over the limit; one loopback test in the `running` suite, two Stitchwort services | Opus; review with lane 2's | 35 min |
| 4. `https://` (if the first question is yes) | first a measurement: rustls in the runtime with each provider, the Nix build on both machines, the runtime library's size before and after, `net.connect` with a `secure` flag against a public test server. Then the host code, `Http.Origin`'s `https`, and `Postgres.Settings`' TLS (an `SSLRequest` first) | the measurement's figures on the ticket; a handshake against a local server with a certificate made for the test: a good one, an expired one, a wrong name, each with its error; nothing in scripted tests changes | Opus for the measurement; **Fable reviews the host code**: it is trusted, and a mistake is silent | 45 min, then 60 to 90 |
| Later | keeping a connection (§6.3) and the one retry it makes safe; a 503 by SW-8300's means; the reader's law (the request reader's is 1,126 lines) | | | not estimated |

Lanes 1 and 4's measurement can start together: they touch different
crates. Lane 2 needs nothing of lane 1 and can run beside it; lane 3 needs
both. So plain `http://` is three lanes in two rounds, about 2 hours of
agent time with the review, and the first lane is useful by itself: a
service that calls another is written, and tested against the other's own
routes.

**What must not be built wrong before then** still holds **[read]**:
`Request` and `Response` have nothing server-only; the header and chunk
readers are functions of their own below the request line; anything new
in `Http.Limits` or `Http.Refusal` should not assume there is a status to
answer with.

**Lanes 2 and 3 as built (SW-8625, 26 December 2026)**, in
`Http/ResponseReader.sw` and `Http/OverNet.sw`. Where they differ from the
sections above:

- A body with neither a length nor chunks is read until the connection
  closes (§7.3 refused it), whatever the version and with no
  `connection: close` asked for. A reset there is a failure, an orderly
  close isn't, so a body cut short by a program that died looks whole.
- The reader's refusals are `Http.Unanswered.NoAnswer`, not a case of their
  own.
- After the review (SW-8638): the client has a chunk reader of its own,
  which ignores extensions and drops trailers, within a limit; a header
  value that isn't UTF-8 is read with U+FFFD, but for a length and an
  encoding; and a status line may end at its code. The server's reader
  refuses what it did (D4179).
- What arrives is read while the request is still being sent (SW-8643), by
  `Net.sendWatching` (net.md §9), as RFC 9112 §9.5 asks of a client with a
  body. From a status of 300 or over, or what is no answer, no more is
  sent; after a success the rest is, since a client "SHOULD continue
  sending" unless told otherwise (RFC 9110 §7.5). The line at 300 is
  curl's. If the send fails, a whole answer that had arrived is given.
- Every interim answer but 101 is skipped, four at most; one that says it
  has a body is refused.
- The body's limit is `Http.Call.mostBody`; the head's 32 KiB count the
  status line and the interim answers.
- A call to an `https` origin is `NotSent`. A secured connection needs from
  the host what `Net` has now, on a socket that `connect` gave: `receive`
  and `send` with their limits, `close`, and an orderly close told from a
  cut-off one (TLS's `close_notify`), which a body that ends at the close
  depends on.

## 10. Questions for Matt

Two. Both change what the first lanes build. They are on the page too.

**TLS for outgoing connections, by rustls in the runtime?** [rec: yes,
and measure it now.]

- *The problem.* A public API can only be called over `https://`, and
  hosted PostgreSQL mostly requires TLS (§7.2). Today a service can do
  neither without a proxy beside it.
- *The change.* `net.connect` gains a secure form: the handshake by
  rustls, inside the connect's time limit; certificates and the name
  always checked, against the machine's list; TLS 1.2 and 1.3 only. About
  200 lines of host code **[guess]**. `Http.Origin` takes `https://`,
  and `Postgres.Settings` gains the same.
- *The effect.* A service on a laptop or in a container calls a public
  API, and connects to a hosted database, with nothing beside it.
- *The costs.* A TLS library and a cryptography library that we trust and
  didn't write, in every built executable: by rustls's recommendation
  that is aws-lc-rs, a C library, which needs a C compiler to build and
  nothing else; ring is the smaller alternative. A bigger runtime
  library, not measured. A rebuild of the runtime, and of every service,
  when either has a security fix. Lane 4: 45 minutes to measure, then 60
  to 90 to build, and a Fable review.
- *If no.* The client is for plain `http://`: inside a cluster, or through
  a proxy the deployer runs. The same for the database.

**An `Endpoint` value as the one definition of both sides of an API,
beside `Route.on`?** [rec: yes.]

- *The problem.* A route knows its address and its request body's type but
  not what it answers with, so a client is told the answer's type
  separately, and the two can disagree.
- *The change.* `Http.Endpoint a b`, `Route.serving endpoint handler` (the
  handler returns a `b`, not a response) and `endpoint.call`. `Route.on`
  stays for answers that aren't a typed 200.
- *The effect.* A changed field breaks the build of whichever side hasn't
  followed, when it is rebuilt (§4 says what that doesn't catch).
- *The cost.* About 20 minutes inside lane 1; the probe wrote it in 37
  lines **[run, probe]**.
- *If no.* Typed `get` and `post` take a path and an answer type, and
  agreement is by tests (§8.3).

**Calls that are the orchestrator's or mine, and easy to change:** a
failed call is a `Fail` (§1.2); no `Http.Client.real` (§2); no retries
until connections are kept (§6.2); 5 s as the default limit; redirects not
followed; a response that ends by closing refused (D4179); the service
doesn't check at its start that the other service is there (§13); a call
inside a transaction stays a compile error (§13).

## 11. Findings worth tickets

1. A handler passed as an argument without a lambda, where its row is
   more general than the parameter's, is refused with `Std.Effect.rowOp
   _e₂` and `Std.Effect.NoOp` in the message; the same wrapped as `run =>
   handler run` checks. Either it should check, or the message should
   speak of rows. Repro: `def routes (zones: (() → {Zones, Throw ApiError}
   Response) → {Throw ApiError, Fail | e} Response): Http.Routes e`, then
   `routes (Zones.overHttp addresses zonesDown)`, with `zones.sw`'s definitions
   (not tried again in this revision).
2. A handler in a list given to `Http.serve` can't use `Clock.real`,
   `Env.real` or `Net.real` itself: `IO` would be in the server's row twice
   (`E-DUPLICATE`). The way out is SW-7768's: write the service as a
   function and serve it with `Http.serveWith`, whose handlers may perform
   `IO`. The guide's service chapter says so.
3. *Done (SW-7789).* A test that builds an address at run time had to write
   the request record by hand; now `Http.Test.to`.
4. *Done (SW-7789).* `Http.Path.ofBody`'s `print` dropped the value; now it
   is the request's body.
5. *Done (SW-7989).* `Net`'s doc says listening is IPv4 only.
6. New, from this revision: `stitchwort check --warnings --std-dir DIR
   FILE` is refused ("the following required arguments were not provided:
   --std"), while `stitchwort test --std-dir DIR FILE` runs. A loose file
   checked against another checkout's std needs the second form or a
   plain `check --std-dir`.
7. New: `Postgres.Settings.replyWithin` is 30 s and the server's stop time
   8 s, so a clean stop during a long write is a kill. The same care the
   guide asks for a connect's limit; worth a line in chapter 14.

## 12. What I couldn't verify

- Every size in §7.2 for choice A: the runtime library's growth with
  rustls and a cryptography provider (no published figure was found
  either), whether the Nix build of the standalone runtime takes
  aws-lc-rs without trouble, and the 200 lines. Nothing was built. Lane
  4's measurement comes first.
- rustls: the year of release 0.23.49 (the page shows "11 Dec"); whether
  any audit followed 2020's (the repository has an `audit/` folder whose
  report wasn't opened); what rustls-platform-verifier does on Linux when
  no certificate bundle is found; whether 0.24, which makes the provider
  an explicit choice, is out (a pre-release only was seen).
- The log lines for a slow call and an unread answer in the page's table
  are proposed wording. Only the first row's text was produced by a
  program.
- The theorem of §14 is over the domain ability's answers. The same over
  every HTTP response, and with failures, was not tried.
- No line count for any TLS 1.3 client was found; the BearSSL figure is
  for a server without TLS 1.3 and is there for scale only.
- That the helper thread for name lookups can be abandoned cleanly on
  every platform we run on (a lookup that never returns holds a thread
  until the program ends). Read, not tried.
- How many real servers send a body that ends only by closing. I know of
  no survey; the refusal is on D4179's principle, not on data.
- The lane times of §9 are from the database stages' recorded times, not
  from anything of the client's built.
- The Go write-up often cited beside Cloudflare's ("Don't use Go's default
  HTTP client") could not be fetched and is not quoted. Blaze's defaults
  and sttp client3's names were not checked; the table uses client4.
- `Http.Client.overNet`'s state (the kept connection) is a handler
  carrying a value from one operation to the next round a server that
  runs for ever. `Net.scriptedOn` does this in tests; I didn't measure
  that it holds no memory per request on the real runner.
## 13. Beside the database

The database library answered, by being built, questions this design had
answered on paper. Where the two differed I looked for a reason, and
without one took the database's way.

| Question | The database, as built | The client | Same? |
|---|---|---|---|
| How `main` names the outside | `Sql.overPostgres settings schema (() => …)`, under `main`'s `Net.real`, `Clock.real`, `Entropy.system`; its program may use those too | `Http.Client.overNet (() => …)`, typed the same way (§2) | made the same; `Http.Client.real` dropped |
| Settings | `Postgres.Settings.fromEnv "WORKSHOP_DB"`, a `Fail` naming the variable | `Http.Origin.fromEnv "ADDRESSES_URL"` | made the same |
| What a failure is | what the program decides about is a value (`Sql.Clash`); anything broken is a `Fail` where the program asked: a 500, the reason logged | a refusal with its `code` is a value; `problem.fail` makes the rest a `Fail` (§1.2) | made the same in the taught path. Different underneath, with a reason: `send` and the typed call *return* the problem, because a service can often answer without another service and never without its database |
| Trying again | one attempt to connect, "with no waiting and no loop"; sent again only what can't have been saved | no retry; later, only a call on a kept connection found dead, if it is safe twice (§6.2) | made the same |
| Time limits | `connectWithin` 5 s, `replyWithin` 30 s, each step's own, in the settings | `within`, one deadline for the whole call, 5 s, on the call | different, with a reason: a write may rightly take long and the connection is one; a call is one question, and the server answers nobody else while it waits. Both say `within`. Both can outlast the server's 8 s stop time: the database's 30 s already does |
| Checks at the start | the schema against the tables, and the live database against the schema: a stop before listening | the origin is read and, without TLS, an `https://` one refused, before listening. The other service is not asked | different, with a reason: a service can do nothing without its database, and a wrong schema is silent; two services that each wait for the other never start, and a service that is down at our start may be up at the first request |
| In a test | `Sql.onModel start way prog` | `Http.Client.answeredBy routes.answer prog`, inside `Sql.onModel` **[run]**; the other way round not tried | the same shape |
| Words for the log | `500 GET /takings: can't reach the database: can't connect: Refused` | `500 POST /quotes: addresses:8080: not sent: Refused` | the same: the server's own line for a `Fail` |
| In a proof | `Sql.outcome`, whose row is closed: `{Throw r, Fail, Sql db}` | the domain ability is handled inside it, by any function (§14) | fits as it is **[run]** |

### A handler that writes to the database and calls another service

**What happens when a transaction is run again.** `Sql.overPostgres` runs
a transaction's body again from its start at a conflict, up to `tries`
times. It can, because the body's row is closed: `Sql.transaction (body:
() → {Sql db, Fail, Throw r} a)`. Nothing else is ever run again: outside
a transaction the handler re-sends statements, not the program.

**So a call inside a transaction doesn't compile, today, and that is
right.** With the call written inside **[run: in-transaction.sw.txt]**:

```
[E-ABILITY] Error: this may perform `Zones`, which isn't allowed here
  Note: this is inside a lambda passed to a parameter that takes a function in `{Fail, Throw r, Sql db}`: the
  lambda may perform those and no others, whatever the enclosing function may; perform `Zones` before or after
  the call, or have the lambda return what to do
```

`Http.Client` directly is refused the same way. Of the three choices
(refuse, warn, leave), refusing is what the types already do, it costs
nothing, and the note says what to do. A warning would let through the
one case that silently charges a card twice; and holding a serializable
transaction open across a 5-second call is how other requests run out of
tries. The cost is real and small: a handler that needs the other
service's answer to decide a write asks before the transaction, as
chapter 14 already says of the clock ("Read the clock before it"). Nothing
is added to the library for this.

**A call between a read and a write** is then two pieces, and the
existing warning fires on it **[run: with-database.sw, `requoted`]**:

```
[L-SPLIT-TRANSACTION] Warning: `requoted` changes the database because of what it read there, and somebody
else may change it in between
```

That is the right warning: the other service took its time, and the row
may be gone. The cure is the warning's own: the transaction that writes
reads again for itself.

**What nothing can give.** The database and the other service don't
commit together. Write then call: if the call fails, the write stays.
Call then write: if the write fails, the other service has acted. The
guide's section says so, and says the order that is safe most often: ask
first, write last, and make a call that changes something safe to repeat
(a key the other side remembers, `repeatable := Some True`). A table of
calls still to make, written in the transaction and sent afterwards, is
the full answer and is a library of its own, not proposed here.

**One thing to watch in lane 3.** `Http.Client.overNet` sits inside
`Sql.overPostgres`, and both keep a connection in a handler's state round
a server that runs for ever (§12's last item). With the stand-in, which
keeps nothing, this order checks **[run]**; the other order, and a real
kept connection, are lane 3's to try.

## 14. What can be proved

**A rule about the data, whatever the other service answers.** The
database library's statements take a handler that performs `Sql`, `Fail`
and `Throw` and nothing else (`Sql.outcome`). A handler that also asks
for a zone fits once `Zones` is handled inside, and the theorem then
quantifies over the handler: every function from a postcode to an answer.

```
def Zones.answering (answers: Postcode → Option Zone) (prog: () → {Zones | e} a): {e} a

theorem quotedPriced ∀ (answers: Text → Option Nat) (book: Book) (way: Sql.Way) (ask: Ask) (before: book.Priced):
    Sql.keeps Book.Priced book way (Sql.outcome (() => Zones.answering answers (() => quoted ask)))
```

"No saved quote is free, whatever the address service says": it checks
today, 13 lines of proof in two theorems, with no new lemma **[run:
any-answer.sw]**. It is the domain ability that makes it short: the
theorem never meets HTTP. A wrong answer from the other side (a zone of
0, say) is then something the handler must check for the rule to be
provable, which is the point.

**Not tried, and likely to work the same way:** the same statement with
the other service failing (`Zones.find` answered by a `Fail`: nothing
was written, so the rule is kept), by `Sql.keepsThroughFailures`; and the
statement one level down, over every function from a request to a
response (`Http.Client.answeredBy`), which computes through the JSON
codec and may be slow, as the third trial found with dates.

**For the library itself:** the response reader reads what the response
printer writes, however the bytes are cut, as the request reader's law
says of requests (`Http/ReaderLaw.sw`, 1,126 lines). Tests first (lane
2); the law is a lane of its own, later.

**What can't be proved.** That the deployed address service is the one
whose routes the tests and theorems used (two services are built and
released apart, §4). Anything about time: that a call ends within its
limit is the handler's promise, tested on a scripted clock, not a
theorem. That a call was made once, or at all. That a write and a call
both happened or neither (§13). That the other side told the truth.
