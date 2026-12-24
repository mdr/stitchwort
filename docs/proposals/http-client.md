# Calling other services: the HTTP client (SW-7771)

**Status:** a design, for Matt's decisions (23 December 2026, Fable);
corrected 24 December (SW-7858) after it was tried as a program,
[SW-7855](../reviews/SW-7855-http-client-probe.md) ("the probe"; its tests
are marked **[run, probe]**). Nothing is built. The client comes after the first version of a service;
this note is so that it can be built well, and so that nothing built
before it has to be rebuilt. It reads with [http.md](http.md),
[net.md](net.md), [host-abilities.md](host-abilities.md),
[first-service.md](first-service.md), [service-crypto.md](service-crypto.md)
and [concurrency.md](concurrency.md) §4, and settles SW-7738 (`Net` twice
in a row).

Taken as decided: D4166 (host abilities are ordinary abilities handled
into `IO`), D4168 (no user-defined host code), D4173, D4174, D4179 (strict
reading to start with), and abilities on arrows only. Not decided, and not
assumed here: concurrency, and D4181.

**[run]** tried today on main's compiler and library (`c205f434f1`);
**[read]** from the code or papers named; **[web]** looked up today, with
the page; **[guess]** an estimate, not measured. Sizes are lane-hours.
The code that was run is in [http-client/zones.sw](http-client/zones.sw)
and [http-client/capture.sw](http-client/capture.sw).

## 0. The page that stands alone

**The case.** The parcel service prices a parcel by zone. The address
service knows which zone a postcode is in. To answer `POST /quotes`, the
parcel service asks the address service `GET /postcodes/IV27%204AA/zone`.

**What the author writes.** The service says what it needs in the
domain's words, and one handler says how that is got over HTTP:

```
ability Zones where
  find: Postcode → {Zones} Option Zone

def quote (ask: Ask): {Zones, Throw ApiError} Quote := match Zones.find ask.postcode with
  | Some zone => price zone ask.grams
  | None => Http.refuse Status.unprocessable "unknown_postcode" "we don't deliver there"

def Zones.overHttp (addresses: Http.Origin) (down: Http.Problem → err)
    (prog: () → {Zones, Throw err | e} a): {Http.Client, Throw err | e} a :=
  handle prog() with
    | return result => result
    | Zones.find postcode, resume =>
      match Addresses.zone.call addresses postcode with                      -- NEW: one typed call
        | Ok zone => resume (Some zone)
        | Err Unaddressed | Err (Refused _ (Some "no_such_postcode")) => resume None
        | Err problem => Throw.throw (down problem)

def respond (request: Http.Request): {Zones, Throw ApiError, Fail} Response :=
  Http.Routes.respond [Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask))] request

def addresses: Http.Origin := Http.Origin.of "http://addresses:8080"          -- or read from the environment

def main(): {IO, Fail, Partial} () :=
  Http.Client.real (() =>
    Http.serveWith (port := 8080) (request => Zones.overHttp addresses zonesDown (() => respond request)))
```

`quote`'s type says it needs zones and may refuse; it doesn't say HTTP.
`Zones.overHttp`'s type says zones are got by HTTP calls; `zonesDown`
(§1.2) makes a failed call a 502 or 503. `main` puts the real client on,
once, round the server. All of this but the lines
marked NEW and `Http.Client.real` checks and runs today, with a stand-in
for the client **[run]**.

**What the design is.**

1. **One ability with one operation**, `Http.Client.send: Http.Call →
   Result Http.Response Http.Client.Error`. A call names where
   (`Http.Origin`), what (the same `Http.Request` the server reads) and
   how long (`within`, 5 seconds unless the call says otherwise). There is
   no way to say "no limit".
2. **Failure is a type with three cases**, sorted by what the other side
   may have done: `NotSent` (it never heard us), `NoAnswer` (it may have
   acted), `BadAnswer` (it answered with something we won't read). A
   response with any status is not an error of the client's: a 404 or a
   503 is the other side's *refusal*, and what it means for our own caller
   is the author's to decide. The library never passes the other side's
   status on as ours.
3. **Retries only where nothing can happen twice**: after `NotSent`, and
   after a reused connection turned out to be dead, for a call that is
   safe to repeat. Never on a time-out. All inside the call's one time
   limit.
4. **The same reader, strict in the other direction.** The header, chunk
   and limit code of the request reader is reused; the response reader
   adds a status line and the rules for where a response ends. A response
   that doesn't say where it ends, a redirect and a compressed body are
   not followed or guessed at.
5. **Tests need no network.** The other service's own route list answers
   the calls in memory (`Http.Client.answeredBy Addresses.routes.answer`,
   which passes today **[run]**); recorded answers replay; and the fakes
   can fail in each of the three ways.
6. **`Net` gains `connect`**, by name, with a time limit, the name looked
   up by the host. `http://` only at first. TLS is not solved by this
   paper: it is question 1.

**SW-7738, solved.** A route handler never has `Net` in its row. It has
`Http.Client` (or `Zones`), and the client's real handler is typed like
`Net.real` is: it takes a program that may *also* use `Net`, so the
server's sockets and the client's are one `Net` in one row, on one
network, real or scripted **[run]**. §2.

**A service's own ability goes on an arrow (D4186).** A row can't be
written as a type's argument, and Matt has decided it stays so (D4186, 23
December 2026: an ability is a property of an arrow, not of an arbitrary
type). So a service whose handlers perform `Zones` is written as a
function, `respond: Http.Request → {Zones, Throw ApiError, Fail}
Response`, and served with `Http.serveWith`, which is on main; `Http.serve`
takes a list only when the handlers refuse and fail and nothing more
**[run]**.

**Stages** (§9), each useful when it lands: (1) the ability, the typed
call and the in-memory fakes, with no network: two services can already be
tested against each other, 3 h; (2) `Net.connect`, 3 h; (3) the response
reader, 4 h; (4) the real client, one connection a call, 3 h; (5) reuse
and retries, 3 h; (6) one definition for both sides of an API, 2 h; (7)
TLS, by question 1.

**Questions for Matt** (§10), when the client is scheduled: TLS by the
host's library [rec: yes]; an `Endpoint` value for both sides of an API
[rec: yes]; a refusal's reason, logged and never sent [rec: yes].

## 1. The handler, and what its type says

Both styles, for the same call. Each was run with a stand-in ability
`Client` of the shape in §3 **[run: zones.sw]**.

### 1.1 The client used directly

```
def quote (addresses: Http.Origin) (ask: Ask): {Http.Client, Throw ApiError} Quote :=
  match Addresses.zone.call addresses ask.postcode with
    | Ok zone => price zone ask.grams
    | Err Unaddressed | Err (Refused _ (Some "no_such_postcode")) =>
      Http.refuse Status.unprocessable "unknown_postcode" "we don't deliver there"
    | Err problem => Throw.throw (zonesDown problem)
```

The type says: this may make HTTP calls. It doesn't say to whom or for
what. A test of `quote` needs a fake that speaks HTTP (§8), and the
address `addresses` is threaded through the service's code.

### 1.2 An ability of the domain, handled into the client

The code of §0. `quote: Ask → {Zones, Throw ApiError} Quote`. What a failed
call is to our own caller is one more function:

```
def zonesDown (problem: Http.Problem): ApiError :=
  let status := match problem with
    | Failed (NotSent _) | Failed (NoAnswer _) => Status.of 503
    | _ => Status.of 502
  { status, code = "zones_unavailable", message = "try again shortly", details = Json.JNull }
```

**Why the handler takes `down`.** An earlier draft's handler threw
`ApiError` itself. A function's row takes one `Throw`, so a service that
refuses with a type of its own (`Throw Refusal`) couldn't run under it:
`` `Throw` is used with different arguments: `Refusal` and `ApiError` ``.
With `down: Http.Problem → err` it throws whatever the service throws
**[run, probe]**. The rule behind it is the database library's too
([typed-database.md](typed-database.md) §2): **a library never throws an
error type of its own.** The one `Throw` in a row is the program's. What a
program would act on is returned as a value; anything else is a `Fail`. So
`send` and the typed calls return a `Result`. An author who doesn't mind a
500 can answer `Err problem` with `Fail.fail problem.describe`, which also
puts the reason in the log.

**Why it matches the refusal's `code` and not its status.** The earlier
draft read every 404 as "no such postcode". A service that hasn't that
route answers 404 too (the library's own is `no_such_route`), so a wrong
address in the configuration told customers "we don't deliver there"
**[run, probe]**.

| | Direct | Domain ability |
|---|---|---|
| The service function's type says | "calls something over HTTP" | "needs zones" |
| Where "the address service is down" is decided | at each call | once, in `Zones.overHttp` |
| A unit test's fake | an HTTP answer | a table: `Zones.fixed [("IV27 4AA", 4)]` |
| Swapping HTTP for a database table or a cache | every caller | one handler |
| Extra code | none | the ability and its handler, about 12 lines |
| Where the other service's address goes | an argument of every function | the handler's argument |

I'd teach the domain ability, and keep the direct call for inside its
handler. It is what layered.sw's `Courier` and host-abilities.md §5.2
(`Courier.overHttp`) already assume, and the guide's chapter on abilities
teaches the same move for `Files`.

**Where each handler sits.** `Zones.overHttp` may refuse, so it must be
*inside* the route, where `Http.outcome` turns a
refusal into an answer; round the server, a refusal would end the server.
`Http.Client.real` goes *outside* the server, because it holds the open
connection between requests (§6.3). It isn't forced there: a service
written as a function may perform `IO` (SW-7768), so `request =>
Http.Client.real (() => …)` inside `Http.serveWith` checks and serves
**[run, probe: every call refused, for want of `connect`]**; it would open
a new connection for each request. Handlers in a list
given to `Http.serve` still can't perform `IO` (`E-DUPLICATE`).

**The service is a function, and the ability is on its arrow (D4186).**
`Http.Routes {Zones}` can't be written, and by D4186 it won't be: an
ability is a property of an arrow, not of an arbitrary type. So a service
whose handlers perform an ability of its own names itself as a function
and is served with `Http.serveWith`:

```
def respond (request: Http.Request): {Zones, Throw ApiError, Fail} Response :=
  Http.Routes.respond [Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask))] request

test "a quote" := Zones.fixed [("IV27 4AA", 4)] (() => Http.answer respond (ask "IV27 4AA")) == …

def main(): {IO, Fail, Partial} () :=
  Http.Client.real (() =>
    Http.serveWith (port := 8080) (request => Zones.overHttp addresses zonesDown (() => respond request)))
```

All of it but `Http.Client.real` checks, and the tests pass **[run:
zones.sw]**. The direct style is the same with `Http.Client` where `Zones`
is and no handler in `main`'s lambda. The list is still checked for hidden
routes where `Http.Routes.respond` is called; what a function loses is
`describe`, which wants the list.

One thing met on the way **[run]**: a handler that itself refuses, as
`Zones.overHttp` does, must name its `Throw` in the row of the program it
takes (`prog: () → {Zones, Throw err | e} a`), or it is in a row twice.

## 2. `Net` twice in a row (SW-7738)

**The rule.** A row has each ability at most once, and a row variable
can't stand for a row that has an ability already named beside it
(`E-DUPLICATE`) **[run]**.

**Where it bit.** `Http.serveOver`, the server over `Net`, has the row
`{Net, Fail, Partial | r}`, where `r` is the route handlers' row. A
handler that used `Net` to call out would put `Net` in `r`: refused
**[run]**.

**It is not a capture problem.** I checked what I feared first: a library
function with a handler of its own round the caller's code, and the
caller's code performing the same ability. The caller's operation goes to
the caller's handler, not the library's (`capture.sw` prints 11: the
library's own `get` is answered 10 by its handler, the callback's 1 by the
one outside) **[run]**. So `Net.real (() => Http.serve routes)` with
handlers that perform `Net` checks today, and each `Net.real` answers its
own; they share the host's one table of handles.

**The answer has two parts.**

1. *Handlers don't name `Net`.* They name `Http.Client` or a domain
   ability. `Net` in a route handler's row would mean "this handler may
   listen on ports", which no handler should say.
2. *The client's handler takes a program that also uses `Net`*, as
   `Net.real` takes one that also uses `IO`:

   ```
   def Http.Client.overNet (prog: () → {Http.Client, Net, Clock | e} a): {Net, Clock | e} a
   def Http.Client.real (prog: () → {Http.Client, IO | e} a): {IO | e} a :=
     Net.real (() => Clock.real (() => Http.Client.overNet prog))
   ```

   With the first line typed `(prog: () → {Http.Client | e} a): {Net | e}
   a`, wrapping `Http.serveOver` is refused; typed as above it checks, and
   so does `main` **[run]**. In a test, the server and the client are over
   one scripted network: `Net.scripted callers peers (() =>
   Http.Client.overNet (() => Http.serveOver …))` (§8, §7.2).

One `Net` for both is also the right meaning: a service has one network,
1,024 handles in all (net.md), and a test scripts its callers and the
services it calls in one world.

## 3. The client, as std would write it

```
--| Where a service is: `Http.Origin.of "http://addresses:8080"` (checked when compiled), or
--| `Http.Origin.parse` for one from the environment. No path, no query, no user name.
type Http.Origin = { secure: Bool, host: Text, port: Nat }

--| One call. `within` is for the whole of it: finding the name, connecting, sending,
--| and reading the answer to its last byte. At most a day; zero fails at once.
type Http.Call = {
  to: Http.Origin,
  request: Http.Request,
  within: Duration := Duration.ofSeconds 5,
  limits: Http.Limits := Http.Limits.default,     -- the answer's head and body; 1 MiB of body
  repeatable: Option Bool := None                 -- None: by the method (§5.2)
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
```

and, with §4's `Endpoint`, `Addresses.zone.call addresses postcode`. They
return the problem and never throw it (§1.2).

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
   `problem.describe: Text` for a log line, and the author writes
   §1.2's `zonesDown`. A problem nobody handled is a `Fail`, so a
   500 with the reason printed and not sent, as any failure nobody meant
   (first-service.md §6).
2. **Whether the service can answer without the other one.** A default
   zone, a cached answer, or 503. Only the domain knows.
3. **Whether a call may be made twice** when its method doesn't say
   (`repeatable := Some True` on a `POST` the other side makes safe, with
   a key).
4. **How long this call is worth.** 5 s is a default, not a
   recommendation: a quote that is itself wanted in 1 s gives its zone
   lookup less.

### 5.3 Who logs the reason

An earlier draft left this out. The server prints a reason only for a
`Fail`. A failure handled as §1.2 handles it is a refusal, so an address
service that is down gives our callers 503s and our log nothing **[run,
probe]**. Since SW-7768 `Zones.overHttp` can print
`problem.describe` itself, with `IO` in its row, if each author remembers.
Question 3 proposes that the refusal carry its reason to the server.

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
- Connecting gets at most 2 s of it, so that a dead address leaves time
  for the one retry.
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
| `NotSent` | always: nothing was sent |
| a *reused* connection that was lost before any byte of an answer | the call is repeatable: by its method, or `repeatable := Some True` |
| `NoAnswer` otherwise (a time-out, a fresh connection lost) | never |
| `BadAnswer`, any response | never |

One more try, not three, and inside the same `within`: a retry never makes
a call longer than its limit. That bounds the extra load on a struggling
service at twice, which is what Finagle's budget is for ("attenuating the
amplifying effects of many clients … retrying requests multiple times",
[RetryBudget.scala](https://github.com/twitter/finagle/blob/develop/finagle-core/src/main/scala/com/twitter/finagle/service/RetryBudget.scala))
**[web]**. A share-of-traffic budget needs many calls at once to mean
anything, so it waits for concurrency. Never retrying a time-out is the
important line: a service that is slow because it is overloaded gets, from
every client that retries time-outs, more load exactly then.

Retrying a 503, with or without `retry-after`, is the author's (§5.2), as
a plain loop round the call: `Clock.pause`, call again. No policy type is
proposed until two services have written that loop.

### 6.3 The reused connection

Opening a connection for each call costs a round trip on a local network,
and with TLS a handshake of two more and some public-key arithmetic, so
reuse matters most when §7 arrives.

With one request at a time there is never a second call in flight, so the
whole pool is: **at most one idle connection for each origin**, kept in
the handler's state (which is why the handler is round the server and not
inside a route).

- After a response read to its end, with no `connection: close` and no
  bytes left over, the socket is kept, with the time.
- Before reuse: older than 30 s, it is closed and a new one opened
  (http4s keeps an idle one 30 s, Go and reqwest 90 s **[web]**). Then a
  `receive` with a limit of zero, which doesn't wait (net.md): `Closed`
  means the other side hung up while we were idle; bytes arriving that
  nobody asked for mean the connection can't be trusted. Either way, a
  new one. This catches most dead connections before anything is sent,
  and the retry rule above covers the rest.
- After any error, a response refused by the reader, or a time-out: the
  socket is closed. Where the next response starts is exactly what is in
  doubt.
- At most 8 origins' connections are kept; the oldest goes.

**Today it buys nothing between two Stitchwort services**: `Http.serve`
answers one request a connection and says `connection: close` **[read:
Serve.sw]**. Reuse starts to pay when the server keeps connections
(http.md stage 4) or the other side is something else. So it is stage 5,
not stage 4.

## 7. Reaching the other side: names, TLS, and reading what comes back

### 7.1 Names

Today `Net` has no addresses at all beyond `Loopback` and `Everywhere` to
listen on, both IPv4. A client must reach `addresses:8080` in a compose
file, `addresses.parcels.svc.cluster.local` in a cluster, and
`api.example.com` outside.

| Choice | Asks of the host | Problem |
|---|---|---|
| Numeric IPv4 only | nothing more | useless where services are found by name, which is everywhere a service runs |
| **The host looks the name up** (recommended) | `net.connect` takes a name; the host asks the system, as every program on the machine does (`/etc/hosts`, the cluster's DNS, search domains) | the system's lookup has no time limit of its own |
| A DNS client in Stitchwort | UDP sockets, reading `/etc/resolv.conf` | ignores `/etc/hosts` and everything else the system does; a second resolver to keep right |

Rust's lookup "may block the current thread while resolution is
performed", and has no time parameter; `connect_timeout` "takes a single
`SocketAddr` since timeout must be applied to individual addresses"
([socket_addr.rs](https://github.com/rust-lang/rust/blob/master/library/std/src/net/socket_addr.rs),
[tcp.rs](https://github.com/rust-lang/rust/blob/master/library/std/src/net/tcp.rs))
**[web]**. So the host runs the lookup on a helper thread and stops
waiting for it at the call's limit (the thread is left to finish and its
answer dropped). That is the one piece of new host code with a thread in
it; it is small and it is ours to get right.

**IPv6.** A name may have addresses of both kinds. The host tries them in
the order the system gives, each within what is left of the connect limit,
and takes the first that connects. Racing the two families (Go and hyper
start the other after 300 ms **[web]**) is left out: one extra knob, for a
gain that matters to browsers. A `Socket` doesn't say which family it is,
so nothing in `Net`'s types changes. Listening stays IPv4 until someone
needs otherwise; that is the server's paper.

**A name is looked up at each new connection**, and not remembered by us:
a service that moved is found at the next connection, and the system's own
cache does the saving.

**Where an origin comes from.** `Http.Origin.of "http://addresses:8080"`
for a literal, checked when compiled; `Http.Origin.parse` for one from
`Env`. Neither takes a path. An origin built from text in a *request* is
how a service is made to call an address inside its own network on a
stranger's behalf; nothing here does that by itself, and the docs of
`parse` say so.

### 7.2 TLS: not solved, three choices

Calls inside a cluster are often plain HTTP, or made secure by a mesh's
proxy beside each service. A call to a public API (a payment provider, a
postcode API) must be `https://`. service-crypto.md §1.6 said: the host's
library, checked certificates, no switch to turn checking off. Here is
what each choice costs.

| | A. The host's TLS library | B. A proxy beside the service | C. TLS in Stitchwort |
|---|---|---|---|
| What the author writes | `https://…` in the origin | `http://localhost:9001`, and the proxy's configuration says where that goes | `https://…` |
| New host code of ours | `net.connect` gains `secure`; a handle is a plain socket or a TLS session; `receive`, `send`, `finish` and `close` go through it; the handshake inside the connect limit. About 200 lines of Rust and their tests **[guess]** | none | none |
| Code we take on trust | rustls, and the cryptography under it. rustls's own recommendation is aws-lc-rs, which needs a C compiler to build and "can be harder to build on some platforms"; ring "is easier to build … but has a more limited feature set" ([rustls](https://github.com/rustls/rustls/blob/main/README.md), [aws-lc-rs](https://github.com/aws/aws-lc-rs/blob/main/book/src/requirements/README.md)) **[web]** | the proxy (Envoy, stunnel, a mesh), which the deployer already trusts or doesn't run | our own: a handshake state machine, X.509 reading and chain checking, and a dozen primitives in a language that can't promise constant time |
| Size | a C library in the runtime that every built executable links; some megabytes on a 36 MB runtime library **[guess, not measured]**; the first C in the runtime's build | nothing in ours; one more process a service | service-crypto.md's "tens of thousands of lines"; for scale, BearSSL, written to be minimal, is about 20 KB of compiled code for a server without TLS 1.3 ([bearssl.org](https://www.bearssl.org/)) **[web]**. Months, and then an audit nobody has offered |
| Which certificates are believed | the system's, by rustls-platform-verifier, or Mozilla's list built in, which is "suitable for use in applications that can always be recompiled and instantly deployed" ([webpki-roots](https://github.com/rustls/webpki-roots/blob/main/README.md)) **[web]**. In a small container there may be no system list: the image must carry one | the proxy's | the same question, and ours to implement |
| Our update duty | a rebuild of the runtime, and of every service, when the library has a security fix | none | all of it |
| Works on a laptop against a public API | yes | only with a proxy set up | yes |
| `--js`, the playground | no sockets at all today | the same | the same |
| Lost | | the hop to the proxy is plain, so it must be on the same machine or pod; the name in the certificate is checked by the proxy, not seen by us | |

A fourth, between A and C: the TLS state machine in Stitchwort over
primitives from the host, as Haskell's library is over C
(service-crypto.md §3). It moves the certificate checking, where the
application-level breaks are, into code we write, and still needs the C
library. I wouldn't.

**Recommendation (question 1).** Stages 1 to 6 are `http://` only, and an
`https://` origin is refused where it is made, with a message that says a
proxy does it today. That is B, and it is honest for calls inside a
cluster. A is built when a service first has to call a public address: it
is the only choice that works on a laptop, and what service-crypto.md
planned. Never C. What Matt is asked is whether A's cost (a C library in
the trusted runtime, a bigger executable, an update duty) is accepted for
when that day comes, since B alone is a real limit on what a service can
call.

Whatever is chosen, three things have no switch: certificates are checked,
the name is checked, and nothing older than TLS 1.2 is spoken
(service-crypto.md §1.6).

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
| Neither, and a status that has a body | **refused**: "the response doesn't say where it ends". The RFC lets such a body run until the connection closes, and then a connection cut short looks the same as a whole answer |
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

```
test "a quote, with the real address service" :=
  Http.Client.answeredBy Addresses.routes.answer (() =>
    Zones.overHttp addresses zonesDown (() => Http.answer respond (ask "IV27 4AA")))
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

The client's own code (the deadline, the reuse, the retry, the reader) is
tested as the server is: `Net.scripted` gains *peers*, each a list of the
`Net.Step`s that callers already use, so a peer can answer a byte at a
time, stall, hang up half-way through a body, or never accept. This is
WireMock's fault list (`EMPTY_RESPONSE`, `MALFORMED_RESPONSE_CHUNK`,
`CONNECTION_RESET_BY_PEER`, a response "dribbled" in chunks,
[faults](https://wiremock.org/docs/simulating-faults/)) **[web]** with no
port and no waiting, on `Net.scriptedTimed`'s clock. And one test in the
`running` suite, on real sockets on loopback: the parcel service calls the
address service, both Stitchwort.

## 9. What is added to `Net`, and the stages

```
type Net.Peer = { host: Text, port: Nat }                                 -- later: secure: Bool

ability Net where
  …
  connect: (Net.Peer, Duration) → {Net} Result Socket Net.Error            -- waits, at most that long
```

- New errors: `NoSuchHost` (the name has no address), `NobodyListening` (the
  connection was refused), `Unreachable` (no route; the system's word goes in a
  log through `Other`'s text). `TooSlow` already says a limit passed;
  `TooMany` already says 1,024 handles. All of them are `NotSent`.
- One host row, `net.connect`, argument `Items [Words host, Number port,
  Number millis]`, answer `Number handle` or the error pair that
  `Net.errorOf` reads. It waits (`waits: true`), is Unix only and has no
  JavaScript body, so `--js` refuses a program that reaches it up front
  (`E-JS-HOST`). The host name is never put in an error's text by the
  host: the handler already has it.
- A connected socket is the same `Socket` as an accepted one: `receive`,
  `send`, `finishSending` and `close` are unchanged, and it counts
  against the same 1,024.
- `Net.scripted` gains peers (§8.4).

The same `connect` is what the Postgres client needs (host-abilities.md
stage 5), so stage 2 below serves both.

| Stage | What is built | What it is good for by itself | Hours **[guess]** |
|---|---|---|---|
| 1 | `Http.Origin`, `Http.Call`, `Http.Client` and its error; `Http.Problem`, typed `get` and `post`; reading a refusal's `code`; `answeredBy`, `served`, `replaying`, `recording`, a failing fake; the guide's section | a service that calls another is written, and tested against the other's own routes, with no network; two services run in one process | 3 |
| 2 | `net.connect` in the host, by name, with the lookup's time limit; `Net.connect`; scripted peers | any client protocol: this one, and Postgres | 3 |
| 3 | The response reader, on recorded bytes and however cut; both readers against both printers | proof that our reader takes what real servers send (recorded from `curl -i` against two or three servers) | 4 |
| 4 | `Http.Client.overNet` and `real`: one connection a call, the one deadline, the retry after `NotSent`; the loopback test | the parcel service really asks the address service | 3 |
| 5 | The kept connection and its checks; the retry on a dead reused one | fewer handshakes, once the server keeps connections or TLS exists | 3 |
| 6 | `Http.Endpoint`, `Route.serving`, `endpoint.call` | one definition for both sides (§4). Needs only stage 1, and is small enough to be built with it | 2 |
| 7 | TLS, as question 1 is answered | `https://` | A: 6 to 8 |

Stage 1 first because it is useful with nothing else built, fixes the
types the other stages fill in, and is what shows how the function form
of §1.2 reads in a real service before more is built on it.

**What must not be built wrong before then.** Three things in the first
version of a service, all already true on main **[read]**: `Request` and
`Response` have nothing server-only; the header and chunk readers are
functions of their own below the request line; `Net`'s sockets are
handles with a time limit on every wait. One thing to watch: anything new
in `Http.Limits` or `Http.Refusal` should not assume there is a status to
answer with.

## 10. Questions for Matt

Numbered by the orchestrator. Each changes what is built, and waits here
until the client is scheduled.

**1. TLS for outgoing calls: by the host's library (rustls and a C
cryptography library in the runtime) when a service first needs
`https://`, and `http://` with a proxy until then?** [rec: yes]. The
problem: a public API can only be called over TLS, and we have none. The
change: nothing now; later about 200 lines of host code and a library we
trust but didn't write, in every executable. What it does: `https://`
origins work on a laptop and in a container with no proxy. If no: the
client is for calls inside a cluster, and a public API needs a proxy
beside the service for good. TLS written in Stitchwort is not offered
(§7.2).

**2. An `Endpoint` value as the one definition of both sides of an API,
beside `Route.on`?** [rec: yes]. The problem: today a route knows its
address and its request body's type but not what it answers with, so a
client must be told the answer's type separately, and the two can
disagree. The change: `Http.Endpoint a b`, `Route.serving endpoint
handler` (the handler returns a `b`, not a response) and `endpoint.call`;
`Route.on` stays for answers that aren't a typed 200. The effect: a
changed field breaks the build of whichever side hasn't followed, when it
is rebuilt (§4 says what that does not catch). The probe wrote it in 37
lines and served and called one rates service with it, so it is about 2
hours and could be built with stage 1. If no: typed `get` and `post` take
a path and an answer type, and agreement is by tests (§8.3).

**3. May a refusal carry a reason that the server logs and never sends?**
[rec: yes]. The problem: when a service we call is down, our callers
rightly get "try again shortly", and our own log says nothing, so whoever
is on call sees 503s with no cause. The change: `Http.ApiError` gains a
reason that is left out of the answer, and the server prints it as it
prints a 500's. The effect: `rates: not sent: connection refused` is in
the log without the author remembering to print it, and no caller can read
it. Not tried yet. If no: each handler prints for itself (§5.3).

One more, whether a row might be written as a type's argument
(`Http.Routes {Zones}`), was answered while this was written: no (D4186).
§1.2 is written to that.

Calls I made that are mine to make, and easy to change: 5 s as the
default limit; one retry and never on a time-out; redirects not followed;
a response that ends by closing refused (D4179); the host looks names up.

## 11. Findings worth tickets

1. A handler passed as an argument without a lambda, where its row is
   more general than the parameter's, is refused with `Std.Effect.rowOp
   _e₂` and `Std.Effect.NoOp` in the message; the same wrapped as `run =>
   handler run` checks. Either it should check, or the message should
   speak of rows. Repro: `def routes (zones: (() → {Zones, Throw ApiError}
   Response) → {Throw ApiError, Fail | e} Response): Http.Routes e`, then
   `routes (Zones.overHttp addresses zonesDown)`, with `zones.sw`'s definitions.
2. A handler in a list given to `Http.serve` can't use `Clock.real`,
   `Env.real` or `Net.real` itself: `IO` would be in the server's row twice
   (`E-DUPLICATE`). The way out is SW-7768's: write the service as a
   function and serve it with `Http.serveWith`, whose handlers may perform
   `IO`. The guide's service chapter says so.
3. *Done (SW-7789).* A test that builds an address at run time had to write
   the request record by hand; now `Http.Test.to`.
4. *Done (SW-7789).* `Http.Path.ofBody`'s `print` dropped the value; now it
   is the request's body.
5. `Net`'s doc says "IPv4 only" under "Addresses"; with `connect` by name
   that becomes "listening is IPv4 only", in stage 2.

## 12. What I couldn't verify

- Every size in §7.2 for choice A: the runtime library's growth with
  rustls and a cryptography provider, whether the Nix build of the
  standalone runtime takes aws-lc-rs without trouble, and the 200 lines.
  Nothing was built. A two-hour spike would measure them, and should come
  before question 1 is acted on, not before it is answered.
- No line count for any TLS 1.3 client was found; the BearSSL figure is
  for a server without TLS 1.3 and is there for scale only.
- That the helper thread for name lookups can be abandoned cleanly on
  every platform we run on (a lookup that never returns holds a thread
  until the program ends). Read, not tried.
- How many real servers send a body that ends only by closing. I know of
  no survey; the refusal is on D4179's principle, not on data.
- The stage hours are guesses from the sizes of SW-7709 (`Net`) and the
  request reader, not from anything like them measured.
- The Go write-up often cited beside Cloudflare's ("Don't use Go's default
  HTTP client") could not be fetched and is not quoted. Blaze's defaults
  and sttp client3's names were not checked; the table uses client4.
- `Http.Client.overNet`'s state (the kept connection) is a handler
  carrying a value from one operation to the next round a server that
  runs for ever. `Net.scriptedOn` does this in tests; I didn't measure
  that it holds no memory per request on the real runner.
