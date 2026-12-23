# What wraps every request: each part an effect, and the order they go in (SW-7653)

Status: proposal, 23 Dec 2026. A paper: nothing here is built. It follows
[microservices.md](microservices.md) (the target, §1.3),
[host-abilities.md](host-abilities.md) (the runner, D4166),
[concurrency.md](concurrency.md) and
[deriving-from-shape.md](deriving-from-shape.md). Bytes, the HTTP reader,
request and response types and how routes are written are the sibling paper's
(SW-7652, http.md); this one uses layered.sw's types for them.

**Read with [first-service.md](first-service.md)** (SW-7711, 23 Dec 2026),
which set the service papers side by side. Where they differed, the first
version takes one spelling; these are the orchestrator's choices for the first
version, easy to change, and not decisions of Matt's. Whether logging and
sign-in belong to the framework is undecided (D4181). The first version is
layers 5 and 6 alone, as one function `Http.answer`, under `Http.serve`; the
other layers, the fixed order and `Service.run` are later, and undecided with
logging. So §8's stage 2 splits: `ApiError` and `Http.answer` now
(first-service.md §3, step 2), the logging layers and their laws later. In the
code, read `status: Nat` as http.md's `Status` (`Status.of 422`), `body: Json`
as `Bytes` read by `request.json Ask`, a response literal as `Http.ok value`,
and `throw` as std's `Throw.throw` (SW-7705). `calling` is `Throw.mapError
QuoteError.toApi`. `Secret` and `Caller` give way to service-crypto.md §4's
(`abstract type Secret`, `Verified Identity`) when that work is scheduled.

Claims are marked **[run]** (I ran it with the compiler built for these
papers), **[read]** (in the repo), **[web]** (a page read on 23 Dec 2026,
linked in §12) or **[guess]**.

Scope, from Matt on 23 Dec 2026: the first services built take HTTP and JSON
in, compute, and answer with HTTP and JSON; the database and the HTTP client
come later, but are designed for now. Runaway computation gets no emphasis
yet, since a typical service spends its time waiting. Nothing about the
concurrency model is decided, and nothing here depends on which is chosen
except where it says so.

## 0. The page that stands alone

**The problem.** In a Spring or ZIO service, most of what happens to a
request isn't in the controller: an exception becomes a status and a JSON
body, every log line gets a request id, a token is checked, a transaction is
opened, a timer runs. Each framework has its own machinery for this (filters,
controller advice, aspects, layers), and the *order* the parts are stacked in
decides things nobody wrote down: whether a failed request is logged, whether
a thrown error rolls the transaction back, whether the time limit covers the
sign-in. In Stitchwort each part can be an ordinary handler, a function that
wraps a piece of code, so the stack is ordinary code that can be read, tested
and partly checked by the types.

**What you'd write.** A service that prices a parcel. This is the whole
application; it is cut from
[request-pipeline/pipeline.sw](request-pipeline/pipeline.sw), which checks
and passes its tests today **[run]**. The JSON conversions are written by hand
there, and `Service.run` stands for the runner of host-abilities.md §5.2.

```
--| The price in pence: a fixed 250 and the zone's rate for each 100 g.
def Tariff.pence (zone: Zone) (weight: Weight): Nat := 250 + zone.rate * (weight.grams / 100)

--| No quote is over £47.50, whatever is asked for.
theorem Tariff.neverOver ∀ (zone: Zone) (weight: Weight): Tariff.pence zone weight ≤ 4750 := …

type QuoteError = | WeightRefused (grams: Nat) | NoDelivery (postcode: Text) | TooHeavyOffshore (grams: Nat)

-- The service: no HTTP. Its type says it needs a signed-in caller, logs, and can refuse in three ways.
def QuoteService.quote (ask: Ask): {Caller, Log, Throw QuoteError} Quote :=
  let Some weight := Weight.parse ask.grams else throw (WeightRefused ask.grams)
  let Some zone := Zone.of ask.postcode else throw (NoDelivery ask.postcode)
  …
  Log.info "quoted" [("user", JText (Caller.who ()).user.value), ("pence", JNumber pence)]
  { pence, zone }

-- The controller: statuses and JSON. Each refusal is given its status once; one left out is a compile error.
def QuoteError.toApi: QuoteError → ApiError
  | WeightRefused grams => { status = 422, code = "weight_refused", message = …, details = [("grams", JNumber grams)] }
  | NoDelivery postcode => …
  | TooHeavyOffshore grams => …

def QuoteController.quote (request: Request): {Caller, Log, Throw ApiError} Response :=
  let ask := Fail.recover (why => throw (badBody why)) (() => Ask.fromJson request.body)
  let quote := calling (() => QuoteService.quote ask)
  { status = 200, body = JObject [("pence", JNumber quote.pence)] }

def routes (config: Config) (request: Request): {Log, Fail, Throw ApiError} Response :=
  match (request.method, request.path) with
    | (Get, ["health"]) => { status = 200, body = JObject [] }            -- public: no `Caller` here
    | (Post, ["quotes"]) => signedIn config request (() => QuoteController.quote request)
    | (Get, ["rates", zone]) => signedIn config request (() => QuoteController.rate zone)
    | _ => throw notFound

def main(): {IO, Fail, Partial} () :=
  let config := Config.fromEnvironment ()          -- every mistake reported together, then stop
  Service.run config (routes config)               -- the wrapping, in the framework's order
```

A request with too heavy a parcel is answered `422
{"code":"weight_refused",…}` and the log gets one JSON line with its request
id and status. A bug (a `Fail` nobody mapped) is answered `500
{"code":"internal","message":"something went wrong"}`, and the reason goes
to the log only **[run]**.

**The recommendation.**

1. *Every part is a handler, and the framework writes the stack once.*
   `Service.run` puts the parts on in one fixed order (below). An
   application supplies its routes, its error mapping and its settings. It
   does not assemble a middleware list, because the order is where the
   mistakes are, and three of the mistakes I tested look identical to the
   type checker.
2. *The order, outermost first.* Later layers are in brackets; the first
   version is the same list without them.

   | # | Layer | Why here |
   |---|---|---|
   | 1 | log sink and level (the runner's) | everything inside can log |
   | 2 | request id on every line | so no line, not even a refused sign-in's, lacks it |
   | 3 | access line and request metrics | outside 5 and 6, so it sees every request end as an answer, with its status |
   | 4 | [time limit on the whole request] | inside 3 so a timeout is logged; outside everything that waits, the sign-in too |
   | 5 | unexpected failures to a 500 | the reason to the log, a fixed body to the client |
   | 6 | thrown errors to their answers | every `ApiError` becomes its status and body |
   | 7 | [transaction] | inside 5 and 6: committed when the work returns, so a throw, a failure or a timeout never commits |
   | 8 | routes, then sign-in on the routes that need it | a public route has no `Caller` and can't call code that wants one |
   | 9 | controller, `calling`, service | service errors become API errors at the call |
   | 10 | [each outgoing call: retries, then its own time limit, then the client] | a retry repeats one call, never the request |

3. *One rule for application code makes the later layers free to add:*
   a controller returns only successes and throws every refusal. Then "the
   transaction commits when the work returns" is right without looking at
   statuses, and adding layers 4, 7 and 10 changes no controller or service.
4. *What the compiler checks, and what tests must.* The types check that
   every error is mapped (an unmapped `QuoteError` constructor is
   `E-NONEXHAUSTIVE`; an unhandled `Throw` doesn't type-check), that a
   service wanting a `Caller` is only reached through sign-in, and, if the
   access log takes a closed row, that it sits outside the error mapping
   **[run]**. The types don't see where the request id or the transaction
   sits: both orders check, and one is wrong **[run]**. Those are laws about
   `Service.run`, tested once in the framework (§6.3).
5. *Sign-in, first version:* a proxy in front checks the user's token and
   passes who it is in headers, with a shared secret the service compares.
   No cryptography of ours. Signed tokens wait for a host operation.
6. *`Secret`* is a std type that prints as `***`, alone or inside a record
   **[run]**, and has no JSON form, so a record holding one can't be marked
   `@[json]`.

**The cost.** The first version (layers 1 to 3, 5, 6, 8, 9, settings and
`Secret`) is about 6 to 10 agent hours in five stages **[guess]**, all
library code once the HTTP types and `IO.host` exist. At run time five nested
handlers cost about 43,000 instructions, 3 microseconds, a request today
**[run]**, against 155 for the bare function: handler removal doesn't reach
handlers nested over operations that resume (logging, say) yet: stages 4 and
5 of open-row-handlers.md. That is a ceiling of some 300,000 requests a
second a core from the wrapping alone, far above what a service that waits
on a database will reach **[guess]**.

**Your decisions** (§9): whether the order is the framework's or the
application's to write; the first sign-in; whether `Secret` is enough or
printing needs a mark.

## 1. Errors to answers

**Three kinds of ending, three places.**

| Ending | Raised by | Becomes an answer at | Client sees | Log gets |
|---|---|---|---|---|
| A refusal the service means (`WeightRefused`) | `throw` in the service, type `Throw QuoteError` | `calling`, in the controller: `error.toApi`, then layer 6 | its status, code, message, details | the access line with the status, at `info` |
| A refusal the controller means (bad body, no such route, 401, 403) | `throw` of an `ApiError` | layer 6 | the same shape | the access line; a refused sign-in also a `warn` line |
| A failure nobody meant (`Fail`: a missing table entry, a "can't happen") | `Fail.fail`, `orFail` | layer 5 | `500`, code `internal`, a fixed message | an `error` line with the reason, then the access line |

All three are in pipeline.sw's tests **[run]**. The split between what the
client sees and what the log gets is Dream's default too: its error handler
sends an empty response and logs the exception **[web]**. ZIO HTTP has the
same two tiers: typed errors must be turned into a `Response` before
`Server.serve` accepts the routes, and defects outside the error type become
a 500 and a log entry **[web]**.

**Does the type say which errors a route can give?** For the service, yes:
`QuoteService.quote` is `Throw QuoteError`, three constructors.
`QuoteController.quote` is `Throw ApiError`, which says only "may refuse".
The list of codes a route can answer with is therefore not in a type; it is
`QuoteError.toApi` plus the controller's own throws. Getting it into the type
(for generated API docs) means routes described as data, which is http.md's
subject.

**Is every error mapped?** Yes, by two checks that exist today:
`QuoteError.toApi` is a `match`, so a new constructor without an arm is
`E-NONEXHAUSTIVE` **[read: microservices.md §1.3]**; and `Service.run` takes
a function whose row has no `Throw QuoteError` in it, so a controller that
forgets `calling` doesn't type-check.

**Failures that aren't values today.** Running out of steps, memory or stack
ends the whole run (exit 2) **[read: microservices.md §3]**; nothing catches
it for one request. A service needs "one request's failure ends that
request", which is concurrency.md §7.3's `IO.limited`. It belongs to the
runner, below layer 1, and answers as layer 5 does. Per Matt's scope note it
is not designed further here. A wrong answer from the database or a host
operation is checked in the wrapper that reads it (host-abilities.md §0,
point 2) and becomes a `Fail` there, so it arrives at layer 5 like any other
bug.

**One error type or one per service (D4163).** Both, on the same two
services:

| | A type per service ([pipeline.sw](request-pipeline/pipeline.sw)) | One for the application ([one-error.sw](request-pipeline/one-error.sw)) |
|---|---|---|
| The service's type | `{Throw QuoteError}`: three ways to refuse, all its own | `{Throw AppError}`: eight constructors; nothing says a quote is never `UnknownZone` or `Forbidden` |
| In the controller | `calling (() => QuoteService.quote ask)` at each call | the bare call |
| Mappings | one `toApi` per service, beside its controller | one `toResponse` for everything |
| HTTP in the service layer | none | the controllers' own refusals (`BadBody`, `Unauthorized`, `NoSuchRoute`) join the application's type, or a second `Throw ApiError` is carried beside it |
| A new refusal | touches one service's type and one mapping | touches the shared type; every service's file depends on it |
| Lines here | `calling` is 4 lines once, a word per call | 0 |

Both check and run **[run]**. What one-per-service costs the reader is the
word `calling`; what one-for-all costs is that types stop saying which
errors a function has, and that HTTP notions enter the application's error
type. I lean to one per service. The framework need not choose: layer 6
takes `Throw ApiError`, and either style maps into it. So D4163 needn't be
answered for the first stages, and I don't ask it again.

## 2. Logging

```
ability Log where
  write: (Level, Text, List (Text, Json)) → {Log} ()

def Log.info (message: Text) (fields: List (Text, Json)): {Log} () := Log.write (Info, message, fields)
```

- **Levels** are a type, `Debug | Info | Warn | Error`, compared with the
  derived `<`. `fromLevel least` is a handler that drops lines under
  `least` **[run]**.
- **Fields that every line carries** are a handler, `withFields`, which
  answers each `Log.write` by writing it again with its fields added
  **[run]**. The request id is `withFields [("request_id", …)]` at layer 2.
  Nothing is passed around, and the service's code never mentions it. The
  same handler adds the signed-in user to every line inside the sign-in, if
  wanted.
- **One JSON line each.** The sink (`Log.asJsonLines` in the runner,
  `logToLines` in the tests) renders an object of level, message and fields
  **[run]**. A time stamp is the sink's to add, from `Clock`.
- **Interleaved requests.** Within one request, lines come out in the order
  written. Across requests, they come out in the order the writes reach the
  runner; whatever the concurrency model, the runner writes each line whole,
  so lines interleave but never split **[guess: follows from concurrency.md
  rule 3, "one answer at a time", not run]**. The request id is what puts a
  request's lines back together. Holding a request's lines and writing them
  together at its end reads better and loses them all in a crash; I'd not.
- **The cost when a level is off.** The field list is built before the
  operation is performed, and the operation then travels out to the level
  handler, so a dropped `debug` line still costs its fields and a trip
  through the handlers between (about 7,000 instructions each today
  **[read: concurrency.md §0]**). The fix is in the library, not the
  language: `Log.debug` takes the fields as a function, `Log.debug "parsed"
  (() => [("body", …)])`, called only if the line is kept, and the level
  handler goes innermost of the log handlers. Stage 1 measures both.
- **Tests that assert on lines** are ordinary: the sink is a handler into a
  list, and the test compares the list. Five of pipeline.sw's eight tests do
  **[run]**:

```
test "an unexpected failure: the log gets the reason, the client doesn't" :=
  answers [rateFor "staff" "XX"]
    == (
      [(500, "{\"code\":\"internal\",\"message\":\"something went wrong\"}")],
      [
        "{\"level\":\"error\",\"message\":\"request failed\",\"request_id\":1,\"why\":\"no zone for 'XX' in the rate table\"}",
        "{\"level\":\"info\",\"message\":\"request\",\"request_id\":1,\"path\":\"rates/XX\",\"status\":500}"
      ]
    )
```

## 3. Sign-in and permission

```
ability Caller where
  who: () → {Caller} Identity          -- { user: UserId, role: Role }
```

- **A function that needs the caller says so.** `QuoteService.quote` has
  `Caller` in its row. The only handler for `Caller` in production code is
  `signedIn`, so the service can't be reached without a sign-in: there is no
  argument to forget or to fill with a made-up user. layered.sw passes
  `user: UserId` as an argument instead; F#, Rust and Gleam do the same
  **[read: microservices.md §2]**. The ability is better where the identity
  is wanted three calls down, and for the log.
- **Public routes** are arms of `routes` outside `signedIn`. Their row has
  no `Caller`, so calling a service that wants one from a public route is a
  type error.
- **Roles** are a check in the controller: `staffOnly ()` throws `forbidden`
  (403) unless the caller is staff **[run]**. A role in the type
  (`Caller Staff`) is possible and I'd wait for a second role before
  building it.
- **Where the token is checked:** in `signedIn`, which is layer 8: inside
  the error mapping (it throws 401), inside the request id (its refusal is
  logged with one) and, later, inside the time limit and the transaction
  (looking up a session waits on a store).

**What the first version does without cryptography.** Checking a signed
token needs HMAC or public-key signatures, and we don't write our own.
Three options that need none:

| | How | Missing |
|---|---|---|
| **A proxy in front (recommended)** | The proxy that already ends TLS checks the user's token and passes `x-user` and `x-role`, with a shared secret in a header. The service compares the secret and believes the rest. pipeline.sw does this **[run]** | The service trusts its network position and one secret. No tokens checked by us |
| A table of API keys | Each caller has a long random key; the service looks it up. layered.sw does this | Keys in settings or a database; no expiry; a `Map` lookup's timing depends on the key |
| Sessions | An opaque session id, looked up in a store | Needs the database; making ids needs the host's random bytes |

The comparison of the secret must not stop at the first wrong character:
Python's `hmac.compare_digest` and Go's `ConstantTimeCompare` exist because
an ordinary comparison leaks where the difference is through its timing
**[web]**. pipeline.sw's `Secret.is` looks at every character, but that is a
stand-in: nothing promises what compiled Stitchwort does with it. The real
one is the first cryptographic host operation, `Crypto.sameBytes`, one line
of Rust over a vetted library, added through `IO.host`. Signed tokens (JWT
with HMAC) and password hashing are further host operations, later
(microservices.md §4, layer 13).

## 4. Configuration and secrets

- **Read once, at the start.** `Config.fromEnvironment` runs in `main`
  before `Service.run`, so a bad setting stops the service before it listens.
  The environment itself is a host operation (host-abilities.md stage 1).
- **All mistakes together.** `Config.read` takes the environment as a `Map`
  and answers `Result Config (List Text)`: each setting is read on its own,
  and the complaints are gathered **[run]**:
  `["LOG_LEVEL can't be 'loud'", "PROXY_SECRET can't be 'short'",
  "WAIT_MILLIS is not set"]`. Hand-written it is three lines a setting; a
  mark for settings (`@[config]`, a library's own mark under D4175) would
  derive it later.
- **A typed record.** `Config = { logLevel: Level, proxySecret: Secret,
  waitMillis: Nat }`; a level is a `Level`, not text, from the first line of
  `main` on.
- **`Secret`.** `type Secret = new Text` with its own `Show` instance prints
  `***`; a record holding one prints `{ port = 8080, proxySecret = *** }`,
  and a list `[Some ***]`, because derived printing uses the field's own
  instance **[run]**. So SW-7633's leak is closed for anything typed
  `Secret`, today, with no language change. Three gaps remain:
  1. A password typed as plain `Text` still prints. `Secret` is opt-in.
     Whether printing should need a mark, as JSON does, is question 3.
  2. `secret.value` is public for any `new` type, so `Secret` can't be made
     opaque in a program today. Std's `Secret` wants a private constructor
     and a single, greppable `reveal`.
  3. Log fields are `Json`, not `Show`. `Secret` gets no `Json.Codec`
     instance, so under deriving-from-shape.md §5.2 a record with a secret
     field can't be marked `@[json]`, which is the check wanted
     **[read, not run: the mark isn't built]**.

## 5. The rest of the wrapping

| Part | A handler? | Where | Needed early? |
|---|---|---|---|
| Request metrics (count, duration, status by route) | Yes, the same shape as the access log; first version *is* the access line, with a duration once `Clock` exists | layer 3 | The line, yes. Counters and a `/metrics` page later |
| Time limit on the whole request | Yes: `Task.within` of concurrency.md §2.3, answering 504 when it returns `None` | layer 4 | No. A computing service can't wait on anything. Needed with the first layer that waits; depends on the concurrency model, which isn't decided |
| Transaction, one a request | Yes (§6.2) | layer 7 | No: with the database |
| Time limit on one outgoing call | Yes, around the call | layer 10 | No: with the HTTP client |
| Retries | Yes, around one outgoing call that is safe to repeat. Not around a request or a transaction: handlers make "run it again" one line, and it would repeat the writes | layer 10, outside the call's time limit so each try has its own | No |
| A limit on a computation's steps | The runner's, not a handler (`IO.limited`, concurrency.md §7.3) | below layer 1 | No (Matt, 23 Dec 2026) |

## 6. The order of wrapping

### 6.1 The rule behind the order

Two layers, 5 and 6, turn every way a request can end into an ordinary
returned `Response`. Everything else is placed by one question: **must this
layer see every request end, or must it be skipped when a request ends
badly?**

- A layer that must see every ending goes **outside** 5 and 6: the access
  line, the metrics, the request id's scope.
- A layer whose finishing step must *not* happen after a bad ending goes
  **inside** them: the transaction's commit. A handler's code after
  `prog ()` simply doesn't run when a throw passes through it. That is the
  mechanism, and it is the same one in both of the next two results.

The answer `answer` in pipeline.sw, which is the first version's stack
**[run]**:

```
def answer (config: Config) (id: Nat) (request: Request): {Log} Response := fromLevel config.logLevel (() =>
  withFields [("request_id", JNumber id)] (() =>
    accessLog request (() => failuresToAnswers (() => errorsToAnswers (() => routes config request)))))
```

and the whole target's, with layered.sw's database and courier **[not run:
`Task.within`, `Sql` and the client don't exist]**:

```
fromLevel config.logLevel (() =>
  withFields [("request_id", JNumber id)] (() =>
    accessLog request (() =>
      withinSeconds config.requestSeconds (() =>                      -- later
        failuresToAnswers (() => errorsToAnswers (() =>
          Sql.transaction (() =>                                      -- later
            routes config request))))))
```

The application's own abilities (`Parcels` into `Sql`, `Courier` into the
client with its retries and time limit) are handled in the function it hands
to `Service.run`, as in host-abilities.md §5.2; they sit inside `routes`' row
and outside nothing here.

### 6.2 Three wrong orders, run

Each is the right stack with two layers swapped; all type-check.

| | Swap | Result **[run]** |
|---|---|---|
| 1 | access log inside the error mapping | two requests, one refused at sign-in (401), one too light (422): the log has no access line for either. Right order: one each, with the status |
| 2 | request id put on inside the sign-in | the `sign-in refused` line and both access lines have no `request_id` |
| 3 | transaction outside the error mapping ([transaction.sw](request-pipeline/transaction.sw), over a fake table) | a booking that writes its row and is then refused (422) leaves the row committed: by the time the transaction sees the refusal it is an ordinary answer. Right order: the throw leaves through the transaction and nothing is committed |

On 3: the fake's transaction gives the work its own copy of the table and
commits the copy when the work returns. That is the recommended meaning,
"commit on return; anything else never commits", and it is concurrency.md
§4's too (a request dropped at a time limit never continues, and the runner
rolls back what it held). It is also what a Spring user expects, where a
runtime exception rolls back and a normal return commits **[web]**. It is
right only together with the rule of §0, point 3: a controller that
*returned* a 422 as a value would commit. The other pairing (transaction
outside, deciding by the answer's status) also works and opens a transaction
for every 401; I'd not. Lean's book makes the same point about state and
exceptions: in one order of the two, "throwing an exception rolls back the
state", in the other the changes persist **[web]**.

The other questions the brief asks of the order:

- *Is a failed request's log line kept?* Yes: lines are written as they
  happen, through the sink outside everything, not held in state that an
  error would drop.
- *Does the time limit cover the sign-in?* Yes (layer 4 is outside layer 8).
  It doesn't cover writing the access line.
- *Is a timeout logged with its status?* Yes (layer 4 is inside layer 3).
- *Is a 404 or a 401 inside a transaction?* It would be, so `Sql.transaction`
  should begin when the first query is made, not when the scope opens
  **[guess]**.

### 6.3 What the types check, and what a law must

| Property | Checked by |
|---|---|
| Every thrown error is mapped; no `Throw` or `Fail` escapes a request | Types: `answer` is `{Log} Response` |
| Sign-in is inside the error mapping | Types: `signedIn` throws `ApiError` |
| A service wanting `Caller` is reached only through sign-in | Types |
| The access log is outside the error mapping (wrong order 1) | Types, **if** `accessLog` takes a closed row: with `prog: () → {Log} Response` in place of `{Log \| e}`, the wrong order is refused, `[E-ABILITY] this may perform Fail, which isn't allowed here` **[run: pipeline.sw with that one line changed]**. A layer that must see every ending should ask for code that can't end any other way |
| The request id is outside the sign-in (wrong order 2) | Not the types: both orders have the same type. A law: every line written while answering a request has a `request_id` field |
| The transaction is inside the error mapping (wrong order 3) | Not the types. A law: a request answered with status 400 or more leaves the table as it was |
| One access line a request | A law |

The three laws are statements about `Service.run`'s stack over the fakes,
for every request and every `routes`. As tests they are a few lines each
(the wrong-order tests above are their negations). As theorems they quantify
over all programs in a row, which is the "handlers are folds over a tree of
operations" argument of microservices.md §2; nobody has tried it, and stage
9 is a spike with a stop rule. Either way they are the framework's to
establish once, which is the main reason for recommendation 1: an
application that never writes the stack can't get its order wrong.

### 6.4 What people know

| | How order is written | Outermost | Errors |
|---|---|---|---|
| Spring **[web]** | Servlet filters in a chain ahead of the `DispatcherServlet`; `@ControllerAdvice` beans sorted by `@Order` | the first filter | `@ExceptionHandler` methods handle exceptions "thrown from a request handler"; what a filter throws is outside that (the docs I read imply it and don't say it outright); `@Transactional` rolls back on `RuntimeException` and `Error`, not on checked exceptions |
| axum and tower **[web]** | `.layer()` calls, or a `ServiceBuilder` | with `.layer()`, the **last** added; with `ServiceBuilder`, the **first** listed | services must be `Infallible`; a handler's error becomes a response through `IntoResponse`; `HandleErrorLayer` goes above the timeout "because it will receive errors returned by `TimeoutLayer`" |
| ZIO HTTP **[web]** | `routes @@ f1 @@ f2`, or `f1 ++ f2` | with `@@`, the **last** attached; with `++`, the **left** | typed: `Server.serve` takes only routes whose error is `Response` or `Nothing` |
| servant **[web]** | `hoistServer` with a function from the application's monad to `Handler` | (one translation, not a chain) | `throwError err404`; `Handler` is `ExceptT ServerError IO` |
| Dream **[web]** | `Dream.logger @@ … @@ handler`; a middleware is `handler -> handler` | the leftmost (implied by the type; not stated on the page read) | one error handler for everything; client gets an empty response by default |
| wisp **[web]** | `use <- wisp.log_request(req)` lines at the top of the handler | the first `use` (my reading; not stated) | `rescue_crashes` turns a crash into a 500 |
| Unison **[web]** | handlers; the pages read don't discuss their order | | `Abort`, `Throw`, `Exception` abilities |

Three things stand out. First, two of these have two spellings with
opposite orders (axum's `.layer()` against `ServiceBuilder`, ZIO's `@@`
against `++`), and their docs spend paragraphs on it. Nested function calls
have one reading: the outer call is the outer layer. Second, Spring's
filters and controller advice are two mechanisms whose boundary is itself an
ordering rule to learn; here there is one mechanism. Third, axum and ZIO
HTTP check by types that errors are mapped before serving, as we would;
none of them checks where the logger or the transaction sits. wisp is the
closest in spirit: the stack is plain code in the handler, read top to
bottom. I couldn't confirm a Koka or Effekt page on handler order (§11).

## 7. What the first version must get right

So that adding the time limit, the transaction and outgoing calls changes no
controller or service:

1. **Refusals are thrown, never returned.** (§0, point 3; §6.2.)
2. **A service's errors are its own type; `Fail` means a bug.** A time-out
   on an outgoing call will be a new constructor of the service's error
   (`CourierRefused`), mapped in `toApi` like the rest; nothing in the stack
   changes.
3. **The stack is the framework's.** New layers go into `Service.run`.
4. **Log context comes from handlers.** A layer added later logs with the
   request id without being told it.
5. **`Caller` is an ability from the start.** A database-backed session
   changes `signedIn`, not the services.
6. **Layers 5 and 6 are the only places an ending becomes an answer.** The
   time limit answers 504 itself, as a value, outside them.
7. **Services keep open what they touch.** `QuoteService.quote`'s row gains
   `Parcels` when it stores quotes; `routes`' row gains it too, and the
   function handed to `Service.run` handles it. No wrapper in this paper
   mentions an application's ability.

One thing in today's language pushes against 7: a wrapper written
`(prog: () → {Caller | e} a): {Log, Throw ApiError | e} a` can't be given
code that itself logs or throws, since `e` can't stand for a row containing
`Log` (`E-DUPLICATE`) **[run]**. `signedIn` therefore lists `Log` and `Throw
ApiError` on both sides. Wrappers in the framework will all be written that
way; it is a line in the guide, not a language change.

## 8. Stages

Agent hours, all **[guess]**, already scaled down (our estimates have run
about three times high). Each is library code. Stages 1 to 5 are the first
version; 6 to 8 follow the database, client and concurrency work in that
order.

| # | Stage | Needs | Size | Stop if |
|---|---|---|---|---|
| 1 | `Throw`, `Log` (levels, fields, `withFields`, the JSON-lines sink, the list sink for tests, fields as a function), `Secret`, in std | a `Json` value type (http.md or the JSON stage) | 1 to 2 | the cost of a dropped `debug` line is over 20,000 instructions after the fix: file it against handler removal and go on |
| 2 | `ApiError`, layers 2, 3, 5, 6 as `Service.answer`, the three laws as tests, the quote service as an example in the repo | 1, http.md's request and response types | 1.5 to 3 | the closed-row access log makes `Service.answer`'s type unusable for an application with its own abilities: fall back to the open row and the test |
| 3 | `Caller`, `signedIn` behind a proxy, roles, `Crypto.sameBytes` | 2, `IO.host` (host-abilities.md stage 1) | 1 to 2 | Matt answers question 2 otherwise |
| 4 | Settings from the environment, all complaints together | 1, the environment host operation | 1 to 2 | |
| 5 | Durations on the access line; counters later | 2, `Clock` | 1 | |
| 6 | The request's time limit, 504 | the concurrency stage that gives `Task.within` | 1 to 2 | the chosen model can't drop waiting work: redesign with concurrency.md's author |
| 7 | `Sql.transaction` at layer 7, lazy begin, the law over the fake and a real database | the database stage | 2 to 3 | "commit on return" can't be given by the runner for dropped requests |
| 8 | A call's time limit and retries | the HTTP client stage | 2 to 3 | |
| 9 | The laws of §6.3 as theorems about `Service.answer` | 2 | 2 as a spike | no proof of the first law (one access line) in 2 hours: keep the tests |

## 9. Questions that are Matt's

1. **Is the order the framework's, or the application's to write?**
   *Recommended: the framework's.* `Service.run config routes` applies the
   stack of §0; an application can't reorder it, and adds its own layers
   only inside `routes`. The other way is a list the application writes
   (`Service.run [requestId, accessLog, errors] routes`, as in axum or ZIO
   HTTP), free to reorder and to get wrong orders 1 to 3. *Next:* with the
   framework's, stage 2 builds one `Service.answer` and its laws; with the
   application's, it builds separate exported layers and a documented
   order, and the laws become advice.
2. **The first sign-in: trust a proxy, or wait for signed tokens?**
   *Recommended: the proxy, with one host operation for comparing the
   secret.* Example: the service believes `x-user: ada` when
   `x-proxy-secret` matches its setting. The cost is that the service is
   only as safe as its network position. *Next:* yes makes stage 3 an hour
   or two; "wait" puts HMAC and JWT parsing (host operations, 8 to 12 hours
   by microservices.md's guess) before any route can need a caller.
3. **Is a `Secret` type enough, or should printing need a mark?**
   *Recommended: the type is enough.* `proxySecret: Secret` prints `***`
   today; `password: Text` prints the password, and nothing stops that. The
   stricter choice (SW-7633) is that only marked types print, as only
   `@[json]` types convert, which costs a mark on every type ever printed
   in a test failure or a debug line. *Next:* "enough" closes SW-7633 with
   stage 1's `Secret`; "a mark" is a language design note first.

D4163 is not asked: §1 shows both, the framework takes either, and no early
stage depends on it.

## 10. Findings worth tickets

1. **Nested handlers over operations that resume run on the runtime.** cost.sw,
   `build --native --optimize`, a million requests, startup (23.1 M) taken
   off **[run, once, a busy machine; instruction counts are the figures to
   trust]**:

   | Around the service function | Instructions a request | Time a request |
   |---|---|---|
   | nothing (a plain function) | 155 | too small to time |
   | 3 handlers (`Caller`, `Throw`, a log that drops), 2 operations | 20,866 | 1.4 µs |
   | 5 handlers (those, `withFields`, `Fail.recover`), 2 operations, one of them re-performed | 42,863 | 2.9 µs |

   `STITCHWORT_DIRECT_RESIDUALS` says of nearly every handler there
   "its row may hold an operation that can be resumed" **[run]**. It isn't
   that a program declares the ability: a user's own state and failure are
   compiled away (SW-7580). Stages 4 and 5 of open-row-handlers.md are for
   this, and a request's wrapping is a good test case for them.

   Per request that is nothing beside a database round trip. It is the whole
   cost of a computing service's wrapping, though, and it grows with every
   log line: each line crosses every handler between it and the sink.
2. **`arithmetic` doesn't use a record's proof field** until it is named:
   `Tariff.neverOver` needed `let ok := weight.ok` before the `match`.
   Without it the error shows a model with `weight.grams = 112600`, which a
   `Weight` can't have.
3. **A `new` type's `.value` is always public**, so a program can't make an
   opaque `Secret` (§4).
4. **A dropped log line still builds its fields** (§2): the std `Log` wants
   the function form.
5. **The guide should say how to write a wrapper that both uses an ability
   and passes it through** (§7, `E-DUPLICATE`): the message is clear, the
   pattern isn't written down.
6. **`Config` reading is three lines a setting by hand**: a `@[config]` mark
   is a natural second user of deriving after `@[json]`.

## 11. What I couldn't verify

- Anything with real time, a real database, a real HTTP client or more than
  one request at once. The time limit, the lazy transaction and the log's
  interleaving are designs from concurrency.md's rules, not runs.
- That `Service.run`'s stack can be typed for an application with its own
  abilities exactly as written in §0; pipeline.sw calls `answer` directly.
- The laws of §6.3 as theorems: not attempted.
- Timings: one run each on a busy machine.
- The web: Spring's docs don't say outright that a filter's exception
  misses controller advice; Dream's and wisp's outermost-first reading is
  inferred from their types; Unison's pages say nothing on handler order;
  no Koka or Effekt page on handler order could be read (the Koka book's
  page was too large to fetch), so Lean's chapter on ordering monad
  transformers stands in.
- The fake transaction models "commit on return" with a copy of the table;
  that a real driver and the runner give the same meaning is §8 stage 7's
  stop rule.

## 12. Pages read (23 Dec 2026)

- Spring: [controller advice](https://docs.spring.io/spring-framework/reference/web/webmvc/mvc-controller/ann-advice.html),
  [`ControllerAdvice` javadoc](https://docs.spring.io/spring-framework/docs/current/javadoc-api/org/springframework/web/bind/annotation/ControllerAdvice.html),
  [exception resolvers](https://docs.spring.io/spring-framework/reference/web/webmvc/mvc-servlet/exceptionhandlers.html),
  [Spring Security's filter chain](https://docs.spring.io/spring-security/reference/servlet/architecture.html),
  [rolling back](https://docs.spring.io/spring-framework/reference/data-access/transaction/declarative/rolling-back.html)
- axum and tower: [middleware](https://docs.rs/axum/latest/axum/middleware/index.html),
  [error handling](https://docs.rs/axum/latest/axum/error_handling/index.html),
  [`TimeoutLayer`](https://docs.rs/tower-http/latest/tower_http/timeout/struct.TimeoutLayer.html)
- ZIO HTTP: [middleware](https://ziohttp.com/reference/aop/middleware/),
  [routes](https://ziohttp.com/reference/routing/routes/)
- servant: [the server tutorial](https://docs.servant.dev/en/latest/tutorial/Server.html)
- Dream: [the reference](https://camlworks.github.io/dream/),
  [the error example](https://github.com/camlworks/dream/tree/master/example/9-error)
- wisp: [the module's docs](https://wisp.hexdocs.pm/wisp.html),
  [the routing example](https://github.com/gleam-wisp/wisp/blob/main/examples/src/routing/app/web.gleam)
- Unison: [error handling with abilities](https://www.unison-lang.org/docs/fundamentals/abilities/error-handling/),
  [Unison Cloud's core concepts](https://www.unison.cloud/docs/core-concepts/)
- Lean: [ordering monad transformers](https://lean-lang.org/functional_programming_in_lean/Monad-Transformers/Ordering-Monad-Transformers/)
- Effekt: [effect handlers](https://effekt-lang.org/docs/concepts/effect-handlers) (nothing on order)
- Constant-time comparison: [Python's `hmac`](https://docs.python.org/3/library/hmac.html),
  [Go's `crypto/subtle`](https://pkg.go.dev/crypto/subtle)
