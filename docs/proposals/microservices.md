# A microservice in Stitchwort: what it would take

**Status:** a paper for a direction discussion (SW-7600, 23 December 2026,
Fable). Nothing is built and nothing here is a plan: it is for talking
through. Matt's question: "I'd like to see how Stitchwort might be used to
write a microservice ... what might we have to build, where might we start,
what are some good strict typed FP frameworks we might imitate".

**Read with [first-service.md](first-service.md)** (SW-7711, 23 Dec 2026),
which set the service papers side by side. Where they differed, the first
version takes one spelling; these are the orchestrator's choices for the first
version, easy to change, and not decisions of Matt's. Whether logging and
sign-in belong to the framework is undecided (D4181). Superseded here: §0's "a
server the *host* owns", §6.1's milestone B and "SQLite first" (D4174:
connections first, protocols in Stitchwort; the build order is
first-service.md §3). In §1.1's code, read `deriving Json` as the `@[json]`
mark over `Json.Codec`, `Http.stop` and `{Http.Stop}` as `Throw.throw` and
`{Throw ApiError}` (`Throw` is in std, SW-7705), `Http.Test.answers (inMemory
respond)` as `Http.answer routes request`, and `Config.fromEnvironment
Settings` as not in the first version (`Http.serve (port := 8080) routes`).
`main` is `{IO, Fail, Partial}`. [layered.sw](microservices/layered.sw) is
still the target for the layered shape.

Labels: **[run]** I ran it today with the release compiler; **[read]** from
this repository's code or docs; **[web]** looked up on 23 December 2026 on
the project's own pages (links in §5); **[memory]** a lookup's recollection
that the pages read didn't confirm; **[guess]** an estimate with no
measurement behind it. Sizes are agent time: hours of lane work.

## 0. The page that stands alone

**What you'd see.** A service is one function, `respond: Request → {Parcels,
Courier, Log} Response`, whose type lists what it may touch. Production
gives those abilities real handlers (Postgres, an HTTP client, JSON lines on
standard output); a test gives them fakes and compares responses, with no
network and no mocks library. A stand-in for this checks and runs today:
[microservices/parcels.sw](microservices/parcels.sw), 231 lines, two
routes, bearer-token auth, a validated weight that carries its proof, a
database and a courier behind abilities, typed errors turned into
responses, five tests. It checks and runs its tests in 0.7 s, and answers a
million requests in memory in 7 s, about 7 µs each **[run]**. About 90 of
those lines are a JSON type and HTTP types a library would own.

**What to build.** Three things nobody can write as a library today, then
libraries:

1. *A door to the host.* Every host operation is a compiler built-in: `IO`'s
   ten operations and `Files`' four, each wired by hand through four runners
   **[read]**. There are no sockets, clock, environment variables or foreign
   functions. A service needs either more built-ins or one general door.
2. *Bytes.* Input arrives as `List Nat` (`IO.readBytes`); there is no byte
   string type **[read]**.
3. *Deriving code from a type's shape* (JSON codecs, config readers, row
   decoders): backlog paper SW-3382 (deriving code from a type's shape).
   Without it every type's codec is written by hand, as in Elm.

After those: JSON, HTTP types and a router, a server, a clock, a database,
an HTTP client, logging. Concurrency is the big unknown, and the first
milestones don't need it decided.

**Where to start.** With no network at all: make the stand-in real as a
library (`Std.Json` with a parser, printer and codecs; `Http.Request`,
`Response`, a router, a test client), so `parcels.sw` shrinks to about a
page and runs in the playground too. About 20 to 30 lane-hours **[guess]**,
no new trusted code, and everything later needs it. Second, a server the
*host* owns (`stitchwort serve Parcels.respond`, a Rust HTTP library in the
runtime, TLS left to a proxy), ending in `curl`. Third, SQLite behind a
`Sql` ability. Only then choose a concurrency model, after a one-page
experiment (§6.3).

**Whom to imitate.**

| Take | From |
|---|---|
| The host owns the sockets and the loop; the application is functions | Roc's platforms, Unison Cloud |
| A handler is `Request → Response`, middleware is a function, tests call it directly | Gleam's Wisp |
| Services, storage and deployment as abilities; the same code local and deployed | Unison |
| Structured concurrency, cancellation by scope, authority passed as values | OCaml's Eio, Cats Effect's `Resource` |
| The protocol written in the language, I/O kept outside it | Lean 4's `Std.Http` (in its std since June 2026) |
| SQL checked against a real database at build time | Rust's sqlx, Gleam's Squirrel |
| Endpoints as data, giving docs and a client (later, if at all) | Scala's Tapir |
| Avoid: APIs as type-level programs; `F[_]` everywhere | Servant; http4s |

**The honest part.** Abilities and refined types are worth having here and
already work. Most of the rest of a service (TLS, HTTP parsing, Postgres,
password hashing) is better borrowed than proved, and proving it would be
showing off. The one proof I'd want to try is a security property over all
requests (§2).

## 1. What it would look like

### 1.1 As you'd want it to read

Everything marked `-- NEW` doesn't exist. Unmarked lines are today's syntax
and check in the stand-in (§1.2), give or take the library names.

```
namespace Parcels

import Std (Http, Json, Sql, Log, Config)                       -- NEW: all five libraries

type ParcelId = new Nat deriving Json, Sql.Value                -- NEW: deriving
type UserId = new Text deriving Json, Sql.Value

--| A weight a courier will take: over nothing, and at most 30 kg.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

def Weight.parse (grams: Nat): {Fail} Weight :=
  if h: 0 < grams ∧ grams ≤ 30000 then { grams, ok = h }
  else Fail.fail "a parcel weighs between 1 g and 30 kg, not ${grams} g"

instance Weight.instJson: Json Weight := Json.nat.refine Weight.parse (.grams)   -- NEW: a codec through a check

type Booking = { postcode: Text, grams: Weight } deriving Json                    -- NEW
type Parcel = { owner: UserId, postcode: Text, weight: Weight, pence: Nat } deriving Json, Sql.Row

-- What the service may touch

ability Parcels where
  insert: Parcel → {Parcels} ParcelId
  find: ParcelId → {Parcels} Option Parcel

ability Courier where
  quote: (Text, Weight) → {Courier} Result Nat Text

-- The endpoints. A `Caller` is made only by `authenticate`.

def book (caller: Caller) (booking: Booking): {Parcels, Courier, Log, Http.Stop} Http.Response :=
  let Ok pence := Courier.quote (booking.postcode, booking.grams)
    else why => Http.stop (Http.badGateway "the courier said: ${why}")            -- NEW: else that sees the rest
  let id := Parcels.insert { owner = caller.user, postcode = booking.postcode, weight = booking.grams, pence }
  Log.info "parcel booked" { id, pence }                                          -- NEW: a record as fields
  Http.created { id, pence }                                                      -- NEW: anonymous records

def show (caller: Caller) (id: ParcelId): {Parcels, Http.Stop} Http.Response :=
  let Some parcel := Parcels.find id else Http.stop Http.notFound
  if parcel.owner == caller.user then Http.ok parcel else Http.stop Http.notFound

def respond (request: Http.Request): {Parcels, Courier, Log, Auth} Http.Response :=
  Http.answering (() => match (request.method, request.path) with                 -- NEW: Stop becomes a response
    | (Get, ["health"]) => Http.ok "ok"
    | (Post, ["parcels"]) => book (authenticate request) (request.json Booking)   -- NEW: body decoded by type
    | (Get, ["parcels", id]) => show (authenticate request) (request.segment ParcelId id)
    | _ => Http.stop Http.notFound)

-- Production: each ability gets its real meaning

def Parcels.inSql (prog: () → {Parcels | e} a): {Sql | e} a :=
  handle prog() with
    | return result => result
    | Parcels.insert p, resume =>
      resume (Sql.one sql"insert into parcels (owner, postcode, grams, pence)
                          values (${p.owner}, ${p.postcode}, ${p.weight.grams}, ${p.pence}) returning id")   -- NEW
    | Parcels.find id, resume => resume (Sql.optional sql"select * from parcels where id = ${id}")

def Courier.overHttp (base: Text) (prog: () → {Courier | e} a): {Http.Client, Log | e} a :=
  handle prog() with
    | return result => result
    | Courier.quote parcel, resume =>
      let reply := Http.Client.post "${base}/quotes" (Json.encode parcel) (timeout := Seconds 2)   -- NEW
      resume (reply.flatMap (.json Quote) |> .map .pence)

type Settings = { port: Nat, database: Text, courier: Text, signingKey: Secret } deriving Config    -- NEW

def main(): {IO, Fail} () :=
  let settings := Config.fromEnvironment Settings                                 -- NEW: fails naming the variable
  Http.serve (port := settings.port) (request =>                                  -- NEW: the host owns the loop
    with Log.asJsonLines, Sql.pool settings.database, Parcels.inSql,              -- NEW: a flat handler stack
         Http.Client.real, Courier.overHttp settings.courier, Auth.jwt settings.signingKey
    respond request)

-- A test: the real `respond`, other handlers, no network

test "book a parcel, then read it back" :=
  Http.Test.answers (inMemory respond)                                            -- NEW: the test client
    [Http.Test.post "/parcels" (as := "ada") { postcode = "EH1 1AA", grams = 1200 }, Http.Test.get "/parcels/0" (as := "ada")]
    == [Http.created { id = 0, pence = 1200 }, Http.ok { postcode = "EH1 1AA", grams = 1200, pence = 1200 }]
```

Things to notice as a reader:

- `show`'s type says it can read parcels and stop with an error. It can't
  call the courier, log or reach the network, and no review is needed to
  know that.
- `book` receives a `Booking` whose weight is already known to be in range:
  the proof travelled from the JSON decoder. Nothing downstream re-checks.
- There is no dependency injection and no `F[_]`: `main` chooses meanings,
  the test chooses others.
- `main` is ordinary code. The accept loop, the threads and TLS are not in
  the program at all (§4, "who owns the socket").

### 1.2 What checks today

[microservices/parcels.sw](microservices/parcels.sw) is the same service
with the libraries written out by hand and no network. `stitchwort test
parcels.sw` runs five tests (book and read back; no token; someone else's
parcel; an elephant refused before the courier is asked; the courier's
refusal is a 502) and `stitchwort run parcels.sw` prints **[run]**:

```text
201 {"id":0,"pence":1200}
200 {"postcode":"EH1 1AA","grams":1200,"pence":1200}
404 {"error":"no such parcel"}
log: parcel booked {"id":0,"pence":1200}
```

What already works as you'd hope: abilities per dependency and handlers as
fakes; the endpoint rows; `Weight` with its proof field and `if h: … then`
handing the proof over; `type ParcelId = new Nat`; routing as a `match` on
`(method, path)` with list patterns; `let Some ("Bearer " ++ token) := … else
stop Unauthorized`; `==` on records and new types without writing instances;
record update in tests; `State` threading the fake world. Every error I hit
named its fix.

What was awkward, each a gap whatever is decided (§8 lists them as ticket
candidates):

| In the sample | Today | Wanted |
|---|---|---|
| The fake world | "a handler handles one ability" (`E-ABILITY`): three handlers, nested as thunks, each naming `State World` | one handler for several abilities, or a flat `with a, b, c` stack |
| `Courier.quote (postcode, weight), resume =>` | works (SW-7602): the argument may be a pattern that can't fail, and an operation takes one argument | patterns that can fail ([handler-clause-patterns.md](handler-clause-patterns.md), D4195) |
| `items.map Json.render` | `E-TERMINATION` on the nested type, also when eta-expanded; two list helpers written by hand | recursion through `map` (rules 1 and 2 of recursion-through-map.md, parked by D3611). JSON is the standard nested type: every function on it meets this |
| Typed errors | `Fail` carries only `Text`; a typed stop is an ability returning `Empty`, an `absurd` wrapper and a handler, by hand | `Throw e` in std |
| Codecs | `Parcel.toJson` and the field-by-field decode are by hand | deriving (SW-3382) |
| JSON text | no escaping, numbers are `Nat`, no parser: the sample's `Request` holds a `Json`, not text | the library |

### 1.3 The target: a controller over a service (Matt, 23 Dec 2026)

This is the straw-man architecture to refer back to while the pieces are
built: a foundation is worth building if it makes this sample shorter, or
more real. It is expected to change.

Matt builds services as a controller (routes, status codes, JSON) over a
service that knows nothing of HTTP, with structured error bodies, and likes
code being able to end a request by throwing an error that the framework maps
to a status. [microservices/layered.sw](microservices/layered.sw) is the
sample in that shape; it checks and runs today. `Throw e` is a declared
ability (12 lines a library would own); the service throws `ParcelError`, the
controller turns each into an API error with a status, code, message and
details, and one handler at the top writes the response. Two things a JVM
exception doesn't give: a service's type says it may throw, and what; and an
error added without a mapping is a compile error (`E-NONEXHAUSTIVE`).

Left open until the foundations exist (D4163): an error type for each
service, mapped to HTTP in its controller, as the sample does, or one for the
whole application, mapped once.

## 2. What's special here

| Offer | Verdict | Why |
|---|---|---|
| Abilities instead of dependency injection; the row as "what this endpoint touches" | **Worth having; works today** | The sample is the evidence. Unison is the only other language where a service reads this way. Scala gets there with ZIO layers or tagless final, at a cost in types every user pays |
| The same service against fakes, in tests and in the playground | **Worth having; cheap** | No test containers for the logic. A service you can poke in a browser tab is something nobody else has; the browser build can't open sockets, so it would always be the fakes there |
| Fault and interleaving tests by handler | **Worth trying; not tried** | A handler decides what `Courier.quote` means, so a test can fail every third call or hold a clock still. With `Each` (handlers that resume more than once) a test could try *every* placement of one failure. This is deterministic simulation testing for the price of a handler |
| A parsed request that carries its validity | **Worth having; works today** | `Weight` above. Other typed languages do it with private constructors; here the invariant is also usable in proofs and erased at run time |
| Every request handler terminates | **Worth having, modestly** | `respond` is total, so no request loops for ever by a bug in our code. It says nothing about a slow database. The runtime's step limit counts "between two operations" **[read: `crates/rt/src/shared.rs`]**, which is already a per-request runaway guard |
| Authorisation that can't be forgotten | **Split** | Taking a `Caller` argument is plain typing; F#, Rust and Gleam do the same. What only a prover can do is a theorem over *all* requests: "any request outside `/health` without a valid token is answered 401, and no parcel operation is performed". Handlers are folds over a tree of operations, so this is statable. Cost unknown; I'd spike it before claiming it |
| A router with no unreachable or overlapping route | **Free, if routes are a `match`** | The compiler already reports unreachable arms. Routes as data (for generated docs, as in Tapir) lose that and would need a decision procedure run at check time, which is also feasible |
| JSON printer and parser proved to round-trip | **Worth having for the library, once** | `parse (render j) = Some j` is a real guarantee users inherit. The formatter proofs show the cost is weeks, not days. Per-type codec round-trips are worth having only if deriving produces the proof with the codec |
| A proved HTTP/1.1 parser, a proved Postgres protocol | **Showing off** | Mature, fuzzed implementations exist; the bugs that hurt are in semantics we wouldn't be stating |
| Proved cost bounds on an endpoint | **Showing off for now** | We have cost bounds for pure code; I/O dominates a request |

## 3. What we have and lack

Checked in the code today unless marked.

| Need | Today |
|---|---|
| Host operations | `ability IO` (print, readLine, readAll, console, keysMode, readBytes, write, randomSeed, args, printError) and `ability Files` (read, write, list, info). Both are built into the compiler. One `IO` operation, `randomSeed`, appears in about a dozen source files: the registry in `crates/core`, the reference runner in `crates/driver`, lowering, optimiser, primitives and runner in `crates/rt`, `crates/js`, `crates/web`, plus `IO.simulate` |
| Foreign functions | None. The `extern "C"` in `crates/rt/src/native_abi.rs` is the runtime's own interface to compiled code, not something a program can use |
| Network, clock, dates, environment variables, JSON, UUIDs, crypto | None. On the board: SW-3361 (a clock ability, paper, backlog) and SW-3382 (deriving from a type's shape, paper, backlog). I found no ticket for sockets, HTTP, JSON or packages |
| Bytes and text | `IO.readBytes` gives `List Nat`; `Char.utf8` encodes; text input must be valid UTF-8 (`RunError::InvalidUtf8`). No byte-string type. `Std.Array` exists |
| Libraries that help | `Parse` (parser combinators with proofs), `Text` (prefix patterns, split, join), `Map`, `Set`, `State`, `Fail`, `Emit`, `Each`, `Stream`, `Random` (SplitMix64, not for cryptography), `Float`, `Rat`, `Int`, `Args` (command lines), `ExitStatus` |
| Concurrency | None for programs. Values are counted with `Rc`, not atomically (`crates/rt/src/value.rs`), so a value can't be shared between threads as things stand |
| Packages | A project is a folder with `stitchwort.yaml`, whose only keys are `sources`, `audit`, `check` and `lint`. No dependency key, registry or lock file. (`docs/publishing.md` is about publishing the playground, not packages.) Whether `sources` may name a folder outside the project I didn't test |
| Executables | `stitchwort build` writes a self-contained native executable linked with the system C compiler; `--optimize` uses clang. `build --js` exports functions to JavaScript with TypeScript types, and its `@[js.name]`, `@[js.tag]`, `@[js.optional]` attributes are already a record-to-JSON-shape mapping, though only at that boundary |
| A long-running loop | Must be `Partial`, and "a handler still can't go around partial code" (guide, chapter 8). So a server loop written in Stitchwort can't sit under the application's handlers; handlers would go inside the loop, per request. A host-owned loop avoids the question |
| Limits | 16 million pending calls native, 2 million on the machine; steps counted between operations; output capped only for live runs. A resource error ends the run with exit 2; a real stack overflow exits at once (SW-5129 notes exit 4). Nothing catches a failure in one request and carries on |
| Memory over months | Reference counting, immutable data, so no collector pauses and no cycles to leak. Unmeasured over a long run; the runtime's own caches (cells, code) aren't audited for growth. No memory limit (memory-limit.md is a proposal) |
| Signals, shutdown | `crates/host/src/interrupt.rs` cleans up `build`'s temporary files; Ctrl-C ends a program (D1248) and buffered output is flushed (SW-1635). No way for a program to learn of a signal and finish its work |
| Configuration, exit | `IO.args` and `Std.Args`; `main` may return an `ExitStatus`. No environment variables |
| Speed | Rows with several abilities run through the run-time effect machinery: 10,000 to 20,000 instructions per `State` step against 183 for the plain loop (open-row-handlers.md, measured on a `State` loop; the planned work reaches `IO` only at a late stage). For a service that is not the bottleneck: the sample's request crosses five handlers and costs about 7 µs all told **[run, Cranelift build, busy machine]**, against hundreds of microseconds for one database round trip **[guess]**. It would matter for a JSON parser written with `Parse` over `State` |

Not read for this paper: `docs/research/*.md` and `games/rogue` beyond its
file list.

## 4. The foundations, in layers

"Kind" is language (L), runtime (R) or library (Lib). Sizes are lane-hours
and all **[guess]**, scaled from this repository's record that lanes finish
in about a third of their estimates.

| # | Layer | Main choice, with my lean first | Kind | Needs | Size | Also helps |
|---|---|---|---|---|---|---|
| 1 | Door to the host | **A general way to declare a host-performed ability** vs a built-in per feature. See below | L, R | a design note | 3 paper + 15 to 30 | clock, env, files, terminal, anything later |
| 2 | Bytes | An opaque `Bytes` over the runtime's buffer, with `List Nat` views for proofs | R, Lib | none | 8 to 12 | files, hashing, parsers |
| 3 | Deriving | SW-3382's paper first: macros, or a derived description of a type's fields | L | a design note | 3 paper + 10 to 25 | `Show`, `Args`, config, SQL rows |
| 4 | JSON | `Json` value, parser over `Parse`, printer, `Json a` codec interface, hand-written codecs first. Numbers as `Rat` or `Int` plus `Float`: a choice | Lib | (3 for comfort) | 8 to 12; round-trip proof 15 to 40 more | the JS export boundary, config, tools |
| 5 | HTTP types, router, test client | Routes as a `match` first; routes as data later if docs are wanted | Lib | 4 | 6 to 10 | none |
| 6 | Serving | **Host-owned server, a Rust library in the runtime**, behind a proxy for TLS; vs sockets as operations and HTTP/1.1 in Stitchwort over `Parse` | R (or Lib) | 1 or a built-in, 2 | 10 to 20; ours 25 to 40 | none |
| 7 | Concurrency | **Shared-nothing workers first**, then suspended requests on an event loop; §4.2 | R, L | 6 | 10 to 20 workers; 30 to 60 event loop | parallel `stitchwort test`, AoC |
| 8 | Time, ids, randomness | `Clock` ability (SW-3361), instants and durations as new types, calendar dates later; UUIDs from the host's entropy | R, Lib | 1 | 4 to 8; dates 10+ | tools, logs |
| 9 | Database | **SQLite first, bundled**, then Postgres through a Rust driver; a Postgres protocol in Stitchwort only as a later exercise | R, Lib | 1, 2 | 8 to 15 SQLite; 15 to 25 Postgres | any stateful tool |
| 10 | Typed queries | Row codecs first (skunk, Caqti); checking SQL against a schema later (sqlx, Squirrel) | Lib, tool | 3, 9 | 6 to 10; checking 15 to 30 | none |
| 11 | HTTP client | A host operation over a Rust client, with TLS | R, Lib | 1, 2, 4 | 6 to 10 | scripts, AoC input fetch |
| 12 | Logs, metrics, traces | `Log` ability with JSON lines; a request id carried by handler; metrics and OpenTelemetry later | Lib | 4, 8 | 4 to 6; telemetry 15+ | tools |
| 13 | Auth | Bearer tokens and HMAC-signed JWTs through host crypto; password hashing from a host library. **Never our own cryptography** | R, Lib | 1, 2, 4, 8 | 8 to 12 | none |
| 14 | Configuration | Environment variables as an operation; a record reader by deriving | R, Lib | 1, 3 | 3 to 5 | every tool |
| 15 | Testing | `Http.Test`, fakes in std for each ability, fault handlers | Lib | 5 | 4 to 8 | none |
| 16 | Operations | Catch a failed request and carry on; graceful shutdown; a memory ceiling; a soak test | R | 6 | 10 to 20 | the language server |

A demo-grade service (layers 2, 4, 5, 6 as a built-in, 8, 9 SQLite, 12, 14,
15, hand-written codecs) is about 60 to 100 lane-hours **[guess]**. A
service you'd leave running, with deriving, the general door, Postgres, the
client, auth, concurrency and operations, is 200 to 350 **[guess]**, and the
figure is soft because layers 1, 3 and 7 are designs not yet written.

### 4.1 Write it, bind it, or leave it out

| Thing | Recommendation | Trust added | Effect on executables, browser, licences |
|---|---|---|---|
| JSON | Write it | none | runs everywhere, including the playground |
| Router, middleware, test client | Write it | none | same |
| HTTP/1.1 parsing and serving | Bind (hyper, or a small parser crate under our own loop); revisit writing it once `Parse` is fast over bytes | a Rust HTTP stack | hyper is MIT **[web]**. The runtime is linked into users' executables, so this must be a feature a program opts into, or every hello-world carries a server. Not in the browser |
| TLS | Leave out: sit behind a proxy, as Roc's web server platform does **[web]**. For the client, bind rustls | rustls and a crypto provider | rustls is Apache-2.0, ISC or MIT; `ring` is Apache-2.0 and ISC; aws-lc-rs has a longer list of permissive licences and a C build **[web]**. All permissive, none copyleft |
| Database | Bind SQLite, then a Postgres driver | SQLite; the driver | SQLite is public domain; rusqlite is MIT and can compile SQLite in ("bundled"), so the executable stays self-contained **[web]**. Not in the browser, where the fake handler runs |
| Postgres protocol in Stitchwort | Leave out for now | (none if written) | skunk does this in Scala and pgx in OCaml (archived) **[web]**; whole-library sizes are 840 KB and 138 KB of source, so it is not small. A bare client being a few hundred lines is **[memory]** |
| Cryptography, password hashing | Bind, always | the library | timing-safe code can't be written in a language with no control over evaluation |
| Clock, environment, entropy | Bind (the Rust standard library) | negligible | browser has its own versions |
| Dates and time zones | Write instants and durations; bind or postpone zones | a tz database if bound | |
| Metrics, tracing protocols | Leave out until wanted | | |

### 4.2 Concurrency, the big one

What a service needs: many requests in flight, most of them waiting on a
database or another service; a time limit on each; cancelling work when the
client goes away; sometimes two outgoing calls at once.

| Model | What it is | Meets our runtime how | Cost |
|---|---|---|---|
| A. One request at a time | The host reads a request, runs `respond`, writes the answer | Works today | none; fine for a demo and behind a queueing proxy, useless when one database call is slow |
| B. Shared-nothing workers | N threads (or processes), each with its own copy of the runtime and its own values; requests and responses cross as bytes | `Rc` stays as it is; in-place updates stay sound because nothing is shared; a crash or a runaway request is one worker's | 10 to 20 h **[guess]**. No in-process shared state: caches and rate limits live in the host or the database. One thread per waiting request |
| C. Suspended requests on an event loop | A request that performs an operation is parked as a value until the reply arrives; one thread carries thousands | An operation already hands the runner "the rest of the computation" as a value: that is how abilities are compiled, and the step limit already counts between operations **[read]**. So parking a request needs no new stacks. Unknown: what parking costs in native code, and memory per parked request | 30 to 60 h **[guess]** |
| D. Shared-memory threads with atomic counts | Values move between threads | Needs atomic reference counts, or Lean's scheme: counts are plain until a value is handed to another thread, then everything reachable is marked shared **[web]**. Costs every program something, and in-place update needs the "unique" test to be thread-aware | large, and it touches the core of the runtime; not recommended before a need shows |

B then C is my lean: B+C together is the shape of Erlang's and Roc's
servers, and it never requires D.

Three things to settle whichever is chosen:

- **Handlers that resume more than once.** OCaml 5 forbids it outright:
  continuations are one-shot and a second resume raises
  `Continuation_already_resumed` **[web]**. We allow it (`Each`), and a
  continuation resumed twice across a database call performs the call
  twice. That is a meaning, not a crash, since our continuations are
  immutable values. But anything with a lifetime (a transaction, a
  connection, a lock) must be a *scope* (`Sql.transaction (() => …)`), never
  a pair of open and close operations, and a multi-shot handler outside such
  a scope should probably be a type error. Design work, small but subtle.
- **Structured concurrency.** "Do these two calls at once" should be one
  operation that takes both thunks and returns both results (Eio's
  `Fiber.both`, which cancels the sibling if one fails **[web]**), not a
  `fork` that returns a handle. It keeps cancellation tree-shaped and needs
  no shared memory under model C.
- **Cancellation and time limits.** Under C a parked request is a value, so
  cancelling is dropping it; release of what it held has to come from the
  scopes above. Cats Effect's `Resource` is the model to read **[web]**.

## 5. What to imitate

Looked up on 23 December 2026 unless marked **[memory]**. Versions show the
project is alive, not a recommendation of that version.

**Strict, typed, functional**

- **Unison** ([unison](https://github.com/unisonweb/unison),
  [unison.cloud](https://www.unison.cloud/); language MIT). The nearest
  relative: abilities, and a cloud where a service is a function, deployed
  by a call (`deployHttp`), with typed transactional storage (`Table`,
  `Cell`) and a `Remote` ability for distributed work. *Take:* services,
  storage and deployment as abilities; one code path local and deployed.
  *Avoid:* tying the framework to one hosted platform. Couldn't verify:
  whether the cloud is closed source (I believe so), the local interpreter's
  name, and the routing library's details.
- **Roc** ([roc-lang.org](https://www.roc-lang.org/),
  [basic-webserver](https://github.com/roc-lang/basic-webserver), UPL-1.0).
  The host owns all I/O; its web server platform is Rust on hyper and
  tokio, and the application exposes `init!`, `respond!` and `shutdown!`.
  No TLS (a proxy is expected), and a crash in the application takes the
  server down. *Take:* the split, which fits a language whose runtime is
  already Rust, and suits proofs: the application stays total. *Avoid:* its
  crash behaviour, and one platform per program, which our abilities don't
  need. Roc is at 0.1; that its compiler rewrite is finished I read only
  second hand.
- **Gleam** ([gleam.run](https://gleam.run/),
  [Wisp](https://github.com/gleam-wisp/wisp), Mist,
  [pog](https://github.com/lpil/pog); Apache-2.0; Gleam 1.19). A handler is
  a function from request to response taking a context; middleware is a
  function whose last argument is the next handler, written with `use`;
  Squirrel types `.sql` files against a live Postgres and generates
  decoders; pog wraps an Erlang driver instead of rewriting it. *Take:* the
  size of the API (it is tiny), tests that call the handler, binding the
  driver. *Avoid:* nothing much; decoders by hand are its known chore.
- **OCaml** ([Eio](https://github.com/ocaml-multicore/eio), ISC;
  [Dream](https://github.com/camlworks/dream), MIT, 2.0.0 this month;
  [Caqti](https://github.com/paurkedal/ocaml-caqti), LGPL with a linking
  exception). Eio is direct-style I/O on effect handlers: switches group
  fibers and release resources, and authority is passed in as a value from
  `main`, not ambient. Dream is one flat module: `Dream.run @@ Dream.logger
  @@ Dream.router […]`. Caqti pairs SQL text with typed parameter and row
  descriptions and a multiplicity (one, zero-or-one, many) without parsing
  the SQL. *Take:* switches; capabilities (for us, the row is the
  capability); Caqti's multiplicities. *Avoid:* Dream's promise style, which
  we don't need.
- **Scala** ([http4s](https://github.com/http4s/http4s),
  [Tapir](https://github.com/softwaremill/tapir),
  [ZIO HTTP](https://github.com/zio/zio-http),
  [Cats Effect](https://github.com/typelevel/cats-effect), all Apache-2.0;
  [doobie](https://github.com/typelevel/doobie) and
  [skunk](https://github.com/typelevel/skunk), MIT). http4s: routes as a
  partial function over requests, which is our `match`. Tapir: an endpoint
  is a value describing inputs and outputs, from which a server, a client
  and OpenAPI docs come. Cats Effect: fibers, cancellation and `Resource`.
  skunk: Postgres's own protocol, queries typed by explicit codecs. doobie:
  queries as values run by a transactor, checked against a database in
  tests. *Take:* Tapir's idea if we ever want docs; `Resource`; skunk's
  codecs. *Avoid:* `F[_]` and stacked monads in user code, which abilities
  replace; a 1.0 that never arrives (http4s is on 0.23, doobie on a release
  candidate).
- **F#** ([Giraffe](https://github.com/giraffe-fsharp/Giraffe),
  [Falco](https://github.com/falcoframework/Falco), Apache-2.0). Handlers
  composed with `>=>` inside `choose […]`, on top of ASP.NET Core. *Take:*
  proof that a thin functional layer over an industrial server is enough.
  *Avoid:* handlers that mutate a context object.
- **Lean 4** ([Std.Http](https://lean-lang.org/doc/api/Std/Http.html)).
  The closest peer as a prover: HTTP data types arrived in 4.30 (May 2026)
  and an HTTP/1.1 server with async over libuv in 4.31 (June 2026). The
  protocol is written in Lean with the I/O kept outside it. I saw no client
  or TLS on that page. *Take:* that split, and its reference-counting scheme
  for threads if we ever need model D. Their choice to write the protocol in
  the language is the counter-argument to my lean in layer 6.
- **Koka and Effekt** ([Koka](https://github.com/koka-lang/koka), 3.2.9;
  [Effekt](https://effekt-lang.org/), MIT). A caution more than a model:
  both have fine effect handlers and thin I/O. Koka's README still lists
  porting `std/async` to libuv as to do and calls itself a research
  language; Effekt has TCP in `io/network` and I found no HTTP library in
  either. *Take:* Koka's `finally` and linear-effect ideas for resources
  **[memory]**. *Avoid:* arriving where they are, with handlers and nothing
  to run on them.

**Others, for one idea each**

- **Rust** ([axum](https://github.com/tokio-rs/axum),
  [tower](https://github.com/tower-rs/tower),
  [sqlx](https://github.com/launchbadge/sqlx),
  [hyper](https://github.com/hyperium/hyper)). axum: a handler's argument
  types say what to extract (`Json<T>` parses the body). tower: one
  interface, request to response, for every layer. sqlx: SQL checked at
  compile time against a development database, with an offline cache.
  *Take:* extraction by type (our `request.json Booking`), and sqlx's check
  as a `stitchwort` command. hyper is what we'd bind; its C interface is
  unstable and seems client-only, which doesn't matter from Rust.
- **Haskell's Servant**
  ([servant](https://github.com/haskell-servant/servant), BSD-3). The whole
  API as one type. *Take:* the goal (server, client and docs from one
  description). *Avoid:* the means; with dependent types an API description
  can be an ordinary value, which is Tapir's shape.
- **Elm** ([elm/json](https://github.com/elm/json), BSD-3). Decoders as
  values combined by hand. *Take:* as the layer deriving generates, so a
  hand-written decoder is always possible and error messages name the path.
  *Avoid:* making users write every one.

## 6. Where to start

### 6.1 Four first milestones

| | Milestone | Ends in | Teaches | Size [guess] | Leaves open |
|---|---|---|---|---|---|
| A | **The service in memory.** `Std.Json` (value, parser, printer, codec interface, hand-written codecs), HTTP types, a router, a test client, fakes | `parcels.sw` at about 100 lines, its tests, and the same service answering in the playground | what the language lacks for this kind of code (§1.2's table, with real pressure on deriving); `Parse` on a real grammar | 20 to 30 h | everything about the host |
| B | **A server behind a proxy.** `stitchwort serve Parcels.respond`: the host owns a listener, one request at a time | `curl localhost:8080/health` | how a host ability is added, bytes, a request's real cost, failure of one request | 10 to 20 h after A | concurrency, the general door |
| C | **Stitchwort all the way down.** Sockets as `IO` operations, HTTP/1.1 parsed by `Parse` | the same `curl`, from a program with its own accept loop | bytes and parser speed, `Partial` loops under handlers | 25 to 40 h | the same, plus who maintains an HTTP implementation |
| D | **A thin slice to SQLite.** Minimal A and B plus a `Sql` ability over bundled SQLite | a service that keeps data across restarts | the whole path once, shallowly | 40 to 60 h | depth everywhere |

**Recommended: A.** It adds no trusted code, every other milestone needs
it, it is useful on its own (JSON for tools and the JavaScript boundary),
and it is where the language questions are: deriving, handlers over several
abilities, recursion over nested types. D is tempting but would settle the
host design by accident. C is the one I'd argue against as a start, though
Lean chose it.

**Then B**, as a built-in to begin with, since one more built-in is cheap
and teaches what the general door must carry. **Then SQLite** (layer 9) and
a clock, which makes a real small service. The door (layer 1) and deriving
(layer 3) get design papers alongside A, since each stops for decisions.

### 6.2 What would tell us to stop

- After A, the sample is still well over a page, or needs workarounds on
  most lines: the language work comes first, and the service waits.
- Deriving turns out to need a macro system: that is a language project of
  its own, to be weighed as one.
- In B, a request costs over about 50 µs of our own time, or memory grows
  across a million requests: runtime work before features.
- Nobody wants to write the second service.

### 6.3 Before choosing a concurrency model

What we'd want to know: what it costs to park a request at an operation and
resume it, in native code; how much memory a parked request holds; whether
many parked requests can share one runtime; and whether shared-nothing
workers start quickly (each evaluates the program's constants).

The cheapest experiment needs no network and no compiler change: a
scheduler written in Stitchwort as a handler. It takes a list of requests,
runs each `respond` until it performs `Courier.quote`, keeps the
continuation in a queue, and resumes them in another order. A page of code.
It shows the semantics (including what a multi-shot handler does across a
parked call), and its timing against the sequential 7 µs is the cost of
parking, measured on the machinery we have. If parking costs microseconds,
model C is mostly host plumbing; if it costs far more, the open-row work
comes first.

## 7. Questions that are Matt's

1. **Who owns the socket?** The host (the application is `respond`, the
   runtime's Rust owns the listener, threads and later TLS) or Stitchwort
   (sockets as operations, HTTP written and perhaps proved in the
   language). *Recommend the host.* Cost: a Rust HTTP stack becomes trusted
   and is linked into services' executables; HTTP isn't "ours". It keeps the
   other road open, since `respond` is the same either way.
2. **Start with milestone A, the service in memory?** *Recommend yes.*
   Cost: 20 to 30 lane-hours and nothing to `curl` at the end of it.
3. **One general door to the host, or built-ins as needed?** A way for a
   library to declare an ability the host performs (which is a foreign
   function interface, and every use is trusted code), or each of network,
   clock, SQL and the rest wired into the compiler. *Recommend a design
   paper on the door now, and built-ins until it is decided.* Cost: a paper
   (about 3 h), then a language decision with soundness and trust in it.
4. **Schedule the deriving paper (SW-3382) now?** The sample reads well
   only with derived codecs, and the answer shapes `Std.Json`. *Recommend
   yes, beside A.* Cost: a paper, and probably a sizeable language feature
   after it.
5. **A demonstration, or something to leave running?** A demo needs neither
   concurrency beyond workers, TLS, Postgres nor operations work, and is
   about 60 to 100 lane-hours; the real thing is several times that and
   changes the runtime. *Recommend aiming at the demo through SQLite and
   deciding again there.* Cost of the recommendation: some choices (workers,
   SQLite) may be redone.

## 8. Gaps worth tickets whatever is decided

From writing the sample **[run]**:

1. A handler handles one ability, so a fake for three abilities is three
   nested handlers; there is no flat way to stack handlers.
2. A handler clause's argument can't be a pattern, and an operation takes
   one argument, so `quote (postcode, weight)` is taken apart on the next
   line.
3. Recursion through `map` on a nested type (`List Json` inside `Json`) is
   `E-TERMINATION`; it needs hand-written helpers per container.
4. No typed failure in std: `Fail` carries `Text`. A `Throw e` ability with
   `toResult` would replace about ten lines of the sample.
5. `lint --fix=let-else` reported "no fix for the code written here" on a
   two-level `match` that rewrites cleanly by hand.
6. `(xs.map f).join ','` isn't found (`Text.join` takes the list first); the
   note explains it, but a `List Text` dot-call would read better.
7. No way to state a test's handler stack once and reuse it across tests
   other than a helper like the sample's `answers`.

## 9. What I couldn't verify

- Our side: the default step limit for a run (only that it counts between
  operations); whether the runtime's caches grow in a long run; whether
  `stitchwort.yaml`'s `sources` can reach outside a project; how
  `crates/standalone` links the runtime, and so what a server library would
  add to an executable's size. The 7 µs figure is one run on a loaded
  machine, with the Cranelift build, of a probe that keeps every response
  (its memory grew to 1 GB at a million requests for that reason, which
  says nothing about leaks).
- Their side: Unison Cloud's licence and local runner; Koka's licence
  (Apache-2.0 **[memory]**); the licences of the Gleam, Roc and Lean
  compilers themselves; Roc's rewrite status at first hand; Falco's current
  stable version; whether hyper's C interface can serve; any published size
  for a minimal Postgres client; how Koka and Unison treat a continuation
  that crosses a fork.
- The estimates in §4 and §6 are guesses throughout.
