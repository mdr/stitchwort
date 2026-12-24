# A service that calls another: the page (SW-7771)

24 December 2026. The full design is [http-client.md](http-client.md). Nothing here is built except where it says so.

**What you get.** A service asks another a question in one typed line, with a time limit it can't forget. Its tests need no network: the other service's own routes answer in memory. When the other side is down, slow or talking nonsense, one request fails with the reason in the log, and the service carries on. About two hours of agent time for plain `http://`.

## The program

The parcel service keeps quotes in PostgreSQL and asks the address service which zone a postcode is in.

```
ability Zones where
  find: Postcode → {Zones} Option Zone

def quoted (ask: Ask): {Zones, Sql Book, Fail, Throw ApiError} Response := match Zones.find ask.postcode with
  | None => Http.refuse Status.unprocessable "unknown_postcode" "we don't deliver there"
  | Some zone => … (save ask.postcode zone).save …                -- chapter 14, unchanged

def Zones.overHttp (addresses: Http.Origin) (prog: () → {Zones, Fail | e} a): {Http.Client, Fail | e} a :=
  handle prog() with
    | return result => result
    | Zones.find postcode, resume =>
      match Addresses.zone.call addresses postcode with           -- NEW: the typed call
        | Ok zone => resume (Some zone)
        | Err Unaddressed | Err (Refused _ (Some "no_such_postcode")) => resume None
        | Err problem => problem.fail addresses                   -- NEW: a 500, the reason in the log

def main(): {IO, Fail, Partial} () := Net.real (() => Entropy.system (() => Clock.real (() => Env.real (() =>
  let addresses := Http.Origin.fromEnv "ADDRESSES_URL"            -- NEW
  Sql.overPostgres settings Schema.current (tables := Tables.all) (() =>
    Http.Client.overNet (() =>                                    -- NEW: beside the database, the same way
      Http.serveWith (request => Zones.overHttp addresses (() => respond request))))))))
```

The handlers say `Zones`, not HTTP. `main` names the outside once, the client just as the database is named. All but the lines marked NEW checks and runs today, with a 20-line stand-in for the client ([with-database.sw](http-client/with-database.sw)).

## Its test

```
--| The answer's status, and the prices of the quotes saved.
def served (other: Http.Request → Response) (request: Request): (Nat, List Nat) :=
  let (book, response) := Sql.onModel empty Kept (() =>
    Http.Client.answeredBy other (() => Http.answer overHttp request))
  (response.status.code, book.quotes.map .pence)

test "a quote is saved from what the address service said" := served Addresses.routes.answer (ask "IV27 4AA") == (201, [500])
```

The database is the model and the address service is its own route list, both in memory; `Http.Client.failing (NotSent "Refused")` plays an outage. These pass today on the stand-in.

## What the author is told

| The other side | The caller gets | The log would say |
|---|---|---|
| is down | 500 at once | `500 POST /quotes: addresses:8080: not sent: Refused` |
| is slow | 500 after the call's limit (5 s unless the call says) | `…: no answer: nothing in 5s` |
| answers nonsense | 500 | `…: an answer we don't read: no status line`, or `not the answer promised: zone: expected a number` |
| says no | whatever the handler decides | nothing: it is a value, with the other side's `code` to match on |

The compiler says two more things, both today:

- **A call inside a transaction doesn't compile.** A transaction may be run again, so its body may only ask the database: "this may perform `Zones`, which isn't allowed here … perform `Zones` before or after the call" ([in-transaction.sw.txt](http-client/in-transaction.sw.txt)). So running a transaction again never repeats a call.
- **Read, call, then write gets the existing warning** `L-SPLIT-TRANSACTION`: what was read may have changed while the other service was asked. The cure is to read again in the transaction that writes.

Nobody is told one thing: while a handler waits for the other service, this one serves nobody else. Hence a limit of 5 seconds that can't be left out.

## What can be proved, and what can't

**Proved today:** "whatever the address service answers, no saved quote is free" ([any-answer.sw](http-client/any-answer.sw), two theorems, 13 lines of proof, on the database library's `Sql.keeps`). The theorem is about every possible answer, not a test's three.

**Can't be proved:** that the deployed address service is the one the tests used; anything about time or the network; that a call happened once; that a database write and a call both happened or neither. The guide will say: call first, write last, and make the call safe to repeat.

## What changed from the December design

The database was built since, and answered the same questions its own way. Where the two differed without a reason I took the database's: a failed call is a `Fail` (logged, a 500; a 503 if SW-8300 lands a way to say so), where the old design had every author write a function from failures to statuses; and there are no retries at first, as the database's handler connects once and doesn't loop.

## The first stage, and its cost

Plain `http://`, one connection a call: three lanes and a review, about 2 hours of agent time. The first lane (40 min, no network) already gives the typed call and the tests above. The figures come from the database's actual times (`Net.connect` 42 min, the Postgres protocol 30, the connection 22, the ability 34 a stage); expect as much again in fixes once a newcomer tries it, as the database had. `Net.connect`, which the design counted as a stage, is built.

## Left out

`https://` (below). Keeping connections open, which buys nothing until the server keeps them too. Redirects, compressed answers and answers that don't say where they end are refused (D4179). Retries, circuit breakers, HTTP/2, cookies. Concurrency: one request at a time.

## Two questions

**https.** *Problem:* a public API (payments, postcodes) can only be called over TLS, and most hosted PostgreSQL requires it too (Amazon's default since version 15, Azure, Neon), so today neither can be used without a proxy beside the service. *Change:* `Net.connect` gains a secure form, done by rustls, a Rust TLS library, inside the runtime; certificates checked against the machine's list, with no switch to turn checking off. *Effect:* `https://` origins work on a laptop and in a container, and the same lane opens hosted databases. *Costs:* cryptography we trust and didn't write, in every executable (its usual provider is a C library); a bigger runtime, not yet measured; a rebuild at each security fix; about 45 minutes to measure, then 1 to 2 hours to build. The machine itself offers nothing better: Apple calls its own old TLS library legacy, and Linux ships none (sources: the design's §7.2). **Recommend yes**, started beside the first lane, since it touches other code. If no: `http://` only, and a proxy for everything public.

**One definition for both sides of an API.** *Problem:* a route knows its address and what it reads, but not what it answers with, so the caller is told the answer's type separately and the two can drift. *Change:* `Http.Endpoint`, a value both the route and the call are made from (`Addresses.zone` above). *Effect:* a changed field breaks the build of whichever side hasn't followed. *Cost:* about 20 minutes inside the first lane; `Route.on` stays. **Recommend yes.** If no: the call takes a path and a type, and agreement is by tests.
