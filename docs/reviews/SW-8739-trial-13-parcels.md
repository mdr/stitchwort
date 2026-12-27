# Trial 13: a shop's parcels, kept in step with Sendcloud

27 December 2026, SW-8739. A newcomer's program: it reads a carrier's changed parcels into PostgreSQL, keeps the shop's own notes beside them, and serves both to the shop's other program. The minutes are an agent's. They compare the parts with each other and don't say how long a person needs.

## The verdict

I would put it in front of a small shop on an internal network, with a TLS proxy beside it, after one try against the real carrier. I have only run it against a pretend one. What stops me from going further:

- **No `https`** (chapter 16 says so). The proxy has to be set up and trusted.
- **Nobody signs in to my service.** Whoever reaches the port can read parcels and write notes. I left this out; the brief didn't ask for it.
- **`POST /sync` answers when the sync is over.** A long first sync keeps the caller, and I expect other requests, waiting. I didn't measure that.
- A sync stops at 1000 pages, and a change that keeps the same `updated_at` is ignored.

Everything asked for works. The theorem about notes is about the handlers, not about raw requests, and the theorem about syncing twice is about the saves of a page, not the whole sync. Both gaps are described below.

## The carrier's pages

[Sendcloud's API v3](https://sendcloud.dev/llms.txt); the index says not to write new code for v2.

| What | Page |
|---|---|
| Signing in: `POST https://account.sendcloud.com/oauth2/token`, HTTP Basic, `grant_type=client_credentials&scope=api`, `expires_in` 3599 | [token](https://sendcloud.dev/api/v3/oauth2/token.md), [authentication](https://sendcloud.dev/docs/getting-started/authentication.md) |
| Changed shipments: `updated_after`, `page_size` 1 to 100, `cursor`; the JSON; the errors | [retrieve shipments](https://sendcloud.dev/api/v3/shipments/retrieve-shipments.md) |
| The next page is in the `Link` header | [pagination](https://sendcloud.dev/api/v3/pagination.md) |
| Note the time at the start, ask again with a minute's overlap, keep the time only when every page is in | [keep your system in sync](https://sendcloud.dev/docs/shipments/keep-your-system-in-sync.md) |
| 1000 reads a minute, then 429 | [rate limits](https://sendcloud.dev/docs/getting-started/rate-limits.md) |
| Status words | [parcel statuses](https://sendcloud.dev/api/v3/parcel-statuses/retrieve-a-list-of-parcel-statuses.md) |

Two gaps in the pages. The full list of status words comes only from a live call, so I named the four I found (`READY_TO_SEND`, `ANNOUNCED`, `CANCELLED`, `ANNOUNCING`) and keep any other as it came. And the pagination page's example address lacks the `/api` that the reference has.

## Times and lines

| Part | Clock | Lines |
|---|---|---|
| Reading the guide and the carrier's pages, design | 01:07 to 01:13 | |
| Carrier: types, sign-in, paging | 01:13 to 01:15, with the next three | 110 |
| Store, schema (54 generated), migration | | 64 + 54 + 9 + 24 |
| Sync | | 86 |
| Endpoints, service, worker, the shop's client | | 52 + 125 + 43 |
| Tests on fakes: 13, all pass | 01:15 to 01:17, one added at 01:53 | 200 |
| Theorem: no note is lost | 01:17 to 01:45, sockets in between | 218 |
| Theorem: the same page twice | 01:45 to 01:52 | 270 |
| Run over sockets, twice | 01:35 to 01:37, 01:53 | 37 of Python |

Reading, the program and its first tests took 10 minutes, the proofs about 33. The proofs are 488 lines, the program 489 without the generated schema and the migration.

## The run over sockets

The pretend carrier's log, PostgreSQL 18.7 behind the service and the worker:

```
01:53:04 token 1
01:53:04 200 page_size=100
01:53:04 401, token ran out page_size=100&cursor=cD0yNTM1NDIyODI%3D
01:53:04 token 2
01:53:04 429 page_size=100&cursor=cD0yNTM1NDIyODI%3D
01:53:09 hang up page_size=100&cursor=cD0yNTM1NDIyODI%3D
01:53:13 200 page_size=100
01:53:13 200 page_size=100&cursor=cD0yNTM1NDIyODI%3D
```

And the worker's:

```
sync: broke off, 2 saved: GET http://127.0.0.1:55441/api/v3/shipments?page_size=***&cursor=***: no answer: the other side closed the connection without answering
sync: passed over parcel 3: CantHold "parcels" "number": a text with the character U+0000, which no database's text can hold
sync: 1 saved
```

The page before the hang-up was kept, and the next sync began from the same place. Then the shop's program wrote a note, the carrier cancelled that parcel, and after the next sync `show` gave the new state with the note under it. `STUCK_IN_CUSTOMS`, which no page has, was kept as it came. This worked the first time it was run. The second run was the final program on emptied tables.

## The obstacles, by time

### 1. No law for a `Route.serving` route (14 minutes, not solved)

Chapter 16 has you write a service's routes with `Route.serving`, one definition for both sides. Chapter 15 proves a rule about every request with `Http.Routes.everyHandler` and, for each route, `Route.handles`. The two don't meet. The smallest program:

```stitchwort
def Shop.greeting: Endpoint Text Text := Endpoint.on Get (Path.from "hello" |> .hole (Http.Hole.text "name")) Text

theorem every ∀ (request: Request) (holds: (() → {Throw ApiError, Fail, Clock} Response) → Prop)
    (refused: ∀ (error: ApiError) => holds (() => Throw.throw error))
    (greeted: ∀ (name: Text) => holds (() => Shop.greeting.write (hello name))):
    holds (() => respond request) :=
  Http.Routes.everyHandler [Route.serving Shop.greeting hello] request (answer => holds answer) refused
    (Route.handles (name => greeted name), ())
```

- **Expected:** it checks. A route that serves an endpoint is `Route.on` with the endpoint's `write` after the handler.
- **Got:** `Route.on … here, but Route.serving Shop.greeting (name => hello name) is expected`, "these make two `Http.Route`s that differ in `shape`, `query`, `body` and 3 more fields".
- With the route written out, `Route.on Shop.greeting.method Shop.greeting.path (name => Shop.greeting.write (hello name))`, the same proof checks.
- The source says why the two differ: `Route.serving` also sets `answersWith`, and `Route.handles` is only about `Route.on`.

Writing the routes out didn't save my own theorem. The route for `POST /sync` still failed, with two terms that differ, says a note, "at `o => R (R (R (R (R o))))` against `Std.Effect.noInject`". I don't know the cause. I only ever saw the first error, so I can't say that the other three routes were fine.

**Round it:** the theorem is about any mixture of the four handlers and the worker's sync. How a request is read into a handler's arguments is outside it.

On the way: with `_` for the list of routes, as the chapter's example has it, a wrong proof took 30 to 95 s to be refused. With the list written out it took 4 to 25 s.

### 2. A function that calls nobody must say that it might (about 6 minutes)

```stitchwort
def small (job: Job): {Sql Shop, Fail, Throw Text} () := match (Jobs.table.insert job).save with
  | Ok _ => ()
  | Err _ => Throw.throw "taken"

theorem smallSteps ∀ (rule: Shop → Prop) (job: Job) (adds: (Jobs.table.insert job).Keeps rule):
    Sql.Steps rule (() => small job) :=
  now kept => adds.step kept (saved := byComputing) (refused := _ => .impossible)

theorem smallCalling ∀ (rule: Shop → Prop) (job: Job) (adds: (Jobs.table.insert job).Keeps rule):
    Sql.StepsCalling rule (() => small job) :=
  Sql.StepsCalling.noCalls (Sql.Steps.withClock (smallSteps rule job adds))
```

- **Expected:** `withClock` and `noCalls` lift the smaller proof.
- **Got:** a type mismatch with five notes, none of which mentions the row. In my program the "expected" and the "found" printed the same text.
- **Round it:** `{Clock, Sql Shop, Fail, Throw Text}` on `small`, with `@[allow "unused-ability"]`, and `Sql.StepsWithClock` in the first theorem. A loop over such functions needs `Client` in its row as well.

Chapter 16 says that the row must be exactly the law's, but about the whole worker. So a proof decides the types of the program's small functions, and a lint has to be silenced to allow it.

### 3. A literal 1000 in a theorem's program (about 5 minutes, twice)

`sync api` read `pages api after 1000 None`, the 1000 being the most pages. The theorem about it ran for over 100 s, with `over 500,000,000 evaluation steps so far, unfolding Tracking.Carrier.Asking.cursor`, and no error. I guess that it unrolled the loop 1000 times. With the number as a parameter (`syncUpTo most api`) it checks in seconds. The guide doesn't warn of this, and I made the same mistake again one level up, in `respond`.

### 4. `search` (about 5 minutes)

- Inside a project it checks the project first. With a slow failing theorem in it, each search took about 90 s, just when I was stuck and searching.
- The first search of the library went over 50 s twice.
- Plain words are an error: with a comma `E-SEARCH-QUERY`, without quotes a type mismatch.
- Quoted words match names only. `"next page"` finds nothing, though the documentation of `Client.linkedPages` has those words.

### 5. Following the carrier's link (about 2 minutes)

The link names `https://panel.sendcloud.sc`, and I call a proxy at another address. `Client.linkedPages` follows only links under the address it was given. It also returns all the pages at once, and I had to save each as it came. **Round it:** my own loop, which takes only the `cursor` from `Response.nextLink`. The guide has no example of saving page by page.

### 6. Two `Client`s in one row (1 minute)

A test of the shop's client against a service that itself calls out gives `E-DUPLICATE`, "`Http.Client` appears twice in this row". The message is good. The answer, to handle the service's own calls inside the fake, isn't in the guide:

```stitchwort
      Client.answeredBy
        (request => Clock.fixed noon (() => Client.given answers (() => Http.answer (respond 10 api) request)))
        (() => prog (Origin.of "http://parcels.internal"))
```

### 7. Smaller ones (under a minute each)

- `cases` ran out of budget on the save inside a transaction. Going by `match`, as the guide advises, worked.
- An attribute that doesn't exist, `@[sql.name …]`, gave its own clear error and six more that said "`Tracking.Store.Parcel` is a proposition, and `id` is data".
- `Json.unread` doesn't look inside `Json.Tried`: it lists `parcels[] (read by hand)`, so a misspelt optional field in there isn't noticed. I tested each type on its own piece of the manual's JSON.
- Names I guessed wrong: `foldl`, `findSome`, `Eq.congr`, `absurd`, `n + 1` as a pattern, `_ == x` as a function. All but the last came with a note that put me right.
- An impossible equation. `.impossible` was refused for `[r] = []` in one place and accepted elsewhere; `cases` closed it.

## What the errors and the search did well

- "Did you mean" and "add `import …`" were right nearly every time. In the second theorem, five wrong names cost about two minutes.
- `newer` was a test fact where a proposition was needed, and the note said "add `.read`". It was right.
- The goal at a `?` shows the hypotheses by name. I wrote the second theorem by leaving `?` and reading.
- `doc` on a theorem says when to use it and which arguments are `byComputing`. `Sql.Table.insertOrChangeRow`, `onlyRow`, `sameRow` and `insertOrChangeSucceeds` were what I needed, and all were found by search or in `doc Sql.Table.Keyed`.
- The schema and the migration worked first time. So did the renewed token, the wait after 429 and the hidden values in the log.

## What I had to be told by a source file

- Why `Route.handles` doesn't fit `Route.serving` (`std/Http/Endpoint.sw`), after 14 minutes. It explained the refusal and gave no way round.

What I never found: a law for `Route.serving`, and why the written-out `/sync` route fails.

## What the theorems say

**No sync loses a note.**

```stitchwort
def Noted (note: Note) (shop: Shop): Prop := note ∈ shop.notes ∧ ∃ (p ∈ shop.parcels) => p.id = note.parcel

theorem noNoteIsLost ∀ (note: Note) (most: Nat) (api: Origin) (shop: Shop) (turns: List (Sql.Turn (Instant, Doing)))
    (before: Noted note shop):
    Noted note (Sql.mixed (play most api) shop turns).now
```

However many requests and syncs there are, however their steps fall between one another, whatever the carrier answers and wherever one stops: a note that was there is there, word for word, and so is its parcel. `Doing` is a sync, a listing, a look at one parcel, a note, or the worker's sync. It uses the axiom `Quot.sound`.

It doesn't cover: how a request becomes a handler's arguments (obstacle 1); other programs that write to the database; that the real database behaves as the model.

**The same page twice changes nothing.**

```stitchwort
theorem twiceIsOnce ∀ (shop: Shop)
    (sound: Sound shop)
    (page: List Parcel) (first second: Instant) (way other: Sql.Way):
    let once := page.foldLeft shop (kept first way)
    page.foldLeft once (kept second other) = once
```

`kept` is the shop after one parcel's save, `keepNewer`, has run. `Sound` is what the database promises: no two parcels with one key, and every note's parcel is there. The page may hold one parcel twice, and parcels that the database can't hold. It uses no axiom.

It doesn't cover:

- **The function that saves a page.** `keepPage` runs `keep` on each row; the theorem runs `keepNewer` on each, one after another. I didn't prove that the two agree. A test on the fakes does sync one page twice, and compares the parcels.
- **The whole sync**, which does write one thing the second time: the time it started.
- **Other requests in between.**
