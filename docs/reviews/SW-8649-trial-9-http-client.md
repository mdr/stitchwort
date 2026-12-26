# Trial 9: a service that calls a carrier's API, from the guide alone

26 December 2026, 16:11 to 16:27. The program works: eight tests with no network pass, and every route gave the right answer the first time it was tried with curl against the running carrier. The first call passed its test 6 minutes after I started reading. The things that would hurt a real user are below; most of them compile, and show up only when the program runs, or not at all.

"Measured" means I ran it and the output is quoted. "Guess" is marked as such. All programs named are in `trial-9/faults/`; each starts with the same 13 lines (`ok.sw`), left out here.

## The five that matter most

### 1. `NotSent` and `NoAnswer` mix "they are down" with "we made a mistake", and only the text tells them apart

The guide presents `NotSent` as "the other side was never reached", and its shop turns every problem it doesn't know into a 503. I did the same. Measured, through my service:

    POST /parcels {"reference":"o\n1", …}      (the customer's reference is the idempotency key)
    503 {"code":"carrier_down","message":"the carrier can't be reached just now: ask again"}
    log: … not sent: the header idempotency-key can't be sent: its value has a control character, such as a line end

    CARRIER_URL=https://api.carrier.example/v1
    503 {"code":"carrier_down", …}   for every request, for ever
    log: … not sent: https isn't there yet: calls go to http origins only

The same goes for a key with a line end after it (`key-newline.sw`: `not sent: the token can't be sent: …`). An answer over the size limit is a `NoAnswer` (`too-big.sw`: `no answer: the body is over 100 bytes`), though an answer did come and asking again can't help.

So a customer's bad input and our own bad settings are both told as the carrier's outage, which is what the task said mustn't happen. The program can't do better than search `why`, a text "for a log".

Expected: a call that can't be made is its own case, as `Unaddressed` already is for a hole ("usually our own caller's mistake, where the next is an outage", says its doc). What would help: `Unaddressed` widened to "this call can't be sent" (a bad header value, a bad token, `https`), so `NotSent` means only the network; the same for "too big". And `Client.overNet`, or `Origin.of`, refusing `https` at the start for as long as it can't be sent.

### 2. A misspelt name of an optional field is never noticed, by the compiler, the program or the kind of test the guide shows first

`option-misspelt.sw`; the carrier's field is `delivered_at`, and shp_003 is delivered:

    @[json]
    type Wrong = { id: Text, @[json.name "delivery_at"] delivered: Option Text }

    Ok { id = "shp_003", delivered = None }

The guide does say that unknown keys are skipped and an `Option` may be missing, but not what follows from the two together. And the first test it shows, a fake made of routes on the same paths and types, agrees with whatever is misspelt. `hidden-by-fake.sw` has two wrong names, and:

    ✓ the fake made from our own types agrees with us

What would help: a sentence in "Testing the calls" saying that such a fake tests your logic, not your names, and that each type needs one answer copied from the manual; and a function for that test which reads a text as a type and lists the keys nobody read, `Json.unread Parcel shown == ["carrier_notes"]`, say.

### 3. When a required name is misspelt, the message hides the name

`name-misspelt.sw`, `@[json.name "weight_gram"]`:

    Err (GET http://127.0.0.1:8931/v1/shipments/shp_001: 200, and the answer doesn't read: missing field "***")

The name hidden is my program's own, not a value of the carrier's, and it is the one word I need. This is likely the first mistake anybody makes with an API. The guide says that `describe` leaves values out, and doesn't mention the way to see more, `misread.inFull` (found with `doc`), which gives `missing field "weight_gram"; it starts "{\"id\": …`. A wrong type is told better: `weight_grams: expected text, found ***`.

What would help: the missing name shown; `inFull` in the guide, beside `describe`.

### 4. `stitchwort audit` says nothing of `main` in a project, and doesn't say that it says nothing

The smallest: `faults/audit/`, a project of one namespace whose `main` prints a word. `stitchwort audit --trust Hello` says ``note: no theorems in `Hello` `` and nothing of `main`. In mine:

    $ stitchwort audit Parcels.Desk          (also with --trust, and with the path of the file)
    audited 0 theorems and 11 generated lemmas: 0 failed, 0 with warnings, 11 passed
    $ stitchwort audit Parcels.Desk.main
    error: there's no theorem `Parcels.Desk.main`

The guide says "for a file with a `main` it also lists what the program trusts". A reader who has moved from one file to a project, as chapter 6 tells them to, gets a clean report with the interesting half missing. I had to join my files into one (`one/desk.sw`) to see it: 16 things outside itself, `net.connect` among them, and 60 native definitions.

What would help: the list for a project's `main`, by its full name as `run` takes it; until then, a line saying why it isn't there, above all with `--trust`.

### 5. A list in an envelope, with the next page in a `Link` header, fits neither of the two paging functions

The carrier's pages are `{"object":"list","data":[…],"has_more":true}` and the next address is in `Link`. The guide says `Client.linkedPages` is for "an API that puts the next address in a `link` header". It isn't for this one (`linked-pages.sw`):

    … 200, and the answer doesn't read: expected a list, found *** (after 0 items)

Only `doc` says that each page must be a bare JSON list. `Client.pages` needs a cursor in the page. So I wrote a 12-line page function from `callWhole`, `response.json`, `response.nextLink` and `origin.follow`, the last two of which are nowhere in the guide, took the cursor out of the address, and built a `Misread` by hand, since `ask` must give a `Problem`.

What would help: `linkedPages` taking the type of the page and how its items are found, as `pages` does (`linkedPages (most := 5) carrier path holes Page (.data)`); and in the guide, that today's wants a list.

## Smaller ones

6. **`Client` not imported gives no hint.** `no-import.sw`, and it happened to me: ``[E-ABILITY] `Client` isn't an ability … rows list abilities, declared with `ability` ``, underlining the whole row. For a type the same mistake says ``import Std.Http (Origin)`` and offers to add it. In a row, and for `Client.overNet` ("not in scope"), nothing.
7. **A service that reads the clock can't be run by `Http.Test.serve`.** `clock-serve.sw`: `Http.serveWith respond` compiles, `Http.Test.serve respond` is ``E-DUPLICATE: `Clock` appears twice in this row``. The three notes explain rows and not this. What works: `Http.Test.serve (request => Clock.fixed noon (() => respond request))`. The guide's own request log reads the clock, so others will meet it.
8. **A header is written three ways.** `(headers := [("a", "b")])` on a call; `Http.Header` with a proof in `ApiError.headers`; two arguments in `.withHeader`. My `Retry-After` has a number known only at run time, so I tried the pair (type error), the record (missing proof `clean`), and then found `(Http.Header.parse "retry-after" "${seconds}").toList` with `doc`. The guide never puts a header on a refusal, and "ask again in 7 seconds" is the commonest reason to.
9. **A call with no handler in `main`**: ``add `Http.Client` to the function's type (`-> {Http.Client …} …`), or handle it``. `main` can't have it, and the name of the handler, `Client.overNet`, isn't said. Handlers the wrong way round are the same: they say `Clock` is missing, and not that `Net.real` and `Clock.real` go outside.
10. **A path with no holes can't be given to `Client.call` as it is.** `fixed-path.sw`: ``expected `Path _`, but this has type `Std.Http.FixedPath` ``, with two notes that are beside the point. It wants `|> .path` and `()`; the guide says neither, though `GET /health` is many people's first call.
11. **The message for a bad `CARRIER_URL` recommends the address that can't work**: `expected an address such as https://api.example.com/v2`. The guide's examples are `https` too.
12. **One slow call holds up everybody.** Measured: while a request waited 2 s for the carrier, an address my service doesn't have took 1.69 s to be told 404. The guide says so. What it doesn't say is that the limit of a list is for each page: 5 pages of 2 s is up to 10 s (reckoned, not run), over the 8 s it tells you to stay under. A limit for the whole of `pages` is missing.
13. **`.refusedAs` replaces the problem**: when the refusal's body isn't the expected type it is a `Misread`, so the first problem must be kept to see a 502 with HTML as an outage. The guide should show one function that sorts all problems, as everybody will write it (mine is 15 lines, in two functions).
14. **`callOrFail` or `problem.fail` in a route makes a 500**, that is, our fault. `shop-orders.sw` in the guide does this, a few lines after the shop shows why not to.
15. **A header with a secret under a name of its own compiles**: `(headers := [("x-carrier-key", key.reveal)])`, `key-other-name.sw`. `reveal` is the warning. Nothing leaked in what I printed.
16. **Forgetting `signedIn` compiles** and is a 401 when run. Reasonable, and worth a sentence.
17. **The guide says that a `Net.connect` written directly in a route's handler reaches nothing**, and quotes the error. It isn't so: `connect-in-route.sw`, with `Net` on `respond`'s arrow and `Net.real` round `Http.serveWith`, answers `"connected"`. `Client.overNet` inside a route works too (`service-inside.sw`: the carrier's 401 came back). `main` still has to put `Net.real` on, so nothing is less safe than it says.
18. The first `doc` with theorems in a new folder took over 2 minutes; `--theorems 0` is instant. After that every check of mine took 0.6 to 9 s.

## Broken on purpose: what I was told, and when

| What | When | Told |
|---|---|---|
| wrong type for a field | run | well: field, wanted type |
| required name misspelt | run | badly (3) |
| optional name misspelt | never | (2) |
| field `Nat`, or its type not marked | compile | very well, with the fix |
| field my type lacks | compile | very well, lists the fields |
| path with a slash | compile | the note says it well; the headline is about `segmentFaults … = []` |
| key as plain text, in a call or round it, any case | compile | the note is right: `Client.signedIn sends it, as a Secret` |
| `Text` for the `Secret` | compile | well |
| no handler in `main` | compile | half (9) |
| `https` address | run, as `NotSent` | clear words, too late, wrong case (1) |
| a problem's case forgotten | compile | very well, gives the line to add |
| answer over the limit | run, as `NoAnswer` | clear words, wrong case (1) |
| arguments in the wrong order | compile | well |

## Is an `Endpoint` right here?

Not for the carrier. The guide says that who only calls needs `Client.call`, and I agree after trying (`endpoint.sw`). The carrier has one shape for all refusals and tells them apart by `code`, across eight statuses. An endpoint names statuses one at a time, and each `.refusing` nests another `Result` (`endpoint-two.sw`: `Result (Result () Refused) Refused`). The 429, whose header I need, stays a `Problem` anyway, so there would be two places to look. A page's `Link` header is out of its reach. Two questions the guide leaves open, both measured: an endpoint of status 201 accepts the 200 of a repeated booking, and `.call` takes `headers` and `within`.

For my own `GET /parcels/{number}` it was right: `Desk.look` is the route and the call a test makes as another program of ours, and the handler got shorter, `number => shown (orRefuse (parcel carrier number))`.

## What went well

- The first call, with its type, passed its test at the first compile, and so did the first run against the real server.
- `@[json.other]` kept the undocumented `held_at_customs`; `json.names "snake_case"` and an `Instant` field needed nothing more.
- Problems are values and `match` insists on all five; "sent, may have happened" against "never sent" is a distinction most libraries don't have.
- The key: `Secret.fromEnv` and one `signedIn` in `main`. I searched both logs and all answers of the scripted runs, and it was in none.
- Testing with no network: the silent carrier is one line, takes no real time, and asserts exactly 2 seconds.
- `retry-after` sent, down and slow told apart, clean stop on `kill`, all without looking further than the guide.
- `doc` is excellent. It answered every question the guide didn't.
- Speed: under 10 s from an edit to test results.

## Names and forms

- **`Client.call Get carrier Paths.shipment number Parcel`** reads well: method, where, path, holes, type. Swaps don't compile. The type as a last plain argument surprised me for a minute and then felt right.
- **`Problem`**: `Refused`, `NoAnswer`, `Misread` are good. `Unaddressed` is not a word I would look for. `NotSent` should mean one thing (1). `Refused` clashed with a type I had named the same, and I wrote `Problem.Refused`.
- **`signedIn`** is a good name for a token and an odd one for an API key; I found it only since the guide says so, and the compiler's note points there. `(header := "x-api-key")` is right.
- **`withHeaders`** is good. Having to name the origin twice, in it and in `signedIn`, is noise when there is one API, and worth it for what it prevents.
- **`pages`** is good; `(.fst) (.snd)` for a page of my own reads poorly. `Unfinished` with the items read is a very good idea.
- **`Endpoint`** is a clear name, with the clearest section of the chapter: who owns which side.
- **`json.names`** and **`json.name`** differ by a letter; I never mixed them up but expect others to. `json.other` is excellent.

## Times

| Step | At | Took |
|---|---|---|
| Started | 16:11:41 | |
| Read chapters 12, 6 (JSON), 8 | 16:14 | 2 min |
| `doc` and curl; paging gap found | 16:15 | 2 min |
| First call tested | 16:17:54 | 6 min from the start |
| First real answer | 16:18:06 | 6½ min |
| Service compiles | 16:19:22 | 50 s of it on `Retry-After` |
| All tests pass | 16:20:19 | 30 s of it on two `Clock`s |
| Both programs running, all routes right | 16:20:45 | 9 min |
| `audit` of `main` seen | 16:21:30 | 1 min |
| 40 small programs, nearly all of them faults | 16:23:20 | 3 min |
| Endpoint decided, final run | 16:25:22 | 14 min |

I was never stuck for 3 minutes. I read and write much faster than a person, so take the order of the difficulties from this, not their length.

Lines, without blanks and comments: the carrier's module 95, the service with `main` 114, tests 96, the first try 13; 318 in all.

## About the trial's carrier

It serves one request at a time, so for some seconds after `shp_slow` everything else times out too. That made `shp_busy` look like a time-out in my first run. It also remembers an idempotency key before it has made the shipment: my booking without a `destination` ended its thread with a Python error, and so did the next, whole one with the same key. (I read that error in `server.log`; I haven't read `server.py`.) To my program both were a `NoAnswer`, which is right.

## Causes, from the repository (looked at after all the above was written, but for the counts, item 17's direct test and item 4's small project)

- **1.** By design, documented in `std/Http/OverNet.sw`: a call with a fault (`Http.Call.fault`, `https` among them) is `NotSent why`; the header and token cases are made in `Client.sw`, in `withHeaders`, `callWhole` and `sendSigned`. `Unanswered` has only the two cases, so the difference is lost there.
- **3.** `std/Json/Codec.sw:318` writes ``missing field ${Json.quote field.name}`` and `Http.Misread.masked` hides everything in double quotes, as it can't tell the reader's names from the body's values. For a required name a rule for `missing field` would do; reading errors that carry the name apart from the value would be sounder.
- **4.** In `crates/cli/src/main.rs`, `audit` calls `trust_of_file` only in its branch for files. The one for a project never does, and says nothing. The branch for files has a note for a file with no `main`.
- **5.** `Http.Client.linkedPage` reads `List b`. It is otherwise the function I wrote by hand, so the page's type and its items are the only things to add.
- **6.** `crates/elab/src/effects.rs`, after "isn't an ability": the import hint asks whether the name is directly under `Std` (`is_std_root`), and `Client` is `Std.Http.Client`.
- **7.** `Http.Test.serve` performs `Clock` itself in the same row as `respond`'s; `serveWith` runs its own `Clock.real` inside.
- **17.** The same sentence is in `Http.serve`'s doc in `Serve.sw`. A guess: `respond`'s own `Net` is part of `e`, which passes the server's handler by.
