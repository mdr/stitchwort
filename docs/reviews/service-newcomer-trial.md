# A newcomer writes two services (SW-7769)

23 Dec 2026. One agent (Fable), playing somebody who has read the guide and wants a small JSON service.
The rule: read only `docs/guide/` at first; when stuck, look at the error message, then the guide, then
`docs/syntax.md` by search, then std's source. Every step past the guide is a finding.

The two services are beside this file:

- [service-newcomer-trial/split.sw](service-newcomer-trial/split.sw): a bill splitter, 70 lines. `POST /splits?round=50`
  (a JSON bill in, each person's share out), `GET /tips/{percent}?on=PENCE`, `GET /health`, four tests.
- [service-newcomer-trial/rooms.sw](service-newcomer-trial/rooms.sw): room bookings for a day, 168 lines.
  `POST /bookings/check?min=30` takes the existing bookings and one wanted and answers a tagged union
  (`fits` or `clashes`, with the free slots either way); `GET /hours`. A `Span` can't hold an end before its
  start, the handler reads the time through its own ability `Now`, six tests, three theorems.

Times are wall-clock times of an agent, which reads and types in seconds. They show the order of
difficulty, not what a person would spend; where I say "a person", it is my estimate.

## Times

| When (GMT) | What |
|---|---|
| 22:48:12 | start; read chapter 12, then chapter 8's "A service without a network" and "Routes", and chapter 6's "JSON" |
| 22:48:39 | `split.sw` written in one go; `stitchwort test`: 4 of 4 passed on the first run |
| 22:49:16 | `stitchwort run split.sw` answering `curl`: about a minute after the reading. A person: within the 20 minutes, comfortably |
| 22:50:07 | first run of `rooms.sw`: three errors |
| 22:51:06 | compiles, after five tries at the routes' type (obstacle 4) |
| 22:51:43 | six tests green |
| 22:55:16 | the two theorems proved (three minutes of that were lemma searches) |
| 22:55:54 | built, curled with good and bad input, SIGTERM: the program printed an error and exited 2 (the trial's compiler was stale: "Working friction" in the lane report) |
| 22:57:08 | rebuilt with a newer compiler: SIGTERM, exit status 0 |
| 22:57:52 | the ten deliberate mistakes run |
| 22:59:05 | a third theorem, about the handler itself, proved |

## What worked at once

- **The whole first service.** Written from the shape of chapter 12's `quotes.sw` plus chapter 8's
  `.query`, it compiled and passed its tests on the first run, and `curl` got the answers the tests
  predicted. Nothing had to be looked up outside the guide.
- **`@[json]`.** Nested records, a `List`, an `Option` field left out of the request, a union with
  `@[json.tag]` and `@[json.name]`, and a record with a proof field: all correct with no conversion code.
  A body with `"start":700,"finish":650` was refused with a 400 before my code ran. This is the feature
  I would show somebody first.
- **Refusals the library writes.** `wanted.span.start: expected a whole number, found "nine"`,
  `existing: expected a list, found {}`, `missing field "people"`, the 405 with `allow`: every one names
  the place. I wrote no validation code for shape.
- **Tests with no network**, including a query in `Http.Test.post "/splits?round=50" …`.
- **`stitchwort build`**: nine seconds, one 7 MB file, which ran.
- **Proof holes.** `?` printed the goal with my own names; `stitchwort search --at FILE:LINE` answered
  "`cases` alone closes it" for three of four goals. Both theorems the brief asked for took about five
  lines each.
- **Six of the ten deliberate mistakes** got a message that says what to do (below).

## Obstacles, in the order met

### 1. Chapter 12 has no query parameter

The brief wanted one; chapter 12 mentions "a query that doesn't read" but never shows a route with one.
A search of the guide for "query" found `.query (Hole.text "title")` in chapter 8, "Routes". Cost: seconds
for an agent with grep; a person reading chapter 12 as the service chapter would not know chapter 8 has
a second, fuller account (`.at`, `.query`, `.request`, `Route.fixed`, `routes.under`, `Http.created`).

Suggestion (guide): chapter 12 ends with a short "what else a path and a response can hold" list that
links to chapter 8, or `quotes.sw` gains one query parameter.

### 2. A proof field filled from literals: `byComputing` is refused and doesn't say what to write

```stitchwort
def openHours: Span := { start = 480, finish = 1080, ok = byComputing }
```

```text
[E-TYPE-MISMATCH] Error: type mismatch
 `byComputing` proves an equation or `Unit`, but the expected type is `480 < 1080 ∧ 1080 ≤ 1440`
```

True, and no help. Chapter 12 builds its `Weight` only through `if h: … then … else None`, so a constant
with a proof field is never shown. Grepping chapter 10 for "deciding" found `byDecision`, which then
needed `import Std (byDecision)` although `byComputing` and `arithmetic` need no import. Afterwards I found
that leaving the field out, `{ start = 480, finish = 1080 }`, also checks (chapter 10 says a record
literal may leave out a proof field, in a list of bullet points far from any service). That is the
answer a newcomer should be given. Cost: two runs.

Suggestion (message): when the expected type is a decidable statement with no variables, add "leave
the field out, or write `byDecision`". (Guide): chapter 12 shows one constant of a proved type. (Std): `byDecision` in the
prelude beside `byComputing`.

### 3. `points.tail`

```text
[E-UNKNOWN-FIELD] Error: `List` has no shared field `tail`
 Note: only `Cons` has `tail`; match on `points` to read it: `| Cons { tail, .. } => …`
```

A clear message, but the newcomer wants the list without its first element, and `points.drop 1` (a
guess) is that. Suggestion (message): mention `.drop 1`.

### 4. Routes whose handlers perform an ability of my own can't be given a type

The biggest obstacle by far. The handler `check` performs `Now`. Chapter 12 says "The `e` in
`Http.Routes e` stands for whatever else your handlers perform", so I wrote what that sentence implies.
Five tries:

```stitchwort
def routes: Http.Routes {Now} := [ … ]
```

```text
[E-PARSE] Error: expected `|` and the fields to update, but found `}`
```

(The braces were read as a record update. Nothing says a row can't go here.)

```stitchwort
def routes: Http.Routes Now := [ … ]          -- and the same for Http.Routes {Now | e}
```

```text
[E-ABILITY] Error: `Now` is an ability, not a type or a value
 abilities go in a function type's row: `-> {State s} …`
```

```stitchwort
def routes := [ … ]
```

```text
[E-PARSE] Error: expected a parameter such as `(x: Nat)`, or `:` and the definition's type, but found `:=`
```

```stitchwort
def routes: Http.Routes e := [ … ]
```

```text
[E-TYPE-MISMATCH] Error: type mismatch
 Note: expected: Route e
          found: Route (Ops (Std.Effect.Plus Now (Std.Effect.rowOp _)) (Std.Effect.PlusRes (result of Now) (Std.Effect.rowRes _)))
```

The answer was in `docs/syntax.md` ("a row can't yet be written as a type's argument") and in the doc
comment of `Http.serve` in `std/Http/Serve.sw` ("round the whole server, or inside each handler").
Chapter 12's "Handlers that do more" shows only the `respond` function, which can be tested but not
served, and its sentence "A `main` does the same round `Http.serve`" describes something a reader can't
write today. What I ended with is a function from a clock to the routes, with the ability handled inside
the handler:

```stitchwort
def routes (clock: () → {e} Nat): Http.Routes e := [
  Route.on Post Paths.check ((minLength, ask) => Http.ok (Now.fixed (clock ()) (() => check minLength ask))),
  …
]

def main(): {IO, Fail, Partial} () := Clock.real (() => Http.serve (port := 8432) (routes minuteNow))
```

It works and is served, and the row `{Clock}` is inferred where `routes minuteNow` is used without ever
being written. But it is dependency passing; the ability is decoration. Cost: five runs for an agent; I
think most people stop here for half an hour or give up on abilities in handlers.

Suggestions, in order of value: (language) let a row be a type's argument, `Http.Routes {Now}`; (message)
print the found row as `{Now | _}`, never `Ops (Std.Effect.Plus …)`, and make the parse error at
`Http.Routes {Now}` say that a row can't be written there yet; (guide) until then, chapter 12 says so in
a sentence and shows the working shape for a served service whose handlers perform something.

### 5. A refusal with details

Chapters 8 and 12 both say a refusal's body has `details` "when the refusal has any", and neither says
how to give it any. `docs/syntax.md` names `Http.refuseWith … details`; the type of `details` (`Json`) and
the way to make one (`Json.encode value`) came from the doc comment in `std/Http/Http.sw`. Cost: one
search each. Suggestion (guide): one `Http.refuseWith` in `quotes.sw`.

### 6. A failed test on a response prints the body as a list of bytes

My first expectation was wrong (I had written `[]` for the free slots). The failure printed two lines of
about 5,000 characters each:

```text
✗ a free hour fits  ran  (`==` is False)
    left:  { status = { code = 200, final = … }, headers = { entries = [{ name = "content-type", value = "application/json", clean = … }] }, body = { toList = [{ value = 123, small = … }, { value = 34, small = … }, { value = 118, small = … }, …
    first difference at .body.toList[83].value: 123 vs 93
```

The style the guide teaches (`routes.answer request == Http.ok value`) is exactly the one that fails this
way. I switched to `(routes.answer request).body.toText == Some "…"`, which fails readably but makes me
write JSON by hand with escaped quotes. `response.json Verdict == Ok …` is not open to me, because
`==` isn't derived for a type with a proof field (known). Cost: one run to see what to do, then uglier
tests for good.

Suggestion (std): show a `Bytes` that is valid UTF-8 as text in a failed comparison, so the first
difference reads `…"free":[{"start"…` against `…"free":[]}`. This would stop every newcomer the first
time a test of theirs fails.

### 7. The message a client gets when a proof field fails

```text
{"code":"bad_body","message":"wanted.span: `Span` needs start < finish ∧ finish ≤ 1440"}
```

Correct, and I was glad the check exists, but it is my source code sent to my client, with `∧` in it.
In the failed test's output the same text appears as `\u{2227}` and `\u{2264}`. I found no way in the
guide to give the type's refusal my own words. Suggestion (std): an attribute such as
`@[json.refuse "a span ends after it starts, by midnight"]`; (test output) print `∧` as itself.

### 8. `stitchwort search`

It found everything I needed (`List.memFilter`, `List.memFilterIntro`, `List.allMember`), and `--at` is
the best thing in the proving workflow. Three rough edges: the first search took 91 s and 719 MB (later
ones 5 s); `search FILE --at FILE:LINE` is refused ("--at takes no query or file"), which the help's
usage line doesn't suggest; and each `--at` answer ends with five warnings about `Std.Float.Theory`
candidates and time limits that mean nothing to somebody proving a fact about bookings.

### 9. The handler theorem: the guide's recipe didn't carry over as written

Chapter 12 proves a fact about a handler through `Throw.toResult (() => quote ask) = Ok given`, and says
of the refusing cases "the compiler drops those cases itself". My handler refuses with `if … then
Http.refuse …` and performs `Now`. Splitting on the same conditions with `if early: … then ? else …` left
each refusing case as an open goal, with a hypothesis that reads

```text
answered: Throw.toResult (arg => Now.fixed now (arg1 => Std.Effect.liftD Total (Ops (Std.Effect.Plus Now
  (Std.Effect.Plus (Throw ApiError) (Std.Effect.rowOp Empty))) (Std.Effect.PlusRes (result of Now …
```

and the `match` on `decide …` demanded its `Clashes` arm. I guessed `cases` for all three and it closed
them, so the theorem (`checkClashesWithNone`, eight lines) holds. But I could not have read that
hypothesis, and nothing told me `cases` was the move. Suggestion (guide): chapter 12 says "where the
handler refused, `cases` closes the case" and shows a handler with an `if`; (display) a goal never shows
`Std.Effect.liftD`.

### 10. Small things, each a few seconds

- `{"pence":1000.5,…}` is refused with `pence: expected a whole number, found 10005e-1`. The number
  should be printed as it was sent.
- `?round=x` is refused with `round isn't a Nat`: a type name sent to a client. "isn't a whole number".
- `check` ends with "17 lint hints, not shown". Fifteen were `L-NAMED-ARGUMENTS` on my test helper
  `booking "ada" 540 600`; I left them.
- The request's `content-type` isn't looked at: a `text/plain` body is read as JSON. Fine by me, but the
  guide could say so.
- Chapter 8 says the hidden-route error "says only that the proof can't exist". It now names both routes
  (mistake 3 below), so the guide undersells it.
- My own rule ("that time has gone") made the live service refuse every booking, since it was 22:55 UTC
  and the room shuts at 18:00. `Clock` gave me seconds since 1970 and no time zone; a real booking
  service would need one.

## Ten mistakes on purpose

Each on a file of ten lines or so in the shape of `split.sw`.

| # | Mistake | Message (as printed, shortened only by leaving out the source excerpt) | Would a newcomer know what to do? |
|---|---|---|---|
| 1 | `pence: Nat` in a marked type | `[E-MARK-FIELD] Error: `Bill` is marked `@[json]`, and its field `pence` holds a `Nat`, which has no `Json.Codec`` … `Note: a `Nat` can be any size, and most JSON readers keep a number as a float, which is exact only up to 2^53: use `SafeNat`, which stays inside that, or say how the field is written with `@[json.text]` or `@[json.digits]`` | Yes. The best message of the ten |
| 2 | nested type without `@[json]` | `[E-MARK-FIELD] … its field `payer` holds a `Person`, which has no `Json.Codec`` … `Note: only marked types convert: mark `Person` with `@[json]` where it is declared, or give it an instance of `Json.Codec` by hand. If `Person` is marked, it and `Bill` hold each other, which a mark can't follow yet: give one of them its instance by hand` | Yes. The last sentence (about types that hold each other) is noise in the common case |
| 3 | `/bills/latest` after `/bills/{name}` | `[E-AUTO-FALSE] Error: `Http.Routes.hidden routes = []` is false, so `Http.serve` can't be called` … `Note: `Http.Routes.hidden routes` is `[{ route = "GET /bills/latest", hiddenBy = "GET /bills/{name: Text}" }]`` (and again at the test) | Yes, from the note. It doesn't say "move it earlier", but that follows |
| 4 | handler returns a `Tip`, not a response | `[E-TYPE-MISMATCH] … expected `Http.Response`, but this has type `Tip`` | Mostly: "wrap it in `Http.ok`" would finish it |
| 4b | `Http.ok (pence / 2)`, a bare `Nat` | `[E-INSTANCE-NONE] Error: no `Json.Codec` instance for `Nat`` … `Note 1: `Json.digits` has type `Std.Json.Codec Nat`: pass it with `[codec := Json.digits]`` | Yes, though it doesn't say why a `Nat` has none (message 1 does) |
| 5 | `IO.print` inside a handler | `[E-TYPE-MISMATCH] Error: type mismatch` … `expected: Route e` / `found: Route (Ops (Std.Effect.Plus IO (Std.Effect.rowOp _)) (Std.Effect.PlusRes (result of IO) (Std.Effect.rowRes _)))` | No. Nothing says "this handler performs `IO`, which `Http.Routes e` doesn't allow". (That it can't be served yet is known; the message is the finding) |
| 6 | `.withHeader "Cache-Control" "no-store"` | `[E-AUTO-FALSE] Error: `Http.Header.fine "Cache-Control" "no-store"` is false, so `Http.Response.withHeader` can't be called` … `this needs a proof that can't exist` | No. It doesn't say the name must be lower-case, and chapter 8 only speaks of line ends. `explain E-AUTO-FALSE` is generic |
| 7 | `Hole.text` where the handler wants a `Nat` | `[E-TYPE-MISMATCH] … expected `Nat`, but this has type `Text`` (at the use, `tip pence`) | Yes |
| 8 | imports left out (`SafeNat`, `Post`, `Hole`, `Status`) | `[E-UNKNOWN-NAME] Error: unknown name `SafeNat`` … `add `import Std (SafeNat)`` (printed twice); `unknown name `Post`` … `import Std.Http.Method (Post)` | Yes. But `SafeNat`'s is doubled, and `Hole` and `Status` weren't reported in the same run, so it takes two rounds |
| 9 | tests on `/helth`, `/health//`, `health` | `/helth`: the test runs and fails, `left: 404 right: 200`. The other two: `[E-AUTO-FALSE] Error: `Http.Target.served "health"` is false, so `Http.Test.get` can't be called` | `/helth`: yes. The others: half; "an address starts with `/`" or "has an empty segment" would say why |
| 10 | `peple` in a test body | typed body: `[E-UNKNOWN-FIELD] Error: `Bill` has no field `peple`` … `Note: its fields are `pence`, `people``. As text: the test runs and the service answers `missing field "people"` | Yes, both |

Mistakes 5 and 6, and the two address cases of 9, share a cause: a check that fails with the name of an
internal function or an internal type, without the reason in the user's terms.

## Suggestions, ranked by how many newcomers each would stop

1. **A handler with an ability of its own (or `IO`) can't be put in a served `routes`, and the messages
   on the way are internals** (obstacle 4, mistake 5). Everybody who wants a log line meets this on day
   one. Rows as type arguments, or `Http.serveWith`; meanwhile a message that prints rows as rows and a
   paragraph in chapter 12.
2. **A failed response comparison prints bytes** (obstacle 6). Everybody whose first test fails.
3. **Chapter 12 doesn't show a query parameter, refusal details, or a constant of a proved type**, and
   doesn't point at chapter 8's fuller account (obstacles 1, 2, 5).
4. **`E-AUTO-FALSE` for a header name and a test address doesn't say why** (mistakes 6, 9).
5. **The proof-field refusal sent to clients is source code** (obstacle 7).
6. **`byComputing` on a decidable statement doesn't suggest `byDecision`**, which also needs an import
   (obstacle 2).
7. **Proving a fact about a handler with `if … then refuse`**: goals show `Std.Effect` internals and the
   guide's "the compiler drops those cases" doesn't hold; `cases` does it (obstacle 9).
8. **`search`**: a 91-second first run, and warnings about `Float` lemmas (obstacle 8).
9. **Client-facing wording**: `10005e-1`, `isn't a Nat` (obstacle 10).
10. **Doubled and staged unknown-name errors; `.tail`** (mistake 8, obstacle 3).

## Known already, so only mentioned

No database and no HTTP client; one connection at a time; `==` isn't derived for a type with a proof
field (which is why my tests compare bodies as text); `IO.print` in a handler can't be served yet; a
`respond` function can't be served until `Http.serveWith` arrives.

## Would I choose it?

For a small service that computes, yes, and more readily than I expected. The first service took one
attempt, and the parts I usually write by hand and get wrong (reading a body, refusing a bad one with a
message that names the field, 404 against 405, a test that doesn't need a port) were simply there. The
second service is where it earns its keep: a `Span` that can't be backwards arrives checked from the
network, and "an accepted booking clashes with none" is a theorem about the handler itself, in eight
lines, which I have never had in another language at this price. Against that, the moment I wanted a
handler to do anything besides compute (read a clock, write a log line) I fell out of the guide into
`syntax.md` and std's source, and the error messages on that path were the library's insides. So today I
would choose it for a pure calculator behind a proxy, and not yet for anything that must log or talk to
something. The one thing I'd want next is that: a served service whose handlers perform abilities,
written the way chapter 12's sentence about `e` already promises (`Http.Routes {Log}` in `routes`, one
handler round `Http.serve` in `main`), with a log line per request as the worked example.
