# A second service, written from the guide alone (SW-7830)

24 December 2026. The trial: a competent backend programmer who doesn't know Stitchwort writes a lending desk for a tool library, using only `docs/guide/`, `docs/syntax.md`, `stitchwort search`, `stitchwort doc` and error messages. Unlike the guide's price quotes, this service remembers: tools and loans are kept between requests and saved to a file. The result is [second-service/tools.sw](second-service/tools.sw): 235 lines of service, 9 tests, 2 theorems.

## How it went

About 20 minutes from the first page of the guide to a service running under `curl`, restarted, and built as an executable. That is far quicker than I expected, and nothing in the library had to be worked around.

| Minutes | What |
|---|---|
| 0 to 6 | Read chapter 12, the examples for routes, secrets, files and JSON, and `stitchwort doc Http` (two of these minutes were the first `search` checking the library) |
| 6 to 8 | Types, rules and a first theorem: checked at the first attempt |
| 8 to 9 | Settings, the file, the routes, `main`: three errors, each fixed from its message |
| 9 to 10 | Nine tests on a pretend disk and environment: one failed, on my guess at an error's wording |
| 10 to 12 | Live on 127.0.0.1:20731: every route, SIGTERM, restart, a damaged file, a missing key. Nothing to fix |
| 12 to 15 | A theorem about the whole desk that I gave up on (finding 2), and one that worked |
| 15 to 20 | Probes for this report; `stitchwort build`, and the executable run on the saved file |

The service as it stands: `State Desk` handled round `Http.serveWith`, `Files.onDisk` and `Env.real` round that; each change is written to the file before the state is replaced; a file that doesn't read, or that breaks a rule (`lent ≤ owned`), stops the program at the start with status 1 and is not touched.

## Findings, dearest first

**1. The guide doesn't say a service can remember, and says it can't (wrong docs).** Chapter 12 ends: "No database and no HTTP client: a handler can compute, and that is all." Nothing in the guide shows state kept between requests, a file written by a handler, or settings read at the start. All three work today, and the whole recipe is five lines:

```stitchwort
def main(): {IO, Fail, Partial} () := Env.real (() =>
  Files.onDisk (() =>
    let config := Config.read ()
    let desk := Desk.load config.file
    State.eval desk (() => Http.serveWith (port := config.port) (respond config))))
```

I guessed it from the logging example (an ability "handled round the server"), and had no way to know before running it that state put by one request would be seen by the next. A newcomer who believes the last section stops here. The chapter needs this service, or one like it, as its second example: state, a file, the environment, a key in a header. Reading a request's header is also not in chapter 12 (I found `request.headers.get` in `Secret`'s doc and `|> .request` in chapter 8).

**2. A fact about the whole desk was out of reach in the time (proof tools).** The two theorems that are in the file took a minute: `cases` proved both. The one a colleague would ask for first, "a loan given back can't be given back again", I gave up on after six minutes:

```stitchwort
theorem Desk.backOnce ∀ (desk after: Desk) (id: Nat) (given: desk.giveBack id = Ok after):
    after.giveBack id = Err AlreadyBack :=
  cases
```

```text
[E-CASES] Error: `cases` couldn't close the case it reached by the splits id.equal 0 = False, desk.loans.get (id - 1) = Some value✝, value✝.back = False, List.get (desk.loans.set (id - 1) { value✝ | back = True }) (id - 1) = None
     Note 2: goal: Err NoSuchLoan = Err AlreadyBack
     Note 4: 18 other cases couldn't be closed either
```

The message is good: it shows the missing fact is "get after set finds the new value", and `stitchwort search 'List.get (List.set _ _ _) _ = _'` found `List.getSet` at once. But with that fact bound by a `let` before `cases`, `cases` splits `desk.loans` into a head and a tail, after which the fact no longer has the shape of the case it should close; and my hand-written `match` then `rewrite` stopped on `if id.equal 0` inside the hypothesis. So the rule that matters most here, that `lent` is the number of loans not yet back, is held by neither a type nor a proof: only `lent ≤ owned` is. The message's Note 6, a paragraph about a `match` "the compiler turned into a function that source can't name", was noise each time.

**3. The row of a route list can't be written (gap in the language; misleading message).** The guide writes `Http.Routes e` and says `e` "stands for whatever else your handlers perform". Filling it in:

```stitchwort
def routes: Http.Routes {State Nat} := [ … ]
```

```text
[E-PARSE] Error: expected `|` and the fields to update, but found `}`
```

It is read as a record update. `Http.Routes (State Nat)` gives `[E-ABILITY] … abilities go in a function type's row: -> {State s} …`, and leaving it as `Http.Routes e` gives a mismatch that shows the row's insides: ``expected: Route e, found: Route (Ops (Std.Effect.Plus (State Nat) (Std.Effect.rowOp _)) …)``. So a service whose handlers perform anything is written as a function round an inline list, as the logging example is, and has no top-level `routes` to list with `describe` or to state `nothingHidden` about.

**4. Numbers in stored JSON (gap in the library; one untrue message).** A `Nat` field takes `@[json.digits]`, but a `List Nat` can't be marked at all (`json.digits applies to a field whose type is written Nat or Int itself`), and a map keyed by a number is refused with a message that isn't true as written:

```stitchwort
@[json]
type Desk = { tools: Map SafeNat Tool }
```

```text
[E-MARK-FIELD] Error: `Desk` is marked `@[json]`, and its field `tools` holds a `SafeNat`, which has no `Json.Codec`
   │ Note: `SafeNat` is the library's and has no `Json.Codec`, and a program can't give it one: hold it in a type of your own
```

`SafeNat` converts everywhere else; it is the key that doesn't. I kept tools in a list and used the position as the id, which is why nothing can ever be deleted.

**5. A constructor before a dot, in an `else` (poor message).** With `def Refusal.refuse: Refusal → {Throw ApiError} a`:

```stitchwort
  let Some tool := found else NoSuchTool.refuse
```

```text
[E-TYPE-MISMATCH] Error: type mismatch
   │ expected `Response`, but this has type `{Throw ApiError} _`
```

`Refusal.refuse NoSuchTool` checks, and so does `refusal.refuse` on a variable. The message doesn't say what was wrong with the first.

**6. Searching by a word (poor message).** `stitchwort search header` answers `[E-SEARCH-PATTERN] this pattern is a hole on its own, which would match everything`, and `search 'Http.serve'` answers `No matches`. The way is `search '"header"'`, which only `search --help` says. The first search also spent over two minutes checking the library, on a busy machine.

**7. Smaller things.** `Http.Test` has `get`, `post` and `postText` but a DELETE is `Http.Test.request Delete "/loans/1" "".utf8` (missing function). No `Hole.bool` for `?available=true`: I wrote `readBool` and `.refine` (missing function). `stitchwort doc State.run` lists its theorems as `Effect.liftD Total (Ops (Effect.Plus (State s) …` (poor output). `List.getSomeLt found` fails with "expected `List _`" and a note about `match` refinement, when the cause is that the lemma's three `∀` arguments are explicit (poor message). A cut-off `let` line made `fmt` print the parse error and exit 2, which is right; I mention it only because the same edit's `check` printed the error twice.

## What was good

- Everything in the first half, with proofs in the types (`ok: lent ≤ owned`, `if h: … then Some { tool | lent = tool.lent + 1, ok = h }`), checked the first time. `E-RECORD-UPDATE` ("updating `lent` needs `ok` updated too") is exactly the rule one wants enforced.
- `@[json]` reads a proof field back by checking it: the damaged-file rule cost nothing. Live: `error: …/bad.json doesn't hold a desk (tools[0]: Tool needs lent ≤ owned); it is left as it is`.
- Tests with no network, no disk and no environment were one helper (`Files.simulate`, `Env.fixed`, `State.eval`, `Http.answer`), and a restart is a test: run twice, the second time on the first run's disk. The failing test showed the first differing character.
- `stitchwort doc Http` is a readable map of the library, and every doc I opened answered my question. Search by shape found both lemmas I needed.
- The messages for an unknown `Head`, an ambiguous `Path` and an unannotated `Json.decodeText` each named the fix.
- The server: `stopped` on SIGTERM with status 0; a failed write is a 500 to the client and `500 POST /tools: …/nofolder/desk.json: no such file or folder` in the log; the key appears in no output.

## What I would miss, for a real tool library

- Two requests at once: one connection at a time, as the guide says, so a slow client holds the desk.
- A key compared in constant time (`Secret`'s doc says it isn't there), and more than one key or any notion of who is asking.
- A log of requests: a handler can't print, so an audit trail needs an ability of my own.
- The file is rewritten whole on every change and I don't know whether a write is flushed to the disk before the answer; no backup, no format version for the day `Tool` gains a field.
- Dates: a loan has days but no start, so nothing is ever overdue (`Clock` exists; I didn't use it).
- Deleting a tool, paging the list, and ids that survive a deletion (finding 4).
- The proof of finding 2.

## Is it already known? (written afterwards, with the board and proposals open)

| Finding | Covered |
|---|---|
| 1. The guide and a service that remembers | No ticket found. SW-7780 (chapter 12: a query, details, a proved constant) and SW-7800 (port from the environment) add to the chapter but not this; SW-7769 is the first trial. `microservices.md` puts the database later, and doesn't offer `State` round the server as the interim |
| 2. `Desk.backOnce` | Partly: SW-7802 (`cases` opens too much), SW-4494 and SW-608 (`cases` and its split equations). None is this case; the two further attempts are in the lane's report on the ticket |
| 3. A row as a type's argument | Yes: SW-7733 (backlog), also SW-7761. The record-update wording of the parse error is not mentioned there |
| 4. `List Nat` and number keys in `@[json]` | No ticket found; `json-numbers.md` (D4176) decides the single-field case only. SW-7817 is about `Map`'s round-trip proof |
| 5. `NoSuchTool.refuse` | No ticket found |
| 6. Search by a word; the first search | The slow first run: SW-7782 (next), SW-7810. The message for a bare word: no ticket found |
| 7. `doc` showing `Effect.liftD` | SW-7784 (doing) covers goals and mismatches; `doc`'s theorem lists may need adding to it |
