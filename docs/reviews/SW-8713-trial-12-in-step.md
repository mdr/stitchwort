<!-- The newcomer's own report (SW-8713), 26 December 2026. The program is in a scratch folder; only pieces are here. -->

# Trial 12: a table kept in step with somebody else's API (SW-8713)

**The verdict.** Yes, I would write such a service in this today, on a private network and for a small desk: the client, the
tables, the shared API and the tests nearly all worked the first time, and so did the run over real sockets. I would not put the
sync behind a route, as I was asked to, because nobody else is answered while it runs (3 seconds of waiting, measured below).
What I missed most is small: a write that inserts or replaces, a type of "these words or another" that is also a column, and
laws that let a worker log.

## What was built

A payments desk keeps `refunds` in step with a made-up company, "Cobalt Pay", and asks it for refunds.

- **The company's API** is a page written first, `company-api.md`, in the style of
  [Stripe's refund](https://docs.stripe.com/api/refunds/object) (`created` in unix seconds; `customer` an id, an object or null),
  [Stripe's idempotency keys](https://docs.stripe.com/api/idempotent_requests),
  [OAuth's client credentials](https://www.rfc-editor.org/rfc/rfc6749.txt) (section 4.4) and
  [GitHub's rate limits](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api?apiVersion=2022-11-28).
  Amounts as text on new refunds and numbers on old ones are the brief's, not either company's.
- **The desk's API** is four `Endpoint`s, used by the server and by a small command-line client: `GET /refunds?status=`,
  `GET /refunds/{id}`, `POST /refunds`, `POST /sync`.
- **Asking for a refund** follows chapter 16: the request is saved and answered, and the next sync sends it, with the key
  `desk-ask-N` made from the saved number. The caller's own number is a unique column, so a button pressed twice is one request.

| Lines, without blanks and comments | | of which ceremony |
|---|---|---|
| Client of the company | 77 | about 17: codecs for the amount and the customer, and the status's words written again |
| Tables, queries, writes | 45 | about 5 |
| The desk's API | 29 | 0 |
| Handlers, sync, `main` | 135 | about 60: 40 of imports, and three records copied field by field |
| Command-line client | 20 | 0 |
| Migrations program and schema | 49 | not written by hand, or copied from the guide |
| Tests (8) | 97 | |
| Proof | 115 | |

"Ceremony" is my own count by eye. I am an AI agent, so my times aren't a person's: the program with its tests took about 7
minutes from an empty folder, the proof 2 to 3, and the reading 1. Below, cost is in rounds of write, check and mend.

## What was run

- **Tests, on the library's fakes:** 8, all pass. The company's JSON is copied from its page, not made from my types.
- **Over real sockets,** loopback only, against a pretend company in Python and PostgreSQL 18.6 started as chapter 14 says
  (it worked at once). The company takes the first refund and hangs up without answering. The desk's log then has
  `no answer: the other side closed the connection without answering`, the next sync sends the same key, and the company logs
  `SAME KEY desk-ask-1`. One refund was made. A token that expired between two pages, and a 429 between two pages, were both
  got over with no page read twice. An amount that isn't one was logged as
  `[2].amount: expected an amount in pounds such as "24.50", found "***"`.

## The statement proved

In plain words: **storing the same list of refunds a second time leaves the desk's two tables exactly as the first time left
them.**

```stitchwort
theorem secondSyncChangesNothing ∀ (rows: List Row) (desk: Desk) (way later: Sql.Way)
    (keyed: Refunds.table.Keyed desk):
    stored (stored desk way rows) later rows = stored desk way rows
```

`stored` is the desk after the service's own `store`, run on the library's model of the database. `rows` is any list, with one
id in it twice too, and with rows the database can't hold. `keyed` says that no id is in the table twice to begin with, which
the primary key sees to. `stitchwort audit` passes it.

What it does **not** say:

- **It is about `store`, not about all of `POST /sync`.** That the sync writes `refunds` only through `store`, and that the same
  answer from the company gives the same `rows`, can be seen in its 20 lines and is tested, and is not proved. I tried one
  proof about the whole sync, of another and simpler rule (finding 3), and it did not go.
- **Nothing about others writing between the two syncs,** or while one runs.
- **Nothing about being asked twice for a refund.** That rests on the unique column, on the key, and on the company's promise.
- That PostgreSQL does as the model says is trusted, as chapter 15 explains.

## Findings, by what they cost

"New" means that I found no ticket by searching the board's titles.

### 1. No write that inserts a row or replaces the one with its key (gap, new)

The one write that a sync needs. The guide, `docs/syntax.md` and `search '"upsert"'` have nothing; `insert` is refused as `Taken`
and `change` does nothing when there is no row. I wrote:

```stitchwort
def put (row: Row): Sql.Write Desk := Refunds.table.delete .id (Sql.is row.id) |> .then (Refunds.table.insert row)
```

It is right here, and needs no transaction of mine. But it is two statements for each row, on every sync, for rows that haven't changed, and it
is refused (`StillUsed`) as soon as another table refers to the row. The other way, read then `insert` or `change`, needs a
transaction and a third statement. Then every law had to be made by hand: that a `put` is saved, what it leaves, and that doing
it twice is doing it once. **That is most of the proof's 115 lines.** Wanted: `Refunds.table.put row`, one statement
(`on conflict … do update`), with a law for what it leaves and one that a list of them can be stored twice.
Cost: reading the library's source (`Sql/Sql.sw`) to be sure there was none, and most of the proof.

### 2. "These words, or another" can't be a column or a query parameter (gap, new)

`json.other` makes the client safe against new words. The next thing to do with the value is to save it:

```stitchwort
@[json, json.names "snake_case"]
type Status = | Pending | Succeeded | @[json.other] Other (word: Text)

@[sql]
type Refund = { id: Text, status: Status }
```

The error is ``no `Sql.Stored` instance for `Status` `` and points to `Sql.Stored.through`. That can't be given:
it asks for a proof that every value reads back, and `Other "pending"` reads back as `Pending`. `Spelling.of` refuses the type
too (``no `Finite` instance for `Status` ``). Both messages are right, and neither says what to do. So the column is a plain
`Text`, the filter `?status=` is a plain `Text` that takes any misspelling, and the words are written a second time, by hand,
in a function `RefundStatus.word`. Wanted: one line that makes such a type a column and a hole, as `Spelling` does for a closed set.
Cost: one round, eight lines, and the type is lost where the queries are.

### 3. The laws for workers don't take a program that logs (gap, new)

Chapter 16's `Sql.WorkerSteps` wants exactly `{Client, Clock, Sql db, Fail}`. My sync also performs `Emit Text`, for the log,
and the statement alone is refused: ``this may perform `Emit`, which isn't allowed here``, with the advice to add `Emit` to
"the function's type", which is the library's. With `Emit.toListIn` round the sync the statement is accepted. Then `cases` gave up at its
20,000,000 steps, which I expect, since the laws for loops and for calls can't see through the handler (I did not go further by
hand). The guide's worker avoids this by returning its log lines as a value, and doesn't say that this is why.
Wanted: the laws with other abilities in the row, or a sentence in chapter 16 before the reader has written the program.
Cost: I gave up a theorem about the whole sync.

### 4. The sync holds up every other caller (known, in the guide)

With the company asking for 4 seconds of patience: `sync 4.02s`, and `GET /refunds`, sent one second later, `3.01s`. Chapter 16
("Why the route doesn't call") says so and tells you to write a second program. For `POST /sync` that means a row in a table that
says "please sync", and a worker that looks for it. It was the brief that asked for the route. It is still the first thing that a person would write, and
nothing but the guide warns of it. Cost: none now, a second program later.

### 5. One row that the database can't hold ends the whole sync, and the guide's pattern leads there (the documents' fault, new)

I copied chapter 16's `written`, which fails on any clash, with its comment: "A refusal would be a mistake of ours, since no
constraint is in the way." With somebody else's data that isn't so. An amount over a `bigint`, or a text with U+0000 in it, is
`CantHold`: `Fail` ends the sync at that row, at every sync, and the refunds after it are never stored. I noticed when the proof
made me say what `store` does with a refused row, not from a message or a test. The way out is good once found: `(put row).refused` says it
before anything is sent, so the sync can log the row and go on (a test covers it). Wanted: a sentence beside `written`, since the
bakery saves the company's own payment id in the same way. Cost: one round, and it would have been an incident.

### 6. `match` on a write's `refused` is refused, inside a proof (gap; the family of SW-8706)

```stitchwort
theorem refusedLeaves ∀ (row: Row) (shop: Shop): (put row).leaves shop = shop ∨ (put row).refused = None :=
  match fits: (put row).refused with
    | None => Inr byComputing
    | Some _ => Inl ?
```

`E-MATCH-MOTIVE`: "generalising this `match`'s scrutinee makes its type ill-formed". Its first note, to make a helper, is the
answer: a theorem that any `Option` is `None` or is `Some`, and a `match` on that. Whether this has the same cause as SW-8706 I
don't know. Cost: one round, five lines.

### 7. No law that two joined writes are saved when each is (gap, new)

`Sql.Write.thenSaved` goes from the joined write to its parts. I needed the other way, `first` saves and `second` saves so
`first.then second` saves. Rewriting inside my own `put` ended in a long mismatch between two hidden `match`es. Stated for any two writes
it is one line: `rewrite free, alsoFree, one then other`. It belongs in the library. Cost: two rounds.

### 8. `Emit.forEach IO.printError` refuses a program that may fail (bug or a poor message, new; akin to SW-7737)

```stitchwort
def work (): {Emit Text, Fail} Nat := …
def named (): {IO, Fail} Nat := Emit.forEach IO.printError (() => work ())            -- E-ABILITY
def lambda (): {IO, Fail} Nat := Emit.forEach (line => IO.printError line) (() => work ())   -- checks
```

The first says ``add `Fail` to the function's type``, where it already is. The two mean the same, and the function's doc shows the
first form. Given `work` itself, not in a lambda, the message is better: it says that one used here may perform only `Emit` and `IO`.
Cost: one round.

### 9. A project and a type of one name (message, new; near SW-8136)

With `namespace Desk.Cobalt` and `type Desk` in `Desk.Store`, as a small project easily has:

- `Desk.Cobalt.refund` in a file that imports the type: ``no function `Cobalt` in `Desk.Store.Desk` ``, with no word that the namespace `Desk` was hidden by the import.
- `def Desk.with (desk: Desk)`, a method for the type: ``` `Desk` is a namespace of the project, and Desk.Proofs can't add to it ```.
  So the type can have no methods outside its own file.

Chapter 14 says not to name a namespace after a table, and doesn't speak of the model's type. Cost: two rounds.

### 10. Signing in before the first call, and staying signed in (gap, new)

`Client.signedIn` needs a token to begin with. I have none, so I give it a false one, `Secret.of "none-yet"`, and let the 401
fetch a real one. It works, and costs a refused call each time. As I put it inside the sync, each sync signs in again (seen in the company's
log). Round the server in `main` it would keep the token; the guide shows neither. `expires_in` can't be used at all.
Wanted: the token as an option, and an example of the OAuth form, which is the most common sign-in there is. Cost: none, but
an oddity in the program that a reader will ask about.

### 11. Small ones

- **Money is still a codec by hand** (known: SW-8555, SW-8616): 14 lines to read `"24.50"` and `24.5` as pence, through `Rat`. They
  worked the first time.
- **An id or an object** is 6 lines by hand. I found how in an accept example that `docs/syntax.md` links. The guide has no codec by hand in chapters 12 to 16.
- **`Json.unread` stops at a `Json.Tried`** (documented). On my page type it says `data[] (read by hand)`. So the check for a
  misspelt optional field, which chapter 12 tells you to do, has to be done again on the item's type.
- **A count as a `SafeNat`.** `kept: SafeNat` for a list's length is a plain mismatch with `Nat`, and no word of a way out. I took
  `@[json.digits] Nat`.
- **`Refused`** is a word of mine and of `Http.Problem`. The message is clear and says what to write (SW-8696 settled this). One round for each place.
- **`stitchwort search upsert`** is `E-SEARCH-PATTERN`, which says to quote it; three words give `E-TYPE-MISMATCH` with no such note. And `--in Std.Sql`
  answers "no declaration is in Std.Sql", though that is how one imports it.

## Went well, and should stay

- **The client, the tables and `tablesFit` checked the first time** I ran the compiler on them, 122 lines.
- **The first run over sockets was right,** with a hang-up, an expired token and a 429 in it. The tests on the fakes had already found all there was.
- **`Json.Tried` and `Json.sift`.** The bad item cost one field's type and one line, and its log line has the place, the field and the reason, and nothing of the value.
- **`Client.pages`, `Client.waiting` and `signedIn` together.** Each does its one thing, and the pages go on from where they were.
- **`Endpoint`.** One definition gave the server's routes, the command-line client and a test with both sides.
- **`L-SPLIT-TRANSACTION`** pointed at the one real gap between a read and a write in my program, and its third note was the right answer.
- **Proof by holes.** `?` shows the goal and what it computes to. That `storedIs` was two trivial cases, one of them only itself again, I
  could read off the screen. The messages for a missing case, for `rewrite` the wrong way round, and for a law with no receiver each named the mend.
- **PostgreSQL by the guide**: three commands, and `schema` wrote the file.

## When I had to read the library's source

1. `Sql/Sql.sw`, to see whether there is an upsert, and what `delete`, `insert` and `then` mean on the model.
2. `Sql/Laws.sw`, `Sql/Keyed.sw`, `Sql/KeyedWrites.sw` and parts of `List`, for the names of the laws. Chapter 15 has the laws for rules
   that are kept, and none for "this write is saved" (`deleteSaves`, `insertSucceeds`), which are there and good.

## The program

In the scratch folder `trial-12`: `company-api.md`, `src/Desk/` (`Cobalt`, `Store`, `Api`, `Service`, `Ctl`, `Tests`, `Proofs`), `migrations/`,
`servers/cobalt.py`, and `probes/` with the small programs above.
