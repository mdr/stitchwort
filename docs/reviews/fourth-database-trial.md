# Trial 4: a theatre's ticket shop, from the guide alone (SW-8316)

Everything asked for was built, run and proved, starting from the guide, `doc`, `search` and the examples: first test on the model after about 10 minutes, all routes on PostgreSQL after 15, both rules proved for every request and every mixture of requests after 29. Nothing stopped me for good. The worst trouble came afterwards, when I put a mistake into the finished program.

The program is in `SW-8316/` (Shop, Rules and Tests; the schema, the service and the breaks are left out): Shop 242 lines, Rules 382, Tests 90, Service 22, Migrate 9, and the schema the tool wrote. `stitchwort audit Theatre.Rules --no-search`: 23 theorems and 3 generated lemmas, 0 failed, 0 warnings.

**About the times.** The machine was heavily loaded (load average 146 when I looked at 00:05), so elapsed times are pessimistic; I give processor time where I have it. Times come from `date` except where marked as approximate.

**About me.** I am a model and read quickly. The order of difficulty should carry over to a person; the minutes won't.

## The design, and what the first rule needed

The obvious design counts the holds that are paid or still running at `now`, and a payment is refused if the hold has run out by its own `now`. **That design is false.** The guide says to read the clock before the transaction, so a payment can carry an older time than a booking that was saved before it (two copies whose clocks differ, or a request that waited). The booking sees the hold as run out and sells its seats; the payment then sees it as running and is accepted. I saw this while designing, before writing the program. Later I put the obvious design in to check, and a model test showed it: 13 seats of 10 sold (`[201, 204]` where the kept design answers `[201, 404]`). I did not try to prove the false design, so I can't say how the proof would have told me.

The design I kept: booking first deletes the show's holds that have run out, then counts every hold left. A hold that has been given up can't be paid. The rule then has no clock in it: the seats of all holds of a show, run out or not, are at most its seats. `neverOversold` gives the statement at any moment as a consequence. The other parts of the invariant are that every payment has its hold, every hold has its show, and shows have distinct keys.

## The five findings that matter most

### 1. One wrong column in a query, and the check gives no report for many minutes

In the finished program I changed `holdById` to compare `.show` instead of `.id`, and separately `holdsOf` to compare `.id` instead of `.show`. One word each; both still have the right type.

`stitchwort check`, `holdsOf` changed:

```
note: still checking `Theatre.Rules.heldKeeps`: over 500,000,000 evaluation steps so far, re-checking after an error at app/src/Theatre/Rules/Rules.sw:254:31 (E-ARITHMETIC: `arithmetic` can't prove `(seatsOf show middle.holds) + wanted.seats.value ≤ row), unfolding `Theatre.Shop.Hold.until` (it stops at 10,000,000,000)
check stopped early: stopped by SIGTERM, while checking Theatre.Rules.heldKeeps
  70.01s user 1.25s system 71% cpu 1:40.05 total
```

I stopped that one at 100 s. Run again with no limit, it had passed 4,000,000,000 steps after 12.5 minutes and had not finished; I stopped it there. `holdById` changed: no output at all in 35 s (22 s of processor time). With `check --only` on the one theorem and no limit it ended after **9 minutes, 5 min 36 s of them processor time**, and then printed the right error, without a counterexample:

```
[E-TYPE-MISMATCH] Error: `(Sql.is id).on (.show)` here, but `(Sql.is id).on (.id)` is expected
 287 │                             (Sql.Query.firstFrom (holdById id) way theatre hold found)
```

So the error was known early (the progress note at 500,000,000 steps quotes it) and shown minutes later. The correct program's whole check takes a few seconds.

The same mistake in a small file is told very well. `SW-8316/column.sw.txt`, 0.8 s:

```stitchwort
def holdById (id: Nat): Sql.Query Theatre Hold := Holds.table.all |> .whereIs .show id   -- meant .id

theorem foundIs ∀ (theatre: Theatre) (way: Sql.Way) (id: Nat) (hold: Hold)
    (found: (holdById id).first.means way theatre = Some hold):
    hold.id = id :=
  let (there, isIt) := Holds.table.all.whereSound ((Sql.is id).on .id) theatre hold
    (Sql.Query.firstFrom (holdById id) way theatre hold found)
  Sql.isSound .id id hold isIt
```
```
[E-TYPE-MISMATCH] Error: `(Sql.is id).on (.show)` here, but `(Sql.is id).on (.id)` is expected
    │ Note 1: this statement is false; a counterexample:
    │           theatre = { holds = [{ id = 1, show = 0 }] }
    ...
```

With the same lines inside a small handler's proof (`SW-8316/handler.sw.txt`, 47 lines) the wrong version takes 5.1 s of processor time against 0.6 s for the right one, and has no counterexample. In the app, moving those lines out of `paidKeeps` into a theorem of their own brought the good message back, counterexample included, in 9.5 s of processor time for the whole check.

- Expected: the message of the small file, in seconds.
- What saved me: the model tests. With `holdsOf` changed, three tests failed in 7 s, but only because I ran `test` on the test namespace alone.
- Would help: print the error in full when it is found, before any re-checking; give the re-checking after an error a small budget. In the guide: put what a read found into a theorem of its own ("the row found is in the table and has that number"), not inside the handler's proof.
- Guess: the re-checking tries to improve the message. The progress note says "re-checking after an error"; I haven't measured what it does.

### 2. With the default three tries, two copies of the service already answer some requests with a 500

Twenty rounds of six requests at once for the last seats, two copies, the service as the guide writes it:

```
rounds by answers:
  (201, 201, 409, 409, 409, 409) 17
  (201, 201, 409, 409, 409, 500) 3
500 POST /shows/15/holds: the transaction was tried 3 times and met a conflict or lost the connection each time; nothing of it was saved
```

Measured over 720 requests with the default: 8 were 500s. With `(tries := 10)`: none in 1,080. Each copy answers one request at a time, so at most two transactions ever competed.

- Expected: 201s and 409s only.
- What helped: the guide does say "3 times at most unless you give `tries`", and the log line is clear.
- Would help: a higher default, or a wait of random length between tries (I don't know whether there is one); the words "give `tries` to `Sql.overPostgres` for more" in the log line; and in the guide, that a few 500s are to be expected at 3.

### 3. The guide's proof for a transaction runs out of budget on a handler that only reads

My `GET /shows` reads two queries in one transaction. The guide's two lines (`match Sql.Closed.aroundIs …`, `rewrite same then before`) worked for the booking, the payment and `GET /sales`. Here:

```
[E-REWRITE-BUDGET] Error: `rewrite` couldn't decide whether a part of the goal is the rule's left side
  35 │     | Witness closed same => rewrite same then before
     │                                      ╰─── comparing them by computing ran out of budget, so the rewrite can't tell which occurrences to replace
     │     Note 3: this is about cost, not truth: the two may well be equal
     │     Note 5: state the step with `calc`, or rewrite with a more specific equation
```

The smallest program I found is `SW-8316/i1.sw.txt`, 36 lines: two linked tables with made keys, one query with two day bounds, one with an `or` and a group, a `let Some … else` before the transaction. It is a threshold: removing the links, the `let … else`, or `.withMade` on both tables makes it pass.

- What worked, found by reading `doc Std.Sql.StepsWithClock`: `Sql.StepsWithClock.keeps (Sql.StepsWithClock.bind (Sql.StepsWithClock.transaction (now way kept => now way kept => byComputing)) (found => byComputing)) before`.
- None of the notes leads there. Note 5's advice can't be followed: the equation is the library's.
- Would help: a law that a handler which only reads keeps every rule, or this one-liner in the guide under "a route that only reads"; and the error naming `Sql.Steps` when the rule is `Sql.Closed.aroundIs`.

### 4. Nothing is said of what a total means in a proof

"No more than there are" is a rule about a sum, probably the most common kind after "exists". The handler reads `(holdsOf show).total (Sql.the .seats).sumOrZero`. `doc Std.Sql.Expr.sumOrZero` answers `Theorems: none mention it`, a search for theorems with `sumOrZero` in the name finds none, and chapter 14 uses totals in queries only.

I wrote my own recursive `seatsOf` and proved by induction that the database's sum is that number (`sumIs`, 14 lines), then three more inductions: removing rows, changing rows, no rows. What made it possible was the note under a failed `byComputing`, which printed what the total computes to.

- Expected: a law such as "the value of a `sumOrZero` total is the sum of the field over the rows, as an `Int`", with laws for how that sum changes under `add`, `set` and `delete`.
- Would help: those laws, and a worked rule about a sum in chapter 14 (stock, seats, a balance).

### 5. Forgetting to give the tables says nothing about tables

`(tables := Tables.all)` left out of `Sql.overPostgres`:

```
[E-TYPE-MISMATCH] Error: type mismatch
 21 │ ╭─▶         Sql.overPostgres database Schema.current (notes := noted) (tries := 10) (() =>
 22 │ ├─▶           Http.serveWith (port := port) (request => respond request))))))
    │ ╰─── this is a function, but the expected type is `List Sql.Described`
```

It is caught at once, which is what matters. But it points at the body, which is right, and never says that an argument is missing or what it is called. Whoever hasn't just read chapter 14 has only the type's name to go on.

- Would help: "`tables` isn't given: `Sql.overPostgres` wants it before the body, as `(tables := [Jobs.table.described, …])`".

## The breaks, judged

| Break | What told me | Judgement |
|---|---|---|
| Transaction off the booking | `L-SPLIT-TRANSACTION`; the proof (`either the Sql.transaction is missing from it, or this proof is for other code`); the `Sql.everyOrder` test (`[201, 201]` for `[201, 409]`) | Excellent, three times over |
| The same, on PostgreSQL | first 20 rounds: nothing wrong. Next 60: 6 rounds sold 6 seats of 5 | Twenty rounds can miss it. The database afterwards held exactly those 6 oversold shows, all from this deliberately broken build |
| Column renamed in a migration only | plain `check` passes; `schema --check` fails; the service stops at the start, naming the column and the migration; with the schema rewritten, `holdsFit` asks "was customer renamed to name?" | Excellent. That `check` passes until the schema is rewritten is as the guide says |
| A route's proof forgotten | "this gives 5 proofs, but the goal takes 6", and the six routes | Good. It doesn't guess which one is missing |
| Wrong column, wrong type or no such field | "expected `Text`, but this has type `Nat`"; "did you mean `show`?" | Excellent |
| Wrong column, right type, in a query a proof is about | finding 1 | Bad |
| Wrong column, right type, in `release` | the check passes, rightly: the rule still holds. One model test fails | Right; the tests are needed too |
| `tables` forgotten | finding 5 | Caught, badly worded |
| Sales ordered by the wrong field | another real field: only my test notices. `.pence`: "the fields of `Sql.Group …`: `key`, `total`" | As good as it can be |

## Smaller findings

- **Clocks.** Chapter 14 says to read the clock before the transaction and doesn't say what follows: times don't come in the order of the transactions. A paragraph with an expiring hold would save someone a real fault. That others would fall into it is my guess.
- **No `Duration.ofMinutes`, and `now + holding` isn't `now.plus holding`.** Both errors were clear, and the first listed what there is.
- **A test helper with a number in the address.** `Http.Test.postText "/shows/${show}/holds" …` is `E-AUTO-STUCK`. Its advice ("test it there, with `if h: … then … else …`") is the long way round. What one wants is `Http.Test.to Post Paths.hold (show, body)`, which I found in the list `doc Std.Http.Test` prints; chapter 8 shows it with `Get`, chapters 12 and 14 don't use it. It then needs `{Fail}`, a second round.
- **`sold` needs `Throw ApiError`** although it refuses nothing, because `Sql.transaction`'s type has a `Throw`. The message was clear, the reason isn't.
- **`Sql.StepsWithClock` inside a transaction.** I used `Sql.StepsWithClock.forEachThen` in the body, where it must be `Sql.Steps.forEachThen`. The error is a type mismatch between two unfolded types and suggests neither name. The doc of `StepsWithClock.transaction` does say it.
- **The sales with titles** need three tables; the pipes join two and SQL text has no `sum`. I grouped by the show's number and looked the titles up from a second read. The guide says so plainly.
- **`search` and `doc` were slow at first**: several calls took over 100 s, each saying the library was being checked "once for this folder", more than once in the same folder. Later calls took seconds. See the note on the tools below.
- **`search 'Sql.Total'`** is `E-ARITY`, "needs 2 argument(s)". A newcomer types a name; a list of what mentions it would be kinder.

## What went well

- The migration tool, the first `apply`, the first start of the service and all its routes worked on PostgreSQL the first time.
- `Sql.keeps` proofs really do follow the handler. With `?` in each arm, the goals said what was needed.
- `@[sql]`, `faults`, `schema --check` and the check at the start: I couldn't get a mismatch past them.
- The second migration: applied with old copies running; one that was restarted said "the database is ahead of this program" and went on. Giving the new field the SQL default (`stage: Text := "main"`) was the whole change to the program, tests and proofs included. An old and a new copy side by side passed the rounds.
- `Sql.Steps` for the loop that deletes: the proof is as long as the loop.
- "Did you mean" and the lists of fields were right almost every time.
- `Sql.everyOrder` found on the model, every time, the race that PostgreSQL showed in 6 rounds of 80.

## Rounds on PostgreSQL

Shows of 5 seats, six requests for 2 seats each, two copies, 20 rounds a run.

| Program | Runs | Requests | 201 | 409 | 500 | Shows oversold |
|---|---|---|---|---|---|---|
| default tries (3) | 6 | 720 | 240 | 472 | 8 | 0 |
| `tries := 10` (one run with an old and a new copy) | 9 | 1,080 | 360 | 720 | 0 | 0 |
| no transaction, on purpose | 4 | 480 | 166 | 314 | 0 | 6 |

## Times

| Time | Since start | What |
|---|---|---|
| 23:20:31 | 0 | started reading |
| 23:26:58 | 6 min | schema written by the tool from the migration |
| 23:27:06 | 7 min | first check of the program: 3 errors |
| about 23:30 | about 10 min | first tests pass on the model (3 of 9; time approximate) |
| 23:35:44 | 15 min | all 9 pass |
| 23:35:45 | 15 min | all routes answered on PostgreSQL |
| 23:36:16 | 16 min | rounds with two copies |
| 23:37:36 | 17 min | proofs started |
| 23:47:03 | 27 min | every write but one keeps the rules |
| 23:48:55 | 28 min | handlers that write proved |
| 23:49:11 | 29 min | both rules proved for every request and every mixture |
| 23:50:44 | 30 min | second migration done |
| 23:50:52 to 00:05:54 | 30 to 45 min | breaking it, reducing the faults |

The two rules were proved together, as fields of one record, so they have one time. Stuck for over 3 minutes: only on finding 1. The test helper took about 3 minutes with its two rounds, and finding 3 took under a minute to get round and about 5 to reduce.

## Causes, from the repository (looked at after the findings were written)

- **Finding 2.** In `std/Sql/OverPostgres.sw`, `Sql.Live.stopped` runs the transaction again at once after a conflict (`if failure.isConflict => again link`), and nothing in that file or in `std/Postgres/Connection.sw` waits (no `Clock.pause`). So there is no wait between tries. That two transactions which conflicted tend to meet again is my inference.
- **Finding 1.** The note is written by `crates/elab/src/progress.rs` (`retry_note`): it marks a declaration being elaborated again after an error. I didn't look for why that is so slow here.
- The library I read is the one the trial's compiler uses, in the worktree `batch-39`.

## Not done, or not known

- I stopped the unlimited run with `holdsOf` changed after 12.5 minutes (8 min 18 s of processor time), so I don't know what it finally prints.
- I did not try to prove the design with the clock.
- The unique column is `payments.hold`. I tested paying twice one after the other, not at once.
- The rounds were for bookings only.
