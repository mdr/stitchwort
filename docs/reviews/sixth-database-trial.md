# Sixth trial: a theatre's box office, from the guide alone (25 December 2026)

**Verdict.** I wrote the service, proved both rules and the promise about `POST /orders`, and ran two copies on PostgreSQL in about 13 minutes from opening the brief, and was never stuck for over 3 minutes. What still falls short is what you are told when a handler and its proof disagree: the error is quick and points at the right arm, but in six of the fifteen breaks it didn't say what was wrong.

The program is in [sixth-database-trial/app](sixth-database-trial/app): `Service.sw` (tables, queries, handlers), `Rules.sw` (the proofs), `Tests.sw`, `Migrate.sw`, and `Schema.sw`, which the tool wrote. The small programs are beside it (`small/way.sw` is `way.sw.txt` there); the whole output of each break was not kept.

What is proved, for every request, every `way`, any clock and any mixture of requests (`everyMixtureSound`):

- each ticket's order is there, and its seat is a seat of that order's show;
- each order's show is there, and allows as many tickets as the order has.

For the handler of `POST /orders` (`orderPostedKeeps`): a success carries the number of an order for that show and customer, with a ticket for the seat at each place asked for. This is about the handler given a body that was read, not about the HTTP bytes. I found no rule false of my program. The audit passes, with no open goals.

## The five findings that matter most

### 1. When a handler and its proof come apart, the message doesn't say at which step

Leaving out a test, answering a later read with the first one's `way`, or naming the wrong add all give the same kind of message: a `Keeps` of something, against `before`. Smallest program, `small/way.sw`: two reads by key and a write in a transaction, where the second `match` says `way` and should say `way.asked`.

```
[E-TYPE-MISMATCH] Error: type mismatch
 28 │               | None => before
    │ Note: expected: (Std.Effect.runPure (handle (handle (handle … with …) with …) with …) { world = { now = shop, kept = [shop], way = { way | orders = List.drop … 1 } }, used = True }).Keeps (shop => Sound shop) (left _ => Sound left)
    │          found: Sound shop
```

In the full service the longer handler (break 5b) loses even that clue: it prints `kept = …, way = …`. `small/decision.sw` (the program lost a test that the proof still splits on) shows two library `match`es and "two different `(match …)` appear here", though the cause is one decision too many.

- **Expected:** "the program's next step here is the read `(byId job.after).first`, answered `way.asked`; the `match` above is on `… way`, so it decided nothing". For the test left out: "this `match` on `asked.length > show.most` splits on nothing in the goal".
- **Would have helped:** a warning at any `match` in such a proof that changes neither the goal nor a hypothesis. That one line would cover breaks 3, 5 and 5b. Break 2c needs its own: the handler saves `newTicket number seat` and the loop's proof says `newTicket order`, and both names are in the message but not set against each other.

### 2. A handler proved with a promise about its answer has to be proved again, or needs a law that isn't there

`Sql.keepsAnswering` is the stronger statement, but the theorem for the service wants `Sql.keeps`. I searched the theorems about both and found nothing that goes from one to the other. Chapter 15 proves `finished` twice, once for each. Smallest program, `small/keeps.sw`:

```
theorem ruleOnly … (kept: Sql.keepsAnswering rule holds shop way prog): Sql.keeps rule shop way prog := kept

[E-TYPE-MISMATCH] expected `(Sql.pieces way prog shop).Keeps rule (left _ => rule left)`, but this has type `Sql.keepsAnswering rule holds shop way prog`
```

- **Expected:** a library theorem such as `Sql.keepsAnswering.keeps`.
- **What I did:** proved it myself by recursion on `Sql.Pieces` (`weaker` and `ruleOnly` in `Rules.sw`, about 17 lines). That needed the constructors of a type the guide never mentions.
- **Would have helped:** the law, and a line in "About the answer" saying to prove the stronger one only.

### 3. A column narrowed to `integer` passes everything until the service starts, and the guide says otherwise

With `most integer not null` in the migration, all of these succeeded: `schema` (exit 0), `schema --check` (exit 0; run once, before the library was replaced), `check`, and `apply`. Only the start refused, by which time the migration had run. What `schema` prints:

```
not in the schema file's data: shows.most is integer, read as bigint: what integer holds less than bigint is not in the schema
wrote src/Theatre/Schema.sw: 4 tables
```

Chapter 14 says that `schema` "already says so, with the `alter table` line that widens the column". It didn't say that the service won't start, and gave no such line. The start does both, and very well (`alter table shows alter column most type bigint`).

- **Expected:** what chapter 14 promises, and a failure from `schema --check`, which is there for build scripts.
- **Note:** the title of a recent commit, shown to me before I began, says that the message of `schema` has been changed. The compiler I was given may be older than that. I didn't look further.

### 4. The small database that shows a wrong query appears for one row, and not for all the rows

Chapter 15 promises that a theorem about what a read found "shows a small database for which it is false". It does for `.first` and doesn't for `.reading`. `small/column.sw` has both, with the same mistake (`.id` for `.after`). For the first:

```
Note 1: this statement is false; a counterexample:
          shop = { jobs = [{ id = 0, done = False, after = 1 }] }
```

For the second there is only the mismatch: `(Sql.is id).on (.id)` here, but `(Sql.is id).on (.after)` is expected.

- **Expected:** a counterexample in both. The mismatch is good by itself, so this costs little when the proof names the column.
- **Related gap in the guide:** it shows `jobFound` for `.first` only. For a list I had to find `allowedFrom` and `fetchAllowed` with `search`. A second example of three lines would do.

### 5. A wrong value in a new row is reported by the names of two functions, not by the field

Break 2a is `seat = order` for `seat = seat.id`, in the add. Smallest program, `small/number.sw`:

```
[E-TYPE-MISMATCH] Error: `newJob after` here, but `other => Sql.Table.add Jobs.table (meant other)` is expected
```

- **Expected:** "the rows differ in `after`: `after` here, `other.id` there".
- **Why it matters:** the pattern of `sql-keeps-list.sw` writes the row once in the add and once in the proof, so this message is the one a newcomer gets for this mistake. The model's tests show it at once (409 for 201), so I would have found it there.

## Smaller findings

- **A bracket left off a long import list hides its own error.** With `import Std (` over several lines and no `)`, the first error is right and stands first (`expected ')', but reached the end of the declaration`). Then come "`Fail` isn't an ability" and the like: 10 errors in 131 lines for my project, 4 errors for the 8 lines of `small/bracket.sw`. Without the bracket on a one-line import the rest is folded into "can't be checked until it's fixed", which is much better, and the same would do here. The caret is at the end of the last name, with no "the list opened here".
- **The advice to write `?` works, but not as described.** The guide says that the goal shows the wanted `way` in front of `.arrange`. That part was cut (`inside.world.way.ar …[97 characters left out; --full-goals shows them]…`). The answer was elsewhere in the same goal, as `way = way.asked`, which is easier to read. The guide could say to look there.
- **An unknown constructor suggests the wrong type.** In a `match` on a `Sql.Pieces`, `Last` gives "the library has `Sql.Attempts.Last` or `Sql.Pieces.Last`: … `import Std.Sql.Attempts (Last)`". The type matched on is known, so it should name `Sql.Pieces`.
- **`E-REWRITE-NOTHING` doesn't try the other direction.** Twice I wrote `rewrite isFirst` for `rewrite <- isFirst`. The message was enough; "the other side, `one`, is in the goal" would have been quicker.
- **Setup that isn't in a rule of thumb.** The guide has no table of what each kind of write needs in a proof. I pieced it together from `thenSaved`, `savedIs`, `deleteKeyed`, `insertNew` and `addEachSaved`. `thenSaved`, for a write joined with `.then`, isn't mentioned in chapter 15 at all.
- **A lemma I had to prove that seems general:** filtering first leaves no more of a kind, `((xs.filter p).filter q).length ≤ (xs.filter q).length`. Counting the rows of a group after a delete wants it.
- **A moment with nine decimals** is refused as "expected a moment such as "2026-12-24T14:08:01Z", found "2027-05-02T19:30:00.123456789Z"", which doesn't say that a column holds microseconds.
- **`List.range n`** isn't a list of `n` numbers: it wants two ends. The message ("it is a function: apply it first") led straight to it.
- **`", ".join texts`** isn't how `Text.join` is called. The message gave the right form.

## What went well

- **The first check of 250 lines of service had one error**, and the first tests to run passed. `@[sql]`, the links, `withUniqueAll` with three columns, `whereNone`, `groupBy` over a join and the date holes all worked as chapter 14 shows them.
- **`tablesFit`** names a table left out of the list in plain words, and says what to add.
- **The proof loop is quick:** 3 to 9 seconds a check once the library was checked, on a machine with a load of about 100. `?` shows readable goals.
- **`stitchwort doc`** of `mapAdds`, `addEachSaved` and `Keyed` has the example to copy. `search` by a pattern found nearly all else.
- **The transaction is asked for from every side:** `L-SPLIT-TRANSACTION` names the write and the read, `rewrite same` says "the code this goal is about has no `Sql.transaction` at this point: either it is missing from the code, …", and two model tests fail.
- **On PostgreSQL it did what the model did**, the first time. With the database stopped, a request was a 500 with the reason in the log only, and the next one after a restart was answered.

### Chapters 14 and 15, read from start to end

Chapter 14 reads well as a story, and its tables (tests, orders, clashes) are what I went back to. It is long: the second half (what runs out, SQL text, when it is in use) is reference, which I read once and mostly did not need. "Something that runs out" is excellent, though a newcomer may think it applies to "not after the show has started", where nothing is shared and it doesn't matter; a sentence on that would help.

Chapter 15 begins very well: the six steps, the table of what to `match` on, and the table of `way.asked` and `way.next` gave me the shape of every proof. It is weakest on exactly this service. An order with its lines is the commonest case there is, and it gets five lines and a pointer to `sql-keeps-list.sw`. Without that file I doubt I would have got through; with it I copied the loop's proof. It deserves a section of its own. I would move "Kept by looking first" after it.

## Times

Clock times on 25 December. The lost minutes from 06:11 to about 06:15, when the compiler's library changed under it, are left out of the durations, and what was measured then was done again.

| Step | At | From the start |
|---|---|---|
| Brief read | 05:53:30 | 0 |
| First check in a new folder (the guide's workshop tests), 2 min 46 s | 05:56:23 | 3 min |
| Schema written by the tool | 05:58:45 | 5 min |
| Service checked, with one error | 05:59 | 6 min |
| Model works, 9 tests pass | 06:00:26 | 7 min |
| Each write proved | 06:04 | 11 min |
| Each handler proved, with the promise about the answer | 06:04:29 | 11 min |
| Whole service and any mixture proved | 06:05:38 | 12 min |
| PostgreSQL works, two copies | 06:06:04 | 12½ min |
| Ten rounds and 240 mixed requests, database looked at | 06:06:17 | 13 min |
| Breaks 1 to 6 and 8 | 06:10 | 17 min |
| Break 7, the race and the small programs (redone) | 06:21 | about 23 min |

Places where I was stuck for over 3 minutes: none. The longest was the missing law of finding 2, under a minute. I am a language model that writes hundreds of lines in a minute, so these times say little of a person's; the number of failed checks says more. `Rules.sw` took 9 checks from nothing to proved, 7 of them with an error or an open goal.

**On PostgreSQL.** Ten rounds of six requests at once for the same two seats, over two copies: each round one 201 and five 409. Then 40 rounds of six mixed orders and deletes: 39 orders made, 32 deleted, 7 left in the database, which agrees. No ticket was on a seat of another show, no order was over its most, and none was without tickets.

**The same without the transaction** (break 1, built and run on a database of its own): the answers for the ten rounds were the same, one 201 and five 409. But after both loads 133 of 160 orders had no ticket: requests answered 409 had left their order behind. Counting the answers alone would have shown nothing.

## The breaks

"First" is the first line with an error, "end" the end of `check` for the whole project. The machine was busy, so take them as rough.

| Break | First | End | What you are told | Good? |
|---|---|---|---|---|
| 1. No transaction round `POST /orders` | 5.0 s | 6.8 s | The lint names the write; the proof says that the code has no `Sql.transaction`; two model tests fail | Very good |
| 2a. Ticket's `seat` is the order's number | 5.0 s | 10.2 s | `newTicket order` here, `ticketFor order one` expected; tests fail with 409 for 201 | Place right, reason missing (finding 5) |
| 2b. Ticket's `order` is the seat's number | 5.0 s | 10.3 s | The same message | The same |
| 2c. The handler gives the show's number as the order's | 7.1 s | 24.9 s | 74 lines; the wrong name is in the middle | Poor (finding 1) |
| 3. No test of the most tickets | 5.2 s | 19.1 s | "type mismatch" at the arm for that test; a model test fails, 409 for 422 | Place right, reason missing (finding 1) |
| 4a. Wrong column, all the rows | 5.0 s | 9.6 s | `.id` here, `.show` expected | Good, no example database (finding 4) |
| 4b. Wrong column in the delete | 5.0 s | 9.0 s | `.seat` here, `.order` expected, then 20 lines about library `match`es | Good first line |
| 4c. Wrong column, one row | 5.0 s | 10.0 s | The columns, and a database for which it is false | Very good |
| 5. Later read answered as the first, in `cancelled` | 6.5 s | 9.6 s | `Keeps` against `Sound theatre`; `way = { way \| orders = List.drop … 1 }` is in it | Poor unless you know (finding 1) |
| 5b. The same in `ordered` | 5.7 s | 22.1 s | The same, with `way = …` | Poor |
| 6. A table left out of the list | 5.0 s | 8.4 s | "the schema's table tickets is not in the program's list of tables: add its `.described`" | Very good |
| 7. An `integer` column | at the start of the service | under 10 s | `schema` notes it and succeeds; the start stops, with the `alter table` line | Late (finding 3) |
| 8a. No `)` on a one-line import | 1.8 s | 1.9 s | "expected `)`", and what waits for it | Good |
| 8b. No `)` on a many-line import | 1.0 s | 1.0 s | The same, then 9 more errors | First error good, the rest noise |
| 8c. No `(` | 1.8 s | 1.8 s | "expected `(` and the names to import, but found `ApiError`" | Good |

## Measured, and only guessed

- **Measured:** everything in the tables and quoted output. Each break was timed once.
- **Guessed:** what a person would find hard; that a warning at a `match` that decides nothing is possible to give; that the compiler I had is older than the change to `schema`.
- **Not proved or tried:** that no two tickets have one seat is left to the unique constraint, and isn't in the rule (the model and PostgreSQL both refuse it). That no order is without tickets isn't in the rule either.

## What I knew beforehand

The project's own instructions were in my context before I started. I used nothing of what they say about the language on purpose, but can't rule out that they made its syntax less strange. The two things I know came from outside the folder are the commit title mentioned in finding 3, and the location of the library when the compiler stopped. While it was stopped I copied the library from a worktree into my folder to get going, removed one kind of attribute line from the copy without reading the files, and deleted it when the right one came. No result above rests on it.
