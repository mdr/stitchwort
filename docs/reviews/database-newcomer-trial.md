# A newcomer writes a service with a database (SW-8119)

24 Dec 2026, on batch 46. One agent (Opus), playing somebody who knows SQL, HTTP and an ordinary typed
language and has read the guide: chapters 12, 13 and 14 whole, chapters 1, 4 and 6 skimmed, 2 and 3
glanced at, and 5, 7, 8 and 10 only searched. The rule: only `docs/guide/` at first; when stuck, the error
message, the guide again, `docs/syntax.md` by search, and std's source last. Every step past the guide
is a finding.

The service is a race's results, in [database-newcomer-trial/](database-newcomer-trial/), a project of
nine source files. Three tables: `clubs` (numbered by the database, a unique name), `runners` (numbered, a
unique bib, a club that may be null, a link to `clubs`) and `finishes` (a link to `runners`). Eight
routes. The rule proved about every request: everyone in the results is entered and has not withdrawn.

Times are an agent's, which reads and types in seconds. They show the order of difficulty, not what a
person would spend.

## Times

| When (GMT) | What |
|---|---|
| 14:08 | start; the guide read, the compiler building |
| 14:09 to 14:16 | tables, queries, routes, tests and first migration written while the compiler built. Everything past the guide was looked up here |
| 14:17 | first `schema` run: worked, with the timestamp column left out |
| 14:18 | first check: six errors with two causes of their own (obstacles 6 and 7) and one missing import |
| 14:19 | everything checks; 6 of 8 tests pass, the other two being my own expectations |
| 14:21 | every route answered by `curl` on PostgreSQL 18.7; the database stopped during a request and started again |
| 14:21 to 14:27 | the rule stated and proved, two minutes of it one check that ran away |
| 14:28 | a second migration carried through tables, routes, tests and proofs |
| 14:29 to 14:37 | the deliberate mistakes; two copies of the service run against each other |

## What worked at once

- **Tables, queries, a join, a total by group, a nullable link.** Once I had found how they are written,
  all of `Tables.sw` and `Queries.sw` checked on the first try, and the SQL sent was the SQL I would
  have written.
- **The migration tool.** `schema` wrote the schema file, `apply` ran the migrations. An edited
  migration was refused with "a migration that has run is never changed; write a new one".
- **The check on connecting.** On an empty database the service listed three missing tables and the
  migration not run. With a column it could not write, it said: `finishes.crossed is in the database and
  not in the schema, must be given, and has no default: every insert the library sends would be refused`.
  That is the best message of the trial.
- **The handlers on a real database.** Every route gave the status I expected the first time, the
  refusals too: a taken bib 409, a missing club 422, deleting a runner in the results 409.
- **A database that stops.** The request in hand and the next one got a 500, with the reason in the log
  only. After the restart the next request was answered, with nothing done to the service.
- **Tests both ways round.** My total by group had no order, and the test failed by showing one. That
  is a bug I would have shipped.
- **The second migration.** After `schema` was run again, the check named the column. After the field was
  added, it named each place in turn: the shape, the write, the handler, two lemmas, the test's rows. The
  whole change took about a minute.
- **The proof.** 190 lines, mostly in the shape of chapter 14's. `?` showed goals in my own names.

## Obstacles, in order of cost

### 1. A handler without its transaction passes the tests, the check and the theorem

I took `Sql.transaction` off `finished`, which reads the runner, decides and records the finish. The
service still checks and all 8 tests pass. The theorem fails with a message about something else,
``[E-REWRITE-NOTHING] `rewrite` found no `Sql.Closed.around _` in the goal``. The natural answer is to
delete the two lines that open the transaction, and then "every request keeps the rule" is proved again
([the change](database-newcomer-trial/probes/no-transaction.diff.txt)).

It is false on a database. I ran that copy beside a sound one and held a lock so that a withdrawal came
between the read and the write. Both requests answered 204, and the table held a withdrawn runner with a
finish. With the transaction, the same steps gave a 204 and a 409.

The theorem isn't wrong: it is about one request at a time on the model. Chapter 14 says so in "What is
trusted", and says that serializable transactions cover the rest. It doesn't say that this holds only if
each handler that reads and then writes is one transaction.

Since then (SW-8129) the service's theorem is stated with `Sql.keeps`, and the proof of the handler without its
transaction is refused. The diff above is against the proofs as they were.

What would remove it: a hint, or a line in `audit`, for a route that performs more than one database
operation outside a transaction. Failing that, a sentence in chapter 14 beside the theorem.

### 2. Joins, groups, chosen columns, nullable and unique columns are not in the guide

Chapter 14 says "The pipes cover selects of one table, joins, groups and totals" and shows neither a join
nor a group. It names `.withUnique` as "not used here", mentions `Sql.isNull` once, and never says that a
nullable column is an `Option`. The reference says "joins" and gives one line on `groupBy`. I read
`Join.sw` and `Totals.sw` to write this:

```stitchwort
Finishes.table.all.join Runners.table.all Event.finishOf.toTarget
  |> .ordered (Sql.ofLeft (.seconds)).ascending
  |> .select (Sql.Choice.of (bib name seconds => { bib, name, seconds })
    |> .with (Sql.ofRight (.bib)) |> .with (Sql.ofRight (.name)) |> .with (Sql.ofLeft (.seconds)))
```

None of `join`, `toTarget`, `ofLeft`, `ofRight`, `select` or `byKey` can be guessed. A real service needs
a join on its first day. This was the most reading of the trial.

What would remove it: a section in chapter 14 with one join, one group and one nullable column.

### 3. No dates or times

`Sql.Kind` has text, whole numbers and booleans. A race wants a time of arrival, and `timestamptz` is
what anyone would write. The tool answers clearly: `finishes.crossed is timestamp with time zone, a type
the library has no kind for: the column is left out`. But it exits 0. As I first wrote the column
(`not null`, no default), the service then refused to start; that the column makes every insert
impossible is known when the schema is written, and is said only on connecting.

I gave the column `default now()`, so the database records a time that the service can never show. The
guide doesn't say that dates are missing, not even under "What isn't there".

### 4. Migrations: a bare error code, and a port that becomes 5432

A migration with a misspelt table name:

```text
error: 0003_chip.sql failed, and nothing of it was kept: error 42P01
```

PostgreSQL's own message names the relation. The code alone sends the reader to PostgreSQL's appendix and
then through the file by eye. The library keeps server messages back so that no row's value leaks, but
this text is the author's own file. A misspelt database name is `sign-in refused: error 3D000`.

A port that isn't a number is read as 5432 (`port.toNat.getOr 5432` in `Sql.Migrate.command`), so
`apply 127.0.0.1 5481g …` runs the migrations on whatever server has the usual port. On this machine none
did, and the message was `can't connect: Refused`, without the address.

### 5. A proof about a delete has no law to lean on

A runner in the results can't be deleted, because the finish refers to the runner. The rule's proof needs
that fact, and it isn't in the library: `Sql.Table.deleteSaved` says what is left and that keys are
distinct, not that references still hold. I took the library's `settle` apart by hand: `removeLeaves`,
20 lines, plus most of `removeFair`. Every service with a link and a delete will want the same lemma.
(Since added, as `Sql.Table.deleteIntact` and `Sql.Link.intactFinds`; `Proofs.sw` now uses them.)

### 6. A type named like its namespace makes the namespace's children disappear

Chapter 14 names its model type `Shop`; chapter 6 names its project's namespace `Shop`. I did the same
with `Race`, and `import Race.Schema (Schema)` failed:

```text
[E-IMPORT-UNKNOWN] Error: there's no namespace `Race.Schema`
```

while a note two errors below said ``Schema` is the namespace `Race.Schema``. Renaming the type to `Event`
cured it. I found that by guessing.
[Reproducer](database-newcomer-trial/probes/type-named-as-namespace/): two files; it checks if the type is
renamed.

### 7. A test's address must be written out in full

My helper `Http.Test.postText "/runners/${runner}/finish" …` was refused: `the text given to
Http.Test.postText has runner in it, so it can't be checked here`. The message is clear, and its advice
(`if h: … then … else …`) is no use in a test. Chapter 8 says that an address a
server refuses doesn't compile, not that a computed one never does. I wrote every address out.

### 8. A `cases` that runs away

A wrong step in my proof printed only progress notes:

```text
note: still checking `Race.Proofs.removeFair`: over 250,000,000 evaluation steps so far, re-checking after an error at …:100:72 (E-CASES-BUDGET …) (it stops at 10,000,000,000)
```

The error was known after 20 million steps, and the checker went on past 500 million, until I stopped it
at 100 seconds. It names the right place, so I replaced the step. Any other errors in the run are lost
when it is stopped. Two of the deliberate mistakes met the same kind of wait in the proofs: one took 158
seconds to say anything, though its first error was a false `faults` theorem known in seconds.
[Reproducer](database-newcomer-trial/probes/runaway-cases.sw.txt).

### 9. Smaller things

- **Nothing asks for the `faults` theorems.** With `Fit.sw` deleted, everything checked, and the service
  started and served with a table one column behind its schema, with no note about that column.
- **A delete or a `set` that matches nothing is `Ok`.** Deleting runner 3 twice gave 204 twice. A 404
  needs a read first, in a transaction. The guide doesn't say so.
- **`Http.noContent` and the method `Delete`** are in no chapter.
- **`schema`'s arguments** are not in the chapter's text, only in a comment in `workshop-migrate.sw`,
  without the last one, the namespace, which a project needs. `schema --check`, which a build wants, is
  only in the library's source. Without it, a new migration with an old schema file passes every check.
- **`import Race (..)` doesn't bring `Runners.table`**, since `Runners` is no type. The error is only
  `not in scope`, with no suggestion; `Race.Runners.table` works.
- **A test of the SQL text**, which the chapter teaches, broke when a column was added that it doesn't
  concern: a join lists every column of both tables.

## Mistakes on purpose

Each in a copy of the finished service. "Where" is whether the first error is at the mistake.

| # | Mistake | Message, shortened | Says what to do? | Where |
|---|---|---|---|---|
| 1 | a column left out of the shape | `` `.id` can't be a field here … a field of `(category: Text) → _` is expected, which is not a record `` | No. It never says a column is missing | No: at `key` |
| 2 | two number columns swapped | `` `{ runner \| id = runner.bib, bib = runner.id }` and `runner` aren't equal `` | Yes, for a careful reader: it shows the swap | Near: at `whole` |
| 3 | two columns of different types swapped | ``expected `Nat`, but this has type `Text` `` at `.with (.name)` | Yes | Yes |
| 4 | text in a filter on a number | ``expected `Nat`, but this has type `Text` `` | Yes | Yes |
| 5 | `.whereIs (.club) id` on a nullable column | ``expected `Option Nat`, but this has type `Nat` `` | Mostly: `Some id` follows | Yes |
| 6 | `.fetch` left out | ``no `Json.Codec` instance for `Sql.Ordered Event (Sql.Joined Finish Runner) Placed` `` | No. "This is a query, not its rows: `.fetch` it" would | Yes |
| 7 | `.save` left out | ``these patterns match a `Result`, but the argument has type `Sql.Write Event` `` | Half: the word `save` is missing | Yes |
| 8 | the wrong body type on a route | ``expected `Arrival`, but this has type `Entry` `` | Yes | Near: at the handler's argument |
| 9 | no `Sql.transaction` | only the proof fails: `` `rewrite` found no `Sql.Closed.around _` `` | No (obstacle 1) | No |
| 10 | the read in a transaction, the write after it | nothing without the proofs; with them the check hadn't ended at 80 s | No | No |
| 11 | a table's name misspelt in `Sql.table` | `the schema has no table runers` | Yes | In the `faults` theorem |
| 12 | a table's name misspelt in a link | `runners.club refers to clubs in the schema and is not in its referredBy`, and that it lists `runers.club` | Yes, from the second line. `referredBy` is a word the guide doesn't use | In the `faults` theorem |
| 13 | `.withReferrer` left out | `finishes.runner refers to runners in the schema and is not in its referredBy` | Mostly: it doesn't name `.withReferrer` | In the `faults` theorem, after 158 s with the proofs in place |
| 14 | `.withMade` left out | ``runners.id is numbered by the database in the schema (identity always): declare it with `made` here`` | Yes (the pipe is `.withMade`) | In the `faults` theorem |
| 15 | `.withUnique` left out | `runners (bib) is unique in the schema and not here` | Yes | In the `faults` theorem |
| 16 | a nullable column as a plain `Nat` | `runners.club may be null in the schema, so its type here must be an Option` | Yes | In the `faults` theorem, and at each use |
| 17 | `insert` on a numbered table | ``expected `Nat`, but this has type `()` `` at the handler's `id` | No: nothing mentions `add` | No |
| 18 | `Sql` left out of a handler's row | ``add `Sql` to the function's type (`-> {Sql Event} …`), or handle it`` | Yes | Yes |
| 19 | a rule made false: the check for "withdrawn" disabled | a type mismatch in the proof, in the arm for the case that broke, with 40 lines of `(match (match … with …) with …)` | Half: the arm is right, the text unreadable | In the proof |
| 20 | `RACE_DB_USER` not set | `RACE_DB_USER is not set: it says who to sign in to the database as` | Yes | Yes |

Eleven of the twenty say plainly what to do. The `faults` theorems account for much of that. Their
messages arrive under the heading "`byDecision` can't be called … this needs a proof that can't exist",
which hides a good sentence in Note 1 and repeats it in Note 2.

## What I looked up outside the guide

| What | Where |
|---|---|
| `join`, `toTarget`, `ofLeft`, `ofRight`, `select`, `Sql.Choice` with a join | std, `Sql/Join.sw` |
| `groupBy`, `Sql.count`, `Sql.byKey` | `docs/syntax.md`, then std, `Sql/Totals.sw` |
| that a nullable column is an `Option`, and that a link may start from one | std, `Sql/Sql.sw` |
| that there is no date type | std, `Sql/Sql.sw` |
| the `schema` command's namespace argument, and `--check` | std, `Sql/Migrate.sw` |
| the cases of `Sql.Clash` | std, `Sql/Sql.sw` |
| `Http.noContent` | std, `Http/Http.sw` |
| `Sql.Query.firstFrom`, `firstNone`, `Sql.isHoldsNat`, `whereSound` | std, `Sql/Laws.sw` and `Sql/AbilityLaws.sw` |
| `List.memMap`, `memFilterIntro`, `findNoneFails` | std, by grep |

I read std before writing the queries instead of after failing, so some of this might have come from
error messages or `stitchwort doc`.

## Which parts read badly

- **The shape.** `runners` names its six columns in the record, in the lambda's parameters, in the
  record it builds, and in the `.with` pipes. The schema and the SQL make six places. `whole` and `key`
  are then the same line in every table.
- **`Sql.link "runners" (.runners) (.club) "clubs" (.clubs) (.id)`**, six arguments in a row, two of them
  names typed again in the table. The chapter explains why; it still reads as a puzzle.
- **`removeLeaves` and `removeFair`** in `Proofs.sw`: they are about the library's `settle`, not about a
  race.
- **The theorem's nesting**: `Http.Route.onKeeps _ _ _ _ _` five underscores at a time, and six arms of
  `=> before` to say that every refusal changes nothing.
- **`main`**: four handlers round the server, the same in every service.

The routes, the handlers and the tests read well. I would show those to a colleague.

## Five changes that would help the next newcomer most

1. **Say when a handler reads and writes outside a transaction** (obstacle 1): a hint or an `audit` line,
   and a sentence beside the chapter's theorem. The others cost time; this one gives a proved rule that
   is false in production.
2. **A section of chapter 14 with a join, a group, a nullable column and a unique one**, plus the
   `schema` command written out and `noContent` (obstacles 2 and 9).
3. **A date and time kind** (obstacle 3). Until then, a line under "What isn't there".
4. **Migration failures with the server's message, and a port that must be a number** (obstacle 4).
5. **Messages that name the missing word**: `.fetch`, `.save`, `add`, "the shape has no `withdrawn`"
   (mistakes 1, 6, 7 and 17). Each is a mistake of the first hour.

Next would be the law about a delete (obstacle 5) and the import (obstacle 6).

## What I did not manage

- **A date or time the service can use.** The column exists; the service can't read it.
- **My first try at row 10** (a write after the transaction) was a syntax error of my own. The row
  is the second attempt.
- **The end of two slow checks.** Row 10 and the runaway `cases` were stopped at 80 and 100 seconds; I
  don't know whether they end.
- **A lost `COMMIT`.** The database was stopped while a statement waited on a lock, not while a commit was
  on its way.
- **A password.** The trial's database trusted local connections, so signing in was not tried.

## Would I choose it?

For a small service on one database, I would now consider it. The database half behaved better than
libraries I know: it refused to start against the wrong tables and told me why, and my tests found an
ordering bug with no database running. Before trusting its theorems with other people's data I would want
the first change above, because the theorem is the reason to choose it.
