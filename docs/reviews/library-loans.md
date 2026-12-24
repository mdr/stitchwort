# A newcomer writes a service on a database (SW-8030)

24 December 2026, 10:49 to 11:23. One agent (Fable) playing a backend programmer who has read the guide and never seen `Std.Sql`. Allowed while building: `docs/guide/`, `docs/syntax.md`, `docs/codes/`, `stitchwort search`, `doc`, `check`, `lint`, `test`, `run`, `audit` and their messages, the first three sections of `docs/proposals/sql-library.md`, and `docs/proposals/sql-ability/made-keys.sw`. Not the `sql-*` examples, the other design notes or the library's source, unless stuck for five minutes on one thing. Compiler: batch 38's, with this worktree's std.

The project is [library-loans/](library-loans/): a village library's lending desk. Three tables (books, readers, loans), five requests over HTTP and JSON, tables made by a migration, the schema file written by `Sql.Migrate.command` and checked when the service connects.

Since SW-8060 the repo's tests check it and run its tests (`examples::the_review_services_and_programs_still_check`, in `crates/cli/tests/running/examples.rs`), so a library change that breaks its proofs or tests is noticed.

## Summary

The service was written, tested on the model both ways round, run on a real PostgreSQL 18.7 and all three rules proved in **34 minutes**, against the 75 expected. Every theorem passes `stitchwort audit` (25 theorems, 0 failed, 0 with warnings, so none is vacuous).

What stopped or misled me, dearest first:

1. **The model answers a clash where PostgreSQL ends the program.** A loan of a book that isn't there: on the model, `Err (Missing "loans" "book" "books")`, and my test of the 404 passed both ways. On the real server the same request ended the whole service with `error 23503 (loans_book_fkey)`. This is the one finding that would have reached production.
2. **A rule about the whole service took as long as everything else in the proofs together**, and I had to read `examples/accept/sql-service.sw` to finish. Three separate obstacles, one of them a type mismatch whose two sides print the same.
3. **No law says an ordered answer without a limit holds every row.** "The overdue list holds *exactly* the overdue loans" has its "only" half in the laws and its "every" half nowhere. I got it by opening `Sql.Ordered.Allows` by guesswork.
4. **A table named as the proposal names it (`Loans.table`) can't be used from another namespace**, and a project named after its main table can't declare it at all.
5. **`.any.fetch` is a `List Bool` and `.total … .fetch` a `List (Option Int)`**, though both docs say "one answer, always".
6. **A `match` in a theorem's statement is read as a `Bool`**, so `after = library` became `library == library`, which nothing proves.
7. `cases` on a handler: runs out of steps (expected), walks into a hypothesis it should leave alone (2 minutes of checking), and keeps a case alive that holds `x = Some v` and `x.isNone = True` together.
8. Small things: section 10 below.

The database-made numbers and a lost connection ending the service were named in the brief as known, and are only mentioned where they shaped the code.

## How it went

| Time | What | Lost |
|---|---|---|
| 10:49 | Start. Read chapters 12 and 13, the proposal's first three sections, `made-keys.sw`; `stitchwort doc Std.Sql` (500 lines) and the docs of some thirty names. Started PostgreSQL in the background | |
| 10:53 | Tables written. First check: six `E-FOREIGN-NAMESPACE` (finding 4). Renamed the project | 1 min |
| 10:55 | `Sql.Migrate.command` behind a three-line `main`; `schema …` wrote the schema file at the first run | 1.5 min finding `IO.args` |
| 10:56 | Queries and the three writing requests. Imports of `Loans.table` refused two ways (finding 4), `.any.fetch` a list (finding 5) | 4 min |
| 10:58 | Routes, `main`, six tests on the model, each run both ways round: five passed at the first run, the sixth had a path built at run time | 1 min |
| 10:59 | `apply` on the real database, the service started, four `curl` calls, and the service was gone: finding 1. Probe written; worked round by reading the book and reader first | 4 min |
| 11:00 | Real server again: every answer as the tests said. Two lends of one book at one moment, through two copies of the service, 15 rounds: always one 201 and one 409 | 0 |
| 11:01 | Database stopped under the service: it exits (known). Schema check at start tried with a changed database: it stops, in a clear line | 0 |
| 11:03 | Proofs begin. Rule 1 for a lend, as a fact about the handler | 5.5 min |
| 11:11 | Rules 1 and 2 for all three handlers | 2.5 min |
| 11:14 | Rule 3: only, every, oldest first, and on the model | 3 min |
| 11:15 | The rules restated over `respond`, every request at once: findings 2a, 2b, 2c | 5.5 min |
| 11:21 | `audit`, `lint`, `fmt`, `schema --check`, a last run on the real server | 2 min |

## Findings, dearest first

### 1. The model says `Missing`; PostgreSQL ends the program (bug, or a law the docs don't state)

`lend` first read as the proposal's table suggests: insert, and turn each `Sql.Clash` into a status.

```
match (Loans.table.insert { id, book, reader, … }).save with
  | Ok _ => id
  | Err (Sql.Clash.Missing _ "book" _) => Http.refuse Status.notFound "no_such_book" …
```

On the model, both ways round, a loan of book 9 was a 404 and the library was unchanged: the test passed. On PostgreSQL:

```
$ curl localhost:58030/loans -d '{"book":9,"reader":2}'
(no answer)
listening on 127.0.0.1:58030
error: the database failed inside a transaction, and nothing of it was saved: error 23503 (loans_book_fkey)
```

and the service had exited with status 1. The smallest form is [library-loans/probe-missing-reference.sw.txt](library-loans/probe-missing-reference.sw.txt): one `insert … .save`, no transaction, no HTTP.

```
model, alone: Missing loans book books
error: the database refused a statement: error 23503 (loans_book_fkey)
```

`Sql.Step`'s doc does say "any other refusal arrives as the database's error". But `Sql.Clash`, `Sql.Table.insert`, `Sql.Write.save` ("`Err` is the constraint that refused it") and `Sql.onModel` ("the model never meets a conflict and is never down") all read as if a clash the model answers is a clash the database answers. `Sql.onModel`'s list of what a model test can't see doesn't have this in it.

This is not the known "lost connection stops the service": the connection was fine. It is the model and the database disagreeing about an ordinary request. Either the handler should answer `Err (Missing …)` for 23503 (and `StillUsed` for a refused delete, which I didn't try), or the model shouldn't answer what the database can't, or `save`'s doc should say which clashes a real database ever answers. As it stands a proof about the `Missing` arm is a proof about code that never runs.

Worked round as a SQL programmer would anyway: read the book and the reader inside the transaction before the insert. Four minutes.

### 2. A rule about the whole service (proof tools; one bug; a page for the guide)

The handler-level facts came fast (below). Saying them of `respond`, for every request, took three goes.

**2a. `Http.Routes.everyRespond` needs a spell.** Written as chapter 12 writes `everyAnswer`, with the property as a plain function of `answer`, it fails:

```
[E-TYPE-MISMATCH] … the tuple's first part is a proof, so the tuple proves `∧` and this part must be a proof too
Note: the call's own type `(Sql.onModel library way (_ => Http.answer (_ => Http.Routes.respondUnchecked _routes request) request)).fst = library`
also does not match the expected type `(… Http.answer (request => respond today request) request)).fst = library`
```

Giving the routes explicitly gets "`Http.Routes.respondUnchecked […] request` here, but `respond today request` is expected". What works is what [third-service/ledger.sw](third-service/ledger.sw) does, and I found it only by copying that proof word for word:

```
(answer =>
  let service: () → {Throw ApiError, Fail, Sql Library} Http.Response := () => answer ()
  library.Step (Sql.onModel library way (() => Http.answer (_ => service ()) request)).fst)
```

Nothing says the `let` with its row written out is what makes it work. `everyRespond`'s doc has no example. Four minutes.

**2b. A lemma about one answer can't be used in a route's proof, and the error prints the same term twice (bug).** I had `lendKeepsOneLoanEach` and five like it, each about `(Sql.onModel library way (() => Http.answer (_ => lendAnswer new today) request)).fst`, which is the goal `Http.Route.onKeeps` shows for that route, character for character. Applied there:

```
[E-TYPE-MISMATCH] Error: type mismatch
 300 │   Http.Route.onKeeps _ _ _ _ _ (new => registerKeepsOneLoanEach library way request new before book)
     │ Note: expected: ((Sql.onModel library way (_ => Http.answer (_ => registerAnswer new) request)).fst.openLoans book).length ≤ 1
     │          found: ((Sql.onModel library way (_ => Http.answer (_ => registerAnswer new) request)).fst.openLoans book).length ≤ 1
```

To see it: [library-loans/probe-identical-mismatch.sw.txt](library-loans/probe-identical-mismatch.sw.txt) copied over `src/Village/Rules.sw`, then `stitchwort check Village`. A theorem stating the two sides equal checks by `byComputing`, so they are the same thing; my guess is a difference in the ability rows that isn't printed. Also: only the first such error in a declaration is shown, so I thought the lend and return routes were fine until I put a `?` in the first.

**2c. So the proof repeats the handler.** After about five minutes on 2a and 2b I looked at `examples/accept/sql-service.sw`. Its `everyRequestKeepsRecorded` states its lemmas about `write.apply`, repeats each handler's decisions as `match`es inside the route's proof, and writes the route list out a second time in the theorem's statement, which looks like the same trouble as 2a met and stepped round. I did the same, once: one theorem, `respondSteps`, says every request is one of four steps (nothing; one more loan of a book with no open loan; one loan marked returned; the loans left alone), with the `match`es inline. Rules 1 and 2 are then plain facts about a step, with no handler in sight, and each rule over `respond` is one line.

That shape (say what a request may do to the state, prove it once over the routes, prove each rule of a step) is worth a page in the guide beside chapter 13, which still says a rule about a service with two abilities "isn't yet" possible. It needed `respond` to take the day as an argument: with `Clock` on its arrow as well as `Sql` I didn't try.

### 3. Nothing says an unlimited ordered answer holds every row (gap in the laws)

Rule 3's "only" half is `Sql.Ordered.allowedFrom`, `Sql.Query.joinSound` and `whereSound` twice: 90 seconds, first attempt. For the "every overdue loan is on the list" half there is `joinFinds`, but nothing from a row of `ordered.rows state` to a member of an allowed answer. `allowedSorted` gives `answer = whole.map shown` for *some* sorted `whole` and says nothing of what is in `whole`.

I got through by guessing that `Sql.Ordered.Allows` is an `∃` (`Exists.elim allowed (whole fact => ?)` showed `fact: ordered.AllowsWhole library whole ∧ answer = ordered.cut whole`), then writing `(fact.left.left: Nat)` to make the error print the type, which was `whole.Perm (…the join's rows…)`. Then `List.permSym`, `List.memPerm`, `List.memMap`. `stitchwort doc` doesn't show a definition's body, so a deliberate type error was the only way to read it without the source.

Wanted: `Sql.Ordered.allowedAll`, "with no limit, every row of `ordered.rows state` is shown in the answer", beside `allowedFrom`; and the same for `Query`, `Rows` and `From`.

### 4. `Loans.table` and namespaces (language; the proposal's naming walks into it)

The proposal writes `def Parcels.table`, `def Parcels.owner`. Two things follow.

A project called `Loans` (namespace `Loans.Tables`) can't declare `Loans.table`: `E-FOREIGN-NAMESPACE`, "`Loans` is a namespace of the project, and Loans.Tables can't add to it". Clear, one minute, but a project is often named after its main table.

A `Books.table` declared in one namespace can't be reached under that name from another. Smallest form, two files:

```
namespace Shop.Tables
type Item = { id: Nat }
def Items.first: Item := { id = 1 }
def Items.table: List Item := [Items.first]
```
```
namespace Shop.Use
import Shop.Tables (..)
def count: Nat := Items.table.length + Items.first.id
```
```
[E-UNKNOWN-NAME] Error: unknown name `Items.table`      (no note, no suggestion)
```

and with `import Shop.Tables (Item, Items.table, Items.first)`: "there's no type `Items`", with the note that `import N (T.f)` is for a function added to a type. Neither message says how to do it. I put every file in one namespace, which worked at once; so did telling the schema command `Village` and not `Village.Schema` as its namespace, since with the latter `Schema.current` is `Village.Schema.Schema.current`. Three minutes. When columns become `.owner` this mostly goes away for columns, not for `X.table` and the links.

### 5. A read of one answer is a list (library)

`Sql.Query.any`: "Whether the query has any row". `Sql.From.total`: "one answer, always, also when there are no rows". Both are `Sql.Rows db a`, whose `fetch` is `List a`:

```
if (openOf book).any.fetch then …
    expected `Bool`, but this has type `List Bool`
```

I wrote `== [True]` and `!= [True]`, and `nextNumber` takes a `List (Option Int)`. The proofs then carry a list match that means nothing. Wanted: a `fetch` for a read of exactly one row (`.any.fetch: Bool`, `.total t |> .fetch: a`), or `.only`.

### 6. A `match` in a statement is a `Bool` (language; the message misleads)

```
theorem lendLeaves …:
    match onModel library way (() => lend book reader today) with
      | (after, Ok (Ok id)) => … ∧ after = { library | loans = […] }
      | (after, _) => after = library :=
```

checked as a statement, and then `byComputing` on the second arm said "`library == library` and `True` aren't equal", with the left side computed to three `List.decEq … .holds`. The statement had been read as a `Bool`, the `=` as `==`. Wrapping it as `(match … with …: Prop)` fixed it. Nothing warned that a theorem's statement was a boolean test with `==` on records; two minutes, since the first two arms happened to close.

### 7. `cases` on handlers (proof tools)

- Plain `cases` on "after a lend, no book is on two loans" ran out of steps, twice, about six seconds each. Its error was the most useful message of the session: "it split on 11:" followed by each thing the handler decides, as terms. I copied them into `match`es. If it said "these are the handler's decisions; match on them in this order" it would be a tutorial.
- With `added: (onModel …).fst = …` in scope as a hypothesis, `cases` on a goal about plain lists went into the hypothesis and took **two minutes** before `E-CASES-BUDGET` ("over 250,000,000 evaluation steps so far"). Moving the list fact to its own lemma, away from the hypothesis, made it instant.
- `cases` didn't use `free: loans.filter … = []` to rewrite the goal; `rewrite free then cases` did.
- In `returningShrinks` a case was reported open with the splits `head.returned = Some value✝` and `head.returned.isNone = True` both in it. A `match head.returned with` round it didn't help: the `Some day` arm's `cases` still reached `head.returned = None`. I went round it with a general lemma (`filterAfterMapShrinks`).
- The guide (chapter 10) says a definition's name is a `rewrite` rule, "one step of `f`". `rewrite Library.openLoans` was refused: "this has type `Library → Nat → List Loan`, which isn't an equation". `Library.openLoans.eq1` doesn't exist ("it has no arms"). The rewrite I wanted worked without unfolding anything, so this cost a minute.

### 8. Numbers the database makes (known; what it did to the code)

With no operation for `Sql.Add`, each insert reads the greatest number in its transaction and adds one, and the tables don't declare `made`. Under two copies of the service this held up: PostgreSQL's log has 11 serialization failures in 15 races, each run again by the handler without the client seeing it. The cost is in the proofs, which carry `nextNumber (way.arrange (…total…))` as the new row's number, and in an arm of each handler (`Err _ => 409 "try_again"`) that can't be reached.

### 9. `Sql.overPostgres settings schema …`: what is the schema for?

Its doc doesn't say. I couldn't tell whether it checks the database against the schema, so I wrote `checked` myself from `Sql.verify`'s doc (whose example was exactly what I needed) and call both. If `overPostgres` does check, the doc should say so; if it doesn't, a line pointing at `Sql.verify` belongs there.

### 10. Small things, each under a minute

- `Http.Test.request Post "/loans/${loan}/return" …`: `E-AUTO-STUCK`, the target must be written out. Fair, but there is no way to make a test request from `Paths.loan.link 1`, the link the guide says can't go stale.
- `Http.Test.post` with a `SafeNat` field can't take a `Nat` argument; I used `postText`.
- `"${x}"` of a `Result () Sql.Clash`: no `Show ()`, so a probe that prints what `save` answered needs a function of its own.
- The generated `Schema.sw` gets a lint hint (`BooleanKind` imported and not used).
- `stitchwort search '"arguments"'` doesn't find `IO.args`; the guide's chapter 11 has it.
- `stitchwort doc Std.Sql` lists about 460 names, the library's test helpers among them (`Sql.Tests.*`, `Sql.Example.*`, `Sql.Verify.Tests.*`), with nothing saying where to start. Almost every entry ends "Examples: none".
- A lambda's body on the next line, when it is a call with its arguments on further lines, is read as several lines (`W-NO-EFFECT`, "a function missing its arguments"); it needs brackets. The warning made this quick.
- Chapter 12 still ends "There is no database and no HTTP client yet".
- Good messages that cost nothing: `byDecision`, `SafeNat` and `Text` imports; `Route.on` with a holeless path ("`Route.fixed` takes a `Http.FixedPath`"); `Text.join` with a `Text` separator ("`Text.joinWith` takes a `Text`").

## What I had to look up, and where I wanted it

| What | Where I found it | Where I looked first |
|---|---|---|
| A program's arguments, `IO.args ()` | guide chapter 11, by `grep` | `search '"arguments"'`, `search '{IO} List Text'` |
| How to start a throwaway PostgreSQL | `docs/reviews/postgres-conformance/run.sh` (the brief) | no guide chapter |
| The `let service: () → {…} Response` form for `everyRespond` | `docs/reviews/third-service/ledger.sw`, linked from chapter 13 | `doc Http.Routes.everyRespond`, which has no example |
| That a route's proof repeats the handler's `match`es and lemmas are about `apply` | `examples/accept/sql-service.sw`, after about five minutes stuck (the one look outside what was allowed) | chapter 13; `doc Sql.onModel`; `doc Sql.transaction` ("Theorems: none mention it") |
| What `Sql.Ordered.Allows` is made of | a deliberate type error | `doc Sql.Ordered.Allows`, `doc Sql.Ordered.AllowsWhole` |
| What `save` answers on a real database for a broken reference | running it | `doc Sql.Write.save`, `doc Sql.Clash`, `doc Sql.onModel` |
| The whole of the query language, the ability, migrations, verify | `stitchwort doc`, name by name: about thirty calls | a guide chapter, which doesn't exist yet |

The proposal's first three sections were enough to write the tables and queries. They were not enough for the ability (`fetch`, `save`, `Sql.transaction`, `onModel`, `overPostgres`), the migration command or `verify`; for those `doc` served, and its texts are good.

## What was missing

- A guide chapter. With one, the first fifteen minutes would have been five.
- `Missing` and `StillUsed` from a real database (finding 1).
- An operation for a row whose number the database makes (known).
- A law that an unlimited answer holds every row (finding 3).
- A one-row `fetch` (finding 5).
- A theorem about `Sql.transaction` on the model. I never needed one, because the kernel computes straight through `Sql.onModel`, `Sql.transaction`, `Fail` and `Throw` once each read's result is matched; but I looked for one first and its absence made me expect worse.
- For std, proved here and general: `filterAfterMapShrinks` (mapping each item by a function that makes a test no easier leaves no more that pass) and `sortedMap` (a sorted list mapped by a function that carries the order is sorted). `search 'List.Sorted _ _ → List.Sorted _ (List.map _ _)'` found nothing of the kind.
- For `Std.Sql`: what `holds` means for the common conditions, as equations. I wrote six one-line lemmas by `cases` (`Loans.returned.isNull.holds loan = True` means `loan.returned = None`, and so on, each way). `Column.isSound` covers `is`; nothing covers `isNull`, `atLeast … .not` or a link's `matches`.

## What was pleasant and should stay

- **The schema command.** A three-line `main`, `schema 127.0.0.1 55830 desk migrations src/Village/Schema.sw Village`, and the file was there, formatted, with the migration's hash. `apply` said what it ran and, the second time, "nothing to run". `schema --check` passed after `fmt` had been over the folder.
- **`theorem loansFit: Loans.table.faults Schema.current = [] := byDecision`.** One line a table, and a wrong column would be a compile error.
- **The check at start.** With `due` made nullable behind the service's back: "loans.due may be null in the database, and the schema says it never is: a row with a null there can't be read", and it didn't listen. With an extra column: a note, and it listened.
- **The model, both ways round.** `Sql.onModel start way` is one line round the same `Http.answer respond` the guide teaches, and five of six tests passed at the first run.
- **Two lends at one moment.** Fifteen rounds through two copies of the service: one 201, one 409, one open loan, every time, with 11 conflicts retried where I never saw them. I wrote no code for this.
- **The kernel computes through the handlers.** `match` on what each read found and on `write.apply`, and each arm is `byComputing` or the library's law. `Sql.Table.insertSaved` and `setSaved` gave exactly the state I needed, and `joinSound`, `whereSound`, `allowedFrom` and `allowedSorted` fitted at the first attempt.
- **`search` by shape** found `List.memPerm`, `permSym`, `memFilterIntro` and `memMap` in one query each.
- **`audit`**: 25 theorems, none vacuous, in under two minutes.

## The proofs

All in [library-loans/src/Village/Rules.sw](library-loans/src/Village/Rules.sw). Times are from the first line of a statement to the check that passed.

| Rule | Statement | Lines | Time | Tried first |
|---|---|---|---|---|
| 1, a lend alone | after `lend` on the model, no book is on two open loans | about 75 with four lemmas | 5.5 min | `cases` (out of steps, twice); then a `match` in the statement (finding 6); then `match`es by hand, which worked |
| 1 and 2, a return and a registration alone | the same, and that a loan that had come back is still there as it was | about 80 | 2.5 min | `cases` for "a return opens no loan" (finding 7); then the general list lemma |
| 3, only | every line of any allowed answer is an open loan due before today, with its reader's name | 38 | 1.5 min | this; first attempt |
| 3, every | every such loan is on any allowed answer | 40 | 1 min | `allowedSorted`, which doesn't say it (finding 3) |
| 3, oldest first; and on the model | each line due no later than the next; `fetch` on the model gives an allowed answer and changes nothing | 30 | 0.5 min | this; first attempt |
| 1 and 2, over `respond` | whatever is asked, on any day, either way round | 64 for `respondSteps`, 30 for the two facts about a step, 10 for the two rules | 5.5 min | the handler lemmas inside `onKeeps` (findings 2a, 2b) |

The handler-level lemmas of the first two rows were replaced by `respondSteps` and are not in the final file; the probe file of finding 2b has them. As the file stands: 22 theorems, 287 lines without blanks.

What the three rules say, as proved:

- `respondKeepsOneLoanEach`: for every library, way round, day and request, if no book has two open loans then none has after `Http.answer (respond today) request` on the model.
- `respondKeepsHistory`: for the same, every loan with a return day is in the loans afterwards, unchanged.
- `overdueOnly`, `overdueAll`, `overdueOldestFirst`: of **every answer a database may give** the overdue query, not only the model's. `overdueOnModel` ties them to the read as the request makes it.

None was weakened and none is left with `?`. Their limits:

- Rules 1 and 2 are about the model, so about a transaction that ran alone (D4203). The race on the real server is the evidence for the rest.
- Rule 3 is about the query's `fetch`, not about the route's response body: `Http.ok` of it is not in the statement.
- Rule 3 doesn't say no line appears twice. It would need the readers' key to be distinct, which the model holds as `Readers.table.sound`; I didn't state it.
- `overdueAll` takes the loan's reader as given. A loan whose reader is missing isn't listed, and nothing here proves the references always hold.

## Lines

| | Lines |
|---|---|
| Declarations: types, columns, links, tables (`Tables.sw`) | 99, of which 10 columns by hand and two links in 18 lines |
| The migration | 19 |
| The schema file, written by the command | 54 |
| Queries and the three writing requests (`Desk.sw`) | 100 |
| Routes, settings, the check at start, `main` (`Service.sw`) | 76 |
| The migration command (`Migrate.sw`) | 8 |
| Tests: six, each both ways round (`Tests.sw`) | 84 |
| Proofs (`Rules.sw`) | 317 |

## On a real PostgreSQL

PostgreSQL from `nix shell nixpkgs#postgresql`, port 55830, its own folder; the service on 58030, a second copy on 58031.

```
POST /readers {"name":"ada"}            {"id":1} [201]
POST /loans {"book":1,"reader":1}       {"id":1} [201]
POST /loans {"book":1,"reader":2}       {"code":"book_out","message":"that book is out"} [409]
POST /loans {"book":9,"reader":2}       {"code":"no_such_book",…} [404]      (after the work-round of finding 1)
GET  /readers/1/loans                   [{"loan":1,"book":1,"due":20832}] [200]
POST /loans/1/return                    "returned" [200]
POST /loans/1/return                    {"code":"no_open_loan",…} [404]
GET  /overdue                           [{"loan":2,"book":1,"reader":"grace","due":20000}] [200]   (a due day set back by hand)
POST /readers {"name":"a\u0000b"}       {"code":"bad_name",…} [422]         (`CantHold`, refused before sending)
```

**Two lends of one book at one moment**, one to each copy of the service, 15 rounds: 11 times the first copy won and 4 times the second, the other always 409 `book_out`, and `select count(*) from loans where book = 3 and returned is null` was 1 every time. The server's log has 11 "could not serialize access" errors, none of which reached a client.

**The database stopped while the service ran** (`pg_ctl stop -m immediate`): the next request got no answer and the service printed `error: the database refused a statement: the connection was found closed; nothing was sent` and exited 1. Known; not counted above.

## Decisions for Matt

None that the work needed. One the findings raise: whether a real database's handler should answer `Missing` and `StillUsed` as the model does, or the model should stop answering them (finding 1). Recommended: the handler answers them, since the tables already declare the references and every proof about a `Missing` arm is otherwise about dead code.

## Working friction

- The brief's reading list had no pointer to `docs/reviews/third-service/ledger.sw` or to how a rule over `respond` is proved; the one look outside what was allowed (`sql-service.sw`) was for that. A line in the brief, "for a rule over the whole service see chapter 13's link", would have saved about five minutes, though finding the gap was the point.
- A command kept in a shell variable (`P="nix shell … psql …"; $P "…"`) is one word in zsh: "command not found", four times in one call. The common brief warns of exactly this; I did it anyway. One minute.
- Nothing else: the ready compiler, `--std-dir`, the port and folder of my own and `run.sh` all worked as the brief said.
