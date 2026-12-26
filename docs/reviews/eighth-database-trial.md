# Trial 8: an invoice service from the guide alone

> The program is in [eighth-database-trial/app](eighth-database-trial/app); the proofs in the guide's style that did not check are in GuideStyle.sw.txt beside it (put it in app/src/Billing).

26 December 2026, 08:03 to 09:15. Compiler and guide as given. The program is in `app/`.
"Measured" means I ran it here and read the output; guesses are marked as guesses.

## Verdict

All ten steps work on PostgreSQL 18.7 without one line of SQL text outside the migration, and in about ten minutes I had a service I would show a team.
The three rules are proved for every request and any mixture of requests, but at a service of this size the guide's way of proving a handler stopped working, and I had to write my own small library of laws before I got further.

## The ten steps and the three rules

Failed checks are runs of `check` or `test` that ended in an error (from `logs/checks.txt`).
Times are my own working times, read from the log; I am an agent, so only their proportions mean anything for a person.

| | Time | Failed checks | How it went |
|---|---|---|---|
| Setup, reading the guide, migration, generated schema | 3 min | 0 | easy |
| 1 Customers, staff, hashed tokens, roles | 2 min | 2 | easy |
| 2 Drafts, lines, exact amounts | with 3 to 5 | 2 for steps 2 to 5 together | possible but awkward: no exact decimal (finding 5) |
| 3 PUT lines, PATCH fields | see 2 | | easy; `Json.Patch` is just right |
| 4 States, gapless numbers | see 2 | | easy |
| 5 Payments, idempotent reference | see 2 | | easy |
| 6 Listing: filters, search, sort, paging | 2 min | 1 | possible but awkward (finding 3) |
| 7 Year report | 1 min | 2, with 8 | possible but awkward: VAT for each month (finding 6) |
| 8 CSV | with 7 | see 7 | possible but awkward: no writer, no plain response (finding 7) |
| 9 Nightly job | with 7 | 0 | easy |
| 10 Log line, settings, stop, health | 1 min | 1 | easy; the log line is hand-made (finding 8) |
| Tests on the model (9, and 5 beside the code) | 1 min | 2 | easy |
| Two copies on real PostgreSQL | 2 min | 0 | easy; it worked the first time |
| Rule (a), payments never exceed the total | | | proved, for every request |
| Rule (b), one number, one invoice in a year | | | proved, for every request |
| Rule (c), a sent invoice's lines stay | | | proved, for every request |
| All three rules together | 55 min | 47, of which 9 were stopped by my own time limit | possible but awkward (findings 1 and 2) |

What is proved, exactly (`app/src/Billing/EveryRequest.sw`, `Nightly.sw`; `audit`: 61 theorems, 124 generated lemmas, 0 failed, no open goal):

- `everyRequestKeeps`: all 14 routes keep the rules, for any caller, day and token, whatever other requests do.
- `everyMixtureKeeps`: so does any number of requests interleaved in any way.
- `neverOverpaid` (a), `numbersDiffer` (b), `linesStay` (c), stated without my helper record, and `emptySound`, that an empty agency keeps the rules.
- `markedKeeps` and `adminKeeps`: the nightly job and `admin NAME` keep them too, each run alone. They are not in the mixture theorem.

What is not proved: that numbers have no gaps (tested with two copies, 122 numbers of 122); that `year` is the year of sending; that the nightly job marks the right invoices.
(c) starts from the first state in which the invoice is no draft, that is, just after the transaction that sent it.
All of it is about the library's model of the database, as chapter 15 says.

Two decisions of mine that the brief left open: an invoice of which something is paid can't be voided (409 `part_paid`), and an invoice of nothing can't be sent (409).
Rounding: each line's net is rounded half up to the cent, then its VAT is; an invoice's total is the sum of the rounded amounts.

### Measured on the real database

- `load.sh`, two copies at once, three runs of 40 drafts, the last with the final program. Each run: 80 sends gave 40 times 200 and 40 times 409; 120 payments of 60 on totals of 100, one of each three being a repeat, gave only 201 and 422.
- After the last run: 122 sent, highest number 122, 122 distinct; 0 invoices paid beyond their total; a reference sent to both copies was always answered the same; no 5xx.
- These two I measured on the build before the proofs, and not again. Database stopped: health 503 with the reason only in the log, other requests 500; the service came back by itself.
- And paging in all four orders returned each of 42 invoices once.

### Size

Lines that are neither blank nor comment, after `fmt`:

| | Lines |
|---|---|
| Program, with 5 tests beside the code | 800 |
| Schema (generated) | 93 |
| Migration (SQL) | 50 |
| Tests on the model | 131 |
| Proofs | 727 |

Of the proof lines, sorted by theorem (the sorting is my judgement):

- **about 285 say something about invoices**: the rules, what each write does to them, that a payment lands on one invoice, that a new number is unused, that lines of one invoice are not another's;
- **about 337 only satisfy the checker**: 55 of step laws, 144 that walk through the handlers in the order the code already has, 73 for "this route is that handler" and for the nightly job and `admin`, 23 for "this only reads", 42 for the rest;
- **105 are imports.**

## Missing or awkward, most important first

### 1. Chapter 15's way of proving a handler doesn't carry over to a service of this size

The guide's proof is a `match` on what each step comes to: `match found: …`, `match saved: write.apply shop with`.
With five tables that failed for `patched`, `voided`, `sent`, `relined` and `paid`. The handler is computed first, and afterwards the `match` no longer finds the write in the goal:

    theorem patchedDirect ∀ (number: Nat) (patch: InvoicePatch): Keeps (patched number patch) :=
      seen id lines agency way closed before =>
        match found: (invoiceById number).first.means way agency with
          | None => before
          | Some invoice =>
            match draft: invoice.state != Draft with
              | True => before
              | False =>
                match saved: (patchTo invoice patch).apply agency with
                  | Err _ => before
                  | Ok after => setKept seen id lines agency after _ invoice.id before saved …

    [E-TYPE-MISMATCH] Error: type mismatch
        Note: expected: (match (match (if not … then Some … else if … then … else …).map (change => CantHold … …) with …) with …).Keeps …
                 found: Billing.Rules.Sound seen id lines after
    note: still checking …: over 1,000,000,000 evaluation steps so far, re-checking after an error …

It then runs on until stopped (100 s here). To see it: `../sw check --only Billing.GuideStyle.patchedDirect` in `repro-guide-style/`.
**I have no small program for this.** Four small services in `mini/` (one table; two with a reference; a patched date; a state column) all check in the guide's style in 1.5 s, so it is some mixture of size and shape that I didn't isolate.

What got me through was `app/src/Billing/Steps.sw`: one law for each kind of step (find a row, ask for a total, save a write, add a row, test, list, one transaction), each leaving the rest of the handler as it is written. They hold for any database and any rule. Four have proofs of one line, for example:

    theorem finding ∀ … (query: Sql.Query db row) (rest: Option row → {Sql db, Fail, Throw r} a)
        (each: ∀ (found: Option row) => query.first.means way now = found
          → Rest rule closed start now way.asked (() => rest found)):
        Rest rule closed start now way (() => rest query.first.fetch) :=
      each (query.first.means way now) byComputing

**I'd have liked** these laws in the library beside `Sql.Table.forEachAdded`, which is already one of them, and chapter 15 built on them.
Better still, a tactic that walks the handler and leaves me only the places where something is written:

    theorem voidedKeeps ∀ (number: Nat): Keeps (voided number) := steps then
      | saved after => setKept … saved …

### 2. Proofs in this style are slow, and the reports along the way mislead

- The whole project takes **2 min 53 s** to check from nothing; the program without proofs takes seconds. `sentKeeps` and `voidedKeeps` took 17 s each and `paidKeeps` about 2.5 min, though all three are only walks through the handler.
- With nested step laws, the first attempt always fails at `| None => before`, because the outer law's `rule`, `start` and `way` are not worked out yet. The error is printed in full, then some seconds or minutes later: "is accepted: the error shown above no longer holds". I went after such errors several times. Please print them only once the declaration has failed.
- Writing out the test (`testing (paid > 0) _ _` for `testing _ _ _`) turned "not after 40 s" into 17 s. Nothing pointed there.
- Splitting `relined` into three functions took its proof from "not after 4 min" to 16 s. That changed the program for the proof's sake. Splitting `paid` the same way ended in a real error instead, so I went back.
- One of my statements said `step one; rest ()` where the library's law has `rest (step one)`. They do the same thing, but the proof ran for minutes. The message that helped came late: "`rest ()` here, but `rest x` is expected".
- `lint --fix` checks everything first, so with a slow proof it ran out of my 100 s and fixed nothing. About 40 unused imports are still there.

### 3. Paging by place has to be written out by hand

The brief's `GET /invoices` is what nearly every service has. The library has `limit`, and neither it nor the guide has anything for "the rows after this one". I wrote about 40 lines: a cursor type, its text, and three functions with one arm for each order:

    def past (beyond: a → Sql.Test a) (of: FieldOf Invoice a) (place: a) (id: Nat) (further: Nat → Sql.Test Nat) … :=
      ((beyond place).on of).or (((Sql.is place).on of).and ((further id).on .id))

    def Sort.past (sort: Sort) (cursor: Cursor): Sql.Condition Invoice := match sort with
      | DayUp => past Sql.moreThan .day day cursor.id Sql.moreThan
      | DayDown => past Sql.lessThan .day day cursor.id Sql.lessThan
      | …

The orders in `Sort.ordered` and `Sort.past` must agree, and nothing checks that they do.
**I'd have liked** `query.ordered (Sql.descending .day) |> .thenBy (Sql.descending .id) |> .after cursor |> .limit 21`, with the cursor made from the order and a row.
Two smaller things in the same step: optional filters needed a helper of my own (`given`), and a condition over a join isn't possible, so searching the customer's name or the reference takes two queries.

### 4. Misspelt fields and repeated parameters are accepted in silence

`mini/Odd.sw`:

    @[json]
    type New = { name: Text, reference: Option Text }

    test "a misspelt field is refused" :=
      let answer := Http.outcome respond (Http.Test.postText "/things" "{\"name\":\"a\",\"refrence\":\"PO 7\"}")
      answer.response.status.code == 400

      ✗ a misspelt field is refused  ran  (`==` is False)
          left:  200
          right: 400

A PATCH of `{"nots": "…"}` is likewise a 204 that did nothing. Of `?state=sent&state=draft` only the first counts.
**I'd have liked** a refusal by default, or `@[json, json.strict]`, and `.query .states (Hole.many (Hole.spelled "state" State.spelling))`. I found neither in the guide, `doc Std.Json` or `doc Std.Http.Hole`.

### 5. No exact decimal number

Quantities such as 1.25 need one. I wrote a `Quantity` over thousandths with its own JSON codec (about 25 lines). It reads and refuses well, but 1.25 comes back as

    "quantity":1250e-3

which is correct JSON that a customer's developer will ask about.
**I'd have liked** `Decimal 3` for a `numeric(12,3)` column and for JSON, with rounding that has to be named.

### 6. No function of a column in a group

VAT for each month needs `date_trunc('month', day)` or the like. Grouping goes by columns only, so I group by day and add the days up in the program. That is right, but it fetches up to 366 rows for each rate.
A pipe over three tables isn't possible either: the CSV export fetches all customers separately.
**I'd have liked** `.groupBy (Sql.monthOf .day)`. This is the only place where I was tempted by SQL text. I used none anywhere.

### 7. CSV and other answers that aren't JSON

There is no text response, and no CSV writer. What I ended with goes against the doc of `Http.Response`, which says not to build one as a record:

    { Http.Response.empty Status.ok | body = text.utf8 }.withHeader "content-type" "text/csv; charset=utf-8"

**I'd have liked** `Http.okText "text/csv; charset=utf-8" text` and `Csv.row [Text]` with the quoting done.

### 8. No log line for each request

Chapters 12 to 14 have none. Mine is ten lines round `Http.outcome` (`Service.logged`), and only `doc` showed me that an outcome has both `failure` and `refusal`.
**I'd have liked** `Http.serveWith (log := Http.Log.line)`, or those ten lines in chapter 12.

### 9. The split-transaction lint fires on the guide's own pattern

Chapter 14 puts the transaction in the function that finds the caller. Every handler inside it that reads and then writes gets L-SPLIT-TRANSACTION, though it is in a transaction. I had to write `@[allow "split-transaction"]` on five handlers, which also turns the lint off where I may need it later.

### 10. The start-up note reports checks that are fine

Each start, and each nightly run, prints that nothing in the program knows the checks on `state`, `rate` and `role` and that "a write that breaks one fails (a 500)". All three only list the words of a `Spelling`, and the build has already compared them (`tablesFit`). In a log, that note is read as a problem.

### 11. Small things

- `reads` can't be proved for a handler behind my sign-in function: the documented line `rule => cases then Sql.Steps.transaction cases` ends in E-RESOURCE ("a value was too large to write out"). A lemma about any handler, and then `rule => cases` for each handler, works at once; the lemma would fit in the chapter.
- `Sql.transaction` asks for `Throw` even if nothing is thrown.
- `Request.withHeader` refuses a text made at run time, and there is no `Http.Test.putText` beside `postText`.
- `import Billing.Rules (Agency.paid)` works, but `(Agency.Declared)` is a parse error, because it begins with a capital. The message does say what to write.
- `(x != y) = False` in a statement needs `((x != y): Bool)`. Also well explained by its message.
- A project namespace `Invoices` clashes with a table called `Invoices.table`. An invoice service meets that first of all.
- No `^`; a continued line can't begin with `.id` as an argument; `Clock.now ().date` needs brackets.

## Documentation that is wrong, misleading or missing

- **Chapter 15**: nothing says that its style may stop working for a larger service, or what to do then. Its section "Handlers of other shapes" was the most useful one to me, and it comes last.
- **Chapter 15**: no generic lemma for "a handler behind the sign-in". Mine (`askedKeeps`, 15 lines) removed that part from eight proofs.
- **Chapter 15 and `doc Sql.OnlyReads`** give three lines "by where the handler has its transaction". The second failed for all five of my reading routes (item 11).
- **Chapter 14**: no paging, no request log, no answer other than JSON.
- **Chapter 14**: `@[json.digits]` is an attribute and `Json.intDigits` a function; I looked for an attribute `json.intDigits`, which doesn't exist.
- **`Text.join`** takes a character; the one for a text is `Text.joinWith`. The guide uses both without saying so.
- **Layout of a project**: no warning about a namespace named like a table.
- `search` by type gave unrelated hits first when I looked for "turn a list of options into an option of a list" (`List.allSome`).

## What went well

- **The database part worked the first time.** The schema is written from the migrations, `tablesFit` compares the two when building, and the generated file even suggests the `withCheck` lines to add.
- **Concurrency needed no thought in the program**: read, compute, write in one transaction, and conflicts are retried. `Sql.everyOrder` tested two sends at once in the model before I had a database, and the real race then showed nothing new.
- **Refusals**: a wrong body, path or parameter gets a 400 that names the field and says what was expected, with no code of mine.
- **Tests on the model** are quick to write and run in a few seconds.
- **Error messages** are the best I have used. Nearly every one named the fix, and most of my failed checks took one edit.
- **The laws about writes** (`savedIs`, `addSum`, `sameRow`, `pointsAt`, `thenSaved`, `forEachAdded`, and `Keeps` by `auto`) are the right ones. `paymentAdded`, the heart of rule (a), passed on its first real check.
- **`everyRespond`** proved all 14 routes at the first attempt once the handlers were done.
- Proving did not find a mistake in this program. It did make me state that a draft has no payments, which nothing else had said.

## As a reviewer in a team

The program reads well, and I'd accept it. 800 lines is, by my guess, about what I'd write in the typed language I know best, with fewer lines on SQL and errors and more on paging, CSV and decimals.
Strange at first: `|> .whereIs .id id`, `let Some x := … else`, and abilities in every signature (`{Sql Agency, Fail, Throw ApiError} Response` stands in the code about twenty times; I'd want a name for it).
Repetitive: each request type, view type and row type lists the same fields again.
The proofs I could not ask a colleague to maintain as they are. The part about invoices I could explain; the walks through the handlers repeat the code line by line and break when it is rearranged.
