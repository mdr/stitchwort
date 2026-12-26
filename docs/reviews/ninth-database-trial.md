# Trial 9: taking over the invoices service

> The program is in [ninth-database-trial/app](ninth-database-trial/app); it began as the [eighth trial's](eighth-database-trial/app). [steps.txt](ninth-database-trial/steps.txt) lists the files each step changed.

Saturday 26 December 2026, 11:45 to 12:52. Compiler and guide as given; checks with `STITCHWORT_JOBS=2`, `nice -n 10`. Everything below was measured unless it says *guess* or *judgement*.

## Verdict

All six changes are in, with every rule proved, the tests passing on the model and each change tried with curl on PostgreSQL. The proofs found real things (a contradiction in the first requirement, every handler that needed thinking about), but two things would worry me as a maintainer: a wrong proof often gives no verdict at all, and the rules hold only while one version of the program is running, which the word "proved" doesn't tell you.

## The steps

Lines are added/removed, by `git diff --shortstat` over the files of each kind. "Failed checks" counts checks that ended in an error or that I stopped for time, whether or not the program was at fault.

| Step | Clock | Failed checks | Program | Schema, migrations | Tests | Proofs | Proofs broken with reason | Proofs broken without |
|---|---|---|---|---|---|---|---|---|
| 0 Taking over, faults | 11:45-11:52 reading and running; the faults ran beside step 1 | - | - | - | - | - | - | - |
| 1 Credit notes | 11:52-12:08 | about 12, 6 of them stopped for time | +115 -12 | +28 -2 | +29 -1 | +264 -54 | `tablesFit`, the rule itself, `paidKeeps`, `voidedKeeps` | `draftedKeeps` (one more table) |
| 5 Dividing `paid` | 12:08-12:09, straight after 1 | 0 | +28 -33 | 0 | 0 | +23 -27 | `paidKeeps` (its shape follows the program's) | none |
| 2 Disputed | 12:09-12:13 | 3 | +42 -9 | +16 -4 | +26 -1 | +33 -8 | `tablesFit`, `voidedKeeps` | none |
| 3 Names, release A | 12:12-12:14 | 1 | +39 -11 | +12 -3 | +43 -2 | +7 -6 | `addedKeeps` | none |
| 3 Names, release B | 12:14-12:18 | 1 | +16 -14 | +23 -3 | +2 -11 | 0 | `tablesFit` (the column left over) | none |
| 4 Lists | 12:17-12:22 | 6 | +134 -120 | +19 -4 | +45 -4 | +170 -155 | the record behind the rule and every write that settles, `listedReads` | none |
| 6 (e) readers | 12:22-12:26 | 0 | 0 | 0 | 0 | +153 -26 | - | - |
| 6 (d) disputes | 12:26-12:41 | 2 of my own, then 13 for one parse error, then 7 (5 stopped for time) | +20 -13 | 0 | +6 | +471 -43 | - | `everyRequestKeeps` (I changed how it is written) |

The proof files grew from 810 lines to 1,612, the program and its schema from 1,180 to 1,404, the tests from 158 to 290.

**How long a check takes.** The finished program, whole:

| Edit | Whole `check` |
|---|---|
| none | 1 s |
| an error text in `Invoicing` | 6 s (`test Billing.Tests` 5 s, `check Billing.Service` 1 s) |
| a comment at the end of `Model` | 4 s |
| a heading of the CSV in `Listing` | 8 s |
| empty cache | 104 s |
| empty cache, the program as I got it (smaller) | about 210 s |

The last two differ because of how the proofs are written, not because of the program: see finding 1.

### 0. Taking over

About seven minutes to a running service on PostgreSQL, tests and the three rules read. I looked up `Sql.keeps`, `Sql.Way`, `Sql.mixed`, `Sql.Closed`, and chapters 14 and 15. The theorems at the end of `EveryRequest.sw` are the best summary the program has. What misled me:

- The first check of the untouched program prints five `[E-TYPE-MISMATCH] Error` blocks, and then takes them back.
- The theorem `isSent` concludes `state ≠ Draft`, not that it was sent.
- A comment in `Reports.sw` says that SQL's month of a day isn't in the library. It is (`Sql.monthOf`, chapter 14).
- The year's CSV writes its own quoting, without protection against formulas, though the library has `Csv.text` and `Csv.notFormula`. I used the library in the new export and left the old one alone.
- `Steps.sw` is the author's own way of proving, and isn't the guide's. I had two styles to learn.

**The planted faults**

| Fault | What caught it | How clearly |
|---|---|---|
| Handler: `paid` tests the total before the payment, not after | Nothing within 420 s: `check` never ended. `test` without a name didn't either (stopped at 200 s), as it waits for the proofs | Not at all. The errors printed are the ones the right program prints too |
| Query: `paidSoFar` filters on `.id`, not `.invoice` | A proof (`paidIs`) | Very clearly, in seconds; the check took 349 s to end |
| Second query fault: the nightly job marks an invoice on the day it falls due (`lessThan` to `atMost`) | Nothing: check and tests pass | There was no test of the nightly job. I added one in step 2 |
| Migration: a column that must be given, schema file not written again | Not `check`, not `test`. `schema --check` does, and the service won't start | Clearly, with both reasons |

I planted the handler fault again in the finished program: exit 1 after 39 s, naming `settledByKeeps`. (That run also had a harmless edit in it that broke two proofs, finding 5.)

### 1. Credit notes

The rule now says `agency.paid id + agency.credited id ≤ invoice.total`. Trying to prove it is what showed that the requirement contradicts itself: a *paid* invoice can be credited, yet payments and credits together never pass the total, so on a paid invoice there is nothing left to credit and every such request is a 422. The service does exactly what was asked, and somebody should be told that crediting a paid invoice needs refunds. The report shows credits; its VAT isn't reduced by them, which wasn't asked and probably will be.

### 2. Disputed

What told me of each place where states are listed:

| Place | Told by |
|---|---|
| The text of each state | The compiler (`E-NONEXHAUSTIVE`) |
| The `check` in the database | `tablesFit`: "the schema's check refuses "disputed" … add it to the check in a migration". Excellent |
| The report's list `[Sent, Paid]` | **Nothing.** Disputed invoices would have disappeared from the report, the VAT and the CSV of the year. Found with grep |
| `voided`, `credited`, the routes, the error texts | Nothing; reading |
| The nightly job | Nothing, but it was right already, as it only looks at sent ones |

I replaced the report's list by a function `State.counts` that matches on every state, so the next state will be asked about.

### 3. Names

Two releases. A adds `legalName` and `tradingName` that may be null, fills them, and writes both old and new columns. B requires `legalName` and stops using `name`; a last migration, not made, drops it.

| | |
|---|---|
| Old program, new tables (A's) | Goes on, and says so at the start. Its rows are read by A |
| New program, old tables | Refuses to start, with the list of what is missing |
| A still running, B's first try (`name` may be null) | **500 on the lists**: `customers.name: a null, and the type here is not an Option`. My mistake, found only by trying it. Repaired by `default ''` |
| API callers that still send `name` | 400 from B on |

### 4. Lists

The library's paging, `overdue=true`, `sort=left` and `-left`, a link that keeps the filters, and `/invoices.csv` with the same filters through one shared path and one query. Queries have no arithmetic between columns that I could find, so "what is left" can't be sorted on as total minus payments minus credits. I keep it in a column `toPay`. The rule is now that `payments + credits + toPay = total`, proved for every request, so the column can't drift, and "never more than the total" follows in one line. Links to pages made by the old version are a 400.

### 5. The refactoring

`paid` became `paid` (is this reference known?), `firstPaid` and `settledBy`, the last shared with credits. The proof had to follow, got 4 lines shorter, and went from 126 s to between 10 and 14 s. Here refactoring made the proof cheaper, which I hadn't expected.

### 6. The two new rules

- **(e)** Nothing like it was proved. I found out by looking for `Reader` in the sources (it appears once outside the tests, in `writing`) and with `stitchwort uses Billing.Access.writing`; only a test of one 403 was there. `readersChangeNothing` now says that any mixture of requests from readers, or from people the agency doesn't know, leaves the whole database as it was. It checked the first time. It is stated for a run in which only readers ask.
- **(d)** The rule about lines of a sent invoice, (c), was the pattern but proves nothing about payments. `disputedPaymentsStay` says that after any mixture of requests, none of which resolves this dispute, the invoice's payments are the list it had. Two limits: the nightly job isn't among those requests (it is proved to keep (a) to (c), and it only writes `overdue`), and "none resolves the dispute" is said of the path of the request, whoever sends it.

Faults against the finished program: the credits route behind `reading` (16 s, names the route's line in `everyRequest`); readers allowed to POST (15 s, names `readersKeepAll`); a disputed invoice payable (69 s, names `firstPaidKeeps` and `firstPaidLeaves`). All three exact. In a new folder none had ended after 34 s.

## Against a typed language

I compare with Kotlin and a typed SQL library. This is *judgement*; I made the changes only here.

- **Dearer:** steps 1 and 6. In Kotlin credit notes are an hour's routine with a few tests, and nobody would write (d) or (e) as anything but tests. Most of my time in step 1 went on proofs that were right but slow.
- **About the same:** steps 2, 3 and 5.
- **Cheaper:** the new state in the database's check, the leftover column, the start that refuses the wrong tables, two requests at once (the tests run them in every order), and the paging.
- **What would have gone wrong there unnoticed:** the contradiction in step 1; a payment and a credit at the same moment passing the total; a disputed state that the database refuses on the first real dispute; a kept column `toPay` that slowly drifts.
- **What goes wrong unnoticed here as well:** the report's list of states, the day an invoice counts as late, and everything that happens while two versions run.

## What matters most to a maintainer

### 1. A wrong proof gives no verdict, and the cause is a `_`

The most expensive thing by far. A handler of `n` tests and one write, with a rule that is false:

```
def handler (id: Nat) (): {Sql Agency, Fail, Throw ApiError} Response :=
  if id == 0 then Http.refuse Status.conflict "c0" "no 0"
  if id == 1 then Http.refuse Status.conflict "c1" "no 1"
  savedOr Http.noContent "not saved" (voidIt id).save

def SamePayments (first agency: Agency): Prop := agency.invoices = first.invoices   -- false: it is written

theorem handlerKeeps … :=
  testing _ _ _ (_ => before) (_ =>
    testing _ _ _ (_ => before) (_ =>
      saving (voidIt id) _ (_ => before) (after done =>
        let is := (voidIt id).savedIs agency after done
        rewrite is then before)))
```

| Tests before the write | Right rule | Wrong rule |
|---|---|---|
| 1 | 2.5 s (cold) | 2.4 s |
| 2 | 1.0 s | 20.5 s |
| 3 | 1.0 s | none in 25 s |
| 3, each rest a named function and given instead of `_` | - | 4 s |
| 3, a theorem for each named function | - | 3 s |

The right error is printed within seconds, marked "still being checked: other ways of checking it are being tried". The right program prints such errors too, so it can't be believed. In the real service that was seven minutes without an answer, for the most ordinary fault there is.

*I'd have liked:* the check to give up on the other ways once the same error comes back; a note such as "this argument was `_`; give it, and the check is quicker"; and in chapter 15 the advice that cured everything: give each stage of a handler a name, prove one law for each, never leave the rest of a handler as `_`. I don't know what the checker does inside; that the time multiplies with each nested `_` is a *guess* from the figures.

### 2. Two proved versions side by side break the rule, silently

The library says that an old copy "goes on beside" a new table. The old service, proved, on the tables of step 1, proved:

```
(new)  POST /invoices/3/credits  {"amount":9000,…}     201
(old)  POST /invoices/3/payments {"amount":10000,…}    201      total 10000, settled 19000
```

The same in step 4: the old copy, still running, took a payment of 100 and left `toPay` at 1000 instead of 900. I put both right by hand. Beside a new state the old copy answers 500 on `GET /invoices` as soon as one invoice is disputed; its note at the start speaks of writes that the new check refuses, not of rows it can't read. Chapter 14 warns only of a migration that changes "what a value means".

*I'd have liked:* a paragraph in chapter 15 saying that the theorem is about one version of the program; a line at the old copy's start that a table it doesn't know may take part in a rule; and, best, a way to put the old version's requests among the requests of the theorem.

### 3. A changing service has no place for the middle stage

The normal way to remove a column without stopping has a release in which the database has a column that the program no longer names. Both the theorem and the start refuse that:

```
the schema's column customers.name is not among the table's columns
```

I got through with `theorem tablesFit: Schema.current.faults Tables.all = Tables.leftOver` and `(accepted := Tables.leftOver)`, which I made up. Then I found by trial that a column left over must keep a default for the new program and may not become null for the old one.

*I'd have liked:* a page "Changing a column of a service that can't stop", with the releases in order and what each version does, and a `leftOver` of the library's.

### 4. A list of states is never asked about

`Sql.isIn [Sent, Paid]` in the report compiles, proves and tests clean after `Disputed` is added. In a language that catches so much I trusted the silence. *I'd have liked:* the guide to say, where it introduces such a filter, to write the test as a `match` over all states and filter `State.spelling.values` with it; or a lint for a literal list of some of a type's constructors in a query.

### 5. Proofs break on how a test is written, and the message doesn't say so

Writing `new.reason.trim.isEmpty` for `new.reason.trim == ""` broke `creditedKeeps` and `creditedLeaves`, though neither cares about the reason. The proof repeats the program's test (needed, by finding 1). The message, whole:

```
[E-TYPE-MISMATCH] Error: type mismatch
 232 │     testing (new.reason.trim == "") _ _ (_ => before) (_ =>
     │                                               ───┬──
     │                                                  ╰──── this has the `found` type below
     │ Note 1: expected: (Std.Effect.runPure (handle Sql.outcome (_ => Sql.Stepping.closing _closed _ifSo) () with …) { world = { now = _now, kept = [_start], way = _way }, used = True }).Keeps _rule (left _ => _rule left)
     │            found: Held id payments agency
     │ Note 2: `_ifSo` is `Billing.Steps.testing`'s `_` for `ifSo`, not worked out
     │ Note 3: `_closed` is `Billing.Steps.testing`'s implicit `closed`, not worked out; give it with `[closed := …]`
     │ Note 4: `_now` is `Billing.Steps.testing`'s implicit `now`, not worked out; give it with `[now := …]`
```

It points at `before`, which is fine. This is the worst message I met, and I met it in every kind of mistake: a wrong rule, a changed test, a law for a handler that doesn't call that function. *I'd have liked:* "the handler tests `new.reason.trim.isEmpty` here, and the proof says `new.reason.trim == ""`".

### 6. `cases` over a write splits on every table

`draftedKeeps` ended in `cases then before`. One more table with a key, and it failed with `E-CASES-BUDGET` (more than 64 cases), though drafts have nothing to do with credits. Every new table will do this to somebody. An explicit `match | Missing _ _ _ => … | _ => …` cured it and checks in 1 s. Likewise the guide's one line for a handler that reads, `rule => cases`, ran out (20,000,000 steps) on the guide's own form of paging once it had a search. Dividing the handler in two did it.

### 7. `fmt` breaks the check of the generated schema file

`stitchwort fmt` reformats `Schema.sw`, which says not to edit it. Then:

```
error: src/Billing/Schema.sw is not what the migrations in migrations give: a migration was added or changed since it was written. Write it again with `schema`
```

No migration was added or changed. *I'd have liked:* `schema` to write the file as `fmt` leaves it, or the check to ignore layout.

### 8. A law I had to write twice, and one that was missing

- The list of routes in `everyRequestKeeps` was tied to one rule. For a second rule it would have been copied, so I made `everyRequest`, for any rule, with a record of one fact for each route that writes. Chapter 15 could show that form from the start.
- `Http.Route.onKeeps` forgets that the value came from the request's path. (d) needs it ("this request isn't the one that resolves invoice 7"). I proved `onKeepsRead` in 15 lines; it isn't about invoices and I would have looked for it in the library.

### 9. One parse error speaks for everything

A `.now` at the start of a line in the last theorem made `check --only` of 13 other theorems exit 1, each with that one message, and nothing said whether the theorem I named was right. It was, for 12 of the 13: they passed unchanged once the line was mended. *I'd have liked:* "`heldSet` itself is accepted" or "was not checked".

## Wrong or misleading documentation

- Chapter 14, "An old copy beside a new migration": true of the tables, silent about rules (finding 2) and about rows an old copy can't read.
- Chapter 14 has no account of removing or renaming a column in stages (finding 3).
- Chapter 15's one-line proofs don't say when they stop working, nor what to do then (findings 1 and 6).
- The generated schema file and `fmt` (finding 7).
- The guide's README, `docs/syntax.md` and links in the chapters name paths such as `crates/elab/src/std/…`, which somebody who has only the compiler and the guide doesn't have.
- `doc` on a type made with a constructor gives `Kept` with no fields, so I learnt the arguments of `Http.Route.Keeps.Kept` from the prose.

## What went well

- `tablesFit`. One line, and it names the missing table, the missing column, and the check that refuses a new state.
- The start of the service against the wrong tables: both directions, clear reasons, and the text to paste if you mean it.
- Holes. `?` in the law about routes showed each case with what is known, told me which cases can't happen, and the proof was then two lines.
- Once the program was in named pieces, 13 of the first 16 laws for (d) were right the first time they were really checked, 1 to 10 s each; the other three were about handlers I hadn't divided yet.
- Testing on the model, with two requests at once in every order, in seconds and without a database. The model and PostgreSQL never disagreed in anything I tried.
- The proof as a reviewer: three faults against the new rules were each named by route, role or handler.
- Removing the field `name` in release B named every place that used it.
- Small edits: 1 to 8 s for the whole check. I never waited on a change to the program, only on proofs.

## What I didn't get to, and what isn't sure

- The last migration of step 3 (dropping `name`) isn't made, and the CSV of the year still quotes by hand.
- `0007_to_pay.sql` isn't safe beside a running old copy: `toPay` has no default, so the old copy can't make drafts (500, nothing saved), and its payments leave the column wrong (finding 2). For a service that can't stop it would need a stage in between, or a trigger.
- I tried changes on PostgreSQL by curl, one client at a time. Two at once I only tried on the model.
- The repository's instructions were in my context against the brief's wish. I didn't look anything up in them, but they may have helped with style: propositions with `∧` and `∨`, lists in brackets, and `fmt` before a commit. Names of some proof tactics were in them too; I took the ones I used from the program and the guide.
