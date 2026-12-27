# Trial 16: a proved service that has to change (SW-8802)

27 Dec 2026, started 09:09. A warehouse over HTTP and PostgreSQL, with proofs about every request in any order, was built in 8 minutes and then changed three times. It learned limits for its shelves, reservations with a clock, and a worker that orders from a supplier.

**Measured** means I ran it. What I only judge is marked *judged*. The compiler was batch 89's (`ver-batch89`), which was still being checked itself; I saw no failure that I blame on it.

## Verdict

**Yes, I would change this service with confidence in its code.** After each change the compiler named the places that no longer fitted, and there were few of them. No theorem was dropped. Each of three bugs put into the finished program was refused.

Three things hold me back:

1. **The rows that are already there.** Nothing said that a new rule was false of the old data. With my first migration the service started with 125 pieces on a shelf for 100, and the theorem, which begins "if the rule holds now", said nothing about it.
2. **How long a wrong program takes to be refused.** With an off-by-one in one `if`, the check of the project hadn't ended after 590 seconds, where I stopped it. A file of 50 lines shows the same: 1.3 s when right, 85 s when wrong by one.
3. **A new rule is only proved if you think of stating it.** After the program had limits for shelves, all was green again before a theorem said that they are kept.

## Times and lines

| | Program | Tests | Proofs | In all |
|---|---|---|---|---|
| Part 1, the service | 5.5 min, guide included | 1 min | 1.5 min | 8 min |
| Change 1, a limit | 1.5 min | with the program | 4 min | 8 min, 2.5 of them on the migration and a check at the start |
| Change 2, reservations | 1.5 min | 0.5 min | 10.5 min | 12.5 min |
| Change 3, the supplier | 2.5 min, chapter 16 included | 0.5 min | 5.5 min | 8.5 min, and 2 more for a route I had forgotten |

The times are from `date` at each milestone, so good to about half a minute. They are an agent's: a person would take far longer, but I'd expect the shares to be alike (*judged*).

| Lines after | Program | Generated schema | SQL | Tests | Proofs |
|---|---|---|---|---|---|
| Part 1 | 267 | 84 | 30 | 74 | 330 |
| Change 1 | 295 | 86 | 36 | 78 | 493 |
| Change 2 | 394 | 109 | 49 | 112 | 942 |
| Change 3 | 614 | 131 | 66 | 168 | 1,370 |

Program is `House.sw`, `Service.sw` and `Worker.sw`; `Migrate.sw`, 10 lines, isn't counted.

## What is proved

About any number of requests, their steps falling in any order, and any number of workers beside them (`wholeSound`, `wholeOnce`):

- **(a)** What is on the shelves and what was sent is what came in, for each product. Amounts are `Nat`, so "never less than nothing" is true of any program; this is the rule that an oversold shelf would break.
- **(c)** No shelf holds more than its limit.
- **(d)** What is reserved on a shelf is there.
- **(e)** No product has two open shortages.

About one request, with others in between: **(b)** a move changes no product's amount (`movedKeepsAmount`), and a reservation less than a day old is untouched by moves, by other reservations and by goods sent for another order (`movedLeaves`, `reservedLeaves`, `sentLeaves`).

`audit --no-search` passes `wholeSound`, `wholeOnce`, `movedKeepsAmount`, `movedLeaves` and `sentLeaves`. The 16 tests pass.

**Not proved:**

- That a shortage ends only when there is enough again. That is tested.
- That the supplier keeps its promise about keys, and that the key is the same each time, which is one line in `orderedFrom`.
- Anything of the loop `rounds`.
- If a delivery is smaller than the shortage, the shortage goes on and nothing more is ordered. That follows from "never twice for the same shortage" as I read it. A real warehouse would want a person told.

## The three changes

| | 1. A shelf has a limit | 2. Reservations, for a day | 3. Tell the supplier, once |
|---|---|---|---|
| Theorems there were | 22 | 33 | 56 |
| held with no edit | 8 | 13 | 51 |
| proof edited, same statement | 10 | 5 | 3 |
| statement edited | 4 | 15 | 2 |
| proved anew | 11 | 23 | 45, most of them two lines |
| The kind of edit | a field more in the rule; "there is room" as a condition where goods are put down | a time in each handler's statement; "the reservations are the same" as one more conclusion | a field more in the test data; one more read in `received` |
| Lines in the program (added, removed) | 32, 4 | 112, 13 | 230, 10 |
| Lines in the proofs | 209, 46 | 547, 98 | 441, 13 |
| What the compiler said first | the table doesn't fit the schema: "the schema's column shelves.most is not among the table's columns" | `this House is missing reservations`, then "may perform `Clock`" at each theorem about a handler that now reads the clock | `this House is missing shortages`, and three more |
| Did its errors lead to the work? | Yes for the code and the old proofs. Nothing asks for the new rule | Partly: the note on `Clock` offers two ways out, and not the right one, `Sql.outcomeAt` | Yes: 4 errors in the proofs, and those 4 places were the work |
| Old rows and the new rule | **Broken, and nobody said so** (obstacle 1) | True of them: there are no reservations yet | True of them: the old products get a lowest amount of 0, so none is short |

The counts come from a script that compares each theorem's text before and after, with spaces evened out. An edit made only by the formatter would count as none.

**Why the third was cheapest.** Its rule is about a table that the old handlers don't touch, so it went into a file of its own. There each handler is followed with `Sql.Steps`, one small theorem for each function of the program. The first two rules are about the stock itself, and each write of the stock had to be shown again. *Judged*: had I used one theorem for each function from the start, change 2 would have cost less.

**Why the second was dearest.** Not the clock. Reservations are another way in which goods are spoken for, so each write to the stock got one more thing to keep, and "nobody else's reservation" needed each write to say what it leaves alone.

## The real run

PostgreSQL 18.6 on 127.0.0.1, its data from before the changes:

- **Two callers, the same goods, one service.** 150 moves each, of random amounts between two shelves: 182 were done and 118 refused, as `too_few` or `shelf_full`. A third caller read the report 151 times meanwhile and saw one sum only, 105 bolts and 30 nuts.
- **The same with two services** over the one database: 165 done, 135 refused, again one sum in 151 reports.
- **Two workers at once, one shortage.** The supplier's log has one order, and one "same key, same order".
- **Killed at the worst moment.** Both workers were ended with `kill -9` after the supplier had the order and before its answer. The shortage was still `waiting`. A new worker asked again:

```
09:49:37.793 ORDERED warehouse-shortage-2 {"product":1,"pieces":135,"reference":"2"}
09:49:40.075 same key, same order warehouse-shortage-2
```

At the end the books balanced in the database: 160 bolts came in, 55 went out, 105 were there. Shelf 1 held 70 of 125 and shelf 2 held 65 of 100.

## Breaking it on purpose

Each bug went into a copy of the finished program. "Adapted" is the same bug with the proof's copy of the test changed to match, as somebody in a hurry might do.

| The bug | Breaks | Refused after | What it says |
|---|---|---|---|
| `take` allows one piece more than is free | (a) | **not in 590 s**, stopped | type mismatches at four places, none of which mentions the test |
| the same, adapted | (a) | 46 s | **"this statement is false; a counterexample"**: a shelf with 0 pieces, from which 1 is taken |
| `put` forgets the new pieces when it looks at the limit | (c) | more than 100 s, stopped | "this `match` didn't find its expression in the goal", with both texts |
| the same, adapted | (c) | 37 s | can't prove `… + pieces ≤ place.most`, with an example: 0 held, 1 put, limit 0 |
| reservations given up after 12 hours, not 24 | a reservation's day | 54 s | "`Duration.ofHours 12` here, but `Duration.ofHours 24` is expected" |
| the same, adapted | a reservation's day | 40 s | can't prove it, with an example: a reservation just under 24 hours old |

No bug got through. Once the proof speaks of the same test as the program, the messages are excellent. Until then the wait is long, and for the first bug the message doesn't name the cause.

The two that I stopped had shown no error yet, only "still checking … (stop the check to see its error)" and, in the longest run, "found an error at …; still checking, the full report comes at the end". Those notes are right and they helped: stopped, it shows what it found.

## Obstacles, by the minutes they cost

### 1. Old rows that break the new rule: nothing says so (2.5 min, and the one that matters)

The migration I wrote first:

```sql
alter table shelves add column most bigint not null default 100;
```

Shelf 1 held 125. The migration ran, the program checked, all theorems held, and the service started. Only new receipts were refused, with `shelf_full`. The theorem is about a house that keeps the rule, and this one didn't.

What I did about it:

- In the migration, an old shelf's limit is `greatest(100, what it holds)`.
- `main` asks for overfull shelves before it serves, and refuses: `error: a shelf holds more than its limit: put that right first`.
- `roomyAtStart` proves that this question is the right one: if it finds none, rule (c) holds.

The third is only possible because queries have laws, and it is very good to have. But nothing in the checks led me to any of it, and I found nothing about it in chapters 14 and 15. I looked because the task told me to.

*Judged*, what would help: a section in chapter 15 on "the rule and the rows that are there", with such a question at the start and its theorem.

### 2. A bug in a test takes minutes to be refused (6 min of waiting, for these trials alone)

`probes/stale.sw`, 50 lines: a move of goods, with a transaction, two reads and two writes. The program has `if pieces > row.pieces + 1`, and the proof still has `match free: pieces > row.pieces`.

```
$ stitchwort check fresh.sw       # the program and the proof agree
checked fresh.sw                                                 1.3 s
$ stitchwort check stale.sw       # wrong by one
note: still checking `Main.movedKeeps`, for 4 s so far: one way of checking it failed at stale.sw:46:29, and others are being tried …
[E-TYPE-MISMATCH] Error: type mismatch
 39 │         match free: pieces > row.pieces with
    │                     ╰─────────── not in the goal, which has `row.pieces + 1 < pieces`
1 error: in `movedKeeps`                                        84.6 s
```

The message is exactly right, and the first way of checking had found it within 4 seconds. The other 80 go on other ways that fail too. In the project the same slip hadn't come to an end after 590 s. It had found four errors by then, the first within 8 seconds, and was trying `takeThen` a second time. There the test is in a helper, and the messages have no "not in the goal" line but long terms.

This is the commonest thing to happen to a proved service: somebody changes an `if`.

### 3. A handler that reads the clock: the standard two lines run out of budget (3-4 min)

Chapter 15's `let (closed, same) := Sql.Closed.aroundIs` and `rewrite same then` fail for a handler that reads the clock and then has a transaction of three helpers:

```
def m (product from to pieces: Nat): {Clock, Sql House, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    released now
    take from product pieces
    put to product pieces)

[E-REWRITE-BUDGET] Error: `rewrite` couldn't decide whether a part of the goal is the rule's left side
```

The same transaction with `now` as a parameter is fine, and so is the clock with only `released` after it. The way round is to split it: `movedAt (now)` with no clock, `moved := movedAt (Clock.now ()) …`, and `Sql.keepsWithClock` to carry the proof over. The message's advice, "state the step with `calc`", doesn't lead there. A file of its own with a transaction of four small steps (`probes/clock.sw`) does **not** show it, so it needs a body of some size.

### 4. In a step proof, `now way kept` or `now kept`? (1.5 min)

In `Sql.Steps` a read and an add take `now way kept =>`, and a change or a delete takes `now kept =>`. Written the other way, `probes/keeps2.sw` with one word more:

```
theorem countedSteps ∀ (id pieces: Nat): Sql.Steps Any (() => counted id pieces) := now way kept =>
  (recountKeeps id pieces).step kept (saved := byComputing) (refused := _ => .impossible)

[E-TYPE-MISMATCH] … this is a function, but the expected type is `(match (match Sql.Table.setRefusal Stocks.table …
```

The guide's examples have both forms, and nowhere did I find the rule. A sentence in chapter 16 would do.

### 5. A second handler's clock changes one that has none (1.5 min)

`Route.on Post … (new => added (newProduct new.name).save)` is written in the route list. When another handler began to read the clock, this one was taken with the clock too, and the theorem about it, `added (newProduct name).save` on its own, no longer fitted: "written for `{Fail, Throw ApiError, Sql House}`, and the found type has it moved to `{Fail, Throw ApiError, Clock, Sql House}`". A name with a type of its own, `productAdded`, settles it for good. Chapter 15 could advise that from the start.

### 6. `steps.keeps before` doesn't work out the service (1 min)

`probes/keeps.sw`, 25 lines, a handler that saves one write and answers:

```
  (countedSteps id pieces).keeps before

[E-TYPE-MISMATCH] Error: the value doesn't fit `Sql.Steps.keeps`'s parameter
   `Sql.Steps.keeps` expects `Sql.Steps _rule (x => _service x)` here, but this has type `Sql.Steps Any (_ => counted id pieces)`
```

Those two look alike to me. `Sql.Steps.keeps [rule := Any] [service := () => counted id pieces] (countedSteps id pieces) before` passes. For my handlers with a transaction, `.keeps before` was enough.

### 7. Small ones, each under a minute

- **`E-ABILITY` when a handler begins to read the clock** says "add `Clock` to the function's type or handle it". In a theorem about `Sql.outcome` the answer is `Sql.outcomeAt now`.
- **A function named `ask`**, as chapter 16 has it, imported with `import … (..)`: in a theorem's `() => heard 1 (ask api row)` it is taken for an operation, "the operation `ask` takes one argument". I renamed mine. (Corrected by SW-8812: a `def` and a theorem do not differ in this. The `def` was in the file that declares `ask`; in another file, `import Std (Sql)` brings the operation `ask`, which comes before what a `(..)` import brings. The error says so now.)
- **`import Warehouse.House (.., Tables)`** isn't read; it takes two import lines.
- **A new shelf is empty** needed the foreign key, and that the number an add makes is new. I found no law for the second by search, and got it from `done.left`.

## What was good

- **The errors after a change are a list of what to do.** Four errors after the third change, four places to mend, 51 theorems untouched.
- **`notAny`, `addSum`, `setSum`, `deleteSumLe`, `sumWhereIs`**: they say what a proof about a table needs, and `search` and `doc` find them. `notAny`'s doc has the very line I needed.
- **Counterexamples.** "This statement is false", with a house, a shelf and a request that show it, is better than any failing test I would have written.
- **`Sql.everyMixtureKeeps` and `HandlersKeep`.** Service and workers joined in one theorem took about a minute. A theorem of the service for any rule meant that the fifth rule cost no new walk through the routes.
- **`Sql.everyOrder`** in the tests: "two workers and a request at once: one shortage, in every order" is three lines.
- **Migrations** that notice a changed text, and a schema that the program is checked against.
- **Chapter 16** gave the design of the worker as it stands here. It ran the first time.

## One route more

The lowest amount can only be set for a new product in my first version of change 3, so the products that were there could never be short. `PUT /products/{id}/least` took 1.5 minutes: 18 lines of program and 38 of proof, of which most says again, field by field, that a write to another table leaves the rule alone.

## How it was done

From the guide, `doc`, `search` and the messages. I didn't read the library's source, but messages quote lines of it. Beyond the guide's text I read one example that chapter 16 links to (`examples/accept/sql-worker-jobs.sw`) and one theorem of its `bakery.sw`. The repository's own instructions were in my context, and I may owe them some habits.

The supplier is a script of 18 lines in JavaScript, so that its answers don't come from my own types.

The program is in `/private/tmp/claude-550/s/318779087158/scratchpad/trial-16/warehouse`, a git repository with a commit for each state, and the small programs are in `/private/tmp/claude-550/s/318779087158/scratchpad/trial-16/probes`. That is a scratch folder and won't last.
