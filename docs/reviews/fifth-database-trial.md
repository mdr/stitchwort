# Trial 5: the stock of a few storerooms, from the guide alone

**Verdict.** The service was written, run on the model and on PostgreSQL, and all three rules proved, in 16 minutes, with no wait over 3 minutes caused by my not knowing what to write. What isn't ready is the wrong handler proof: five of my eleven deliberate faults (three program faults and two proof faults) gave no error in 200 seconds or more, only notes that the check was still running.

The writer is an AI agent (Claude Opus 5.6). It reads and types much faster than a person, so the minutes below say where the obstacles are, not how long a person would need. I read chapters 12, 14 and 15 whole, the first half of 10, and four of `examples/accept`. I read no library source, no earlier trial and nothing of the repository, also not after the work: so there are no causes from the source here, and where I guess at one I say so.

The program is `app/` (service 318 lines, rules and proofs 622, tests 78). `stitchwort audit --no-search Stock.Rules`: 30 theorems and 8 generated lemmas, 0 failed, 0 warnings.

## The five findings that matter most

### 1. A handler proof that doesn't fit its handler can run for minutes with no error

These breaks were each made alone in the finished program (`check` of the right program after an edit: about 6 s of processor time).

| Break | When the check was stopped | Processor time by then | What it had said |
|---|---|---|---|
| `moved` puts the pieces into the wrong room | 580 s | 530 s, 1.3 GB | no error (I didn't capture the notes in this run) |
| the space test left out of `moved` | 200 s | 155 s | three "still checking" notes, the first at 43 s |
| the same-room test left out of `moved` | 200 s | 177 s | three notes, the first at 22 s |
| `deliveredKeeps`: the later read answered with `way` | 200 s | 133 s | three notes, the first at 27 s |
| `movedGives`: the later read answered with `way` | 200 s | 140 s | three notes, the first at 35 s |

None of the five was run to its end. The smallest program I found is 78 lines (`fifth-database-trial/wrong-way.sw.txt`); this is the part that matters:

```stitchwort
def delivered (item to pieces: Nat): {Sql Firm, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    match (roomById to).first.fetch with
      | None => no
      | Some room =>
        if (heldIn room.id).fetch + pieces.toInt > room.holds.toInt then no
        match (record item pieces).save with
          | Err _ => no
          | Ok _ => put item room.id pieces)

-- in the proof, after the arms for the room, the sum and the add:
                    match at: (stockOf item room.id).first.means way noted with   -- should be way.asked.asked.next
```

| The small program | Time |
|---|---|
| with the right `way` | 1.2 s |
| with the wrong `way` | 38 s (35 s processor) |
| with the wrong `way`, and without the `if` on the sum in handler and proof | 3 s processor |

So the sum test before the wrong step makes the difference here. In another small program an add before the wrong read took it from 2 s to 11 s, but two adds and a third read took 3.5 s, so it isn't simply the number of steps.

What the check says meanwhile (from `deliveredKeeps`):

```
note: still checking `Stock.Rules.deliveredKeeps`: over 500,000,000 evaluation steps so far, re-checking after an error at app/src/Stock/Rules.sw:438:33 (E-TYPE-MISMATCH: type mismatch), unfolding `Stock.Service.Room.id` (it stops at 10,000,000,000)
```

**The error is known by then, and is held back.** The time goes into "re-checking after an error". When the check is stopped with SIGTERM it prints what it has: in three of the five breaks a full error came out after 60 to 80 s that way, in the other two only the notes. (Ctrl-C should do the same; I tried only SIGTERM.)

**Expected:** chapter 15 says "With a theorem for each handler, a mistake is shown in seconds and at the handler it is in", and of a wrong `way`, "the error is a type mismatch". I had a theorem for each handler and for each write.

**What would help:**
- print the first error when it is found, and look for a better one afterwards, with a small limit;
- in chapter 15, the way round it. Two open goals in place of the arms after the doubtful step answered in 1.4 s, and showed the goal with `orders = (way.orders.drop 1).drop 1` where the proof had plain `way`. The chapter should say: write each step with `?` in its arms first, and go back to that when a check is slow. `goal --at` did not help: 60 s with no answer, some of it loading the library in a new folder.

### 2. The error that comes in the end points at the wrong place

The same small program, after 38 s:

```
[E-TYPE-MISMATCH] Error: type mismatch
    ╭─[ small/src/Small.sw:77:48 ]
 77 │                           | Ok (key, after) => deliveryFits after
    │                                                ─────────┬────────
    │                                                         ╰────────── this has the `found` type below
    │ Note 1: expected: (Std.Effect.runPure (handle (handle … with …) with …) { world = { now = noted, kept = …, way = … }, used = True }).Keeps Firm.Fits (left _ => …)
    │            found: after.Fits
    │ Note 2: this expression is a function still waiting for 2 more arguments
```

The mistake is eight lines higher, in `match at: … way noted`. That `match` splits on something the goal doesn't contain, so it changes nothing, and every arm below it is wrong. The error names the last arm. The part that would tell, `way = …`, is cut. Note 2 is true of a `∀`, but sends the reader the wrong way.

**Expected:** "this `match` splits on `(stockOf item room.id).first.means way noted`, which is not in the goal; the goal waits for `(stockOf item room.id).first.means way.asked.asked.next noted`". The check for a missing transaction already does this well ("the code this goal is about has no `Sql.transaction` at this point"). It would serve all five breaks of finding 1, since each is a proof that splits on something the handler doesn't do there. I think it could also be found before any long comparison, but that is a guess.

### 3. In a service that reads the clock, every handler's theorem needs `outcomeAt`

Chapter 15 says: "For a handler that reads the clock, write `Sql.outcomeAt now`". Three of my handlers don't read it, so I wrote `Sql.outcome` for them. Each was proved. Then the theorem for the whole service refused them:

```stitchwort
theorem addedKeeps … : Sql.keeps (firm => Sound firm) firm way (Sql.outcome (() => itemAdded new)) := …

theorem everyRequestKeeps … : Sql.keeps … (Sql.outcomeAt now (() => respond request)) := …
      Http.Route.onKeeps _ _ _ _ _ (new => addedKeeps firm way new before) (error refused => before),
```

```
[E-TYPE-MISMATCH] Error: `Sql.outcome (_ => itemAdded new)` here, but `Sql.outcomeAt now (_ => itemAdded new)` is expected
```

The first line is clear, and it came in 8 s. The four notes under it are about hidden `match`es in the library and don't help. The fix is to state all of them with `outcomeAt now`; the proofs didn't change. It cost me a minute, but it means restating theorems already proved.

**What would help:** a sentence where `outcomeAt` is introduced: "if any handler of the service reads the clock, state all of them with `outcomeAt`". The chapter's two services never show the case: in one no handler reads the clock, and in the other every request is given a time. For handlers that only read there is `.withClock`; for those that write I found nothing like it.

### 4. A unique constraint on two columns isn't in the guide

"One row at most for an item in a room" is `unique (item, room)`, an everyday constraint. Chapter 14 has only `.withUnique .name` and a key of one column. The schema tool writes `unique = [["item", "room"]]`, so the program must say it. I found the way by reading what `stitchwort doc` prints for four names:

```stitchwort
def Stocks.pair: Sql.Unique Stock := { fields = (Sql.unique .item).fields ++ (Sql.unique .room).fields }

def Stocks.table: Sql.Table Firm Stock :=
  { Sql.table .stock (key := .id) | unique = [Stocks.pair] } |> .withMade .id |> …
```

It worked at once, on the model and on PostgreSQL. But `doc Std.Sql.table` only says that a key of several columns "is written as the record `Sql.Table` itself", and `doc Std.Sql.Unique` lists the member `fields` with no type and no example.

**What would help:** `.withUniqueAll (.item, .room)`, as `groupByAll` is written, and a line in chapter 14. The laws `setSum` and `sameRow` take a key of one column, so a table like this also wants a number of its own. That is worth saying there too.

### 5. A table left out of `Tables.all` is told only by a line at the start

With `Stocks.table.described` taken out of the list, `check` exits 0 with nothing about it, and all tests pass. The service starts and listens, and prints among its notes:

```
the database: the schema's table stock is not among the tables given to `Sql.overPostgres`, so nothing compared it with the program's: a renamed column of it is only found by the first request that uses it
```

The text is good. But it stands beside a note that is printed at every start (the one about the checks), so it is easily missed. In the same way nothing asks for the `faults` theorem of a table; the chapter says so.

**What would help:** one theorem to write in place of one for each table, such as `Sql.unlisted Tables.all Schema.current = [] := byDecision`, or a lint. Everything it needs is in the program: the list and the schema are both values.

## Smaller findings

- **An import that doesn't parse gives a cascade.** `import Stock.Service (Paths, ..)` is one clear `E-PARSE`, followed by more than a dozen `E-UNKNOWN-NAME`, each with a note that the import on line 3 didn't parse. One would do. The earlier error had led me there: it says to add `import Stock.Service (Paths)`, and not that this is a second line.
- **`rewrite` takes the comma of a record.** In `{ rooms = rewrite same, moves = … }` the comma is read as the next rule's, and the message is only "expected `,` or `}`, but found `=`". Brackets round the `rewrite` cure it. A note could say so.
- **`rewrite p at a, b`** isn't accepted ("expected `,` or `}`, but found `then`"); I had to write two.
- **`cases` takes names only.** `cases row.room == each then …` fails with "expected `,` or `}`, but found `.`". `match same: … with` does it.
- **`Sql.Table.setKeyed` and a number written out.** For `recount b.id (a.pieces + b.pieces)` the guide's line works. For `recount b.id 7` it fails with "`_table` is … implicit `table`, not worked out", and with the table given it fails on the write itself. I didn't look further.
- **Chapter 14 doesn't say what to do with history.** `moves` refers to rooms, and rooms can be deleted. With a foreign key, no room that was ever used could go. I left the key out, and wrote why in the migration. This is my design and not a fault of the library, but a service with a log will meet it often.
- **`Date` has `addDays`** and not `plusDays`, while an `Instant` has `plus`. A search for `Date → Date` found it at once.
- **A field that is `None` is left out of the JSON:** a delivery is `{"id":1,"item":2,"target":1,…}` with no `source`. I didn't see it said in chapter 12.
- **`busiest` leaves out items that never moved**, as chapter 14 says of groups. I left it so; the brief doesn't say.
- **The first command in a folder:** 82 s by the clock (44 s processor) in the project, and over 120 s for a `doc` in the examples folder, on a busy machine. The note explains it well. Late in the trial, after many broken versions, the project loaded the library once more. I don't know why.

## The program and its rules

What is proved, for every request, any number of requests at once, and any clock (`everyMixtureKeeps`):

- **space**: no room holds more than it can;
- **ledger**: for every item, its pieces in all rooms and its sales together are its deliveries, by the moves;
- three facts these lean on: each row of the stock is of a room that is there, and `Keyed` for rooms and for stock.

`movedKeepsTotals` says that a move changes no item's total. `emptySound` says that an empty firm keeps the rule. The proofs say nothing of the answers: a service that refuses everything would keep these rules too, and only the tests speak against that.

I found no rule false of my program. Two traps I had seen while writing: a move from a room to itself (refused with a 422; without that test the total changes, and a model test shows it), and the rooms of a move that was deleted (above).

On PostgreSQL 18.7, two copies of the service, six requests at once in each round (three moves and two sales for the last pieces, a move or a delivery for the last space):

| Run | Rounds | Rooms over | Items whose stock differs from their moves | Answers other than 204, 409 |
|---|---|---|---|---|
| the finished program | 20 | 0 | 0 | none |
| a new copy beside an old one, after the second migration | 20 | 0 | 0 | none |
| the same, longer | 200 | 0 | 0 | none |
| **the transaction taken off the move** | 20 | **4** | **5** | none |

In 40 more rounds two deletes of an empty room met four deliveries to it. In 26 the room went (one 204, one 404, and four 404 for the deliveries), and in 14 a delivery came first (both deletes 409). There was no 500 in any run.

**The second migration** (`alter table rooms add column floor bigint not null default 0`) ran beside two old copies. Both went on reading and writing. An old copy started again said that the database is ahead of it, and named the column. In the program, `roomsFit` named the missing column, then each place that builds a `Room` failed, then the two proofs about a new room. `schema --check` had reported the schema file as out of date.

## Broken on purpose

"Told" is the first error or warning that says what is wrong. Times are by the clock, from the start of `check` on the whole project.

| Break | Told by `check` after | Judgement |
|---|---|---|
| the transaction off the move | 6 s | Excellent: a warning at the read and the write, and an error in the proof that says the code has no `Sql.transaction` here |
| pieces added to the wrong room | not in 580 s | Findings 1 and 2. A model test told in 5 s |
| wrong column in `stockOf` | 8 s | Excellent: at the theorem about the query, with a small database for which it is false |
| wrong column in `heldIn` | 5 s | The same |
| wrong column in `roomById` | 5 s | The same |
| a route's proof forgotten | 2 s | Excellent: "this gives 8 proofs, but the goal takes 9", with the nine routes. It doesn't say which one is missing |
| the first read's `way` for a later read, in the delivery | not in 200 s | Findings 1 and 2 |
| the same in the move | not in 200 s | Findings 1 and 2 |
| a table forgotten in the list | never by `check`; 4 s after starting | Finding 5 |
| the space test left out of the move | not in 200 s | Findings 1 and 2. My model tests passed: none moves into a full room |
| the same-room test left out | not in 200 s | Findings 1 and 2. A model test told in 6 s |

The last two are my own additions. The space test is the one that matters: there the proof is the only thing that notices, and it doesn't say so in time.

## What went well

- **The service checked after one wrong name**, 230 lines written from chapter 14 alone, and its ten tests passed the first time they ran. PostgreSQL worked at the first try.
- **Chapter 15's plan works.** A theorem for each write, then for each handler, then the routes. The file with the delivery, sale and move handlers' proofs, about 150 new lines, checked at the first try.
- **The laws are there and are found.** `addSum`, `setSum`, `deleteThatSum`, `insertNew`, `intactFinds`, `settleSaved`, `andHolds`: each was found by `search` in one or two tries.
- **Checks are fast when the proof is right:** 0.6 to 6 s for the rules.
- **Counterexamples** as whole small databases, and goals with "computes to".
- **`Sql.OnlyReads`**: one line for each handler that reads.
- **The order of chapters 14 and 15 is right.** 14 gives a service that works, 15 a proof about the same one, and I went back to 14 only for syntax. In 15 I would move "What you may take for granted" and "About a sum" before "The handlers": the first question of a real rule is what must stand in it, and `Keyed` comes late. The section on `way` for a second read is five lines, and it is where the five slow breaks lie; it deserves an example with two reads and a write between them.

## Times

| Step | Clock | Since the start |
|---|---|---|
| start | 03:04 | 0 |
| chapters read, PostgreSQL started | 03:07 | 3 min |
| schema written by the tool | 03:12 | 8 min |
| the service checks | 03:14 | 10 min |
| **the model works** (10 tests) | 03:15 | 11 min |
| **PostgreSQL works** (20 rounds, two copies) | 03:15 | 11 min |
| the writes' theorems proved | 03:19 | 15 min |
| **all rules proved**: space, ledger, a move's totals; whole service, every mixture | 03:20 | 16 min |
| second migration beside old copies, new version running | 03:22 | 17 min |
| breaks, and the search for a small program | 03:22 to 03:57 | 53 min |
| everything stopped, last audit | 04:04 | 60 min |

Stuck for over 3 minutes: never while writing. Once while breaking, for 10 minutes: the wrong room, with no error (finding 1).

**Measured:** all times, counts and messages above. The machine's load was between 9 and 99, so times by the clock are high. **Guessed:** that the time in finding 1 goes into re-checking for a better message (the notes say so; I didn't profile), that an earlier check of the `match` would be cheap, and that Ctrl-C does what SIGTERM does.
