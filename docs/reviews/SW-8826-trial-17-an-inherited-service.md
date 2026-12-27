# Trial 17: an inherited service (SW-8826)

27 December 2026, compiler and library of batch 91. The tester (an agent, Opus 5.6) knows programming and used Stitchwort's guide, `doc`, `search`, the messages and the code; not the library's source, the reviews, the proposals or the board. The service is a warehouse over HTTP and PostgreSQL that somebody else wrote and proved: 2,361 lines, of them 1,370 of theorems (`Rules.sw`, `Orders.sw`), with a worker that orders from a supplier. Its history is one commit and it has no README. Times are an agent's, on a machine at load 25 to 100; a person's would be longer.

The programs and messages named `probes/…` are in the session's scratch folder, `trial-17/probes`; the service is beside them in `trial-17/warehouse`.

## Verdict

**Yes, I would be glad to inherit it, more than the same service with tests alone.** After every change `check` named each place that had to answer for it, and once it was quiet I believed the old promises still held. Four changes to a program I had never seen, two of them with a new rule, took 22 minutes, and none broke an old promise without a refusal.

But the proofs guard what the author thought of. **Three faults went past every theorem**: the one reported from the floor, a second I found on the way (an order that has sent all it reserved can't reserve again for a day), and one I put in on purpose (shelf and product exchanged in a route, once the proof's line is made to agree). In each case the program did something the theorems don't speak of.

Of the author I would ask four things, in this order:

1. **A page that says what is not promised.** The theorems' comments, (a) to (e), are good, but they are spread over two files, and only the absence of a sentence tells you what is missing.
2. **Types for the numbers.** `product`, `shelf` and `pieces` are all `Nat`. That is the only reason why the exchange in part 5 can be proved.
3. **The reason for a behaviour beside it, and not only the behaviour.** "A shortage that is open goes on until goods come" stood in the code. I couldn't tell a decision from an oversight.
4. **Tests in which the numbers differ.** All the tests of `/dispatches` send product 1 from shelf 1.

## Times (measured)

| Part | Minutes | Checks | What came of it |
|---|---|---|---|
| 1. Reading, and the page | 0.75 | (the first check, 118 s, ran beside it) | the page below |
| 2. The report from the floor | 14 | 15 | test, mend, rule (f), 21 theorems in a file of its own |
| – reproduced by a test | 2.3 | | of which 1 waiting for the first check |
| – mended, the old rules proved again | 3.6 | 2 | 72 lines, 2.5 min of it waiting for `search` |
| – the new rule, for every request and worker | 9 | 13 | 540 lines; about 3 min lost to one misleading report |
| 3. Cancelling a reservation | 4.5 | 5 | rule (g), 268 lines |
| 4. Goods on a full shelf | 3.5 | 6 | the plain way refused, another built, 103 lines |
| 5. A tired colleague's mistake | 3.2 | 2 | refused; then made to pass |
| The run on PostgreSQL 18.6 | 3.5 | | two versions, a migration, a pretend supplier |

A check after an edit took from 1 to 75 s, mostly 5 to 30. The cache keeps that bearable.

## The parts

**2. The delivery.** With 20 bolts and a lowest amount of 50, the worker opens a shortage and orders 80. Lowering the amount to 10 didn't touch the shortage. If the supplier couldn't be reached on Monday, the worker went on asking, and told them on Tuesday of a product that was no longer short. I saw it in a test and with the real programs: `ORDER warehouse-shortage-1 {'product': 1, 'pieces': 80}` came after the amount was lowered. **If the supplier had been told before Monday's change, the delivery was right**, and nothing in the service can recall it. Which of the two it was on the floor, the row's `standing` and `since` and the supplier's own record would say; I don't have them.

What I decided: lowering the amount ends a shortage that still waits, if there is enough now. One that the supplier was told of stays open until the goods come, because closing it would allow a second order while the first is on its way. A third state is left alone: a shortage that the supplier *refused* stays open and blocks the next order until goods come. A person should decide that.

No theorem said anything about it. (e) says that there is at most one open shortage for a product, not that there is a reason for it. One should, and now does:

```stitchwort
--| (f) Every shortage that the supplier is still to be told of is one now.
def Needed (house: House): Prop :=
  ∀ (row ∈ house.shortages) => row.over = False → row.standing = Waiting → Short house row.product
```

`wholeNeeded` proves it for any mixture of requests and workers. It doesn't cover an amount that is lowered while the call to the supplier is under way; `toldIsShort` says so in its comment. Rows already in the database could break it, so migration 0005 closes them. In the real run it closed the one that the old version had left.

**3. Cancelling.** `POST /cancellations` with order, product and shelf. 204 the first time; 404 `not_reserved` for one that was cancelled before or has run out. In both nothing is reserved, so a caller who repeats after a lost answer has what they wanted, and one who mistyped the order is told, which a 204 for everything would hide. The rule, written before the program: after a success the reservation is gone, its pieces are free at once, every other one that runs is untouched, and no goods move; after a 404 there was none that ran. `cancelledAnswers` proves it of the answer and the database together (`Sql.keepsAnswering`).

**4. The full shelf.** The plain way is a `manager` flag that skips the test. It is refused in two steps. The first error is at the service's theorem and says ``` `False` here, but `goods.manager` is expected ```, since the flag has a default and the old theorems are about that. With the flag carried through, the proof stops at the very line that needs the room:

```
let free := roomFound now way shelf pieces one owing.roomy place full
                                                                 ──┬─ this has the `found` type below
expected: (… < … + pieces.toInt) = False
   found: (… < … + pieces.toInt && manager.not) = False
```

It would also have stopped the service: `main` doesn't start while a shelf is overfull. So a manager's "later" would have become an outage at the next restart.

What I would tell the manager: "You may say that the shelf holds more. You may not have the books say that it holds 100 while 180 lie on it." Built: `PUT /shelves/{id}/most`, refused below what is there. All the theorems stand as they were, but **(c) means less than before**: "no shelf holds more than its limit" was about a limit nobody could change, and is now about the last one that somebody set. The old limit isn't kept, so nothing reminds anybody of "later"; and the service has no sign-in, so anyone is a manager. Both should be settled before this is used.

**5. The mistake.** In the route of `/dispatches`, `goods.product` and `goods.shelf` exchanged. All are `Nat`, so the program compiles. The proof refuses it, at the line of that route, and its first note shows the two calls one under the other: a good error. A note named the line 9 s into that theorem; the error itself came only when the check ended, after 96 s (67 s of CPU).

Then I did what a tired colleague would do: exchanged the two in the proof's line as well. **`check` passes, all the theorems hold, and all 22 tests pass.** The theorems say that each handler keeps the rules for *any* product and shelf; nothing ties them to what the caller wrote. The new test "each route takes the product for the product and the shelf for the shelf" now catches it.

## What the proofs caught and what they missed

| | |
|---|---|
| Caught | every place that a new route touches (the tuple of routes, and a record in three files); the flag for the manager; the exchanged arguments, once |
| Caught, by having to state the rule | that ending a shortage must look at whether the supplier was told; that old rows need a migration |
| Missed: no theorem | a shortage that is open for no reason |
| Missed: no theorem | after `reserve 5, send 5` the reservation stays as a row of 0 pieces, and `reserve 5` is a 409 `reserved_already` until the day is over. Shown by a test, `probes/reserve-again.sw.txt`. **Not mended**: nobody asked for it; a cancellation now gets round it |
| Missed: true of the wrong thing | the exchanged arguments, with the proof exchanged too |

## The page for a new colleague, from part 1

As written after 45 seconds of reading, shortened; [guess] marks what I wasn't sure of, and *italics* are the corrections from the end of the trial.

> A service over HTTP that keeps the books of a warehouse in PostgreSQL. You add products (each with a least amount) and shelves (each with a limit), receive goods, move them, send them for an order, and reserve them for an order for 24 hours. A second program, the worker, looks each second for products under their least amount, opens a shortage and orders from the supplier.
>
> Proved, for any requests at once and any number of workers: (a) on the shelves + sent = received, for every product; (b) a move changes no total; (c) no shelf holds more than its limit; (d) what is reserved lies on the shelf, and a running reservation isn't taken away by a move, another reservation or another order's goods; (e) a product has one open shortage at most, so [guess] one order at the supplier's. *Right, but I read (e) as "orders are right". It says nothing of whether there is a reason for one.*
>
> Not proved: that a request that should succeed does; that the right status comes back; that the reports are right; that a shortage is noticed, told or ended when it should be; that an order's reservation is used up properly; who may ask (there is no sign-in); that the supplier remembers our keys; [guess] that PostgreSQL does as the model says and nobody else writes the tables. *Right, the last by chapter 15. **I had left out the most important one: that a route hands the caller's numbers to the right places.***
>
> `main` asks only about overfull shelves; the books aren't checked at the start [guess: nobody says that they should be]. *Right.*
>
> Odd: a used-up reservation stays as a row of 0 pieces [guess: the order can't reserve there again for a day]. *Right, and a fault.* "It is a shortage no longer only when goods come in" overlooks that the least amount can be lowered. *Right: that was the report from the floor.*

What told me: the first lines of `Rules.sw` and `Orders.sw`, the letters (a) to (e), the names of the tests (the best short description of the service there is), the comments in the migrations, and the comments on types in `House.sw`. What would have helped: one place with (a) to (e) together, what each leaves out, and how the letters and theorem names go together.

## Obstacles, by the minutes they cost

1. **A check that is stopped early leaves out the error that explains the rest** (3 min, two checks of 115 and 60 s; seen three times). `Orders.sw` had a syntax error in one theorem, `(_: Short …)`. `Needed.sw`, which imports it, was then told "unknown name `Short`", though `Short` stands above the mistake and is fine. The advice was wrong too: "add `import Std.Postgres.Cut (Short)`". A check that runs to its end is good here: it shows the syntax error, hides the errors that follow from it and says so (`W-AFTER-SYNTAX-ERROR`, `probes/scope`). But the unknown name sent another proof on a search of minutes, and when that was stopped the report had the follow-on errors and *not* the syntax error (`probes/failed-dependency-scope/stopped-early.log`). Wanted: show the syntax error at once and first; try no proofs that rest on a lost name.
2. **The first `search` in a folder checks the whole library** (2.5 min, once). It says so, but the guide doesn't suggest running it early.
3. **A wrong argument in the theorem of all routes takes minutes to be refused** (part 5: 96 s, over 110 s at higher load; the plain way of part 4: 54 s). The place is known 9 s into the theorem, and the rest is spent on "trying other ways". The note says "stop the check to see its error", which works, but see 1.
4. **No law joins two kept rules** (about 3 min, judged). I had `Sql.keeps` for the old rule and wanted it for the old and a new one together. `search "two rules kept together"` and the 29 theorems that `doc Sql.keeps` lists have none. So I widened what five of the author's shared theorems hand on, some 150 changed lines in `Rules.sw`, before the new rule could begin. Chapter 15's "A second rule" has rules that need nothing of each other. An inherited rule is the usual thing for a new one to rest on. (Corrected by SW-8833: such a law is true, and saves 20 of the 540 lines. The inherited theorems did hand the old rule on; what was missing is what each handler leaves alone, which a theorem "for any rule" should hand on as well.)
5. **`(name := …)` with a default moves the error away** (1 min, part 4). With `manager` defaulting to `False` every theorem about `received` still held, of the case that doesn't matter.
6. Small ones, under a minute each: `rewrite p at a, b` isn't allowed, only one hypothesis; `rewrite` inside a record's field takes the comma (a very good message); a `rewrite` with `andHolds` doesn't see through a condition that has a name of its own; `Paths` needs an import beside `(..)` (good message).

## What was good

- **`HandlersKeep`, the author's record of what each handler keeps, with `everyRequest` for any rule.** A new route gives one error for each rule, each with the statement that is missing. This is the pattern to recommend.
- **The rules are read as sentences.** I could state (f) and (g) by copying the form of (a) to (e).
- **`Sql.Steps` and `.step`**: handlers that keep a rule write by write were proved without looking at a goal.
- **`?`**: every longer proof was written with holes, and the goals that came back were short enough to fill in one go.
- **The messages** for a tuple with a proof missing, a comma in a `rewrite`, a fact that wants `.read`, and a hypothesis that a `match` had already refined.
- **The model as a test bench.** The report from the floor became a test of one line, with a supplier that doesn't answer, before I had a database.

## What the guide should say to somebody who inherits a proved service

A section, at the end of chapter 15 or as a chapter of its own:

1. **Read the theorems first, and then write down what they don't say.** Ask of each: would it hold of a service that refuses everything? that is given its arguments in the wrong order? that does the right thing for no reason?
2. **"It checks" means that the old promises hold.** It doesn't mean that your change does what you wanted. State the new rule first, or nothing asks for it (this is in "A second rule"; it matters most here).
3. **When a proof refuses your change, find out which side is wrong before you touch the proof.** To change the proof's line to match the program is right when the handler's meaning changed, and wrong when you made a slip. A line that lists arguments is the dangerous case.
4. **Compare the statements when you review, not the proofs.** `git diff` on the lines of `theorem`, on the `def` and `type` of the rules, and on conditions such as `before`. The statement of (c) didn't change in part 4, and yet its meaning did, because a new route sets the limit.
5. **A new rule needs the old rows**: a migration, or a question in `main`.
6. **Give each test numbers that differ**, one for each route.
7. Run `search` once on the first day, for its cache.

## Measured and judged

Measured: the times (`date` and `time`), the numbers of lines (`git show --stat`), all results of checks and tests, the run on PostgreSQL. In that run: a second reservation refused with 409, then taken after the cancellation; a second cancellation 404; a full shelf 409, then 204 after its limit was raised, and 409 for a limit under what is there; no order from the new version for a product whose amount was lowered while the supplier was down. Everything started was stopped by its PID, and the database was deleted.

Judged: that the service is better to inherit than one with tests alone (I had no such one to compare), the minutes of obstacle 4, and that types for the numbers would have caught the exchange: I didn't try them with the library's tables.

The last state: `check` passes with no open goal, 23 tests pass, five commits on the author's one. Two lines of the summary in `Rules.sw` and `Orders.sw` don't yet mention (f) and (g).
