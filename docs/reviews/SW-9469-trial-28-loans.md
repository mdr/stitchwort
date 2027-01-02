# Trial 28: a lending library's service, from the guide (SW-9469)

2 January 2027, commit 3778d2e0d7, one worker, 2 GB a run. Written from the guide, `docs/syntax.md`, `doc`, `search`
and the compiler's messages. The board and the library's source were opened only for the "known" remarks.
Project: [SW-9469-loans](SW-9469-loans), as it is after the customer's change. Small programs:
[SW-9469-probes](SW-9469-probes); the `.patch` files there are against the project's `src`.

## Verdict

**Would I use it for this at work?** For the service itself, yes, if PostgreSQL and a service that answers one request
at a time are enough. It was running against a real database two minutes after the first check, and everything between
the JSON and the tables is typed. The proofs found no mistake in my handlers, but they are about those handlers and not
about a model beside them, and "never more than five loans, however requests overlap" is a thing I couldn't have said
of any service I've written.

**What would make me hesitate?** What happens when something is wrong. With `≥` changed to `>` in the limit, the test
said so in 2 s, and the proof took **537 s**; its message was then the best of the day. Every right proof here checks
in under 20 s. In a team, the person who changes the limit isn't the one who wrote the proof, and they would stop the
check long before nine minutes.

**Compared with what I'd have used** (Kotlin or Scala with a typed SQL library and a real PostgreSQL in a container for
the tests): about as much program; the tests are better, since "every order of two requests" is one line and needs no
database; the migration check (`tablesFit`) does at compile time what I'd find at start-up. I'd miss serving requests
side by side, and a quick no.

## Measured

| Step | From | Took |
|---|---|---|
| Guide read, program and tests drafted (while the compiler was built) | 15:02 | 12 min |
| First check to 15 tests passing, schema made and applied | 15:14:55 | 1 min |
| Running on PostgreSQL 18.7, 26 requests with `curl` | 15:16 | 1 min |
| Proofs (a) to (f), (c) in part | 15:18 | 19 min |
| Five breaks | 15:38 | 7.5 min |
| The change: staff may have ten | 15:45:51 | 7 min, 3 of them a `lint --fix` that I stopped |
| Small programs, known or not, this report | 15:53 | 10 min |

45 minutes of the 90, 19 of the 45 for proofs. No sleep of the Mac showed in `pmset`'s log in that time.

| Lines | Before the change | After | Added, removed |
|---|---|---|---|
| Program (Api, Catalogue, Model, Service, Program, Migrate) | 564 | 565 | 6, 5 |
| Schema.sw, generated | 85 | 91 | 10, 4 |
| Migrations | 40 | 43 | 3, 0 |
| Tests (16, then 17) | 189 | 201 | 13, 1 |
| Rules and proofs (Rules, Handlers, Renewal, Proofs, Passing, Looking, Refusing, Fits) | 829 | 861 | 70, 38 |

**Checks over 10 s**

| What | Seconds | Right or wrong |
|---|---|---|
| The whole project, most of the proofs new | 33 | right |
| The renewal's proof alone | 17, 1.46 GB | right |
| The other three handlers that write | 14 | right |
| The statuses of the renewal's refusals | 17, 1.46 GB | right |
| All handlers in one file with the service's theorem | stopped at 2 GB after 43 | the service's part was wrong (finding 3) |
| `cases` for a whole handler that writes | 18 | wrong |
| One wrong leaf under a loop of writes | 25, three times | wrong |
| `Nat.leTrans` with three arguments missing | 58 to 61, 1.7 GB | wrong (finding 2) |
| `byComputing` where `auto` is right | over 150, stopped | wrong (finding 2) |
| The breaks | 46 to 537, or stopped | wrong, on purpose |

## What is proved

About `respond`'s own handlers, on the library's model of the database:

- (a), (b), (f) `alwaysSound`: whatever requests come, at any times, whatever the catalogue answers, and however their
  statements and transactions fall between one another, no member has more loans than they may, and no copy is lent
  twice. An empty library keeps both (`soundAtStart`).
- (d) `lookingKeeps`: a `GET` keeps every rule there is; `lookingChangesNothing` says the same with "equal to what it
  was".
- (e) `returnedPasses`: after a return nobody has the copy, and either nobody waits for the book or the copy is kept
  for the one with the lowest reservation number, whose row says so.
- (c) **in part**, as nine theorems and not one: an endpoint writes only its two statuses, for the five routes that can
  refuse with a 409; and the four handlers that lend, renew, take back and reserve refuse otherwise only with the
  statuses listed. Not said: the refusals of `POST /books` and of the three `GET`s, and nothing about the whole
  service (finding 4).

Not stated at all: that a renewal is refused when the book is reserved (see break 4), and that a kept copy goes to
nobody else. Tests have both. `audit` passes 37 of 38 and warns that it found no example for `isKept`; its hypothesis
is a saved write, and the tests make such writes.

## Findings, heaviest first

**1. A wrong proof after a one-character change takes nine minutes to say so. Slow.**
([2-six-loans.patch](SW-9469-probes/2-six-loans.patch)) `≥ mostLoans` made `>`. `check Lending.Handlers`: 537 s, the
whole file when right 14 s. Meanwhile it prints only places (`one way of checking it failed at Handlers.sw:88:52`, later
`56:37`), and the first place isn't the one it ends with. Then:

```
50 │ match room: ((outTo asked.member).total Sql.count).value library ≥ mostLoans with
   │             ──────────────── not in the goal, which has `mostLoans < ((outTo asked.member).total Sql.count).value library`
```

That line is all anybody needs. `stitchwort test` with no name waits for the same proof (stopped at 60 s), so the
failing test isn't seen either; `stitchwort test Lending.Tests` shows it in 2 s. Cost: 4 min. Timed before the
customer's change; the patch is the same edit after it. Known in kind: SW-9365, SW-9398, SW-9419 and others, all
closed; the longest time I saw in their titles is two minutes.

**2. Two wrong steps of my own, slow, and one blamed on the wrong thing. Slow, misleading.**
([5-three-arguments-short.patch](SW-9469-probes/5-three-arguments-short.patch),
[2-wrong-leaf.patch](SW-9469-probes/2-wrong-leaf.patch))

- `Nat.leTrans (…) (…)` lacks its first three arguments. After 58 s and 1.7 GB: `E-CASES-BUDGET: cases took more than
  20,000,000 evaluation steps`, pointing at a `cases` that is right (with `_ _ _` added it checks in 3 s). Nothing
  mentions the missing arguments. I rewrote the lemma for nothing; 2 min. I found no ticket for the blame.
- `byComputing` for `404 ∈ [404, 503]`. On its own that is refused at once, with the cure. As one leaf of
  `returnedRefuses` it takes 24 s (right: 2 s); in all leaves of `borrowedRefuses` it was stopped at 150 s (right, with
  `auto`: 7 s). 3 min. Known in kind, as 1.

**3. A handler written out in the route list can't be proved by the law meant for it. Missing, misleading.**
([3-clock-in-the-route.sw](SW-9469-probes/3-clock-in-the-route.sw)) `Route.serving borrow (asked => borrowed (today ())
asked)` and the guide's `Sql.keepsAtWithCalls (Sql.keepsWithClock kept)`. Expected: as for a handler with a name. Small
program: refused after 6 s.

```
[E-TYPE-MISMATCH] Error: `heldOn now.date` here, but `heldOn (Clock.now ()).date` is expected
   Note 2: `Sql.Closed.around` is a function of the abstract type `Closed`. …
   Note 4: if none says what you need, a lemma is missing: add it in `Std.Sql.Closed`, …
```

In the whole service there is no message: over 2 GB after 6 s and again after 12. Giving the law its `[service := …]`
leads to another mismatch, about abilities in another order. The cure is to name the handler (`borrowedToday`); then
the same line is accepted. Notes 2 to 4 send you elsewhere. I changed the program for the proof. 4 min, the most of
any finding in the proofs. Near: SW-8788 added the law, SW-8810 asked the guide to say "name a small handler".

**4. A promise about an answer can't be carried into a service that calls another. Missing.**
([4-answer-beside-calls.sw](SW-9469-probes/4-answer-beside-calls.sw)) `Sql.keepsAnswering` has laws for a clock and for
random numbers, and none for `Sql.outcomeCalling`, where `Sql.keeps` has `keepsWithCalls`, `keepsAtWithCalls` and
`keepsMapAnswerCalling`. So "each answer has a declared status" can't be said of this service as a whole, and neither
can (e). `search` lists the six theorems there are. Not known, as far as I could find.

**5. The lint for a check outside the transaction is silent when the transaction reads anything. Missing.**
([1-count-before-transaction.sw](SW-9469-probes/1-count-before-transaction.sw)) The count is fetched before
`Sql.transaction`, and decides the add inside it. The test in the file shows two holds of one place. `heldWarned` has
the warning `L-SPLIT-TRANSACTION`; `held`, which also reads some other row inside, has none. `docs/syntax.md` names the
exception ("a transaction that reads for itself after an earlier read"), so it is deliberate, but the read inside needn't
be the one that matters. In my service the mistake passed all 15 tests and the lint, and the proof was still undecided
at 110 s; I then wrote a 16th test, which shows it. No ticket found for this case.

**6. No law says what an order means. Missing, small.** ([6-first-in-order.sw](SW-9469-probes/6-first-in-order.sw))
`Sql.Ordered.firstBefore` promises that no row comes before the first, as `(queue book).inOrder r other`. To get
`r.id ≤ other.id` I had to split on `compare` and read library names out of the goal. Expected a law such as "for
`.orderBy .id`, `inOrder a b` is `a.id ≤ b.id`". 1 min. None found by `search`, no ticket found.

**7. `lint --fix` went to 3.8 GB. Slow.** `lint --fix=unused-import,sum-by,unused-pattern,unused-ability,named-arguments`
on this project: the first round of fixes was written, and in the second ("trying 8 fixes in 4 files") it was at 3.8 GB
after 3 min, checking the renewal's proof again for the sake of a few imports. I had started it without the cap, which
was my mistake, and stopped it. SW-5200 and SW-6508, both closed, are about its speed on whole projects.

**8. Small.** A `request_id` with U+0000 in it was a 500 until I handled `CantHold`; the log line named table, column
and character, so the mend took a minute. The guide says which clashes there are, but I'd have liked the 422 for free.

## The breaks

| Break | Noticed by | The message |
|---|---|---|
| Six loans (`>`) | two tests in 2 s; the proof in 537 s | tests: `left: None, right: Some TooManyLoans`. Proof: names the comparison |
| The count outside the transaction | no test of the 15, no lint; the proof unfinished at 110 s; a new test of every order, 6 s | `[201, 201]` where `[201, 409]` was expected: leads there |
| A 410 that isn't declared | a test, 7 s; the proof, 46 s | ``410` is not in the list `[404, 422, 503]``: as good as it gets. Types say nothing: a thrown status isn't in the endpoint |
| A reserved loan renewed | a test, 7 s; no theorem is about it, but the renewal's proof no longer fits, unfinished at 60 s | `left: None, right: Some ReservedByAnother` |
| `member_id` renamed in the request | four tests that write their JSON by hand, 7 s | `missing field "member"` |

The last needs a word. Server and typed client take the name from one declaration, so they can't disagree, and the
tests that use the client all still passed. Only a test with the JSON written out sees that *other people's* clients
have been broken.

## The change: members of staff may have ten

- **Database:** a migration of two lines. Before I made the schema again, `tablesFit` said `members has no column staff
  in the schema`. Applied to the running database in 1 s, the rows kept.
- **Program:** six lines. The limit became `member.mostLoans`, so the handler fetches the member where it only asked
  whether there is one.
- **Tests:** a member of staff with nine loans gets a tenth and no eleventh.
- **Proofs:** 70 lines added and 38 removed, in about 4 minutes. The rule now speaks of the members' rows, so it has to
  say as well that no two have one number (`Members.table.Keyed`), and the lending theorem takes the row that was
  found. The theorems for the service, the mixture and the `GET`s didn't change; of `Proofs.sw` only the empty library's
  proof did.

## What was good

- **Most handler proofs were accepted the first time.** Following the handler with one `match` for each read or test
  is a method you can learn from two examples in chapter 15, and `?` shows what is left at each step.
- `Sql.Table.addSum`, `countWhereAll`, `notAny`, `firstBefore`, `memMapIf`: the facts I wanted were there, under names
  `search` and `doc` led to.
- **One walk over the routes for any rule.** `everyRequest` was written once; the change of rule didn't touch it.
- **Messages for everyday mistakes.** Nearly all of those in the first minute named their cure, imports above all.
- `Sql.everyOrder` in a test, and a pretend catalogue that is a function.
- On the real database nothing surprised me: numbers past `bigint` are a 404, the 30th of February a 400 with an
  example, a catalogue that hangs a 503 after 2.0 s with the reason in the log only.
- One message about abilities in another order said "name `Clock` in the program's own type and nothing is moved". It
  worked at once, for `added`, though the type now names an ability that the handler never uses.

## Not done

- (c) for the whole service, for `POST /books` and for the `GET`s' refusals.
- Two requests at once on the real database. I tried twice, and the server wasn't up yet when the calls went out; the
  orders are covered by `Sql.everyOrder` and by the proof, both on the model.
- The five breaks weren't all waited out: three proofs were stopped at 60 to 110 s, so I don't know their messages.
- The service was run with `stitchwort run`; I didn't build it as an executable.
