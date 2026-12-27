# Trial 18: meeting-room bookings (SW-8864)

27 December 2026, by an Opus lane working as a programmer who has the guide,
`docs/syntax.md`, `stitchwort doc`, `stitchwort search` and the compiler's messages, and nothing else.
The library's source was not read. The tickets were searched only once the findings were reproduced.
Compiler: batch 92's. The machine was busy throughout (load 22 to 45), so the seconds are high.

Everything is in `S/trial-18`, a git repository of its own, where S is the session's scratchpad
(`/private/tmp/claude-550/s/318779087158/scratchpad`): branch `main` is the service as first asked for,
`cleaning` the one with step 5. File names below are relative to it.

## Verdict

**Yes, I would use it for this.** The service ran 12 minutes after I began, and all its rules were proved
9 minutes later. The proofs are about the program that runs. When two copies got overlapping requests at
the same moment, 50 times, no overlap was saved; without the transaction all 50 were.

What would make me hesitate:

1. **A proof about the wrong query can cost minutes, and then doesn't say which line is wrong.** One of the
   four breaks got no verdict in 280 s (finding 1).
2. **The theorems promise less than the word "proved" suggests.** A cancel that deletes every later booking
   passes all the proofs and all my tests (step 3). The guide says this kind of thing plainly; it still
   has to be remembered.
3. **An old copy goes on breaking a new rule.** The guide warns of it, and I saw it happen (step 5).

## Times

| Step | Clock | Minutes | Checks | Test runs |
|---|---|---|---|---|
| 1. Service and tests; first ran at 15:42 | 15:30 to 15:42 | 12 | 3 | 2 |
| 2. All rules proved, nothing open | 15:42 to 15:51 | 9 | 12 | 0 |
| 3 and 4. Breaks, race, bad rows, the question at the start | 15:51 to 15:59 | 8 | 13 | 5 |
| 5. The cleaning rule: proved at 16:03, tried on a database by 16:04 | 15:59 to 16:04 | 5 | 7 | 4 |
| Small programs for the findings | 16:04 to 16:12 | 8 | about 12 | 1 |

About 8 minutes of this were my own slips: a stray `cat` waiting for input (4), and an import I took out
without checking (4). I ran some 80 look-ups with `search` and `doc`, most of them before 15:51.

| Lines | Program | Proofs | Tests | Generated schema | Migrations |
|---|---|---|---|---|---|
| as first asked for | 312 | 498 | 140 | 45 | 19 |
| with the cleaning rule | 327 | 625 | 158 | 51 | 26 |

## What is promised, in plain words

`everyMixtureKeeps` says: start from any database that keeps the rules, and let any number of requests
come, their reads and writes mixed in any way the database allows. Then afterwards:

| Rule | Promised | Not promised |
|---|---|---|
| No overlap | Two different bookings of one room never share a moment. Touching is allowed. | That a free time is accepted; that `409` is given only for a taken room. |
| 15 min to 8 h | Every saved booking is that long. | It is written twice, in the migration and in the table; nothing compares the two (the guide says so). |
| Seats | Each booking's room exists and has a seat for everybody. | Anything about rooms changed by hand: no route of the service changes a room. |
| Three to come | For any moment `time` that no request's clock is past, nobody has more than 3 bookings beginning after `time`. | Anything about a copy whose clock is behind that moment. |

Nothing is promised about answers: that a move or a cancel touches only the booking named, or that the
lists are right. For those there are only tests.

`soundAtStart` says that the questions asked before serving are the right ones. It doesn't cover the
loop in `main` that asks them for each booking.

The proof found a mistake that I had only considered: letting a move skip the count if the booking was
still to come already. With two copies whose clocks differ, that breaks the limit of 3.

## Step 3: broken on purpose

| Break | Check | Tests (12) |
|---|---|---|
| A. Check and add not in one transaction | **Refused**, 49 s. The warning `L-SPLIT-TRANSACTION` names the write; the proof says "the code this goal is about has no `Sql.transaction` at this point". | all pass |
| B. `≤` for `<` in the overlap | **Stopped, but not because a rule breaks**: 64 s, the proof names the law for `<`. With the two names changed, all is proved again (`broken/B2-…`): the program now refuses too much, and no rule forbids that. | 4 fail |
| C1. A move finds itself in the way | **No verdict in 280 s**, then stopped by my time limit. This also only refuses too much. | 1 fails |
| C2. A move looks only at bookings with a later number | **Refused**, 78 s: `rewrite` found no `(Sql.is …).not` in a goal with `(Sql.atMost …).not`. | all pass |
| D. Mine: a cancel deletes the booking *and all with a later number* | **Accepted**, everything proved | all pass |

So the proofs caught the two dangerous mistakes that the tests missed (A, C2), and the tests caught the two
that make the service too strict (B, C1). D got through both, as I expected: with fewer bookings every rule
still holds. My test cancels the only booking there is. The way out is a theorem on what a cancel leaves,
or a test with two bookings.

## Step 4: on a real database

Two copies, 50 rounds, two overlapping requests at the same moment in each (`race.py`):

| Version | Saved | Refused | Overlapping pairs |
|---|---|---|---|
| right | 50 | 50, all `room_taken` | **0** |
| without the transaction | 100 | 0 | **50** |

**Rows that break a rule before the start** (an overlap, 6 people in 4 seats, 4 bookings to come for one
person; the database's own constraints allow all three):

- Without a question in `main`, the service starts and says nothing. It lists the overlap, refuses new
  breaches, and lets a move put the overlap right.
- With the question that the guide advises, it doesn't start: "these bookings break a rule, put them right
  first: booking 1 overlaps another; … booking 3 has too few seats; person 5 has more than 3 bookings to
  come …".

## Step 5: a quarter of an hour for cleaning

Old bookings may touch each other, and I didn't want to move them. So bookings got a column `cleaned`:
false for the old ones, true for each one made or moved from now on. The rule: between two bookings of a room
there is a quarter of an hour *if either is `cleaned`*. The old rule stays beside it for all.

- **What the compiler asked for by itself:** the table's new column (`tablesFit` names it), and three
  proofs: two about the query I had changed, one about what a move writes. The other theorems held.
- **What it didn't ask for:** the new rule. The guide says so ("State a new rule before you change the
  program for it"), and it is right.
- **Size:** 163 lines of proofs added and 36 taken out, of 498; 25 and 10 in the program. The changed proofs
  passed on their first check. Most of the new lines state the rule and carry it through add, move,
  cancel, the empty start and the start question; `everyMixtureKeeps` itself didn't change.
- **Four tests failed**, all of them on the old rule.

**Does the guide's advice hold? Yes, all three parts.**

- *The rows that are there:* its remedy, making the rule true of the old rows in the migration, fits; here a
  column does it. It has no example of keeping old rows as exceptions, which I'd expect to be common.
- *The question in `main`:* it accepts two old bookings that touch, and names an old and a new one that do.
- *One version of the program:* the column has no default, as it advises. An old copy started after the
  migration stops, with a clear message. An old copy **already running** can't add bookings any more (500),
  but it **can still move one**: it moved an old booking right up to a new one and answered 204
  (`oldmove.sh`). So "stop every old copy" is needed in earnest; the column only keeps them from coming back.

## What went well

- 8 of the 8 behaviour tests that compiled passed on their first run, on the model of the database.
- `?` for an open goal, and messages that name the remedy: the missing field, the missing transaction.
- `search` by a piece of a name and a shape found every law I needed.
- `L-SPLIT-TRANSACTION` found break A without any theorem.
- `dev/with-postgres` and the generated schema worked the first time; the changeover needed no hand work.

## Findings, by what they cost

**1. A proof that matches on a query the handler doesn't ask: slow, and the wrong line isn't named.**
Break C1. The handler asks `inTheWay`, the proof matches on `othersInTheWay`. The check ran for 280 s until my
limit; its last note was past 2,000 million steps. It isn't the size of the rule: with an unknown `rule` in
its place it was still unfinished after 100 s, and the same proof about the right program took 21 s.
The error it holds back is a type mismatch at the *last* line, on terms such as
`(Std.Effect.runPure (handle let x := …`. The mistaken `match` gets no warning.
`small/wrong-query.sw`: the same in 45 lines, 7 s; `small/wrong-query-four.sw`, two questions more, 25 s.
`small/wrong-query-quiet.sw` and `-warned.sw`: no `W-MATCH-NOT-FOUND` for the mistaken match, with `?` in the
arms or with proofs. I'd wish for: "this `match` is on a query that the handler doesn't ask here; it asks …".
With `?` in both arms the goal comes in 11 s and shows the handler still waiting, if one can read it.
*Known in part:* the time is SW-8621, with SW-8740 for the rest. The missing warning looks new: SW-8742, which
is done, is about a hole in an arm.

**2. A handler that only reads, but whose answer can fail, isn't proved by the guide's one line, and the
linter undoes the proof that works.** `small/reads.sw`: `Http.ok (rows.map .view)` where `view` has `{Fail}`.
`rule => cases` fails, and so does `before`. `Sql.Steps.mapThen` fits only if the *program* says
`room => room.view` (note 7 of the message says so). Then `lint` says "write this lambda as a method
section: `.view`" (`small/reads-lambda.sw`), which breaks the proof again. I'd wish for `cases` or `mapThen`
to take either form, or at least for no hint there. I found no ticket on it.

**3. A rule with a clock: the guide says less than is possible.** It gives only the theatre's way round. "For
any moment that no request's clock is past" is provable, and is what one wants for "at most 3 to come". As
`everyMixtureKeeps` takes no condition on requests, the condition has to go into a type of request that carries
its own proof (`Timely` in `Proofs.sw`). An example of that would have saved me the thinking.

**4. A query parameter that must be given.** `.query` always gives an `Option`, so each handler refuses by hand
with a code of its own. I'd wish for a `.query` that answers 400 itself. I found no ticket.

**5. No example of a start question about pairs of rows.** The guide's asks one query. "No two overlap" needs a
loop over the rows, and the theorem is then about the questions, not about the loop.

**6. Changing or deleting rows by a test other than the key** has no ready sum law for `setExisting` as
there is for `set`; I went through `setExistingSaved`. There is none for "the others and this one" either.

**7. Small ones.**
- `["a", "b"].join "; "` (`small/join.sw`): "`List` has no field or function `join`". In a program with
  `Std.Sql` the note offers `Sql.Piece.join`; the right name is `joinWith`.
- `def main: {IO} Unit` (`small/hello.sw`): "an effectful function's result must be a type of data … this is
  in a larger universe, or a proposition". It could say: write `()`.
- The start question on a person with four bookings names the person four times. That is my loop, not the
  library, but a "distinct" in the guide's example would help.

## What I didn't do

- No theorem that a proper request is accepted, or on what a cancel leaves; both are worth having here.
- No timing of requests, and no race on the cleaning version, only on the first.
- `audit` ran on three theorems of the last version (`everyMixtureKeeps`, `soundAtStart`, `emptySound`), without
  its search for counterexamples: all passed.
