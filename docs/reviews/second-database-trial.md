# A second newcomer writes a service with a database (SW-8210)

24 December 2026, on main with batch 50, PostgreSQL 18.6. The service books the rooms of a small
building; it is in [second-database-trial/](second-database-trial/). I started from the guide alone
(chapters 12 to 14, then 8 and 10) and noted each step past it. The first trial's report
([database-newcomer-trial.md](database-newcomer-trial.md)) was read only after the work was done.

The service was working on the model 12 minutes after the start and on PostgreSQL a minute later, and its
two rules were proved after 21. Those are an agent's minutes, on a machine with a load of about 100. They
compare the steps with one another and don't say how long a person needs.

## The five findings that matter most

1. **A forgotten `Sql.transaction` double-books, and nothing says so unless there is a proof.** `check`
   passes, all seven tests pass, no hint is given. Two copies of the service then booked the same room twice in 132
   of 150 rounds. With the proof in place, `check`, `test` and `lint` each ran past my limit of
   125 s without showing an error. With a theorem for each handler the error comes in 4 s, and
   reads `` `rewrite` found no `Sql.Closed.around _` in the goal ``. It never says "transaction".
2. **PostgreSQL's own answer to "no overlap" stops the service.** An exclusion constraint is noted by
   `schema`, which writes the file and succeeds. `apply` runs it. Then the service refuses to start,
   and the message gives neither a reason nor a cure.
3. **"Bookings per room per day" can't be asked of the database.** The pipes group by one key, and SQL
   text reads neither a cast nor a function of a moment. The guide says "For those, write the SQL".
4. **A loop of reads in a transaction could not be proved, so the program changed.** One query for each room
   was correct and tested. I found no law for it, and the service now fetches every booking and counts in memory.
5. **The rule as the guide leads you to write it has a hole, and proofs that fail are slow.** "Two
   bookings with different numbers don't overlap" says nothing of two rows with one number, and the
   model doesn't offer the primary key as a fact. Separately, four different mistakes each kept the big theorem's check
   going past two minutes.

## Times

| Clock (GMT) | What |
|---|---|
| 17:30:51 | start; chapters 12, 13 and 14 read, and parts of 6, 8 and 10 |
| 17:32:01 | first `run` of the migration program: no output for 125 s, then stopped by my limit |
| 17:35:12 | `Schema.sw` written by the second try. The library is checked once in a new folder |
| 17:36:21 | tables and queries checked for the first time |
| 17:37 to 17:40 | how to group by two columns, and how to find rows without a match: past the guide |
| 17:41:18 | the service checked for the first time |
| 17:42:57 | all tests pass on the model |
| 17:43:36 | every route called with `curl` on PostgreSQL, each answering as I expected |
| 17:44:43 | two copies raced for one room |
| 17:45:10 | the database stopped inside a request and started again |
| 17:45:39 | the rules stated, first goals shown |
| 17:48 to 17:50 | the loop of reads: tried, given up, the program changed |
| 17:51:32 | both rules proved for every request and every mixture of requests |
| 17:51:41 | second migration: rooms have a floor, bookings can be moved |
| 18:00:16 | the second version proved |
| 18:00:53 | booking raced against moving, on two copies |
| 18:01 to 18:21 | the mistakes, most of it waiting for checks |
| 18:23 to 18:28 | copied here, checked and tested again. In the new folder the first check passed 125 s again |

## What worked at once

- **Tables, links, queries and `main`**, typed from the chapter's example. Moments as JSON needed nothing.
- **Every route on the real database, the first time.** A time with `+01:00` was accepted and answered in UTC.
- **A race for one room.** Two copies of the service: 150 rounds of two callers and 200 of eight, exactly one 201 each
  time. Then 200 rounds of a booking against a move: one success each time. No overlapping pair in the
  table. PostgreSQL's log has 431 refused transactions over these runs; no caller saw one.
- **The database killed in a request.** That request got a 500, as did one while it was down. The first request
  after it came back was answered. The unfinished booking was not saved. The log gave the reason each time.
- **The second migration.** `schema` took seconds, and the theorem then said ``the schema's column rooms.floor
  is not among the table's columns``. The new service, started too early, named the file to run.
- **The goals.** `savedIs`, `firstNone` and `onModelSaved` leave goals a person can read, and most were
  closed at the first or second try.
- **Failed tests** print both sides and the first character that differs.

## Obstacles, in order of cost

### 1. A proof that is wrong is slow to say so

A missing route proof, a `_` that couldn't be filled in, a nullable column declared as plain text and the forgotten transaction each
kept `check` going past 125 s. The whole project takes 18 s of CPU when it is right. The end of one run
explains the wait: `this error is in Desk.Rules.everyRequestKeeps, which was being tried another way after it`.
`test` and `lint` wait for the proofs too.

*Would have helped:* showing the first error when it is found; advice in the chapter to give each handler that writes
its own theorem, and `check --only`. I did that late, and it turned minutes into seconds.

### 2. The missing route proof is reported at another route

I added `POST /bookings/{booking}/move` and not its proof. The chapter says the theorem stops compiling, and it does:

```
[E-REWRITE-NOTHING] Error: `rewrite` found no `Sql.Closed.around _` in the goal
 151 │           | Witness closed same => rewrite same then before),
     │ Note 1: goal: `_holds (_ => _handler ())`
```

That is the proof of a later route. *Would have helped:* "10 routes, 9 proofs; the first that doesn't fit is
`POST /bookings/{booking: Nat}/move`".

### 3. A loop of reads in one transaction

`roomsByName.fetch.flatMap (room => (perDay room.id).fetch …)` in a transaction only reads, so it can't
break a rule. `before` doesn't prove it, since the number of reads isn't known. I tried induction on the
rooms. The mismatch was shown well (`they first differ at let x := rest.flatMap busyIn; …`), and showed that
I needed the law that sequencing is associative, inside four handlers. I stopped there and
rewrote the route. *Would have helped:* a law that a transaction or a loop made only of reads keeps every rule.

### 4. Two keys in a group, and what SQL text may say

``.groupBy ((.room), Sql.dayOf (.starts))`` is refused with a note that sends you the wrong way:

```
[E-TYPE-MISMATCH] Error: expected `Sql.Expr Booking _k`, but a tuple builds a pair or a proof of `∧` or `∃`
     │ Note: `Sql.Expr Booking _k` is a record: write `{ text = …, column = …, ordinal = …, worked = … }`
```

So I wrote SQL, as the guide advises, and had these in turn: `a quoted text or name isn't read` (for `'UTC'`),
`the character : isn't read` (for `starts::date`), `the function cast isn't read`. Each is exact. None says
that no form will do. The list of what is read, which leaves out `having` too, is only in the source of
`Sql.Written`. *Would have helped:* that list in the chapter, and `dayOf` in some form.

### 5. Rows without a match

"Rooms free between two moments" needs `not exists`. I tried `leftJoin` and `.where (Sql.ifAny (.id)) Sql.isNull`: ``
`Sql.From` has no field or function `where` ``. The library has just the thing, `whereNone`, and `whereAny`
beside it. Neither the guide nor `docs/syntax.md` names them; I found them by listing the source.
`stitchwort search "Sql group by two columns"` had meanwhile checked the library for more than four minutes, then
answered `` `Sql` is an ability, not a type or a value ``: it takes types and names, not words. It could say so first.

### 6. Refusals told apart in a handler, and not in its proof

The guide's handler treats all refusals of an add alike, so its proof has one arm, `Err clash => before`. Mine answers
`Taken` differently. The same arm then fails, with `expected: (Std.Effect.runPure (handle let run := …)).Keeps …,
found: Promise building` and a paragraph on `match`es the compiler names. The cure is one more arm,
`Err (Taken _) => before`. *Would have helped:* "this waits on which clash it is: split `clash`".

### 7. Smaller things

- `(Sql.atMost …).not` has a law for numbers (`notAtMostHoldsNat`) and none for moments, though `atLeast`
  has both. I proved it (`cases`).
- `.orderBy (.name).byCodePoint`: `` `Function` has no field `byCodePoint` … it is a proof for every `x` ``. It isn't a proof.
  The right form is in the chapter's part on groups, and not where ordering is taught.
- `Http.Test.post "/rooms/${room}/bookings" …` is refused, and the note suggests `if h: …`. The cure is
  `Http.Test.to` with a named path, which chapter 8 has in half a sentence.
- No `Hole` for a day or a moment. `(Hole.text name).refine "Date" Date.read (day => "${day}")` worked, by guessing.
- `` `Missing` has 3 fields, but this pattern has 1 ``: it doesn't say which, and the guide never lists the clashes.
- A rule that is a record type can't be handed to `Sql.keeps` by name: `` `Promise` needs 1 argument(s) ``. Write
  `(now => Promise now)`.
- `movedKeeps`, stated alone, didn't fit its route until the service's row was written with a `let`. Chapter 13
  explains that; the message shows two handlers that look alike.
- A type mismatch advised me to "Write `_` for such an argument" when the `_` I had written was the fault.
- A namespace `Rooms` can't hold `Rooms.table`: ``write `table` ``. I renamed the namespace.

## The statement

The rules are `Promise` in [Rules.sw](second-database-trial/src/Desk/Rules.sw), and the theorems are `everyRequestKeeps`
and `everyMixtureKeeps`, stated as the chapter does. `audit` passes all 17 theorems. What they miss:

- **Two rows with one number.** The first version proved without it. Moving a booking could not be proved: `set` changes every
  row with the number, and the model may hold two. I added `numbered` to the promise.
- **Answers.** A service that refused everyone, or that deleted all bookings at each request, keeps this promise. That a
  201 means the booking is there isn't said. `docs/syntax.md` has `Sql.keepsAnswering` for this; the chapter doesn't mention it.
- **Check constraints.** `Schema.current` records `CHECK ((starts < ends))`, and the model doesn't know it. With
  `check (seats > 0)`, a room of no seats is a 201 on the model and a 500 on PostgreSQL (`error 23514 (some_seats)`).
- **The rows there already**, which the chapter does say.

## Mistakes on purpose

| # | Mistake | What came back, shortened | Led to the cure? |
|---|---|---|---|
| 1 | two number columns swapped | `` `{ room \| seats = room.floor, floor = room.seats }` and `room` aren't equal `` | yes |
| 2 | a link missing from `Bookings.table` | `bookings.person refers to people.id in the schema and not here` | yes |
| 3 | the same link missing from `People.table` | `… is not in its referredBy` | half: the pipe is called `withReferrer` |
| 4 | the transaction forgotten | nothing; with proofs, `rewrite found no Sql.Closed.around _` | no |
| 5 | a value written into the SQL text | ``a number in the text isn't read: a value is given as a parameter, `$1` `` | yes |
| 6 | a local time in a request | `starts: expected a moment such as "2026-12-24T14:08:01Z", found "2026-12-24T12:00:00"` | yes |
| 7 | a `timestamp` column | ``it doesn't say which moment it is …: make it `timestamptz`, an `Instant` `` | yes |
| 8 | a column added by a migration, `Room` not changed | `the schema's column rooms.floor is not among the table's columns` | yes |
| 9 | a migration edited after it ran | `a migration that has run is never changed; write a new one` | yes |
| 10 | a nullable column as plain `Text` | `may be null in the schema, so its type here must be an Option` | yes, but the check didn't end in 125 s |
| 11 | an exclusion constraint in a migration | at the start: `stop: bookings: the constraint no_overlap: EXCLUDE USING gist (…)` | no |
| 12 | a new `not null` column with no default, rows there | `0003_building.sql failed, and nothing of it was kept: … contains null values` | yes |
| 13 | the clock read inside a transaction | ``perform `Clock` before or after the call`` | yes |
| 14 | a text column in `.orderBy` | `` no `Sql.Ranked` instance for `Text` `` | no: `byCodePoint` isn't mentioned |
| 15 | `Sql.lessThan`, a guess | `` `Sql` has no `lessThan` `` | no: `(Sql.atLeast x).not` is the way |
| 16 | a nullable column compared with a text | ``expected `Option Text`, but this has type `Text` `` | mostly |
| 17 | `.withUnique` forgotten | `rooms (name) is unique in the schema and not here` | yes |
| 18 | a plain `Nat` in a JSON type | offers `SafeNat`, `@[json.text]` and `@[json.digits]` | yes |
| 19 | a table left out of `Tables.all` | a note at the start: `nothing compared it with the program's` | yes |

None misled me outright here. The notes that did are in obstacles 4 and 7. For 4, 11, 14 and 15 I had to know the answer.

## What I wanted from the database, most missed first

1. An exclusion constraint, or at least a service that starts beside one. It would guard the rule against other programs as well.
2. A group with two keys.
3. A handler's hint, or a refusal, for a read followed by a write outside a transaction.
4. Check constraints in the model, with a clash of their own in place of a 500.
5. A migration under a running service. The old copy went on, adding rooms with floor 0, until its connection
   was cut. Then it answered every request with a 500, because the database was ahead of it, though the
   new column had a default. So two copies can't be replaced one after the other.
6. More requests at once. Each copy takes one at a time, so two copies are at most two transactions.
7. `Sql.lessThan` and `Sql.moreThan`.
8. Days and moments as holes in an address.

## Where the guide is longer than it needs to be

- **The lists of natives** printed by `audit`: once in chapter 14 and twice in chapter 12, about 50 names each. A line would do.
- **What is trusted** is told in "A rule about every request", again under "What is trusted", and in part under "What isn't there".
- **The pages on catching a `Fail`** and `keepsThroughFailures` come before the service has run once. A handler that lets
  a `Fail` end the request, which is the advice, needs none of it.
- `Http.noContent` is explained twice within three paragraphs.

The space would go to `whereNone`, `whereAny`, `limit`, `having`, the tests of a comparison, the list of clashes, check constraints,
what SQL text may hold, and a proof whose handler tells two refusals apart.

## What I didn't do

- `Sql.keepsThroughFailures`: the theorems are about a database that doesn't fail.
- A theorem about answers.
- The unprovable loop: whether the law exists under a name I didn't find, I can't say.
- The full wait for the forgotten transaction with the single large theorem; each command was stopped at 125 s.
- Nothing in the library, the compiler or the guide was changed.

## Running it

From `docs/reviews/second-database-trial`, with a PostgreSQL that has a user and a database `rooms`:

```sh
$ stitchwort run Desk.Migrate.main -- apply 127.0.0.1 5432 rooms rooms migrations
$ ROOMS_DB_USER=rooms stitchwort run Desk.Service.main
```
