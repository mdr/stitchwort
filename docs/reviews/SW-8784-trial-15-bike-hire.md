# Trial 15: a shop that hires out bikes (SW-8784)

27 December 2026, 06:21 to 07:09, Opus 5.6 as a programmer new to Stitchwort. The program was in a scratch folder (`trial-15/src`) and isn't in the repository. Every program quoted here was checked, or is quoted with the error it gives.

## Verdict

**I would put the program in front of a shop once it has a proxy for TLS on both sides.** The rule that matters, no bike hired twice, is proved for every request, for the worker beside the service, and for any mixture of the two. The service ran against PostgreSQL and two pretend providers, and a worker killed with `kill -9` in the middle of a send sent nobody a second message.

What stops me today:

1. **No https.** Open-Meteo's and Bird's addresses are https, so neither can be called without a proxy that adds it (known).
2. **One caller at a time.** A slow weather service holds up every other caller, here for at most 1.5 s for each list of free bikes (known).
3. **Limits of my own program**, not of the language: run one worker only ([below](#the-reminder-what-can-be-promised)), a day is UTC's, and the paging of `GET /hires` ran only on lists shorter than a page.

The programming took about 10 minutes and gave little trouble. The proof took 28, and 16 of those went on one handler that reads the clock.

## Pages used

- Weather: [Open-Meteo's documentation](https://open-meteo.com/en/docs). `daily` holds a `time` array and an array for each variable asked for; `timezone` is required with `daily`; an error is `{"error":true,"reason":"…"}`. The page shows a sample answer for `hourly` only. My sample for `daily` is written from its description, and is not a copy of a real answer.
- Messages: [Bird (once MessageBird), create an SMS message](https://bird.com/docs/api/reference/create-sms-message). JSON, `Authorization: Bearer`, 202 when accepted.
- [Bird, idempotency](https://bird.com/docs/api/idempotency). A key is kept "for roughly 3 hours". The same key with another body is a 409, `E01005`, and with a request still in hand a 409, `E01004`. A 5xx isn't kept.
- [Bird, errors](https://bird.com/docs/api/errors). `{"error":{"type","code","name","message","doc_url","request_id"}}`.
- Looked at and not chosen: [Twilio's message resource](https://www.twilio.com/docs/messaging/api/message-resource). A form, with HTTP Basic. The part of the page I read says nothing of an idempotency key, which is why I took Bird.

I read these pages through a tool that summarises them, so the wording should be looked at again before anybody relies on it.

## Times and lines

| Part | Minutes | Lines |
|---|---|---|
| Reading guide chapters 12 and 14 to 16, and the providers' pages | 4 | |
| Migration, schema, the shared calls (`Api`), the weather | 3 | 32 SQL, 73 made, 88, 92 |
| Tables, queries and writes (`Store`), the service | 1 | 111, 117 |
| The worker (`Reminders`) and 13 tests | 2 | 134, 131 |
| The theorems about the writes | 3 | 207 |
| The handlers and every request (`Handlers`, `Every`) | 20 | 116, 75 |
| `Main`, the shop's other program (`Desk`), the real run | 2 | 38, 49 |
| The worker's theorems and the mixture (`Worker`) | 4 | 175 |
| Broken versions, small programs, this report | 12 | |

The program is 638 lines without the schema and the tests, and the proofs are 573. The minutes are from the clock and rounded.

A check of the whole project from nothing takes 52 s of processor time (100 s on the busy machine), nearly all of it proofs. After a change to the service it is 5 to 40 s.

## What the program does

- `POST /hires` looks for a clash and inserts, in one transaction. Both the first and the last day are hired days.
- `GET /bikes` makes one weather call for the list, after the read, with 1.5 s to answer. Without an answer, the `weather` key is left out.
- `PATCH /hires/{id}` moves the dates or returns the bike. The write that moves has `standing = open` in its own condition. Dates sent together with `"returned": true` are ignored.
- The service and the shop's other program share four `Endpoint`s, in one file.

**Not asked for, and a choice of mine:** anybody may hire and see the free bikes, and staff list and change hires. A hire can't start before today, and a phone number is `+` with 8 to 15 digits.

### The reminder: what can be promised

The message is saved, words and all, under the hire's number as its key. Then the time of the first try is saved, then the call is made with the key `hire-reminder/ID`, then the answer is saved.

- **After a crash, a hang-up or a silence** the same message goes out again with the same key, for two hours after the first try. Bird promises to make one message of it.
- **After two hours** nobody asks again. The reminder becomes `Unsure` and a line in the log asks a person to look. So a message may be missing.
- **After a 5xx** Bird keeps no answer, and its page says that a retry can write again. A second message is possible there.
- **With two workers** my program has a hole that I found only while writing this: one that can't connect may wipe the time of the other's first try, and the two hours begin again. Run one worker, or make that write conditional.
- **Moved dates** don't bring a second reminder, and the one sent may name the old day.
- **A worker that is down for the whole day before** sends nothing for the hires that end the next day.

### The run over real sockets

PostgreSQL 18, and Python for the two providers, all on 127.0.0.1. The first weather answer took 4 s: the list came without weather. The second list had it. A clash, a move, a return, a move after the return and a wrong token were each answered as they should be, through the shop's other program.

The message provider took the first message and hung up. It took the second and went silent, and the worker was killed with `kill -9` then:

```
06:54:22 SMS SENT hire-reminder/1 …
06:54:22 SMS hangs up
06:54:22 SMS SENT hire-reminder/2 …
06:54:22 SMS slow
06:54:26 SMS same key, same message hire-reminder/1
06:54:26 SMS same key, same message hire-reminder/2
```

Both reminders then stood as `accepted`. After this run I changed the worker in three small ways for its proof (a wider type, `forEach (hired => note hired)`, a function renamed). The tests passed on the last version, and the run wasn't repeated. Two copies of the service at once were tried on the model only.

## The theorems

```stitchwort
type Sound (shop: Shop): Prop = {
  apart: ∀ (a b ∈ shop.hires) => a.standing = Open → b.standing = Open → a.bike = b.bike → a.Meets b → a = b,
  keyed: Hires.table.Keyed shop
}

theorem neverTwice ∀ (weather: Origin) (request: Request) (shop: Shop) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: Sound shop):
    Sql.keeps (shop => Sound shop) shop way (Sql.outcomeCalling now answers (() => respond weather request))

theorem staysReturned ∀ (gone: Nat) (weather: Origin) (request: Request) (shop: Shop) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: OverIn gone shop):
    Sql.keeps (OverIn gone) shop way (Sql.outcomeCalling now answers (() => respond weather request))
```

`a.Meets b` says that the two have a day in common. `OverIn gone shop` says that hire `gone` is there and returned. `wholeNeverTwice` and `wholeStaysReturned` say the same of any mixture of requests and rounds of the worker, whatever both providers answer. `emptySound` proves that an empty shop is `Sound`. `audit` passed the two whole ones.

Two broken versions were refused, each in under a minute: a clash test with `Sql.lessThan` in place of `Sql.atMost` (which lets hires share a day), and `hiredIfFree` with no transaction.

**What they don't cover:**

- That the answer is right: that a free bike is in the list, or that a 201 means a saved hire. A service that refused everybody would pass.
- That a reminder is sent, or sent once. That rests on Bird's keys.
- That the last day of a hire is after its first. The table's check does that.
- Another program that writes to the tables, and rows that were there before.
- `rounds`, the endless loop round `round`; and that PostgreSQL does as the model says.

## Obstacles, the dearest first

### 1. A handler that reads the clock, in a service that calls out: 16 minutes

Two things together. Neither alone would have cost more than a few minutes.

**(a) No law fits a handler that ends with its transaction.** The guide's table (chapter 16) offers `Sql.keepsThenCallingAt` for one that asks the time first. It needs something after the transaction:

```stitchwort
def bookedAt (now: Instant): {Sql Shop, Fail, Throw Text} Nat :=
  Sql.transaction (() => Jobs.table.all.fetch.length)

def booked: {Clock, Sql Shop, Fail, Throw Text} Nat := bookedAt (Clock.now ())

theorem bookedKeeps ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => booked)) :=
  Sql.keepsThenCallingAt [first := bookedAt] [next := _ count => count] (bookedAtKeeps shop way now before)
    (_ _ _ _ => byComputing)
```

```
[E-TYPE-MISMATCH] Error: `let y := Clock.now (); bookedAt y` here, but `booked` is expected
```

*Expected:* those two to be the same, or a law that carries a proof about `Sql.outcomeAt` into `Sql.outcomeCalling`, as `Sql.keepsWithCalls` does for a handler without a clock. I found none by search, nor afterwards in `Sql/KeepsCalling.sw`. *Round it:* the route reads the clock, `Route.serving Api.hire (new => hiredAt new (Clock.now ()))`, and the theorem is about the route's own `Api.hire.write (…)`, which is the "something after". So the proof shaped the program.

**(b) A proof that is right doesn't check, and doesn't say so.** `hiredAt` makes two tests and then runs the transaction. The proof that follows it from top to bottom ran for 110 s with no verdict. The same arms, with the transaction's part as a theorem of its own, check, though slowly: 13 s for that part and 45 s for the two tests around it, by `check --timings` on a busy machine (about half of that in processor time).

```stitchwort
theorem hiredAtKeeps ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (now: Instant) (new: NewHire)
    (before: rule shop) (hires: HireKeeps rule shop):
    Sql.keepsGiving rule (_ => Unit) shop way (Sql.outcome (() => hiredAt new now)) :=
  match new.from < now.date with
    | True => before
    | False =>
      match isPhone new.phone with
        | False => before
        | True => hiredIfFreeKeeps shop way new before hires
```

The slow one is kept as `trial-15/probes/one-part/Probe.sw`, to be put in `src/Shop`. A smaller program of the same shape (`probes/tests-first.sw`: one test, a table of two columns, one clash) checks in under a second both ways, so I don't know what it takes. When stopped, `check` showed an error at the pair's `()`, "this part must be a proof too", which is about a way it was trying and not about my mistake. With `?` in the arms the goals showed that `match ran:` had not reached the `add`.

A third try, `Sql.keepsWithCalls (hiredIfFreeKeeps …)` inside a branch, ran past 170 s too.

### 2. The worker's proof: a loop over a named function: about 3 minutes

`jobs.forEach note` and `jobs.forEach (job => note job)` are the same program to a reader, and only the second can be proved with the law for loops:

```stitchwort
def note (job: Job): {Sql Shop, Fail} () := match (Jobs.table.insertOrChange job).save with
  | Ok _ => ()
  | Err _ => Fail.fail "not saved"

def notedShort (jobs: List Job): {Client, Clock, Sql Shop, Fail} () := jobs.forEach note

def notedLong (jobs: List Job): {Client, Clock, Sql Shop, Fail} () := jobs.forEach (job => note job)
```

`Sql.WorkerSteps.forEach (job => noteSteps keeps job)` proves it of `notedLong`. For `notedShort` it is `E-TYPE-MISMATCH`, with a good note: the loop "is written for `{Fail, Sql Shop}`, and the expected type has it moved to `{Fail, Clock, Client, Sql Shop}`". The note advises naming the row "in the program's own type", and `notedShort` does. The advice that helps is to write the lambda.

### 3. A number with decimals in somebody's JSON: about 1 minute

```stitchwort
@[json]
type Daily = { highs: List (Option Float) }
```

`E-MARK-FIELD`: hold it in a type of your own "and give that type its instance of `Json.Codec` by hand". It doesn't say how, and weather, prices and coordinates all have decimals. The guide's example by hand is for money written as text. From `doc Json` I made:

```stitchwort
type Degrees = new Json.Number

instance Degrees.json: Json.Codec Degrees :=
  Json.Codec.via (degrees => Json.JNumber degrees.value) (match
    | Json.JNumber number => Ok (Degrees number)
    | _ => Err "expected a number of degrees")
```

### 4. Small ones, under a minute each

- **`Sql.Stored` for a type of the shared calls** can't stand in the service's own file (`E-INSTANCE-ORPHAN`), so the file that the client imports names `Sql`. The message says where to put it.
- **A worker's transaction leaves `Throw` open** (`E-ABILITY`). Chapter 14 and the message both say `Throw.never`. I dropped the transaction instead, since the table's key decides.
- **The laws' named arguments differ:** `Sql.WorkerSteps.bind` and `Sql.StepsCalling.bind` take `[first := …]`, and `Sql.Steps.bind` takes `[prog := …]`, where `first` is the proof.
- **A type named as the project is.** With `import Shop.Store (Shop)`, `Shop.Reminders.Refused` is looked for in the type `Shop`: "`Shop.Store.Shop` has no `Reminders`". An error had just told me to write `Shop.Reminders.ask` "in full". The guide's own example model is called `Shop`.
- **`_` as a definition's parameter** is a parse error, though a lambda takes it.
- **An `Option` that is `None` is left out of the JSON**, not `null`. My test expected `null`.
- **`lint --fix=L-UNUSED-IMPORT`** is refused: the name is printed one way and given another. The error lists the names.

## What went well

- **The guide.** Chapters 14 to 16 have the shape of this very program: save then call, one key for each message, the look before the insert, `forStaff`, the page. Most of the code was right at the first or second check.
- **Errors that end the search.** `Hires.table` "is not in scope… `import (..)` brings only names declared without a dot". `And`: "fields are `left` and `right`, not `fst` and `snd`". The two notes on a program "moved" to another row. In `isNotFinds`, a goal with its "computes to" line gave the proof at once.
- **`?` in an arm**, which shows all goals in a few seconds.
- **`noneInTheWay`**: `notAny` with a proof for each `.where`, just as chapter 15 says.
- **A rule as a parameter.** Each handler is gone through once, and the second rule cost three short theorems about the writes.
- **`doc`** gives a law's statement with the case it is for. **`search`** by type found `Date.addDays` and `Instant.date` at once.

`search` was poor at questions in words: "json number with decimals" is a parse error (`with`), "add days to a Date" is an arity error, and "two days overlap" finds nothing.

## What I never found, and what a file told me

- Chapter 15 sends the reader to `examples/accept/sql-none-found.sw` for days that may not overlap, which is this program's rule. The file wasn't in the folder I was given. I looked at it when I had finished: it has the same query.
- I read `Sql/KeepsCalling.sw` after obstacle 1 to see whether I had missed a law. I hadn't found one, and saw none there.
- No other source of the library was read, and no earlier trial.

## Findings worth a ticket

1. A law that carries a proof about `Sql.outcomeAt` into `Sql.outcomeCalling`, or `Sql.keepsThenCallingAt` for a handler that ends with its transaction (`probes/tail.sw`).
2. The runaway check of `probes/one-part/Probe.sw`, and that a stopped check shows an error of a way being tried.
3. `forEach note` beside `forEach (job => note job)`: the law for loops should take both, or the note should say to write the lambda (`probes/loop.sw`).
4. `E-MARK-FIELD` for a `Float`: show the four lines over `Json.Number`, or have such a codec in the library. The guide's client chapter should have a decimal.
5. `search` with a sentence: treat it as words when it doesn't parse as a type.
6. `prog` and `first` in the `bind` laws; `lint --fix` taking the name that the lint prints.
7. Names in full when a type has the project's name.
