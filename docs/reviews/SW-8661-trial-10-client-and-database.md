<!-- The newcomer's own report (SW-8661), 26 December 2026, unedited. The files it names were in a scratch folder. -->

# Trial 10: a bike workshop's bookings and payments (SW-8661)

Written as a backend developer who knows Kotlin and Go and had never written
Stitchwort. I read only `guide/`, `syntax.md`, and what the compiler prints. I
did not open the compiler's or library's source, though error messages quoted a
few lines of the library to me.

"Measured" means I ran it here. "Guessed" means I didn't.

## What was built

- A service (`run/serve`): book, list in pages, look up, cancel, a webhook;
  tokens for two groups, one of which may only read.
- A worker (`run/work`): every 2 s it asks again for unsettled deposits, gives
  refunds and sends the notices.
- Two pretend APIs (`fake/`), PostgreSQL, 10 tests with no network or database,
  17 scenarios on the real executables (`e2e.py`), and a proof (`Rule.sw`).

### How nobody is charged twice and no booking is lost

1. The booking and its deposit row are saved in one transaction, before any call.
2. The deposit is marked `asked` in a transaction of its own, then the call is
   made with the idempotency key `deposit-<booking id>`. The key comes from the
   database, so every later try sends the same one.
3. The answer and the webhook go through one function, `settle`. It changes a
   deposit only if it is still waiting, and adds the customer's notice in the
   same transaction. Whichever comes second changes nothing.
4. If the service dies anywhere, the worker finds the row and asks again.
5. A caller may send a `reference` of its own, which is unique, so a caller who
   got no answer can book again safely.

This relies on the payment API honouring its key. The program can't see to that
part.

### Milestones (start 17:58:49)

| Milestone | Clock | After |
|---|---|---|
| First working call to the payment API | 18:03:27 | 4.6 min, about 4 of them reading |
| Service compiles | 18:07:19 | 8.5 min |
| Booking and payment end to end | 18:07:59 | 9.2 min |
| First 8 tests without network pass | 18:08:52 | 10 min |
| 15 end-to-end scenarios pass | 18:12:08 | 13.3 min |
| 17 scenarios, and a deliberate bug caught | 18:15:16 | 16.5 min |
| Proof finished, except the part across the call | 18:22:58 | 24.2 min (7.5 on the proof) |

These are an agent's times. Read them against each other, not as a person's.

### Lines (`wc -l`)

| Part | Lines |
|---|---|
| Program, by hand (7 files) | 784 |
| Schema, generated | 96 |
| Migrations | 41 |
| Tests without network | 132 |
| End-to-end script (Python) | 116 |
| Pretend APIs (Python) | 126 |
| Proof | 184 |

### Compile errors

I met 32 different errors while building, not counting those I made again for
`faults/`. By my own judgement 27 were enough by themselves to go on. The five
that weren't: findings 4, 5 and 6 (two errors), and `.distinct` in the small
things below.

## Findings, by how much they would hurt a real user

### 1. A call in a handler stops the whole service, and an API that calls back first waits for itself

**Tried:** take the deposit inside the booking request, as one would in Go.
**Expected:** other requests go on meanwhile.
**Happened (measured):**

- A list of bookings waited **2.7 s** behind a booking whose payment was slow.
- When the payment API sent its webhook *before* answering our call, the service
  could not answer the webhook because it was waiting for the call. Booking took
  **3.0 s**, our whole time limit. Without the worker running, the booking came
  back as `asked`, and was paid 0.1 s later by the webhook:

      no worker: answered 'asked' after 3.1 s, paid 0.1 s later, by the event;
      hooks [['evt_1', 200, 3.03]]

Nothing was lost or charged twice, but only because of the design above. The
guide does say "one request at a time ... run more copies" (chapter 14, line
1716). It doesn't say what that means once a handler makes a call.

**Would have helped:** a warning where chapter 12 introduces calls: every other
caller waits, and an API that calls back can deadlock with you until the time
limit. The advice to save, answer and let a worker call belongs there too.
Better still, a server that answers others while a call waits. I didn't try
several copies of `serve`.

### 2. The guide never puts the client and the database together

**Tried:** find how to call an API between two transactions, retry it later, and
receive a webhook.
**Happened:** chapters 12 to 15 cover each part well alone. There is no mention
of a webhook or an outbox, and none of a second program working beside the
service. The idempotency key is shown only as a header, not as something to
save *before* the call. The compiler refuses a call inside a transaction, and
that message is good (`faults/05`), but nothing says what to do instead.

A newcomer who follows the guide alone would, I guess, call first and save
afterwards, which is how people get charged twice.

One linked example, `sql-keeps.sw` ("a call to another service in the gap"),
sounds like this exact case, but the links lead outside the published guide.

**Would have helped:** one chapter with this very service: save, mark, call with
the saved key, settle, worker, webhook with its signature check.

### 3. The library's proof laws stop at the client

**Tried:** prove "no booking is ever without its deposit", through every step.
**Happened:** booking, claiming, settling, recording the answer, cancelling and
the webhook are all proved (13 theorems, `audit` passes). The function that joins
them, `collect` (claim, call, record), is not. After `match reify` on the call,
the goal still holds the inside of the client's handler, a screenful of
`Std.Effect.handlePlus ... MkSigMap ...`, and:

    $ stitchwort search '"answeredBy"' --theorems
    No matches for  "answeredBy"

I gave up on that theorem about **1 minute** after finding there was no law, so
I haven't shown it can't be done. Chapter 10 (line 1664) says such a case "needs
a law about its handler", so I would have had to write one. Chapter 15 (line 741)
says that `sql-keeps.sw` has a proof "with a call to another service in the gap",
so there may be a known way, but that file isn't in the guide. My attempt is in
`faults/06-call-between-two-transactions.txt`.

So the proof covers every database step, but not the whole request.

**Would have helped:** a law like `Sql.StepsWithClock` for a program under
`Client.answeredBy`: "whatever the API answers, each write keeps the rule".

### 4. `Sql.transaction` needs `Throw`, and the advice leads to a worse program

**Tried:** a transaction in a worker function, which has no caller to refuse.
**Happened:** `E-ABILITY`: "this may perform `Throw`, which isn't allowed here"
(`faults/03`). The note says to add `Throw` or handle it. I handled it, in a
wrapper named `together`. That compiled and ran, but later blocked the library's
step laws, so I took it out and put `Throw ApiError` in the worker's rows, which
is an HTTP error in a program that serves nobody.

**Would have helped:** a transaction for programs that aren't handlers, or a line
in chapter 14 on what a worker should do.

### 5. A name nobody declared: "already has `after`"

**Tried:** `def Taking.after` in one namespace, for an enumeration from another.
**Happened:** `E-EXTENSION-CLASH`: "`A.One.Taking` already has `after`". But
`stitchwort doc A.One.Taking.after` answers "no declaration or namespace named".
Enumerations get `index`, `before` and `after` by themselves, which I found only
at `syntax.md` line 1096. In the same file, declaring your own is accepted
(`faults/02-after-is-taken.sw`, against the project `faults/02/`).

**Would have helped:** the error saying "every enumeration has `after`", and
`doc` knowing it.

### 6. A wrong error, pointing at an innocent line

**Happened (measured, `faults/04-project`):**

    [E-NOT-A-RECORD] Error: this record literal needs a record
     14 │   let new := { amount, currency = "gbp", ... }
        │ this has type `200 ≤ 402 ∧ 402 ≤ 599`, which isn't a record

The type belongs to `Http.Status.of 402`, further down. The real cause is that
the record's type, `NewPayment`, wasn't imported. Importing it mends the file (I
checked), and so does writing the type on the `let`. Before this I got
`E-UNSOLVED` for the same line. I found the way round by guessing.

**Would have helped:** "no record type in scope has these fields;
`A.Payments.NewPayment` does".

### 7. `@[sql]` can't map `token_hash` to `tokenHash`

`@[json.names "snake_case"]` exists. For tables there is nothing:
`E-ATTRIBUTE-UNKNOWN: unknown attribute sql.names` (`faults/01`), and `syntax.md`
says "It has no options yet". Every column of two words forces a snake_case
field into the program. The theorem that catches the mismatch is excellent ("was
tokenHash renamed to token_hash?").

### 8. A missing import inside a proof took 60 s to report

`Empty` not imported in `settleSteps`: **60.1 s** to say `E-UNKNOWN-NAME`,
against **3.6 s** to check the theorem once it was right (measured,
`faults/07-slow-unknown-name`). The checker tried other ways of proving it first.
No other way of checking can bring a name into scope.

### 9. What a real API needs is hard to find in the guide

All of these exist and work. I found them in one very long paragraph of
`syntax.md` (line 877) or by `search`, not in chapter 12:

- times as epoch seconds: `@[json.as Json.seconds]`
- a status word you don't know: `@[json.other]`
- snake_case names: `@[json.names "snake_case"]`
- checking a webhook's signature: `Crypto.hmacSha256`
- `retry-after`

### 10. The split-transaction hint gives advice that can't be followed

`L-SPLIT-TRANSACTION` rightly noticed that `book` writes after reading, and made
me fix a real weakness. Its advice, to use one transaction, is impossible with a
call between the two. It could say "or check again in the second transaction".

### Small things

- `search 'retry-after'` is read as a subtraction and gave 245 results; `search
  'epoch seconds'` gave 2,578. Quoting the word inside the pattern
  (`'"seconds"'`) works. I read that part of the help twice.
- `List` has no `distinct`, and the suggestions didn't lead to one.
- `import Std (arithmetic)` is refused ("expected a name to import") while
  `auto` is imported. It doesn't say that `arithmetic` is a keyword.
- There is no `Http.Status.paymentRequired`; the note lists four functions but
  not the constants.
- `Failed` in two enumerations is `E-AMBIGUOUS` even when only one is imported
  by name.
- Hint noise: 34 of the 37 hints left are unused imports.

## At the seams: what was tested

All measured on the real executables, 17 of 17.

| What was done to it | Result |
|---|---|
| Service killed while the payment was being taken | one charge; paid straight after the restart |
| Worker killed at the same point | one charge; paid 0.2 s after its restart |
| Database lost in mid-call | caller got a 500, but was booked and charged once |
| API slow, talking nonsense, hanging up, 500, 429 | one charge each time |
| Webhook twice, or before our own answer | one charge, one notice |
| Service and worker asking at once | two requests, same key, one charge |
| SIGTERM in mid-call | finished the request (201), exit 0 after 2.3 s |
| Unknown status word | kept waiting, looked it up by id |
| Messages API 429, then slow, then down | delivered after 25.2 s, once |

The 500 in the third row is why I added the caller's own reference.

Do the tests catch mistakes? I put the time into the idempotency key: 0 of the 4
scenarios I ran passed. I broke the "only if it changed" check in `settle`: 2 of
10 tests failed, one of them the test of every order of webhook and answer.

## What isn't done

- The amount in the payment API's answer isn't compared with the deposit.
- `Payments.all` lists payments page by page and works (I ran it, two to a page),
  but no part of the service uses it to reconcile.
- Nobody is told about a deposit that stays `asked` for ever.
- `retry-after` is read as seconds, not as a date.
- After the last run of `e2e.py` I made two small edits: a page size for
  `Payments.all`, and two unused `Throw`s dropped. `check` and the 10 tests pass
  on the final source; the 17 scenarios ran just before.

## What worked well

- `Service.sw`, about 260 lines, compiled at the first try.
- Tests of the whole service with no database or network, including
  `Sql.everyOrder`, which tries every order of two requests. I know of nothing
  as easy in Kotlin or Go.
- The theorem that the program's tables match the migrations.
- The client's errors tell "refused", "no answer" and "not what I expected"
  apart, which is just what deciding on a retry needs.
- Checks take seconds, and most errors name the exact fix.
- Showing an open goal with `?` made the proofs quick to write.

## What I'd tell a colleague

For a small internal service on one database, yes, try it: you will be going
within the hour, and the tests are better than what we have. For one that takes
money through someone else's API, not yet. The tools are there, but you must
already know the outbox pattern, because the guide won't teach you it, and one
slow supplier stops all your callers. There is no https in the client either, so
you would need a proxy in front of it.
