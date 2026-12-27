# Trial 14: places in evening classes, paid for at Mollie (SW-8759)

27 December 2026, 03:24 to 04:32. A programmer who knows a little Haskell and Scala writes a real service in
Stitchwort: a climbing gym sells places in evening classes, and the money goes through a payment provider with a
public API. The program was written from the guide, `doc`, `search` and the errors. Library source was read only for
the obstacle that says so.

## The verdict

**The program: yes, for a trial at one gym. Not for a gym I don't know.** The whole service, its worker, its client and
13 tests took 9 minutes to write. The tests passed at the first run, and so did the first run over real sockets, with a
provider that refuses, hangs up after taking the money and repeats itself.

What stops me, in order:

1. **No `https`.** The guide says so itself (chapter 16, "What isn't there"): a proxy has to stand between the service
   and the provider, and another in front of the service.
2. **One request at a time.** `POST /classes/{id}/bookings` has to answer with the pay address, so it calls the provider
   while everybody else waits: 4 s at most for the call here, and 2 s for a 429. The guide advises a worker instead,
   but then the answer has no address in it.
3. Things I left out: no way to sign up or to get a token, nothing for a refund that Mollie refuses for good, and no
   try against Mollie's own test mode.

**The theorems: both are proved, of every raw request, whatever the provider answers.** They took 49 minutes
(03:34 to 04:23), over five times the program, against 40 allowed for the two. About 35 of the 49 went on two
obstacles where the
rule and the program were right and the checker's message didn't say what was wrong. I would not have got through the
first without reading library source. A programmer in a gym's position would have stopped there.

## The pages

Mollie's Payments API v2, read on 27 December 2026. Nothing was called; the key in the program is made up.

| Page | What the program takes from it |
|---|---|
| [Create payment](https://docs.mollie.com/reference/create-payment) | `POST /payments`; `amount {currency, value "10.00"}`, `description`, `redirectUrl`, `webhookUrl`, `metadata`; the status words `open pending authorized paid canceled expired failed`; `_links.checkout.href` |
| [Get payment](https://docs.mollie.com/reference/get-payment) | `GET /payments/{id}` |
| [Create refund](https://docs.mollie.com/reference/create-refund) | `POST /payments/{id}/refunds` and its status words |
| [API idempotency](https://docs.mollie.com/reference/api-idempotency) | `Idempotency-Key`, for `POST` only, kept for one hour |
| [Webhooks](https://docs.mollie.com/reference/webhooks) | a form with `id=tr_…` and nothing else; 15 s; 10 tries; answer 200 for an id you don't know |
| [Payment status](https://docs.mollie.com/docs/handling-payment-status) | which words are final |
| [Handling errors](https://docs.mollie.com/reference/handling-errors), [Rate limiting](https://docs.mollie.com/reference/rate-limiting) | the 422 and its `detail`; 429 with `Retry-After` |

The key is `gym-booking-N`, the booking's own number, so that every try for a booking is the same payment. Mollie
forgets a key after an hour. A place is let go after 15 minutes, so a key is used for less than that as long as the
worker runs.

## Times and lines

The load on the machine was between 20 and 88 for the whole trial. Minutes of the clock are given; where the machine
rather than the program made the time, it says so.

| Part | When | Minutes | Lines |
|---|---|---|---|
| Reading: guide chapters 12, 14, 15, 16 and Mollie's pages | 03:24 | 4 | |
| The calls, both sides (`Api`) and Mollie (`Mollie`) | 03:28 | 1 | 76 + 114 |
| Tables, questions and writes (`Data`), routes (`Service`) | 03:29 | 2 | 145 + 160 |
| Worker, front desk, `main`, migration | 03:31 | 1 | 49 + 31 + 55 + 9, and 30 of SQL |
| Tests on fakes: 13 | 03:32 | 1 | 155 |
| Real sockets, PostgreSQL, a pretend Mollie | 03:33 | 1 | 56 of Python |
| Theorems, both (`Rules`) | 03:34 | 49 | 555 (422 before formatting) |
| Second real run, with the service as proved | 04:24 | 2 | |

`Schema`, 66 lines, was written by the compiler. The proof is longer than the service, the data, the worker, the client
and `main` together (440).

**The proof changed the program in four places.** Three made it better or no worse: the reserving and the
paying became functions of their own; how a booking stands once it is given back became `Standing.givenBack`; and the
hook's path got a name. One is only for the law's sake: five functions (`priced`, `reservedFor`, `hooked` and the
worker's two) name abilities they don't use, each with an `@[allow "unused-ability"]`.

### The real run

The service on 127.0.0.1, PostgreSQL 18 on 127.0.0.1, and the pretend Mollie in Python. It was run twice, the second
time with the service that the theorems are about. From the second run's logs:

```text
04:24:47 429 gym-booking-1
04:24:48 TAKEN tr_1 {'currency': 'EUR', 'value': '12.50'} gym-booking-1
04:24:48 hangs up gym-booking-1
04:24:50 same key, same payment gym-booking-1
04:24:50 PAID tr_1
04:24:51 hook 1 tr_1 answered 200
04:24:52 hook 2 tr_1 answered 200
```

- After the hang-up the service answered 503 `payment_not_ready`; the desk asked again and got the same payment.
- Two members asked for the last place at once: one got it, the other `{"code":"full",…}`.
- Bob's try to cancel Ada's booking was a 404. Staff cancelled it, and the worker asked for the refund.
- A place held for 16 minutes was let go by the worker. It was paid afterwards, and the money went back.
- A hook with an id nobody knows was answered 200, as Mollie's page asks.

## What the theorems say

Both are `Sql.keeps` of `respond shop request`, for any request at all: any method, path, headers and body.

```stitchwort
--| No class has more places held and paid than it has.
type Roomy (gym: Gym): Prop = {
  room: ∀ (class ∈ gym.classes) => gym.bookings.sumBy (takes class.id) ≤ class.places,
  keyed: Classes.table.Keyed gym
}

--| No request leaves a class overfull, whatever Mollie answers.
theorem neverOverfull ∀ (shop: Shop) (request: Request) (gym: Gym) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: Roomy gym):
    Sql.keeps (gym => Roomy gym) gym way
      (Sql.outcomeAt now (() => Client.given answers (() => respond shop request)))
```

```stitchwort
--| The booking is there as it is written here, and whoever is `caller` is a member and not the one who made it.
type Apart (booking: Booking) (caller: Person → Prop) (gym: Gym): Prop = {
  there: booking ∈ gym.bookings,
  others: ∀ (person ∈ gym.people) => caller person → person.role = Member ∧ person.id ≠ booking.member
}

--| A request that isn't the hook's, from a member, leaves a booking of somebody else's as it was, whatever it asks
--| and whatever Mollie answers.
theorem othersUntouched ∀ (booking: Booking) (shop: Shop) (request: Request) (gym: Gym) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: Apart booking (Sent request) gym)
    (notMollie: ∀ (form: List (Text, Text)) => hookPath.read request request.path ≠ Fits (form, [])):
    Sql.keeps (gym => Apart booking (Sent request) gym) gym way
      (Sql.outcomeAt now (() => Client.given answers (() => respond shop request)))
```

(The proofs are left out of the two quotes; the statements are from the file that checked.) Both come from one walk
over the routes, `everyRequest`, for any rule. `stitchwort audit Gym.Rules`: 29 passed, 0 failed, 0 with
warnings. `Sent request` is whoever's token the request carries, by its hash. A request with no known token is covered
too: then nobody is `Sent`.

What they don't cover:

- **The hook, in the second theorem.** I had to leave it out, and it is right to. Anybody may post to it, a member too,
  and it changes whichever booking Mollie speaks of. What it writes is what Mollie answered, not what the caller said.
  The first theorem does cover it.
- **The worker.** The three writes it makes keep the first rule (`letGoFits`, `payAtFits`, `movedFits` or
  `settledFits`), but its round isn't proved, nor that the money ever goes back.
- **Two answers for one booking's row.** `there` says the booking is still in the table, unchanged. That no second row
  has its number is the table's own rule and isn't in mine.
- **Other people's requests.** `Sql.keeps` allows others to write between two transactions, if they keep the rule. That
  PostgreSQL keeps transactions apart as the model does is trusted.
- **What a member may read.** Nothing is proved about who sees whose bookings; the tests look at it.
- **That a class is ever full of people who paid.** Held places count, so the rule is about held and paid together.

## The obstacles, by the time they cost

### 1. A transaction that decides, then a call, then a write: 18 minutes (03:36 to 03:54)

`booked` is what the ticket asks for, and what any service that sells the last of something does:

```stitchwort
def booked (shop: Shop) (request: Request) (class: Nat): {Client, Clock, Sql Gym, Fail, Throw ApiError} ToPay :=
  let now := Clock.now ()
  priced shop (reservedFor request now class)
```

`reservedFor` is one transaction: it counts the places and holds one if there is room. `priced` calls Mollie and writes
the address down.

**Expected:** a law that takes a proof of the transaction as a whole, and a `Sql.StepsCalling` proof of what follows.

**Got:** two halves that don't meet. `Sql.Steps.transactionThen` joins a transaction to the rest, but wants each step
of the transaction to keep the rule *from any state*, and the insert keeps it only in the state that was counted.
`rewrite same then`, which is chapter 15's way for a transaction that depends on what it read, works out the whole
handler and ends in `E-RESOURCE` ("a value was too large to write out (over 2,000,000 parts)").

**Round it:** a lemma with the rest of the handler as an unknown `next`, so that nothing after the transaction is worked
out. In the arms that have written something, the goal is then about a program begun in the middle of a piece, and
chapter 15's pair `(kept, later isKept => …)` doesn't fit, since `next` hasn't shown its first operation. After
10 minutes I read `Std/Sql/Keeps.sw` and `Steps.sw`. `Sql.Stepping.keepsFrom` is the law, "for the proof of
`Sql.Stepping.keeps`". From it, in one step, this (the statement only):

```stitchwort
--| What a handler does after a transaction, each step keeping the rule: from the state that the transaction left.
theorem goesOnFrom ∀ [a: Type] [rule: Gym → Prop] [now: Instant] [answers: Client.Answers]
    [rest: () → {Client, Clock, Sql Gym, Fail, Throw ApiError} a]
    (steps: Sql.StepsCalling rule rest) (left: Gym) (way: Sql.Way) (kept: rule left):
    (Sql.piecesFrom (Sql.outcomeAt now (Sql.Stepping.answered answers 0 rest))
      { world = { now = left, kept = [], way }, used = True }).Keeps rule (left _ => rule left)
```

This, or better a law that joins `Sql.keeps` of one transaction to `Sql.StepsCalling` of the rest, belongs in the
library, with a page in chapter 16. The 18 minutes include 4 for obstacle 3 and about 3 for this, which is a fault of
its own. The program is complete:

```stitchwort
import Std (Clock, Fail, List, Nat, Result, Sql, Throw)
import Std.Http (Client)

theorem onward ∀ [db b: Type] [rule: db → Prop] (state after: db) (way: Sql.Way) (add: Sql.Add db) (answers: Client.Answers)
    (next: Nat → {Client, Sql db, Fail, Throw Nat} b) (id: Nat) (ran: add.onModel way state = Ok (id, after))
    (goesOn: (Sql.piecesFrom (Sql.outcome (() => Client.given answers (() => next id)))
      { world = { now = after, kept = [], way = way.next }, used = True }).Keeps rule (left _ => rule left)):
    Sql.keeps rule state way (Sql.outcome (() => Client.given answers (() =>
      match add.save with | Ok id => next id | Err _ => Fail.fail "no"))) :=
  rewrite ran then goesOn
```

**Expected:** accepted; the goal after `rewrite` is `goesOn`, one step on. **Got:** `E-TYPE-MISMATCH`, with two types
that are the same computation at two stages. Of a variant without `Throw.toResult` outermost the message did say
why: "they first differ at `Succ before` against `before + 1`". That is in `Client.given`'s own handler, which counts
the calls. Without `Client` the same theorem checks. Written with `Sql.Stepping.answered answers 0` in place of
`Client.given answers`, it checks too, and that is how my lemmas are stated.

### 2. "Expected" and "found" print the same: 17 minutes (04:07 to 04:24)

The smallest program, whole:

```stitchwort
import Std (Clock, Fail, Instant, List, Nat, Sql, Throw)
import Std.Http (Client)

theorem small ∀ [db: Type] [rule: db → Prop] (state: db) (way: Sql.Way) (now: Instant) (answers: Client.Answers)
    (handler: () → {Sql db, Fail, Throw Nat} Nat) (steps: Sql.Steps rule handler) (before: rule state):
    Sql.keeps rule state way (Sql.outcomeAt now (() => Client.given answers (() => handler ()))) :=
  (Sql.StepsCalling.noCallsOrClock steps).keeps [way := way] [answers := answers] before
```

**Expected:** accepted: it is chapter 16's own way to carry a proof. **Got:**

```text
Note: expected: Sql.keeps rule state way (Sql.outcomeAt now (_ => Client.given answers (_ => handler ())))
         found: Sql.keeps (x => rule x) state way (Sql.outcomeAt now (_ => Client.given answers (_ => handler ())))
```

The two differ in something that isn't printed. In six probes, one message said what: a program written for
`{Fail, Throw ApiError, Sql Gym}` had been "moved to `{Fail, Throw ApiError, Clock, Client, Sql Gym}`, which isn't
printed". That note is very good, and it gave me the way round: name the whole row in the handler's own type. The same
theorem with `handler: () → {Client, Clock, Sql db, Fail, Throw Nat} Nat` checks. It should come with every such error.

Two things made it longer:

- **The blame is on the first route.** `Http.Routes.everyHandler` takes a tuple with a proof for each route. When any
  one is wrong, the error is at the first, with `_holds` and `_handler` "not worked out". The booking line was wrong and
  the message pointed at the list of classes. I found the bad line by putting a `?` in place of each proof in turn.
- **A mistake of mine, hidden by this.** I carried the proof for `listed` with `noCalls`, for a handler that reads the
  clock, and mine doesn't. The table in chapter 16 says which to take. The error said nothing of the clock. Of the 17
  minutes about 10 are this.

### 3. `search` and `doc` wait for the project's proofs: 6 minutes, 4 of them inside obstacle 1

With a theorem in the project that doesn't check yet, `./sw.sh search "Table.setThat" "∈"` ran for over 2 minutes and
gave nothing until I stopped it. It is the moment one needs `search` most. Expected: an answer from the library at once,
with the project's own names as far as they are known. I went round it by searching the guide's text. The load made
this worse, but the searches before that theorem was there answered in seconds.

### 4. Guessed names: 4 minutes in all

| Guess | What it is | Did the error help? |
|---|---|---|
| `JString` | `JText` | no near name offered |
| `S n`, `n + 1` as a pattern | `Succ n` | no; found in chapter 7 |
| `Date.ofText` | `Date.read` | no; `search 'Text → Option Date'` found it |
| `Result.orFailWith` | `endpoint.callOrFail` | no |
| `Eq.symm` | `h.flipped` | **yes**, at once |
| `DecEq.eqSound` | `DecEq.sound`, or `same.read` | no; for `DecEq.sound` without its import, **yes**: it gave the line |

`Eq.symm` shows how it can be: the error knows the name from another language and says ours.

### 5. A hash of an unknown token fills the checker: 2 minutes

A rule that names `Crypto.sha256Hex token.reveal`, with `token` unknown, can't be in the goal while a transaction is
worked out: `rewrite` ends in `E-RESOURCE`, "a call of `Gym.Rules.SignedIn`, computed far enough to be very
large". `cases` on `signedIn request mine` ends in `E-CASES-BUDGET` for the same reason. Expected: SHA-256 of something
unknown stays a call. Round it: say "is signed in" by an unknown `mayBe: Nat → Prop` in the lemma, and split by hand.
Every service with tokens will meet this. Both messages were good; the second named the call.

### 6. `namespace Main` is advised and refused: 1 minute

A file without a namespace gives `E-NO-NAMESPACE`, whose note says to write one, "such as `namespace Main`". That gives
`E-NAMESPACE-RESERVED`.

### 7. Imports of names with a dot: 2 minutes

- `import Gym.Data (..)` brings `Booking` and not `Bookings.table`; that takes `import Gym.Data (Bookings)` as well.
- `import Gym.Api (Paths.classes)` was accepted, and `Paths.classes` was "not in scope" at its use, in a file that
  declares a `Paths.hook` of its own.
- `Gym.Api.Paths.classes`, in full, was read as a field of the type `Gym.Data.Gym`: "`Gym.Data.Gym` has no `Api`". A
  project and its main type often have the same name.

### 8. A list of routes with abilities can't have a type: 1 minute

`def routes (shop: Shop): Routes {Client, Clock, Sql Gym}` is `E-PARSE`, "a row of abilities can't be a type's
argument". It doesn't say what to write instead. Chapter 12 does: keep the list inside the function that answers.

### 9. A hint that the law contradicts: under 1 minute, but on every handler

`L-UNUSED-ABILITY` says to drop `Clock` from a handler, and `Sql.StepsCalling` needs it there. The library's own example
has the `@[allow]` in it.

## What the errors and the search did well

- **The first check of four files gave seven errors at once in 1.7 seconds**, each at the right place, most with the
  line to write. The missing `Sql.Plain Word` instance was given word for word.
- **`L-SPLIT-TRANSACTION`** saw that `booked` writes after a transaction that read. It was right to ask, and it is
  what made me check that `payAt` can't take a place.
- **"Stop the check to see its error"**, with the line of the arm that failed, while the checker tries other ways. It
  saved minutes each time. I would like the error itself there.
- **`?` as a proof.** The goals, with what the hypotheses compute to, were enough to finish almost every small step.
- **`search` by type**: `Text → Option Date` gave `Date.read` first.
- **One definition for both sides of a call.** `Calls.book` serves the route, the client and the tests, and there was no
  mistake to find there.
- **`@[json.other]`**, with the note on what goes wrong without it. The unlisted word cost one line.
- **`Http.Routes.everyHandler`** and the advice to prove any `rule` once. The second theorem cost three lemmas and no
  second walk over the routes.

## What I never found and had to be told by a source file

1. `Sql.Stepping.keepsFrom` and `Sql.piecesFrom`: how a proof goes on from the state that a transaction left.
2. When a program's next piece begins: at its *next operation*, not after the last one. It is one line in
   `Sql.Pieces.World.next`. With it chapter 15's pairs make sense, and without it I guessed.
3. That `Client.given answers` is `Sql.Stepping.answered answers 0` underneath, which is the form that computes.

## Findings worth a ticket

1. A law and a page for "decide in a transaction, then call, then write" (obstacle 1).
2. `Succ before` against `before + 1` in `Client.given`'s handler stops conversion (obstacle 1, program above).
3. A mismatch whose two sides print the same must say what differs; the note about a moved program exists, and comes
   only sometimes (obstacle 2, program above).
4. `small` above should check: a handler carried by `noCallsOrClock` and the same handler written in place.
5. In `everyHandler`'s tuple, blame the route whose proof is wrong.
6. `search` and `doc` shouldn't wait for the project's proofs.
7. SHA-256 of an unknown text shouldn't be worked out in `rewrite` and `cases`.
8. `E-NO-NAMESPACE` advises a reserved name.
9. Near names for `JString`, `S`, `orFailWith` and `DecEq.eqSound`.
10. The imports of obstacle 7.
11. `L-UNUSED-ABILITY` on a handler that a `Sql.StepsCalling` proof is about.
