# Proving a service: what it buys, what it costs

**Status:** a paper with measurements (SW-7703, 23 December 2026, Fable).
Nothing in the compiler or the library is changed. It runs the table of
[microservices.md](microservices.md) §2, which was argued and mostly not
run, on the two services we have: the parcel service of
[microservices/layered.sw](microservices/layered.sw) (controller, service,
repository) and the quote service of
`examples/accept/json-quote-service.sw`.

Labels: **[run]** I ran it today, with the compiler of tonight's `main`
(e31688882b) and this branch's library; the samples and the script that
re-runs every figure are in [proving-a-service/](proving-a-service/).
**[read]** from this repository. **[web]** a public page, opened on
23 December 2026 by a research agent and listed in §1. **[guess]** an
estimate with nothing run behind it.

## 0. The page that stands alone

You have written a small service: JSON in over HTTP, a lookup or a
calculation, JSON out. You have tests. What would a proof add?

**One property.** The parcel service has an endpoint that shows a parcel.
Its owner wants this to be true: *nobody is shown a parcel that isn't
theirs*. This is the commonest serious bug in web APIs: it is first in
OWASP's API Security Top 10, and it is how a postal service's site exposed
60 million users' account details to anyone who was logged in **[web]**.

The service's code, as it already was:

```
def ParcelService.show (user: UserId) (id: ParcelId): {Parcels, Throw ParcelError} Parcel :=
  let Some parcel := Parcels.find id else throw (NoSuchParcel id)
  if parcel.owner == user then parcel else throw (NoSuchParcel id)
```

The property, as a statement the compiler checks. `shownTo` runs the
service against a parcel table held in memory; `world` is whatever is in
the table:

```
theorem showsOnlyYourOwn ∀ (world: World) (user: UserId) (id: ParcelId) (parcel: Parcel)
    (shown: shownTo world user id = Ok parcel):
    parcel.owner = user
```

Read it aloud: for every table, every user, every id and every parcel, if
the service shows that parcel to that user, the parcel is theirs. A test
checks the cases you thought of. This is all of them.

**Its proof** is six lines, and you don't have to trust it or even read it:
the compiler checks it, in 34 ms **[run]**. It follows the code: either the
table has no such parcel (nothing is shown), or it has one, and then either
the owner matches (which is what we want) or it doesn't (nothing is shown).

```
  match world.parcels.get id.value, shown with
    | None, shown => cases
    | Some found, shown =>
      match same: found.owner == user, shown with
        | True, shown => byFacts
        | False, shown => cases
```

**The bug, put back.** Replace the last line of `show` by `parcel`: the
ownership check is gone. The service's own two tests still pass, because
neither asks for somebody else's parcel **[run]**. The compiler now refuses
the file:

```
[E-CASES] Error: `cases` couldn't close the case it reached …
    Note 2: goal: UserId (MkText chars✝¹) = UserId (MkText chars✝)
1 error: in `Parcels.showsOnlyYourOwn`
```

It is saying: I am left having to show that two arbitrary users are the
same user, and I can't. That message should be better (§5, finding 2). But
the service does not build until either the check is back or somebody
deletes the theorem, and deleting a theorem called `showsOnlyYourOwn` is a
thing a reviewer sees.

**What it cost.** For eleven properties of the two services: about 33 lines
of statements and 36 of proofs, beside roughly 150 lines of service code;
2 to 3 s of checking in all, nearly all of it one theorem **[run]**. Neither
existing service was changed by a character to make its proofs go through
**[run]**.

**What it didn't buy.** Of twelve kinds of bug that public incident reports
describe (§1), a plain type already stops five, and for three more one
property test finds the bug as fast as the proof does. Stitchwort's own
counterexample search, which is a property test you don't have to write,
found five of the eight bugs I put back, without any proof **[run]**. A
proof was the only thing that caught two: the missing ownership check, and
a new route added without authentication. Those two are the security
properties, and they are where I'd spend proof effort. (A third,
"a booking that isn't answered 201 stores no parcel", was proved
afterwards: [proving-through-handlers.md](proving-through-handlers.md).)
Nothing here touches the three that hurt most in practice: two requests at
once, a
clock, and a step that fails half-way against a real database.

| | Bug class | What stops it | Cost here |
|---|---|---|---|
| 1 | Another customer's record is shown | **a proof** | 10 lines of statement, 6 of proof |
| 2 | A route added without authentication | **a proof** | 5 of statement, 4 of proof, one more line per route |
| 3 | A retried request books twice | a property test; the proof is 3 lines | 2 + 3 |
| 4 | A status goes backwards | a property test (finitely many cases); the proof is the word `cases` | 3 + 1 |
| 5 | Pennies lost in a split | a property test; the proof was the dearest | 1 + 12 |
| 6 | Total doesn't match its lines; a voucher larger than the order | a type for the first; a property test for the second | 2 + 1 |
| 7 | A heavier parcel costs less after a band is edited | **a proof** in practice: the search gave up | 1 + 1 |
| 8 | Negative quantity; a field the client mustn't set; null; float money | **a type**, nothing to prove | 0 |
| 9 | A new status with a missing case | **a type**, unless a catch-all arm swallows it; then a theorem noticed | 0 |
| 10 | A refused booking that still stores a parcel (half-done work, against the fake) | **a proof**, in the follow-up paper | 3 lines of statement, 17 of proof |
| 11 | Two requests at once; clocks; half-done work in a real database | **nothing here** | |

**What to build, by value** (§6): make a failed security proof say which
user saw whose parcel (the counterexample search doesn't yet run through
handlers); four small library lemmas; a fix for two misleading errors from
`cases`. *Corrected, SW-7720:* this page first said the stronger
authentication theorem ("any request `authenticate` turns away changes
nothing") couldn't be proved without a new way to carry a helper's fact
under handlers. It can, today, in ten lines, with `match reify` on the
call, and the program is not reshaped:
[proving-through-handlers.md](proving-through-handlers.md). What was
missing was a message that points there (SW-7728).

**Since then: facts about a whole service (SW-7941, 24 December 2026).**
The route theorem of §2 walked a stand-in router with `cases`. For the
library's own routes there are now laws, in `std/Http/RouteLaws.sw`:
`Http.Routes.everyAnswer` proves a property of `routes.answer request`,
for every request, from the same property of the library's 404 and 405
and of each route in turn (`Http.Route.onKeeps`, `fixedKeeps`, `skips`).
Guide chapter 12 has one on the quote service, `everyAnswerIsJson`, ten
lines of proof, checked in under a second; a new route breaks it until
the route has its proof, which is bug class 2 of the table above for the
real library. What is still out of reach, and why:

- **A service whose handlers perform abilities** (a count in `State`, the
  lending desk of chapter 13) was out of reach when this was written, and
  isn't now (SW-7967, [stateful-service-laws.md](stateful-service-laws.md)).
  `Http.Routes.everyRespond` proves a fact of such a service when its
  property is written over a thunk of the service's own type, holding the
  service's body with `answer ()` where its routes were. `ledger.sw` has
  `getChangesNothing` (a `GET` leaves the ledger as it was) with its
  routes still inside `respond`. With two abilities of its own, as
  chapter 13's desk has, a service's routes couldn't be found inside it:
  the order of a row's tail differed. SW-7986 put that right for
  services none of whose handlers handles an ability the service's own
  row holds ([row-tail-order.md](row-tail-order.md)), and the guide's
  desk, as it was, has `lookingWritesNothing` over `_`. A handler that
  catches a failure with `Fail.toResult` still leaves the routes
  unfound (SW-8055; `docs/reviews/SW-7986-probes/exfail.sw.txt`).

SW-7968 closed the other two gaps of that day. Every `Http.Path` now
carries a proof that it refuses only with 400 (the field `refusesBadly`,
proved where each kind of path is built), so `onKeeps` hands the route's
proof `bad: error.status.code = 400`; a path of segments and segment
holes is `Http.Path.Quiet` and `onQuietKeeps` asks nothing about
refusals; and `Http.Routes.underKeeps` carries the proofs through
`..admin.under "admin"`. `docs/guide/examples/notes.sw` proves "nothing
but a POST is ever answered 201" over a query, two bodies and a prefix.

## 1. Twelve bugs, with sources

Each is a class of bug in ordinary back-end services with a public source.
"Type" means Stitchwort's types as the services already use them, with no
theorem. "Property test" means one randomised or exhaustive test of a
stated property; where I ran Stitchwort's counterexample search
(`check --counterexamples`, up to 2,000 inputs and 200 ms a statement) on
the property with the bug in, I say what it found.

| # | Bug | Source **[web]** | A type? | One property test? | A proof? |
|---|---|---|---|---|---|
| 1 | A retried request charges twice | Stripe's engineering post on idempotency keys: a client can't tell whether a failed charge went through, and calling twice "would lead to the customer being double-charged" [1]. GitHub's 2009 double billing was a batch run twice [2] | No | **Yes.** The search found it (`store` empty, any key) and so did a two-line test **[run]** | 3 lines, for every store and key **[run]**. It says nothing about two copies arriving at once |
| 2 | One customer reads another's record | OWASP API1:2023, broken object-level authorisation [3]. USPS, 2018: "the only access control they had in place was that you were logged in at all" [4] | A `Caller` argument makes the check hard to forget, not present | Only if somebody writes the two-user case; the service's tests didn't, and the search doesn't apply to code under handlers **[run]** | **Yes**, 6 lines **[run]** |
| 3 | A total taken from the request, or not matching its lines | An advisory of December 2026: the server computes the right subtotal and saves the client's total unchecked [5] | **Yes**: the request's type has no total (`Booking` is a postcode and a weight) **[read]** | For the voucher case, yes: found at `lines = []`, `voucher = 1` **[run]** | 1 line **[run]** |
| 4 | A status goes backwards | A late payment webhook completing a cancelled order [6]; a cancelled transaction going on to settle and charge [7] | No: the type makes the transition function total, not right | **Yes**, and exhaustively: 4 statuses by 3 events. Found **[run]** | The word `cases` **[run]**. Both sources are really about not reading the current status, or a race: see §4 |
| 5 | Money rounded wrongly | Odoo: 2.5 × 4.83 invoiced as 12.07 [8]. Evergreen: prorating "uses floating point math", totals a penny or two out [9] | **Mostly**: pence are whole numbers, and a float can't go into JSON (D4176) | For the odd pennies of a split, yes: found at `pence = 1, parts = 2` **[run]** | 12 lines with two lemmas the library lacks **[run]**: the worst value here |
| 6 | A new status, and a `switch` that doesn't know it | No incident I could verify. Guidance only: Abseil's tip 147, Error Prone's `MissingCasesInEnumSwitch` [10] | **Yes**, `E-NONEXHAUSTIVE` names the missing arm **[run]**, unless the match has a catch-all | n/a | Where a catch-all hid the new status, a theorem about finished parcels failed and said why **[run]** (§3) |
| 7 | A failed step leaves half the work done | The transactional-outbox write-up: the database updated and the message never sent [11]. No incident verified | No | Against a fake, [guess] yes | Statable in the shape of "strangers change nothing" (§2), but against the fake: it says nothing of a real database. Not run |
| 8 | A negative quantity | An advisory of December 2026: a negative cart quantity offsets other items until the total is zero [12] | **Yes**: `Nat`, and `Weight` carries `0 < grams ≤ 30000` from the decoder on **[read]** | n/a | n/a |
| 9 | A blank or missing field crashes the server | Google Cloud, 12 June 2025: a policy with blank fields, a null pointer, a global crash loop [13] | **Yes**: `Option`, a decoder into a typed record, and every `match` total | n/a | n/a |
| 10 | Clocks: a leap day, a leap second | Azure, 29 February 2012: a certificate dated 29 February 2013 [14]. Cloudflare, 1 January 2017: a negative duration [15] | A duration as `Nat` stops the second | [guess] yes, with a clock a test can set | Nothing here: there is no clock ability yet |
| 11 | Two requests at once | Starbucks, 2015: two simultaneous transfers of the same $5 [16] | No | No | **Nothing here**: every statement in this paper is about one request at a time, and how requests share a program isn't decided |
| 12 | A JSON body sets a field the client mustn't | GitHub, 2012: a public key added to another organisation through unchecked form parameters [17] | **Yes**: only marked types convert (D4170), and `Booking` has no `owner`; the owner comes from the token **[read]** | n/a | n/a |

Scoring it honestly: a type, 5 (and most of two more); one property test,
3; a proof and nothing cheaper, 1 here (and the route theorem of §2, which
is the same bug class from the other side); nothing here, 3.

Sources. [1] stripe.com/blog/idempotency. [2] GitHub Blog, "Revenge of
the double billing", 30 Sep 2009. [3]
api-security.owasp.org/editions/2023/en/0xa1-broken-object-level-authorization.
[4] krebsonsecurity.com/2018/11/usps-site-exposed-data-on-60-million-users.
[5] VulnCheck, "SoftwareZon myShop 1.0.2 Price Manipulation via
Client-Supplied Total". [6] WordPress.org support thread 18992876. [7]
VTEX Help, known issue "Transaction proceeds through authorization and
settlement despite being cancelled". [8] Launchpad bug 977300. [9]
Launchpad bug 2035370. [10] abseil.io/tips/147;
errorprone.info/bugpattern/MissingCasesInEnumSwitch. [11] AWS
Prescriptive Guidance, "Transactional outbox pattern". [12] VulnCheck,
"EverShop through 2.4.0 Negative Cart Quantity Payment Bypass". [13]
status.cloud.google.com/incidents/ow5i3PPK96RduMcb1SsW. [14] Azure Blog,
"Summary of Windows Azure Service Disruption on Feb 29th, 2012". [15]
blog.cloudflare.com/how-and-why-the-leap-second-affected-cloudflare-dns.
[16] sakurity.com/blog/2015/05/21/starbucks.html. [17] GitHub Blog,
"Public Key Security Vulnerability and Mitigation", 4 Mar 2012.

## 2. Eleven properties, run

The samples:

- [parcels-proofs.sw](proving-a-service/parcels-proofs.sw): two theorems
  about `layered.sw`, checked at the end of that file as it stands.
- [quote-proofs.sw](proving-a-service/quote-proofs.sw): two about the quote
  service, the same way.
- [parcels-next.sw](proving-a-service/parcels-next.sw): what such a service
  grows next (a tariff in bands, statuses, an invoice with a voucher,
  instalments, a booking that is safe to retry), each part with its
  theorems. I wrote this code, so it says little about whether proofs
  reshape programs; the first two files do. (One check: `instalments`
  written with a spread, `[..shares, last]`, takes the same proof **[run]**.)
- [check.sh](proving-a-service/check.sh) builds and checks all three, puts
  each bug back, and makes each change of §3; what the compiler says of
  each bug is in [bugs/](proving-a-service/bugs/).

Lines are counted without doc comments. "Spec" counts a helper that only a
statement uses (`shownTo`, `answer`: the service run against the in-memory
table). Times are the compiler's own, elaboration plus kernel, without the
cache. For each bug: whether the file's tests still passed, whether the
counterexample search found it without a proof, and what the failed proof
said. **All [run].**

| Property, as its owner reads it | Code it is about | Statement + spec | Proof | Check | Bug put back | Tests | Search | The compiler's message |
|---|---|---|---|---|---|---|---|---|
| Nobody is shown a parcel that isn't theirs (`showsOnlyYourOwn`) | `ParcelService.show`, 3 lines, under the table's handler | 3 + 7 | 6 | 34 ms | the ownership check removed | pass | doesn't apply | Poor: "goal: `UserId (MkText chars✝¹) = UserId (MkText chars✝)`" |
| A request with no `authorization` header gets 401, or 404 where there's no route, and nothing is stored or logged (`strangersChangeNothing`) | `serve`, `routes`, both controllers, `authenticate`, all three handlers: about 45 lines | 3 + 2 | 4 | 1.6 s, 3.1 s | a new route `GET /parcels` that forgets `authenticate` | pass | doesn't apply | Good: "`(world, { status = 200, body = JNull })` and `(world, { status = 404, … })` aren't equal … in the case where `request.method` is `Get` and `request.path` is `["parcels"]`" |
| A heavier parcel never costs less (`heavierNeverCheaper`) | `priceFor`, 5 lines | 1 | 1 | 104 to 148 ms | a band's price typed as 500, below the band under it | pass | gave up | Fair: the case is shown as the bands' tests, "(lighter <= 5000) = False …", with no weights |
| A status never goes backwards (`Status.neverBackwards`) | `Status.rank`, `Status.after`, 12 lines | 2 | 1 | 2 ms | `(Delivered, Cancel) => Some Cancelled` | pass | **found** | Good: "this statement is false; a counterexample: status = Delivered, next = Cancelled, event = Cancel" |
| Nothing happens to a finished parcel (`Status.finished`) | the same | 1 | 0 (on the statement's line) | 1 ms | the same | pass | **found** | Good, the same |
| Paid plus discounted is the lines' total (`Invoice.addsUp`) | `Invoice.make`, 6 lines | 2 | 1 | 2 ms | the voucher not capped at the order's total | pass | **found** | Good: "lines = [], voucher = 1 … left: 1, right: 0", and "`Nat` subtraction stops at 0 … and no fact says so" |
| Instalments come to the sum, to the penny (`instalmentsAddUp`) | `instalments`, 3 lines | 1 | 12, 7 of them two lemmas | 4 ms | equal shares, the remainder dropped | **fail** | **found** | Good: "pence = 1, parts = 2 … left: 0, right: 1" |
| A booking sent again changes nothing and gets the same answer (`Store.retryChangesNothing`) | `Store.book`, 8 lines | 2 | 3 | 2 ms | the request key not recorded | **fail** | **found** | Good: a counterexample with the empty store |
| Every parcel up to 30 kg is priced, at £5 and a penny a gram (`QuoteRequest.pricedUpToCourierLimit`) | `QuoteRequest.price`, 2 lines | 3 | 1 | 2 to 13 ms | `500 +` typed as `50 +` | **fail** | **found** | Good: "left: Some 50, right: Some 500" |
| A heavier parcel's quote is never lower (`QuoteRequest.heavierNeverCheaper`) | the same | 5 | 7 | 7 to 14 ms | (the same typo doesn't break it) | | | |

Totals: 33 lines of statement and spec, 36 of proof, 1.8 s in one run and
3.2 s in the other (the machine was busy; where two figures are given they
are the two runs). The
parcel service's own code (service, controller, routes, handlers, without
the JSON and HTTP stand-ins and the tests) is about 110 lines; the code
`parcels-next.sw` adds is 34.

What the table says:

- **The two proofs about the real service went through handlers without
  help.** `showsOnlyYourOwn` is about `ParcelService.show` as written, an
  effectful function, run under `parcelsInMemory` and a handler for
  `Throw`; the proof never mentions a handler. `strangersChangeNothing` is
  about `serve`, through routing, both controllers, `calling`,
  `authenticate` and all three fakes, and its proof is one line per route.
  This is the property microservices.md §2 called "cost unknown; I'd spike
  it": the cost is four lines and two or three seconds, for the weaker
  hypothesis (no header). The stronger one, any request `authenticate`
  turns away, I did not prove here; it is proved in
  [proving-through-handlers.md](proving-through-handlers.md) (§5,
  finding 1, corrected).
- **Seven of the eleven proofs are one line** (`cases`, `arithmetic`, one
  `rewrite`). The reader who has never proved anything can write those:
  they are "try every case" and "it's arithmetic".
- **The statement is the work**, not the proof. Each took longer to phrase
  than to prove. `pricedUpToCourierLimit` is close to the code again (the
  price is 500 plus the grams; the theorem says the price is 500 plus the
  grams), and I'd call that one not worth having. The ones that earn their
  place say something the code doesn't: a relation between two calls
  (retry, heavier and lighter), or between an answer and who asked.
- **The search is a free property test.** It found 5 of 8 bugs before any
  proof was written, in the owner's own words. It missed exactly the two
  that only a proof caught, because it doesn't run statements that go
  through handlers ("2 not applicable"), and the tariff, where the
  interesting weights are in the thousands and it tries numbers up to 40.

## 3. What breaks when the service changes

Each change was made by an edit in `check.sh` and checked **[run]**.

| Change | Code lines touched | What the compiler said | Statement lines touched | Proof lines touched |
|---|---|---|---|---|
| A new price band (up to 10 kg, £9) | 1 | nothing: `heavierNeverCheaper` re-proved itself | 0 | 0 |
| A new field on `Parcel` (`fragile: Bool`) | 2 (the type, the one place a parcel is made) | nothing | 0 | 0 |
| A new route that authenticates (`GET /parcels/:id/label`) | 1 | `strangersChangeNothing` fails, naming the path `["parcels", id, head, ..tail]` | 0 | 1: an arm for the route |
| A new status, `Returned`, reached from `Delivered` | 3 (the type, the event, the arm) | `E-NONEXHAUSTIVE` in `Status.rank`: "missing case: no arm matches `Returned`" | | |
| … then the rank it asks for | 1 | `Status.finished` is false: "status = Delivered, event = Return … left: Some Returned, right: None" | 1: "finished" has to be said again, since a delivered parcel no longer is | 0 |

The last row is the interesting one. `Status.after` ends in a catch-all,
`| _ => None`, so the type checker has nothing to say about what a
returned parcel may do next. The theorem did: the owner's sentence
"nothing happens to a delivered parcel" stopped being true, and the
compiler asked for a new sentence. That is a theorem doing a reviewer's
job. Across the five changes: 8 lines of code, 1 of statement, 1 of proof.

Not tried: a change that moves a check from one layer to another (say,
ownership into the repository). The proofs that follow the code's cases
(`showsOnlyYourOwn`) would need rewriting; those that are `cases` or
`arithmetic` wouldn't **[guess]**.

## 4. Where the proof stops

- **The database is the fake.** Both parcel theorems are about the service
  run by `parcelsInMemory`, a list. They say the *service's logic* never
  shows a stranger's parcel given a table that returns what was put in it.
  A real handler that returns the wrong row, or a SQL query missing its
  `WHERE owner = …`, is outside them. The alternative is to state them for
  any handler that obeys laws ("`find` after `insert` gives it back"); I
  didn't try it, and it is a question (§7).
- **One request at a time.** `answer world request` takes a world and
  gives the next. Two bookings with the same key arriving together, which
  is how the retry bug really bites [1], are not in the statement.
  `retryChangesNothing` says the second, *later*, copy changes nothing.
- **The token table is a constant.** `tokens` is a `def` in the sample.
  The theorem is about that table, and reads the same for any, but
  expiry, revocation and the comparison's timing are not there.
- **No clock.** Nothing here mentions time.
- **A status is computed from the status given.** `neverBackwards` is
  about `status.after event`. Both public incidents in row 4 are of code
  that didn't read the current status, or read a stale one; that is the
  database and the race again.
- **The JSON text.** The quote theorems are about `QuoteRequest.price`,
  not `quote: Text → Text`: nothing says the decoder reads what the
  encoder writes (finding 5).
- **Totality is real and free.** Every handler here terminates, and a
  theorem is not needed for that; microservices.md §2 has it right.

## 5. What stood in the way

Did a proof force a program to change shape? **No** for the two existing
services: `layered.sw` and `json-quote-service.sw` are checked unchanged,
with the proofs appended **[run]**. The gaps below are in what could be
stated and what the compiler said.

1. *(Corrected by [proving-through-handlers.md](proving-through-handlers.md),
   SW-7720: the theorem is provable today with `match reify`, and the
   program is not reshaped. What follows is the finding as first written.)*
   **A fact about an effectful helper can't be used under another
   handler.** *The stronger authentication theorem is not proved.*
   [stuck/unknown-caller.sw](proving-a-service/stuck/unknown-caller.sw):
   "any request `authenticate` turns away changes nothing", with the
   hypothesis `caller request = None`, where `caller` runs `authenticate`
   under one handler and `serve` runs it under four. `cases` runs out of
   budget (`E-CASES-BUDGET`, 20 million steps, 19 s) splitting the header's
   characters; by hand I got as far as the header being `Some header` and
   then faced a goal of 1,600 characters of `Std.Effect.foldComp`. What is
   missing is a way to say once "`authenticate tokens request` either
   returns a user or raises `unauthorized`, and performs nothing else",
   and have every theorem about code that calls it use that, whatever the
   handlers. The parser library has this for `Parse` (`byWalking`, lemmas
   marked `@[walk]`); a service's abilities have nothing. The error's own
   advice is to make the `match` inside `authenticate` a local `def` so a
   lemma can name it: that is the proof reshaping the program, which is
   the thing we don't want. Reproduce: `check.sh … stuck`.
2. **The failed security proof doesn't say who saw what.** With the
   ownership check removed ([bugs/owner.out](proving-a-service/bugs/owner.out))
   the message is a warning that a `match` "didn't find its expression in
   the goal" and a goal about `MkText chars✝¹`. The counterexample search,
   which gave the good messages in §2, reports "not applicable" for both
   handler theorems. Run through handlers it would say: `world` has one
   parcel owned by `"a"`, `user = "b"`, `id = 0`, and the parcel is shown.
3. **`cases` on a function written with `if h: … then`.**
   [stuck/cases-dependent-if.sw](proving-a-service/stuck/cases-dependent-if.sw),
   16 lines of program: `cases` on a goal stuck on `SafeNat.ofNat` gives
   `E-MATCH-MOTIVE` ("the kernel's reason: type mismatch", and advice to
   write a helper) for one statement and `E-TYPE-MISMATCH` ("expected
   `True = True`, but this has type `… ≤ 9007199254740491`") for the other.
   Neither says what works: `rewrite SafeNat.ofNat.eq.ifTrue n fits`. Every
   JSON number in a service is a `SafeNat`, so this is the first proof
   anybody will try. The second error looks like a bug in `cases` itself.
4. **Lemmas the library lacks.** `(List.replicate count value).sum = count *
   value`, and `more * (pence / Succ more) ≤ pence` (a share times one
   fewer than the parts fits in the sum); both are in `parcels-next.sw`,
   7 lines, and were most of the instalments proof. For `SafeNat`: nothing
   says `(SafeNat.ofNat n).map .value = Some n` when `n` fits, so each
   proof rewrites with the generated `SafeNat.ofNat.eq.ifTrue` and carries
   the bound 9007199254740991 in its own text.
5. **No laws for the JSON codec.** `Std.Json` has no theorem that
   `decodeText (encodeText value) = Ok value`, so no statement about a
   service can be made at the level of request and response text. The
   quote service's 14 tests check instances of it **[read]**.
6. **The tariff bug's message has no weights in it**
   ([bugs/band.out](proving-a-service/bugs/band.out)), and the search gave
   up: it tries numbers up to 40 and at the edges of a machine word, and
   the bands are at 1,000, 5,000 and 20,000. The constants a function
   compares against are the inputs worth trying.
7. **A route theorem's catch-all arm is checked in 35 cases** and takes
   1.6 to 3.1 s for two routes, since each case runs the whole service under its
   handlers in the kernel. At 30 routes it is [guess] the slowest thing in
   the file. Not a blocker; a measurement for when it is.

Small, not findings: a lemma can't be named `List.sumReplicate` in a
program (`E-STD-NAMESPACE` says so clearly); the search for a lemma about
`List.lookup` only worked with the list written `[(_, _), .._]`, not `::`.

## 6. What to build, by value

1. **The counterexample search through handlers** (finding 2). It turns
   the two proofs that matter from "refused, with a goal about characters"
   into "user b was shown user a's parcel". It also makes the search a
   real property test for services, which today it isn't. Highest value:
   it is what a developer sees on the day the bug is written.
2. **Facts about effectful helpers, usable under any handlers** (finding
   1). Needs a design note first: what a "this computation returns or
   raises, and performs only these operations" lemma is for a user's
   ability, and whether `byWalking` generalises from `Parse`. Without it,
   service theorems are limited to hypotheses on the raw request, as
   `strangersChangeNothing` is.
3. **Fix `cases` on `if h:` functions** (finding 3): at least the two
   messages; better, have it use the function's generated `ifTrue` and
   `ifFalse` equations. Small.
4. **Library lemmas** (finding 4): `List.sumReplicate`, the share lemma,
   and `SafeNat.ofNat`'s value lemmas. An hour of Sonnet.
5. **The search tries a function's own constants** (finding 6). Small, and
   it helps every proof lane, not only services.
6. **Codec laws** (finding 5): a round-trip theorem that deriving gives
   with each codec. Large (microservices.md puts the library's own
   round-trip at weeks **[read]**), and its value to a service's owner is
   lower than 1 to 3: the bugs of §1 are not in the JSON.
7. **A page in the guide, "Proving a service"**: §0 here, with the three
   one-word proofs, once 1 and 3 are done. Not before: today's first
   failed proof is too unfriendly to show a newcomer.

Not worth building for this: anything for classes 10 and 11 of §0 before
the concurrency decision; proofs of the tariff's exact prices (the code
again).

## 7. Questions for Matt

One, since its answer changes what is built after item 2:

- **Should a service's theorems be about its fakes, or about any handler
  that obeys stated laws?** *The problem:* every theorem here is about the
  in-memory table. *The change:* a way to state laws for an ability
  (`find` after `insert` returns it; `insert` gives a fresh id) and prove
  the service against the laws; the real handler is then trusted to obey
  them, or tested against them. *What it should do:* the ownership theorem
  would cover the Postgres handler up to its laws, not only the list.
  **Recommendation: fakes first.** The fake is 8 lines anyone can read, the
  proofs exist, and laws need item 2's design in any case; decide once a
  real database handler exists to test laws against.

## 8. What I couldn't verify

- A public post-mortem of a missing `switch` case after a new enum value,
  or of half-done work without a transaction: the sources for rows 6 and 7
  are guidance and a pattern write-up, not incidents.
- The two December 2026 advisories (rows 3 and 8) were read on the
  advisory site only, not against a CVE record.
- Whether the proofs survive the real `@[json]` deriving (the codecs in
  the quote service are written by hand as it is to generate them), and
  the real HTTP layer: `layered.sw` has stand-ins for both.
- Line counts were made by hand from the formatted samples; times are two
  runs on a busy machine.
