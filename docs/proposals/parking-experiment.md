# Parking requests in a handler: an experiment (SW-7672)

**Status:** evidence, 23 December 2026. No model for how requests share a
program is chosen; this reports what one of them is like to write, test
and reason about, and sets the others beside it. It follows
[concurrency.md](concurrency.md) §1, which measured parking on toy
requests, and [microservices.md](microservices.md) §6.3, which asked for
the experiment. Nothing in the compiler or the library was changed.

Marks: **[run]** I ran it here, and the sample is in
[parking/](parking/); **[web]** read from the cited page on 23 December
(through a summarising fetcher, so a quotation may not be word for word
unless it says so); **[read]** taken from another paper in this folder;
**[guess]** my judgement, not tested.

## 0. The page that stands alone

**The question.** Can many requests share one Stitchwort program, with a
handler that keeps a waiting request as a value in a queue and picks it
up later? And how does that compare with giving each request its own
thread or its own worker?

**What I did.** Put `layered.sw`'s controller, unchanged, under a
scheduler written in Stitchwort, then made it harder: failures and state
across a wait, requests dropped while waiting, a transaction open across
a wait, two requests after the last seat, a request resumed twice, and
requests that might never finish. 20 tests in four files, all passing
**[run]**.

**What it's like.**

- **It works, and the service doesn't change.** `layered.sw` (controller,
  service, typed errors) runs under the scheduler line for line, with 25
  lines of adapter. A typed error raised after a wait still becomes its
  502 **[run]**.
- **A test can try every order.** A waiting request is a plain value, so
  a test can pick it up again in every possible order. Ten lines of code
  find a planted "last seat sold twice" bug and print the order that
  causes it; running the requests one after the other doesn't show it
  **[run]**. Two bookings have 20 orders, three have 1,680 (1.2 s), four
  have 369,600 (not finished in 100 s) **[run]**.
- **The tests can't hang.** The scheduler and the every-order search are
  total functions, so the checker has proved they finish **[run]**.

**What goes wrong without a word.** Each of these checks and runs
**[run]**:

1. A request dropped while waiting never runs again, so tidying-up that
   the request wrote itself ("log the end", "commit") doesn't happen. Only
   what the scheduler was told about (a transaction it opened) gets
   closed.
2. A request picked up twice does everything after the wait twice: the
   transaction is committed twice. Nothing in the types stops it.
3. Cancelling by answering "that failed" lets the request ignore the
   failure and carry on to commit.
4. Two requests that check, wait, then act can both act. The types see
   nothing; only the every-order test does.

**What the types refuse.** A request that might not finish (`Partial`)
can't be parked at all: the queue's type is refused (`E-POSITIVITY`,
`E-PARTIAL`). Such a request can be run to its end by a handler, just not
kept for later **[run]**. So today every parkable request is one the
checker has proved finishes, which is a real limit on what a service
could contain, and also the reason no request can stall the test
scheduler.

**What it costs.** With the whole `layered.sw` controller above it, a
waiting request holds about 5.8 KB, and each wait-and-pick-up costs 54,000
to 71,000 instructions (about 4 to 5 millionths of a second, going by
0.09 s for 1,269 M instructions), nearly all of it the
controller's five handlers being passed, not the parking **[run]**
**[read]**. 10,000 waiting at once: 60 MB, no stack growth; 200,000
requests through one recursive pass of the scheduler ran without a stack
problem **[run]**.

**Against the other shapes.** With a thread per request the service code
would read the same; what changes is that the interleaving points are
every touch of shared memory instead of every operation, that a test can
no longer hold "the rest of the request" as a value, and that every
Stitchwort value would need thread-safe reference counts **[read]**. With
a worker per request sharing nothing (Erlang's shape) a stuck or failed
request can be killed from outside and its memory goes with it, which
parking can't do; shared state moves into a service of its own. §6 sets
them side by side. The experiment doesn't pick: it shows parking is
cheap to build and pleasant to test, and names four silent failures and
one hard limit that any design using it has to answer.

**What the runtime would have to provide,** because a handler can't
(§7): really waiting for the outside world; stopping a request that
computes without asking for anything; parking a request that might not
finish; and closing what a dropped request held.

## 1. The samples

All in [parking/](parking/), checked and tested with tonight's `main`
(commit `e31688882b`) **[run]**:

| File | What it is | Tests |
|---|---|---|
| [layered-parked.sw](parking/layered-parked.sw) | `layered.sw` as it stands, then a scheduler under its controller; `main` is the measuring program | 6 new, 2 of `layered.sw`'s |
| [scopes.sw](parking/scopes.sw) | a transaction and a log scope across a park; dropped, failed, cancelled, resumed twice; a clause that resumes twice | 6 |
| [race.sw](parking/race.sw) | the last seat, and the search over every order | 4 |
| [never.sw](parking/never.sw) | requests that might not finish | 2 |
| [refused/](parking/refused/) | the two ways of parking a `Partial` request that the checker refuses | 2 errors |

## 2. `layered.sw` under a scheduler

`serve tokens request` has the row `{Parcels, Courier, Log}`. A handler
handles one ability and the kept continuation must be pure
(concurrency.md §1.1 **[read]**), so the shape is forced:

```
ability Host where
  quote: (Text, Weight) → {Host} Result Nat Text
  insert: Parcel → {Host} ParcelId
  find: ParcelId → {Host} Option Parcel
  info: (Text, List (Text, Json)) → {Host} ()

def onHost (prog: () → {Parcels, Courier, Log} a): {Host} a :=
  logOnHost (() => parcelsOnHost (() => courierOnHost prog))

type Parked (a: Type): Type =
  | Done (result: a)
  | AtQuote (parcel: (Text, Weight)) (rest: Result Nat Text → Parked a)
  | AtInsert (parcel: Parcel) (rest: ParcelId → Parked a)
  | …
```

Three adapters re-perform each of the service's operations as an
operation of `Host`; `start` runs a request to its first operation;
`move` answers the operation a parked request is at, from a `World` every
request shares, and runs it to the next. `runIn schedule requests` moves
them in a given order; `everyOrder` in all of them.

Found **[run]**:

- **Nothing above the adapters changed.** Service, controller, `calling`,
  `serve`, the typed errors: `layered.sw`'s text. The scheduler and
  adapters checked at the first attempt.
- **Each operation keeps its own answer type**, because `Parked` has a
  constructor per operation. The alternative in concurrency.md §5, one
  operation `Wait.on: Call → Answer` of calls as data, would lose that:
  the adapter would have to invent an answer for "the scheduler answered
  an insert with a quote" **[guess]**; I didn't write that one.
- **Order shows only where it should.** Two bookings interleave in 20
  ways, giving 2 different sets of answers (who gets id 0) and 4 different
  logs. With a booking the courier refuses added, the statuses are `201,
  201, 502` in all 1,680 orders.
- **A request left parked has no answer and no trace**: nothing of it is
  in the log, which is right for the log and is finding 1 of §3 for
  everything else.
- **The cost is the handlers.** A booking's `quote` passes
  `courierOnHost`, `parcelsOnHost`, `logOnHost`, `calling` and `serve`'s
  `Throw` handler. See §5.

## 3. State, failure and scopes across a park

[scopes.sw](parking/scopes.sw). The scheduler keeps, for each request,
the rest of it and the rows of the transaction it has open; `begin`,
`write` and `commit` are operations it answers. The request writes its
scopes as functions:

```
def transaction (body: () → {Host | e} a): {Host | e} a :=
  Host.begin ()
  let result := body ()
  Host.commit ()
  result
```

Each line below is a passing test **[run]**:

| Case | What happens | Silent? |
|---|---|---|
| Two requests, a transaction and a log scope each, interleaved across their parks | each commits its own rows; rows land in commit order, not start order | no |
| Dropped while parked inside the transaction | the scheduler rolls back ("dropped while parked: 1 rows rolled back"); the request's own closing log line is never written | **yes**: nothing says the log scope didn't close |
| A `Throw` the request handles itself, raised after the park, inside the transaction | `commit` is skipped and so is the closing log line; the request ends normally with its error; the scheduler finds the transaction still open at the end and rolls it back | **yes** for the log line; the rollback only happens because the scheduler checks at the end |
| Cancelled by answering the quote with `Err "cancelled"` | the request's own code runs; one that ignores the failure writes "charged anyway" and commits | **yes** |
| The same parked request answered twice | both copies carry the open transaction and both commit: every row twice, the closing log line twice | **yes** |
| A handler inside the request whose clause resumes twice (`resume True ++ resume False`), with a quote in each branch | the request parks once per branch, one after the other; `State` outside that handler is shared by the branches (2), the results are per branch (`[1, 100]`) | no |
| `State` inside a request, across a park | kept, and private to the request (concurrency.md §1.3) | no **[read]** |

What I take from the table:

- **A scope is safe across a drop only if the scheduler holds it.**
  There is no `finally` in the language: a function that does something
  after its body runs it only if the body returns. That was already true
  for `Throw` before any parking (row 3); dropping makes it reachable
  from outside the request. So "begin, body, commit" as three operations
  is the wrong shape for anything that must be closed; the scope has to
  be one thing the runner knows about, which is concurrency.md §4's
  position, and this is the evidence for it.
- **"Dropped" and "answered with a failure" fail in opposite ways.**
  Dropped: none of the request's code runs, so it can't tidy up. Failure:
  its code runs, so it can refuse to stop. Python's asyncio is the second
  kind ("the task receives the request as an `asyncio.CancelledError`
  exception raised inside its coroutine") **[web]**; Rust is between the
  two: "cancellation is performed by dropping a future", and types "can
  implement `Drop` to cleanup background resources" **[web]**, a hook
  Stitchwort values don't have.
- **Resuming twice is allowed everywhere.** OCaml 5 forbids it at run
  time ("attempting to use a continuation more than once raises a
  `Continuation_already_resumed` exception", word for word) **[web]**.
  Here the same freedom gives the every-order test (§4) and the
  double commit. A real runner would hold each parked request in one
  place and answer it once; that is a property of the runner's code, not
  something a type enforces today.

## 4. Shared state, and a test that tries every order

[race.sw](parking/race.sw). One seat, two requests:

```
def careless (): {Host} Text :=
  let _ := Host.quote 1
  if Host.seatsLeft () == 0 then "full"
  else
    Host.take ()
    "booked"

def careful (): {Host} Text :=
  let _ := Host.quote 1
  if Host.takeIfLeft () then "booked" else "full"
```

```
def everyOrder: Nat → List Nat → List (Parked a) → Hall → List Run
  | 0, order, _, hall => [{ order = order.reverse, hall }]
  | Succ steps, order, requests, hall => match waiting requests 0 with
    | [] => [{ order = order.reverse, hall }]
    | indexes =>
      indexes.flatMap (index =>
        let (moved, after) := moveAt requests index hall
        everyOrder steps [index, ..order] moved after)
```

**[run]**:

- One after the other (`[0, 0, 0, 1, 1]`), the careless pair sell one
  seat: the ordinary test passes.
- Over every order, 12 of the careless pair's 20 oversell, and the test
  names the first: `[0, 0, 1, 1, 0, 1]` (both ask how many are left before
  either takes). Three careless requests: 1,008 of 1,152.
- The careful pair never oversell, in all 6 orders (90 for three).
- The search is a total function: structural on the step count, each
  parked request resumed once per branch of the search. No clock, no
  seed, no reruns; the same answer every time.

Two things to hold against it. **The count grows fast**: for requests of
3 operations, 20 orders for two, 1,680 for three, 369,600 for four; the
last didn't finish in 100 s under `eval` **[run]**. Tools that do this
for threads prune orders that can't differ: Loom "runs a test many times,
permuting the possible concurrent executions" and "uses state reduction
techniques to avoid combinatorial explosion" **[web]**. Here that would
mean not branching on operations that don't touch what is shared (a
`quote`), which concurrency.md §3.1's two lemmas are the start of
**[guess]**. And **the test only sees operations**: the scheduler's
answers are single steps, so a race inside one answer can't exist in the
model and can't be found by it. That is honest for one event loop, and
for workers whose shared things are a database with the same operations;
it would not be for threads sharing memory.

The types say nothing about any of this. `careless` and `careful` have
the same type, `() → {Host} Text`.

## 5. What the types allow and refuse; size and depth

**Refused [run]:**

- **A `Partial` request can't be parked.** A handler may wrap code that
  might not finish (`alone` in [never.sw](parking/never.sw); the handler's
  result is then `Partial` too). But to keep the rest of it, the queue
  needs a field `rest: Nat → {Partial} Parked a`, which is `E-POSITIVITY`
  ("has `Parked` inside `Effect.Delay`, which is a definition, not a data
  type"); and wrapping `resume` as a pure function is `E-PARTIAL`, even
  when the scheduler itself is `Partial`. Hiding the recursion behind a
  type parameter is refused the same way. I found no way round in the
  library (no "run this for N steps" for `Partial` code).
- A continuation with any ability left in it, and a handler for two
  abilities (concurrency.md §1.1 **[read]**; met again here, hence
  `Host`).

**Allowed, and worth knowing [run]:** resuming twice or never; a parked
request compared, copied and put in two queues; an operation answered
with the wrong request's data (nothing ties an answer to who asked).

**A handler that never returns.** With requests total, the only code
that can fail to finish is a `Partial` scheduler loop (concurrency's
`drain`, "repeat until nothing waits"), and that one always finishes in
fact, because total requests each ask finitely many things; the checker
just isn't told why. A scheduler given a schedule or a step count is
total. A handler clause that drops a `Partial` request at an operation
ends at once, whatever loop the request was in (never.sw's second test).
A request that loops *between* operations is the case no handler can
help with: the handler isn't running. With parking in a handler that
case can't be written; with `Partial` requests allowed by some other
means, it is the "one request stalls its worker" case of concurrency.md
§4.

**Size and depth [run].** `layered-parked.sw` built with `build --native
--optimize`, `/usr/bin/time -l`, one run each on a busy machine. `COUNT`
bookings are all parked at their quote before any is answered; a round
then answers each once (quote answered, runs to `insert`, parks again).

| Parked at once | Instructions, park only | Instructions, park and one round | Peak memory, park only | and one round |
|---|---|---|---|---|
| 0 | 23.7 M | | 1.95 MB | |
| 1 | 21.5 M | 21.0 M | 2.00 MB | 2.02 MB |
| 100 | 27.9 M | 33.2 M | 2.56 MB | 2.64 MB |
| 10,000 | 731 M | 1,269 M | 59.6 MB | 69.0 MB |

So, from the 10,000 row less start-up (start-up itself varies by about 2
M between runs, which swamps the 1-request row):

- about **71,000 instructions** to build a request, run the controller
  to its quote (authenticate, parse the body, check the weight) and park
  it; about **54,000** to answer the quote, run to the next operation and
  park again;
- about **5.8 KB** held per parked request, including the request itself;
  6.7 KB at its second park;
- these are 35 to 45 times the instructions and 6 times the memory of
  concurrency.md's toy figures (1,500 instructions, 1 KB), and its explanation fits: about 7,000 instructions
  and 1.1 KB for each handler an operation passes, and here there are
  five **[read]**. Parking itself is a small part.

Depth: a parked request holds no machine stack, only linked values, at
about 64 bytes for each call waiting above the operation (concurrency.md
§1.2 **[read]**). The scheduler's own recursion is one frame per request
in a round: 200,000 requests in one round ran in 408 MB with no stack
error **[run]** (of those, 30,000 were parked and 170,000 answered 422,
since the measuring program makes request *n* weigh *n* grams).

## 6. The same program in the other shapes

None of this was run: Stitchwort has no threads. The sketches are
**[guess]**; what other languages do is **[web]**.

**The service code is the same in all three.** `ParcelService.book` and
the controller don't mention waiting. The difference is all in what
stands under `Courier.quote`, in `main`, and in what the shared `World`
is.

| | Parked in a handler (an event loop) | A thread per request, sharing memory | A worker per request, sharing nothing |
|---|---|---|---|
| Under `Courier.quote` | the handler keeps the rest of the request and returns to its loop | the thread blocks in the call; the system or a runtime scheduler runs another | the worker blocks; others carry on |
| `main` | `Http.serve` is a loop over a table of parked values | `accept`, then start a thread on `serve tokens request` | `accept`, then hand the request to a worker |
| Shared `World` | the scheduler's own variable; each operation one step | memory behind a lock, or an atomic value | lives in one owner (a process, the database); workers send it messages |
| Where two requests can interleave | at operations only | at any read or write of shared memory | at messages to the owner |
| The last-seat race | present (§4) | present, and so are races on the data itself | present, at the owner's messages |
| Trying every order in a test | a total function over values (§4) | needs a controlled scheduler for the test, as Loom is for Rust **[web]** | a model of the message orders; in Stitchwort it would be this same scheduler **[guess]** |
| A request that computes without asking | stalls every other request on the loop | is preempted, or occupies one core | occupies one worker |
| Stopping a request from outside | drop the value (if it is parked) | must be asked to stop, in most languages (concurrency.md §4 **[read]**) | kill the worker: its memory goes with it |
| A request that fails badly (out of memory, steps) | takes the loop down unless the runtime contains it | takes the process down unless contained | takes one worker |
| Stitchwort's runtime | plain reference counts, as today | every count thread-safe, or values marked when shared; in-place update needs a thread-aware "unique" test **[read]** | plain counts per worker; values copied across |
| Memory per waiting request | 1 to 6 KB here **[run]** | a stack each | a heap each |

What other systems say about their own shape **[web]**:

- **Thread per request.** Go's `net/http` serves each connection on its
  own goroutine (the package's `Serve` documentation: "creating a new
  service goroutine for each"; taken from a summary, wording not
  confirmed). Java's virtual threads exist for this style: they "can
  significantly improve the throughput—not the latency—of servers written
  in the thread-per-request style" (word for word, Oracle's guide; the JEP
  page refused the fetch). The same guide advises care with thread-local
  variables and discusses `synchronized` pinning; the shared-memory rules
  are unchanged by virtual threads.
- **Sharing nothing.** Erlang: "threads of execution in Erlang share no
  data, that is why they are called processes" (word for word); a
  terminating process emits "exit signals to all linked processes, which
  can terminate as well or handle the exit in some way" (word for word).
  That is the "kill it from outside, and its dependants hear about it"
  that parking lacks. Node's workers are a weaker version: they "can
  share memory … by transferring `ArrayBuffer` instances or sharing
  `SharedArrayBuffer` instances" (word for word), and otherwise messages
  are copied (from a summary).
- **An event loop.** Python's asyncio shows two of §3's hazards as
  documented behaviour: a task must be kept referenced "to avoid a task
  disappearing mid-execution", and cancellation is an exception "raised
  at the `await` where the task is suspended" (both word for word), which
  the task may catch. OCaml's handlers, the nearest relative of this
  experiment, require that "every continuation must be eventually either
  continued or discontinued" (word for word), so that resources are
  freed: its answer to §3's first silent failure is a duty on the
  programmer, ours would have to be the runner's table.

**What each makes hard, from this evidence:**

- *Parking in a handler:* anything that must happen when a request stops
  early (§3); a request that computes for a long time or might not finish
  (§5); using more than one core (needs workers as well). Easy: tests,
  determinism, the runtime as it is, low memory per waiting request.
- *Threads sharing memory:* the runtime (every value's count), reasoning
  (interleaving anywhere), tests (no values to replay). Easy: a blocking
  call just blocks; long computations don't stall others; cores.
- *Workers sharing nothing:* shared state must be designed as a service;
  cost per request is a whole heap, or requests queue for a pool; two
  calls at once inside one request needs something more. Easy: the
  runtime as it is, isolation, killing, cores.

The shapes also combine (parked requests on several workers is
concurrency.md's recommendation). This experiment says nothing about
whether that is the right end, only what the parked part is like.

## 7. What the runtime would have to provide that a handler can't

1. **Waiting.** This scheduler answers every operation itself. To wait
   for a courier it needs `IO` to start a call without waiting for the
   answer and to wait for whichever outstanding call finishes next
   (concurrency.md §7.3 **[read]**). Everything else in this list could
   in principle stay library code.
2. **Parking code that might not finish.** Refused by the types today
   (§5). Either the positivity check learns that `Effect.Delay` only
   stores its result, or parking such requests is the runtime's
   **[guess]**.
3. **Stopping or bounding a request between operations.** A handler runs
   only when an operation reaches it. A step budget per request, returned
   as a value when it runs out, has to come from underneath
   (concurrency.md §4 **[read]**).
4. **Closing what a dropped request held.** A handler can close only what
   passed through it as an operation (§3). Nothing runs when a parked
   value's last reference goes. Either every resource is a scope the
   runner answers, or values get something like a destructor.
5. **"Answered once."** Not enforceable in the language today (§3). The
   runner can be written to do it; a linear type would state it
   **[guess]**.
6. **Containing a resource error to one request**, and more than one
   core (concurrency.md §5 **[read]**).

## 8. What surprised me

- `layered.sw` went under the scheduler at the first attempt. The
  schedules I wrote by hand were the fragile part: the first one for
  scopes.sw was wrong until I counted operations (a booking is three
  moves, a payment with two scopes is seven), and the measuring program
  silently parked only 30,000 of 200,000 requests because the rest
  failed validation. Writing interleaving tests by listing indices is
  error-prone;
  `everyOrder` is the form to reach for, with a property instead of an
  expected order.
- The every-order search is ten lines *because* continuations can be
  resumed more than once: the property that makes "committed twice"
  possible is the one that makes the test tool nearly free.
- `Partial` requests can be handled but not parked. I expected `Partial`
  to cost a `Partial` scheduler, not to be refused outright.
- The log scope not closing isn't new with parking: a handled `Throw`
  skips it today. The language has no way to say "and afterwards,
  whatever happens".
- Cost: the real controller is 35 times the toy's instructions per park, all of it
  handlers. The parking mechanism is not where the time goes.

## 9. For and against, in one place

**For parking in a handler:** runs today with no compiler change; the
service is untouched; tests are deterministic, total, and can be
exhaustive for small cases; a waiting request is small; dropping is
instant and can't be resisted.

**Against it:** four silent failures (§0), none caught by a type; no
`Partial` requests; no help for a request that computes without asking;
one core; a per-operation cost that today grows with every handler in
the service's layers.

**For threads sharing memory:** the familiar model (Matt's first of the
two); blocking calls and long computations need nothing special; cores.
**Against:** the runtime's reference counts and in-place updates
**[read]**; interleaving at every shared access; exhaustive tests need a
special scheduler.

**For workers sharing nothing:** today's runtime; isolation and killing;
cores. **Against:** a heap or a queue place per request; shared state as
a separate service; doesn't by itself give two calls at once or a time
limit inside a request **[read]**.

## 10. Still unknown

- **Real waiting.** Every "wait" here was answered by the scheduler in
  the same step. Nothing was measured with a socket or a timer.
- **Whether the positivity refusal for `Partial` continuations is
  essential** or an accident of how `Effect.Delay` is defined. A kernel
  question; not looked into.
- **Cost after handler removal.** The 54,000 to 71,000 instructions
  should fall when the compiler removes `calling` and the adapters
  (handler-removal.md); whether a parking operation inside removed
  handlers can still be captured is concurrency.md §10's open point, and
  still open.
- **Calls as data** (`Wait.on: Call → Answer`) against one constructor
  per operation (§2): only the second was written. With many abilities
  the second means the framework's `Parked` type lists every operation
  of every provider.
- **Pruning the every-order search** so that four or five requests are
  practical, and whether a proof ("these operations commute") can drive
  it.
- **Timers.** The brief's "a timer" was not modelled separately: a timer
  here is one more operation the scheduler answers when it chooses, so
  it adds orders, not mechanism **[guess]**.
- **Thread and worker shapes** are sketches. No Stitchwort program was
  run on two threads or two workers, so their memory and start-up costs
  are concurrency.md's floors, not measurements.
- Figures are one run each on a busy machine; instruction counts are
  steady to about 2 M per run, so the 1 and 100 rows say little.

## 11. Questions for Matt

None. The findings feed the choice between the shapes, which stays
open; no next step depends on an answer now.

Sources: Go [net/http](https://pkg.go.dev/net/http); Java [virtual
threads](https://docs.oracle.com/en/java/javase/21/core/virtual-threads.html);
Loom [README](https://raw.githubusercontent.com/tokio-rs/loom/master/README.md);
Erlang [concurrent programming](https://www.erlang.org/doc/system/conc_prog.html),
[processes](https://www.erlang.org/doc/system/ref_man_processes.html);
Node [worker threads](https://nodejs.org/api/worker_threads.html); OCaml
[effect handlers](https://ocaml.org/manual/5.3/effects.html); Python
[asyncio tasks](https://docs.python.org/3/library/asyncio-task.html);
Tokio [select, "Cancellation"](https://tokio.rs/tokio/tutorial/select).
