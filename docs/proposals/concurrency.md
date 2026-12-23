# Concurrency: many requests at once in a Stitchwort service (SW-7617)

23 December 2026, Fable, a paper lane with four experiments. It follows
[microservices.md](microservices.md) §4.2 and §6.3 and
[host-abilities.md](host-abilities.md) §4.3 to §4.6, and Matt's yes to this
paper (D4172). The target is
[microservices/layered.sw](microservices/layered.sw). Nothing here is
built; the experiments in [concurrency/](concurrency/) check and pass their
tests with today's compiler.

**Read with [first-service.md](first-service.md)** (SW-7711, 23 Dec 2026),
which set the service papers side by side. Where they differed, the first
version takes one spelling; these are the orchestrator's choices for the first
version, easy to change, and not decisions of Matt's. Whether logging and
sign-in belong to the framework is undecided (D4181). In §0 and §2.1, `main`
is `{IO, Fail, Partial}`, not `{IO}`: the loop doesn't end and a port in use
has to stop it. `Http.serve`'s handler row is open, `{Throw ApiError, Fail |
e}`, so `Task` would be one more ability in it and not part of a fixed list. A
handler's row has no `Partial` (parking-experiment.md's limit), and the first
version keeps it that way. On §7.3: the first server reads with blocking host
calls under a time limit, one connection at a time; `IO.start`, `IO.next` and
`IO.abandon`, or http.md's `Net.await`, replace the loop when this paper's
question is decided, and no service changes, since handlers never touch a
socket.

Each fact is marked: **[run]** measured or run for this paper, **[read]**
read in this repo, **[web]** looked up (sources in §9), **[guess]** an
estimate.

## 0. The page that stands alone

**The problem.** A service spends most of its time waiting: for the
database, for the courier's price. Today a Stitchwort program does one
thing at a time, so one slow courier call holds up every other customer.
A real service also needs a time limit on each request, needs to stop work
nobody is waiting for any more, and sometimes wants to ask two services at
once instead of one after the other.

**What you'd write.** Almost nothing new. A request is handled as if it
were the only one: `ParcelService.book` stays as it is, line for line. Two
things are added where you want them:

```
let (pence, tax) := Task.both (() => Courier.quote (postcode, weight)) (() => Tax.rate postcode)
```

```
match Task.within (Seconds 2) (() => ParcelService.book user booking) with
  | Some booked => …
  | None => throw tooSlow
```

A test says which call is answered first and what the clock reads, so it
gives the same result every run.

**The recommendation.** Requests that wait are *parked*: when a request
asks the courier, the framework's runner (`Http.serve`, itself a
Stitchwort handler that turns the service's abilities into `IO`, D4166)
keeps "the rest of this request" as a value and gets on with another
request, on one thread. `main` is `{IO}` and nothing more. Stitchwort already
compiles abilities that way, and the experiment shows it works today,
written in Stitchwort itself with no compiler change:

- parking a request and picking it up again costs about 1,500 machine
  instructions, well under a millionth of a second, on top of the 3,900
  an operation costs anyway **[run]**;
- a parked request holds about 1 KB, so 100,000 waiting requests fit in
  100 MB **[run]**;
- it doesn't get dearer the deeper in the code the request is waiting
  **[run]**.

Later, to use every core, the same program runs as several *workers*,
each a separate copy that shares no memory with the others. There are
never threads sharing values. That keeps today's fast memory management,
and it keeps the rule that makes services easy to reason about: requests
that share nothing give the same answers whatever order they run in. The
experiment tests that rule and proves its first step.

This changes the order I leaned to in microservices.md (workers first,
parking second). Workers alone can't ask two services at once or stop a
request that has run out of time; parking does both, costs little, and is
what the tests need. Workers then add cores without changing any program.

**Three rules do the rest**, and each is a choice (§9):

1. A branch of `Task.both` gets its own copy of everything the request
   had set up: its error handlers, its settings. A failure in one branch
   ends the request through the request's own error handling, and the
   other branch is dropped **[run]**.
2. Work that is cancelled simply never continues. None of its code runs
   again, so it can't ignore the cancellation or hang while tidying up.
   Connections and transactions are released by the runner, which knows
   what each request holds.
3. Anything two requests share (a cache, a rate limit, the database) is
   reached by asking the runner for it, one answer at a time. There is
   no shared variable to get wrong.

**What it costs.** About 12 to 20 hours of agent time in five stages
**[guess]**, the first (the library and tests, no runtime change) about 2
hours. Because the scheduler is library code, the runtime's part is
small: `IO` must be able to start a call without waiting for it, wait for
whichever finishes next, and run a piece of work under a step budget
(§7.3). One request that computes for a long time without waiting holds up
the others on its worker until its step budget ends it; several workers
limit the damage, as in Node, and we don't interrupt running code as Go
and Erlang do. The experiment also found what an operation costs today
when it passes *through* a handler on its way out: about 7,000
instructions per handler, parked or not **[run]**. That, not parking, is
where a service's time would go, and it is what the handler-removal work
already under way reduces.

## 1. The experiment

Four files in [concurrency/](concurrency/), each checking today with its
tests passing **[run]**:

| File | What it is | Tests |
|---|---|---|
| [scheduler.sw](concurrency/scheduler.sw) | the scheduler of microservices.md §6.3: requests run to `Courier.quote`, the rest of each is kept in a queue, and they are resumed in another order each round | 1 |
| [cost.sw](concurrency/cost.sw) | the same, built natively and measured | 1 |
| [interleaving.sw](concurrency/interleaving.sw) | a scheduler driven by a schedule (which request moves next): private state, shared state, resuming twice, never, and with a failure; two lemmas | 6 |
| [both.sw](concurrency/both.sw) | two calls at once under a `Throw` handler and a `State` handler | 3 |

### 1.1 Does it type-check?

Yes, in a page, with three limits found on the way.

```
type Parked (a: Type): Type =
  | Done (result: a)
  | Waiting (grams: Nat) (rest: Nat → Parked a)

def start (request: () → {Courier} a): Parked a :=
  handle request() with
    | return result => Done result
    | Courier.quote grams, resume => Waiting grams (answer => resume answer)
```

A parked request is an ordinary value in an ordinary `List`. One round of
the scheduler is a total function by structural recursion; only "repeat
until nothing waits" is `Partial`, and a scheduler given a schedule
(`runIn` in interleaving.sw) is total throughout. There is no one-shot
limit: `rest` is a function and can be applied any number of times.

The limits **[run]**:

- **The continuation in the queue must be pure.** `rest: Nat → {e} Parked
  e a` is refused: `E-POSITIVITY`, "field `rest` has `Parked` inside
  `Effect.CompIn`, which is a definition, not a data type". So every
  ability a request uses must be handled *inside* the request before the
  scheduler sees it, and a handler *outside* the scheduler (a `State`
  shared by all requests) can't be written. That turns out to be the
  right rule anyway (§3.2), but here it is an accident of the positivity
  check, and worth a ticket (§8).
- **A handler handles one ability** (`E-ABILITY`). A scheduler that parks
  at `Courier.quote` and at `Tickets.next` can't be one `handle`, and two
  nested handlers bring back the effectful continuation above. So
  everything that parks goes through one ability (`Host` in
  interleaving.sw). That matches host-abilities.md, where every outside
  operation is one kind of message.
- **`resume` isn't quite a function to a value.** It has the type `Nat →
  Comp NoOp NoRes (Parked a)` and must be wrapped, `answer => resume
  answer`, to be stored as `Nat → Parked a`.

### 1.2 What does parking cost?

`cost.sw` built with `build --native --optimize`, counted with
`/usr/bin/time -l` (instructions retired; the machine was busy, so the
times are rough and the instruction counts are the figures to trust). Each
row is a million operations, parked or run straight through (the handler
resumes at once), with startup (23.1 M instructions) taken off **[run]**:

| Requests parked at once | Straight, per operation | Parked, per operation | Extra | Memory per parked request |
|---|---|---|---|---|
| 10 | 3,940 instr, 0.26 µs | 5,500 instr, 0.36 µs | 1,560 | too small to see |
| 1,000 | 3,940 instr, 0.24 µs | 5,470 instr, 0.38 µs | 1,530 | 1.0 KB |
| 100,000 | 4,100 instr, 0.25 µs | 5,770 instr, 0.59 µs | 1,670 | 1.0 KB (100 MB in all) |

So parking and resuming costs about 1,500 instructions, a quarter of a
microsecond when 100,000 are parked and memory is cold, and doesn't grow
with the number parked. By microservices.md §6.3's own test ("if parking
costs microseconds, model C is mostly host plumbing"), it is host
plumbing.

**Depth of calls** between the request and the operation (1,000 parked):

| Calls waiting above the operation | Extra per park | Memory per parked request |
|---|---|---|
| 0 | 1,530 | 1.0 KB |
| 10 | 1,550 | 1.7 KB |
| 100 | 1,690 | 7.4 KB |
| 1,000 | 2,720 | 65 KB |

Under 2 instructions per waiting call: the rest of the computation is
already held as linked values, not copied from a stack. Memory is about
64 bytes per waiting call.

**Depth of handlers** between the request and the scheduler (`State`
handlers, 1,000 parked):

| Handlers passed through | Straight, per operation | Parked, extra | Memory per parked request |
|---|---|---|---|
| 0 | 3,920 | 1,530 | 1.0 KB |
| 1 | 11,040 | 1,580 | 2.1 KB |
| 10 | 72,700 | 1,880 | 11.8 KB |
| 100 | 698,000 | 19,200 | 108 KB |

This is the finding that matters for speed, and it isn't about parking:
**an operation costs about 7,000 instructions for every handler it passes
on the way to its own, whether it is parked or not**, and about 1.1 KB of
a parked request's memory. `layered.sw`'s `Courier.quote` passes `calling`
and `serve`'s `Throw` handlers and, in tests, the fakes: three to five
handlers, so 25,000 to 40,000 instructions per call. The cause **[read]**:
an operation reaching a handler captures the frames above it
(`run::Capture`, a vector of frames per handler). Handler removal
([handler-removal.md](handler-removal.md)) takes away exactly the
handlers the compiler can see, such as `calling`.

A program that does nothing starts in 23.1 M instructions with 3.1 MB
resident **[run]**: a floor for what a worker costs, not a measurement of
one, since a real service evaluates its constants too.

### 1.3 What does state see?

From interleaving.sw's tests **[run]**:

- **State inside a request is its own.** `book` keeps a running total in
  `State.eval` inside the request. Three requests interleaved in the order
  `[0, 1, 2, 2, 1, 0]` each see only their own total: the handler's state
  is part of the parked value.
- **State outside the scheduler can't be written** (§1.1), so the only
  thing requests share is what the scheduler itself answers. The `ticket`
  operation draws from a counter the scheduler holds, and there the order
  shows: schedules `[0, 1, 0, 1]` and `[0, 1, 1, 0]` give the two requests
  tickets `0, 1` and `1, 0`.
- **Requests that share nothing give the same answers in every order**:
  tested for three schedules, and its first step proved (§3.1).

### 1.4 Resumed twice, never, or with a failure

**[run]**, all in interleaving.sw and both.sw:

- **Twice.** A parked request answered with 1 and again with 50 runs
  twice, each from where it stopped with the state it had then: results 12
  and 61. Nothing crashes and nothing is corrupted, because the parked
  request is an immutable value. OCaml 5 raises
  `Continuation_already_resumed` here **[web]**.
- **Never.** A request the schedule doesn't come back to is dropped: its
  answer is `None`, the rest of it never runs, and its memory goes when
  the last reference to it does. OCaml leaks the fiber and what it held
  unless the continuation is explicitly discontinued **[web]**.
- **With a failure.** If the operation's answer type has a failure
  (`Result Nat Text`), answering `Err "cancelled"` runs the request's own
  handling of it: "released the connection: cancelled".
- **Twice, on purpose: that is `both`.** both.sw makes "two calls at once"
  out of resuming twice. `both first second` performs `fork`; the
  scheduler runs the rest of the request once as each branch, until each
  hands in its result, then a third time with both results. The trace
  shows both calls out before either is answered (`quote asked, tax asked,
  tax answered, quote answered`). Each branch has every handler the
  request had, as its own copy: a `Throw` raised in one branch is caught
  by the request's own handler and becomes the request's answer; a `State`
  changed inside a branch is unchanged after the join ("calls counted 0").

## 2. What people would write

All of this section is the proposed end state, not checked, except where
it repeats layered.sw.

### 2.1 A service that needs nothing new

`ParcelService.book`, `ParcelController.book`, `routes` and `serve` in
layered.sw are unchanged. Each request is written as if alone, and stays
correct when thousands are parked, because a parked request carries its
own handlers and state (§1.3). The one change is at the bottom. `main` is
`{IO}` only (D4166, Matt, 23 Dec 2026): `Http.serve` is the framework's
runner, an ordinary function that takes the program in its own abilities
and handles them into `IO`. The scheduler is inside it.

```
def respond (request: Request): {Sql, Http.Client, Log, Task} Response :=
  withPostgres (() => withCourier (() => serve tokens request))

def main(): {IO} () := Http.serve (port := 8080) (requestBudget := Steps 50000000) respond
```

`Http.serve: … → (Request → {Sql, Http.Client, Log, Clock, Task} Response)
→ {IO} ()` names the abilities the runner knows how to turn into `IO`.
The function is run once per request, so no handler of the program's
wraps more than one request (§3.2).

### 2.2 Two calls at once

```
let (quote, rate) := Task.both (() => Courier.quote (booking.postcode, weight)) (() => Tax.rate booking.postcode)
```

The whole function is in §7.1.
`Task.both` takes both computations and gives both results; there is no
handle to forget. `Task.all` takes a list, `Task.first` gives whichever
finishes first and drops the other. The branches may use any ability the
request can (`Courier`, `Tax`, `Throw`), because each runs as a copy of
the request (§1.4).

### 2.3 A time limit

```
def ParcelController.book (tokens: Map Text UserId) (request: Request): … Response :=
  let user := authenticate tokens request
  let booking := …
  match Task.within (Seconds 2) (() => calling (() => ParcelService.book user booking)) with
    | Some (id, pence) => { status = 201, body = … }
    | None => throw tooSlow
```

`within` is `first` against a timer. When time runs out the work inside is
dropped where it waits (§4), and the caller decides what a late answer
means. A limit for every request is an argument of `serve`.

### 2.4 A background job

```
Log.info ("parcel booked", …)
Task.afterwards (() => Mailer.send (confirmation user id))
(id, pence)
```

The job belongs to the server, not the request: it starts when the
request has answered, and the server waits for such jobs (up to a limit)
when it shuts down. It may use the runner's abilities only, since the
request's handlers are gone by then; the type says so. A job that must survive a
crash is a row in the database, not this.

### 2.5 The tests

The fakes become a simulated `IO`: each is a function from the world and a
call to the new world and an answer, and the test says in what order
waiting calls are answered and what the clock reads.

```
test "the tax office is slow: both are asked, and the booking still succeeds" :=
  Task.simulate world (answerOrder := [Tax, Courier]) (() => serve tokens (post "s3cret" (parcelTo "EH1 1AA" 1200)))
    |> .response.status == 201

test "the courier takes three seconds: the request gives up at two" :=
  Task.simulate (world.delaying Courier (Seconds 3)) (() => serve tokens (post "s3cret" (parcelTo "EH1 1AA" 1200)))
    |> (run => run.response.status == 504 ∧ run.clock == Seconds 2 ∧ run.world.parcels == [])

test "two bookings at once get different ids, in every order" :=
  Task.everyOrder world [post "s3cret" a, post "hunter2" b] (runs => runs.all (run => run.ids.isDistinct))
```

No test sleeps, and time is a number the simulation holds. `everyOrder`
tries each interleaving of the shared calls (small tests), and `seeded`
picks orders from a seed that a failure prints (large ones). This is
deterministic simulation, as FoundationDB, TigerBeetle and Tokio's
`turmoil` do it **[web]**, and it comes almost free here because a parked
request is a value and every source of disorder is an operation.

## 3. Meaning and proof

### 3.1 The law for requests that share nothing

Stated for interleaving.sw's scheduler: for requests that perform only
`quote`, and any two schedules in which each request appears often enough
to finish, `runIn` gives the same answers, namely each request run alone.

The scheduler's state is a list of parked values and a counter. The proof
is an induction on the schedule with two facts about one step, both proved
by `byComputing` today **[run]**:

```
theorem quoteKeepsCounter (grams: Nat) (rest: Result Nat Text → Parked a) (counter: Nat):
    (move (AtQuote grams rest) counter).snd = counter

theorem quoteIgnoresCounter (grams: Nat) (rest: Result Nat Text → Parked a) (one: Nat) (other: Nat):
    (move (AtQuote grams rest) one).fst = (move (AtQuote grams rest) other).fst
```

From them: moving request `i` changes only position `i`, so the final
value at `i` depends only on how many times `i` appears. I didn't prove
the whole law (an hour for a proof lane **[guess]**); the scheduler is
total and structural, so nothing about it is unusual. The law is about the
*model* scheduler. With the scheduler inside the runner (D4166), the
runner's loop is the same Stitchwort code with `IO` between the steps, so
the proof is about nearly the code that runs; what stays unproved is that
`IO` answers honestly.

### 3.2 Shared things

A cache, a rate limit and the database break the law, as they should:
"book the last seat" must depend on who came first. The design question is
only where sharing may enter. The experiment's answer, which I'd keep as
the rule: **requests share only what the scheduler answers.** No handler
wraps more than one request, so there is no shared variable; a cache or a
rate limit is an ability of the runner's (`Cache.get`, `Limit.take`) whose
state the runner's loop holds, as the experiment's ticket counter is held,
and each answer is one indivisible step.

Then the law weakens in a stated way: the outcome is that of *some* order
of the shared operations, and requests are still independent between
them. Check-then-act across two operations (`get`, then `put`) is the
remaining race, the same one Swift found with actors, whose state "can
change across an await" **[web]**. The answers are the database's
(a transaction, a unique key) or one operation that does both
(`Limit.take`, `Cache.getOrCompute`). `Task.everyOrder` finds such races
in tests.

### 3.3 Structured scopes

A child can't outlive its parent by construction, and no type is needed.
`both`, `all`, `first` and `within` take the computations and return only
when each has finished or been dropped; there is no `fork` that returns a
handle, so nothing can be kept past the scope. This is Trio's nursery
argument **[web]** with the nursery left implicit. The one unstructured
thing is `Task.afterwards`, whose parent is the server, and whose type
allows the runner's abilities only.

What a type *could* add later is "this handle doesn't leave this scope" (a
transaction used after `Sql.transaction` returns). Today that is a
run-time error from the provider. It's a separate design (regions or
rank-2 types) and nothing here depends on it.

### 3.4 Where disorder enters

In exactly four places, each an operation: which waiting call is answered
first; the clock; which worker gets a request; and what other services
do. The first two are the simulation's in tests. The third doesn't
show, because workers share nothing in the program. Nothing else is
nondeterministic: there is no preemption inside a worker, so between two
operations a request runs alone.

## 4. Cancelling and time limits

**A cancelled computation is dropped, not resumed with a failure.** Both
work today (§1.4). Dropped is the better end state:

- No code of the cancelled work runs again, so it can't catch the
  cancellation and carry on, wait again while cleaning up, or run away.
  Kotlin's cancellation is an exception, and `runCatching` swallowing it
  is an open issue since 2020; Go's needs every function to pass and watch
  a `Context`; Swift's and Lean's are flags that code must poll **[web]**.
  All four are cooperative because their tasks are running code. Ours is
  a value at rest.
- `Fail` and `Throw` see nothing. Cancellation isn't an error a handler
  can catch, and no operation needs a failure case added to its answer
  just to be cancellable.
- Dropping is what reference counts are good at. The parked value's last
  reference goes, and everything only it held goes with it, at once, in a
  known order.

**What runs on the way out** is the runner's, not the program's.
Lifetimes are scopes (microservices.md §4.2): `Sql.transaction (() => …)`
is an operation the runner answers by beginning a transaction and noting
it against the request; when the scope ends it commits, and if the request
is dropped inside, the runner rolls back what it noted. A connection goes
back to its pool the same way. The runner is ordinary code, so this is a
table of "what request 17 holds" in its loop. From `IO` it needs one
thing: a way to abandon a call in flight (§7.3).

Cleanup that is business logic ("refund the charge if we gave up") is
written by the caller, after `within` returns `None`: the parent
compensates for the child, with the child gone.

**In a branch of `both`:** if one branch ends the request (a `Throw`), the
other is dropped the same way **[run]**.

**A computation that never performs an operation** can't be parked: pure
code runs as native code on the native stack, and only an operation
produces "the rest" as a value **[read: `native_abi.rs`]**. It is already
counted: compiled code counts steps against a limit and unwinds cleanly
when it's reached **[read]**. So each request gets a step budget
(`requestBudget`); exceeding it ends that request with a 500 and nothing
else. Until then, the other requests on that worker wait: with a budget of
50 M steps that is some tens of milliseconds **[guess]**. That is Node's
position ("the fair treatment of clients is the responsibility of your
application") with a hard ceiling Node lacks **[web]**. Go added
interruption of running loops in 1.14, and Erlang switches processes every
4,000 reductions **[web]**; both need to stop running code at arbitrary
points, which for us means a second compilation scheme for pure code. I'd
not build that: the budget bounds the harm, workers divide it, and a
service that computes for seconds per request wants a worker pool for that
work anyway. What must change is that running out of steps ends *one
request*, not the run: the runner needs to run a step of a request under
a budget and get "it ran out" back as a value (§7.3).

## 5. The runtime

- **Reference counts stay plain.** `Value` holds `Rc`, not `Arc`
  **[read: `crates/rt/src/value.rs`]**, and native code reads the counts
  directly. One thread per worker touches a worker's values, so nothing
  changes, and in-place update of unique values stays sound. Lean marks
  values shared when they cross threads and pays for a walk at task
  creation; its paper gives 1.89 against 1.24 (geometric means against
  its baseline) with atomic counts everywhere; Roc, which had plain
  counts, proposed atomic by default in 2025 "in the name of starting
  simple and correct" **[web]**. We avoid the question as long as values
  never cross threads, which is what workers guarantee.
- **How a pending computation is held.** Effectful code is compiled to
  computations that the runner steps from the top of the stack; "nothing
  nests" **[read]**. An operation reaching its handler captures the frames
  between as a value (`run::Capture`). The scheduler is a handler in the
  framework's runner that keeps those values in a table by call number
  (D4166), as scheduler.sw does. No stack switching, no separate stacks,
  no assembly, and no scheduler in the runtime.
- **Which operations can be parked.** Those the runner's handler keeps:
  the framework's abilities that wait (`Sql`, `Http.Client`, `Clock.sleep`,
  `Task`). Since a handler handles one ability and the kept continuation
  must be pure (§1.1), the framework's adapters turn each into one
  ability of calls-as-data inside the request (`Wait.on: Call → Answer`),
  and the runner's handler parks at that one. Handler removal compiles a
  handler away where the compiler sees it meet its computation, and falls
  back to today's runtime for "a handler that resumes later" **[read:
  handler-removal.md §0]**, which is what this handler is, so parking
  operations stay real operations. Not verified: that a function compiled
  as a twin for `Throw` still yields a capturable computation for a
  `Wait.on` inside it. The handler-removal stages should carry a test of
  exactly that.
- **Forking.** `both` resumes one capture several times **[run]**.
  Captures are reference-counted, so a branch shares the request's frames.
- **Blocking calls.** Underneath, `IO` runs a blocking call (a database
  driver) on a small pool of threads and hands the answer, which is owned
  data, back to the worker's thread when the runner next waits. Erlang's
  rule that native code must return in a millisecond, and its dirty
  schedulers **[web]**, don't reach authors.
- **Workers.** N instances of the runtime, each with its own values,
  constants and caches of globals (a constant is computed once per run,
  per instance **[read]**), each accepting on the same port. Memory per
  worker is the program's constants plus 3 MB **[run, floor only]**. What
  workers share is outside the program: the listening socket, the database pool's
  limits, a cache if there is one.
- **One request's failure contained.** Today a resource error ends the run
  **[read]**. The runner must end one request instead: drop its capture,
  answer 500, log. It can't do that in Stitchwort today, since nothing
  catches a resource error; it needs `IO.limited` (§7.3). This is needed
  by every model, including "one at a time".
- **Memory.** A request's memory is what its parked value reaches; there
  is no per-request heap to tear down. A memory budget per request would
  need allocation counting by request, which I'd leave until wanted.

## 6. The models, on the target

| Model | layered.sw and its tests | Two calls at once, time limits | Verdict |
|---|---|---|---|
| One at a time | as today | no; a limit only as a timeout on each outgoing call | the demo, and stage 1's production behaviour |
| Workers only | unchanged; one request per worker at a time | no | adds cores; not a concurrency model for waiting |
| Parked requests | unchanged, plus `Task.both` and `Task.within`; tests are simulations | yes | **the model** |
| Parked, on several workers | the same program | yes | **the end state** |
| Threads sharing values | unchanged on the surface; atomic counts or Lean's marking underneath, and in-place update needs a thread-aware "unique" test | yes | no: it costs every program, and buys shared memory, which the rule in §3.2 forbids anyway |

What others do, and regret **[web]** unless marked:

- **Erlang.** A process per activity with its own heap (327 words, 2.6
  KB), messages copied, switched every 4,000 reductions, linked so that
  failure spreads on purpose. This design is closest to it: our parked
  request is its process without a mailbox. Regrets: unbounded mailboxes
  ("all control is lost" under overload), and native functions that block
  a scheduler. We have no mailboxes; requests don't message each other.
- **Go.** Goroutines on growable stacks (2 KB to start, as of Go 1.4);
  `go f()` returns nothing, so leaks are a class of bug that Go 1.26 adds
  a profile to find. Cancellation is a `Context` argument passed by hand;
  one widely read critique calls it "a virus" (a blog post, not the Go
  team's view). Loops couldn't be interrupted until 1.14.
- **Node.** One loop, callbacks then promises. A promise can't be
  cancelled (the proposal was withdrawn), so `AbortSignal` is passed by
  hand, API by API. Blocking the loop stalls everyone. `worker_threads`
  are shared-nothing with copied messages: our workers.
- **Java.** Virtual threads park on blocking calls; "millions" per JVM.
  Structured concurrency is in its sixth preview (JEP 525, JDK 26) after
  an API redesign. Regret: `synchronized` pinned the carrier thread in JDK
  21, fixed by JEP 491.
- **Kotlin.** Scopes own children, and a failing child cancels its parent.
  Regrets: cancellation is an exception that general catch-alls swallow;
  `GlobalScope` is marked delicate because nothing can cancel it.
- **Swift.** Task groups and `async let`; "a child task does not persist
  beyond the scope in which it was created". Cancellation is a flag to
  poll. Actors are reentrant, so state changes across an `await`: the
  check-then-act race of §3.2. `Sendable` polices what crosses.
- **OCaml 5 with Eio.** Fibers are effect handlers over one-shot
  continuations: performing and handling an effect 5 ns, resuming 11 ns,
  a fiber 16 words to start (the paper's figures). Switches give
  structured lifetimes; any waiting operation can raise `Cancelled`;
  domains give cores. A dropped continuation leaks unless discontinued,
  and a finaliser to do it cost 2.1 to 4.1 times on a benchmark, so it's
  off. Our immutable captures are perhaps 30 times dearer per park (0.25
  µs against about 16 ns, different machines) and in exchange can be
  dropped, resumed twice, and reasoned about as values.
- **Koka.** Async was a library over handlers in v1; the v3 README lists
  porting it as to do and calls its parallel tasks "very basic". Perceus
  reference counting; that it marks thread-shared objects as Lean does I
  could not verify.
- **Effekt.** Promises (`promise(box { … })`, `.await`) over the Node
  backend. I found no cancellation or structured story.
- **Unison.** `Remote.fork` and `await` as an ability, STM and `TVar`
  built in. How it tests concurrent code, and whether forks are scoped, I
  could not verify.
- **Roc.** The platform owns all effects and concurrency; the language
  never spawns a thread. Counts were plain, with a 2025 proposal for
  atomic by default; its outcome I could not verify.
- **Lean.** Tasks on a thread pool; values marked shared when a task is
  created; dropping the last reference to a task cancels it, but IO tasks
  must poll `IO.checkCanceled`. A libuv-based async library has since
  been added (release notes, not read in full).

The pattern in the regrets: an unstructured `spawn` (Go, Kotlin's
`GlobalScope`, Swift's detached tasks), cancellation that code must
cooperate with (all of them), and shared memory between tasks (Swift's
actors, Java's `synchronized`). The design here has none of the three.

## 7. Recommendation

### 7.1 The end state, as code for layered.sw

```
import Std (…, Task, Duration)

ability Tax where
  rate: Text → {Tax} Result Nat Text

type ParcelError =
  | WeightRefused (grams: Nat)
  | CourierRefused (why: Text)
  | TaxUnknown (why: Text)
  | NoSuchParcel (id: ParcelId)

def ParcelService.book (user: UserId) (booking: Booking):
    {Parcels, Courier, Tax, Log, Task, Throw ParcelError} (ParcelId, Nat) :=
  let Ok weight := Fail.toResult (() => Weight.parse booking.grams) else throw (WeightRefused booking.grams)
  let (quote, rate) :=
    Task.both (() => Courier.quote (booking.postcode, weight)) (() => Tax.rate booking.postcode)
  let Ok pence := quote else throw (CourierRefused "no quote")
  let Ok percent := rate else throw (TaxUnknown booking.postcode)
  let total := pence + pence * percent / 100
  let id := Parcels.insert { owner = user, postcode = booking.postcode, weight, pence = total }
  Log.info ("parcel booked", [("id", JNumber id.value), ("pence", JNumber total)])
  (id, total)

def tooSlow: ApiError := { status = 504, code = "too_slow", message = "try again shortly", details = [] }

def ParcelController.book (tokens: Map Text UserId) (request: Request):
    {Parcels, Courier, Tax, Log, Task, Throw ApiError} Response :=
  let user := authenticate tokens request
  let booking := Fail.recover (why => throw (badBody why)) (() => Booking.fromJson request.body)
  let Some (id, pence) := Task.within (Seconds 2) (() => calling (() => ParcelService.book user booking))
    else throw tooSlow
  { status = 201, body = JObject [("id", JNumber id.value), ("pence", JNumber pence)] }
```

What `Std.Task` gives:

```
def Task.both (first: () → {Task | e} a) (second: () → {Task | e} b): {Task | e} (a, b)
def Task.all (works: List (() → {Task | e} a)): {Task | e} List a
def Task.first (works: NonEmptyList (() → {Task | e} a)): {Task | e} a
def Task.within (limit: Duration) (work: () → {Task | e} a): {Task | e} Option a
def Task.afterwards (job: () → {Task | runner} ()): {Task} ()

--| Runs the work with a simulated runner: the fakes' world, the order in
--| which waiting calls are answered, and a clock that moves only when
--| every request waits.
def Task.simulate (world: w) (answerOrder: Order) (work: () → {Task | sim w} a): Run w a
```

`Task` is in the row of code that forks or sets a limit, so a reader sees
where a request stops being a straight line. Its handler is `Http.serve`
in production and `Task.simulate` in tests, the same scheduler with real
or simulated `IO` under it; a third, `Task.inTurn`, runs the
branches one after the other with no clock, for unit tests of the service
layer alone, and must agree with the others on everything but order
(§1.4's copy rule makes that possible: it forks too).

### 7.2 Stages

Agent time, each a guess from similar past lanes; microservices.md guessed
30 to 60 h for parking in human terms.

| Stage | What | Time | Stop if |
|---|---|---|---|
| 1 | `Std.Task` with the scheduler in Stitchwort (the experiment, made generic), `Task.inTurn` and `Task.simulate`; layered.sw gets §7.1 and §2.5's tests. No runtime change; a real server still runs one request at a time, `both` in turn | 2 h | `both` can't be given a general type (results of any type through one `fork`) without an unchecked cast; then gap 4 of §8 is fixed first |
| 2 | `IO.limited`: one request's failure or step budget ends that request; the runner answers 500 and carries on | 2 to 3 h | |
| 3 | `IO.start`, `IO.next` and `IO.abandon` (§7.3) for sockets, timers and a thread pool for blocking calls; `Http.serve` runs stage 1's scheduler over them, so requests park for real | 5 to 8 h, two or three lanes | park and resume in the real loop above 5 µs, or a parked layered.sw request above 20 KB: then handler removal for the request's handlers goes first |
| 4 | Workers: N copies of the program on one port | 2 to 3 h | a worker's start-up or memory makes N = cores unreasonable (measure first) |
| 5 | The cost of passing handlers (§1.2): confirm handler removal covers `calling`-style handlers around a parking operation, or make captures cheaper | with the handler-removal work | |

Stage 1 is useful alone: it is the test story for any service, and it
fixes the meaning of `both` and `within` before anything is built under
it. After D4166 stage 3 is smaller than I first wrote it: the scheduler is
stage 1's library code, and the runtime only gains three `IO` operations.

### 7.3 What `IO` must offer underneath

`main` is `{IO}` and the runner handles the framework's abilities into it
(D4166), so the scheduler's needs fall on `IO`. Today every `IO` operation
that waits (`readLine`, a file read) holds the whole program until it
returns **[read]**; a runner built on those can only do one thing at a
time. Four additions, none of which a service author sees:

1. **`IO.start: Call → {IO} Ticket`** begins a call (a connect, a read, a
   write, a timer, a blocking job for the thread pool) and returns at once
   with its number. It never waits.
2. **`IO.next: Option Duration → {IO} Option (Ticket, Answer)`** waits for
   whichever started call finishes first, up to a limit. **This is the
   only operation that waits in a server**, and so the only place a worker
   is ever idle. It is not parked itself: when the runner calls it, every
   request is already parked as a value in the runner's table. Answers are
   owned data and may have been produced on another thread.
3. **`IO.abandon: Ticket → {IO} ()`** gives up a call in flight (closes
   the socket, forgets the timer). Dropping a request is the runner
   abandoning what its table says the request started.
4. **`IO.limited: Steps → (() → a) → {IO} Option a`** runs pure work under
   a step budget and gives `None` if it ran out, or hit another resource
   limit, instead of ending the run. The runner wraps each step of a
   request in it. This is the one piece that can't be written in
   Stitchwort, and the one that contains a runaway request.

And three properties:

5. **Time is an `IO` operation** (`IO.now`, and timers through `start`),
   never read behind the program's back, so `Task.simulate` can stand in
   for all of `IO` with a world, an order and a clock.
6. **A call is data** (`Call`, `Answer`): one type each for everything
   that waits, so one handler can park at all of it (§1.1) and a
   simulation can answer it. host-abilities.md §4.4's "a number, an
   operation, owned data out; the same number and owned data back" is
   this, moved under `IO`.
7. **`IO` state belongs to one copy of the program**, so workers are N
   copies; starting them is the launcher's job (`stitchwort run --workers
   8`, or the runner asking `IO.workers`), not a thread API in the
   language.

The plain blocking `IO` operations stay for scripts. In a server they
would stall every request, so the runner's abilities don't offer them.

## 8. Language gaps worth tickets

1. `E-POSITIVITY` refuses a type's own name in the result of an effectful
   function field (`rest: Nat → {e} Parked e a`): "inside `Effect.CompIn`,
   which is a definition". A computation's result is as positive a
   position as a function's; a scheduler over requests with open rows
   needs it.
2. A handler for operations of two abilities at once (`E-ABILITY`: "a
   handler handles one ability"), or a documented way to merge two.
3. `resume` stored as a function needs `answer => resume answer`: its type
   `Nat → Comp NoOp NoRes (Parked a)` isn't taken as `Nat → Parked a`, and
   the message shows internal names.
4. An operation generic in a type of its own (`fork` returning results of
   the branches' types): both.sw fixes them to `Nat`. Stage 1 finds out
   whether a data type can hide the type instead.
5. `theorem move.quoteKeepsCounter` is `E-PARSE` at the dot ("expected a
   parameter … but found `.`") although `move` is a definition; the
   message doesn't say why `move` can't start a theorem's name.
6. An operation costs about 7,000 instructions per handler passed (§1.2),
   and a `State` handler adds 1.1 KB to each capture: a performance ticket
   with cost.sw as its benchmark.
7. `/usr/bin/time -l timeout 60 PROG` counts `timeout`'s instructions, not
   the program's; `timeout 60 /usr/bin/time -l PROG` is right. A line for
   docs/testing.md, "Measuring a probe".

## 9. The questions that are Matt's

1. **What does a branch of `Task.both` see of the handlers around it?**
   Either its own copy of all of them (the request is forked, §1.4), or
   nothing but the runner's abilities (Eio's rule, as a type). *Recommend the
   copy.* layered.sw's service layer calls `Courier.quote` and `throw`,
   which are the program's own abilities, so the second rule would push
   `both` out of the service layer into the adapters. The cost of the
   copy: a `State` changed inside a branch is as it was after the join
   (a lint can say so), and continuations stay multi-shot for good, which
   handler removal must keep working around.
2. **Is cancelled work dropped, or resumed with a failure?** *Recommend
   dropped* (§4): no user code runs on the way out, cleanup is the runner's
   through scopes it keeps a table of. The cost: you can't write "on
   cancellation, do this" inside the cancelled work; the caller does it
   after `within` returns `None`; and every resource must be a scope,
   never an open and close pair.
3. **Parking before workers?** *Recommend yes*, reversing the earlier
   lean: stages 1 to 3 before 4. The cost: one core until stage 4, and a
   request that computes without waiting delays the others on its worker
   up to its step budget, for good (we don't interrupt running code). If
   several cores matter sooner than two calls at once, stage 4 can go
   second: it is independent.

## 10. What I couldn't verify

- Times are from one busy machine, one run each; instruction counts are
  steadier. The handler figures use `State` handlers only; another
  handler may cost differently.
- A real worker's memory and start-up: only the floor (3.1 MB, 23 M
  instructions) for a program that does nothing.
- That a parking operation inside a function compiled as a handler-removal
  twin can still be captured (§5).
- What `IO.abandon` can promise for a call already sent (a query the
  database has started): per driver, not looked into.
- The whole law of §3.1 is tested and its step proved, not proved.
- `Task.both`'s general type (gap 4), and all of §2 and §7.1, which are
  written, not checked.
- From the web (through a summarising fetcher, so quotations may not be
  word for word): OpenJDK's JEP pages refused the fetch, so Java rests on
  Oracle's docs and InfoQ; Java's bytes per virtual thread; Go's current
  starting stack; why cancellable promises were withdrawn; Kotlin's
  cancellation page; Swift's `async let`; Koka's thread-shared counts and
  the state of its async; Effekt beyond promises; Unison's scoping and
  testing; Roc's atomic-counts outcome and its `Task` changes; Lean's new
  async library beyond release notes; that Swift regrets reentrant actors
  (the proposal states the trade-off only).

Sources: Erlang [processes](https://www.erlang.org/doc/system/eff_guide_processes.html), [`CONTEXT_REDS`](https://raw.githubusercontent.com/erlang/otp/master/erts/emulator/beam/erl_vm.h), [overload](https://ferd.ca/handling-overload.html), [NIFs](https://www.erlang.org/doc/apps/erts/erl_nif.html); Go [1.4](https://go.dev/doc/go1.4), [1.14](https://go.dev/doc/go1.14), [1.26](https://go.dev/doc/go1.26), [context](https://go.dev/blog/context), [critique](https://faiface.github.io/post/context-should-go-away-go2/); Node [the event loop](https://nodejs.org/en/learn/asynchronous-work/dont-block-the-event-loop), [workers](https://nodejs.org/api/worker_threads.html), [cancelable promises](https://github.com/tc39/proposal-cancelable-promises); Java [virtual threads](https://docs.oracle.com/en/java/javase/25/core/virtual-threads.html), [pinning](https://www.infoq.com/news/2024/11/java-evolves-tackle-pinning), [JEP 525](https://www.infoq.com/news/2026/01/timeout-joiner-refinements); Kotlin [exceptions](https://kotlinlang.org/docs/exception-handling.html), [#1814](https://github.com/Kotlin/kotlinx.coroutines/issues/1814), [GlobalScope](https://kotlinlang.org/api/kotlinx.coroutines/kotlinx-coroutines-core/kotlinx.coroutines/-global-scope/); Swift [SE-0304](https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0304-structured-concurrency.md), [SE-0306](https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0306-actors.md), [SE-0302](https://raw.githubusercontent.com/swiftlang/swift-evolution/main/proposals/0302-concurrent-value-and-concurrent-closures.md); OCaml [effects](https://ocaml.org/manual/5.3/effects.html), [the retrofitting paper](https://ar5iv.labs.arxiv.org/html/2104.00250), [Eio](https://raw.githubusercontent.com/ocaml-multicore/eio/main/README.md); Koka [README](https://raw.githubusercontent.com/koka-lang/koka/dev/readme.md); Effekt [IO](https://effekt-lang.org/tour/io); Unison [at a glance](https://www.unison-lang.org/docs/at-a-glance/); Roc [atomic counts](https://roc-lang.github.io/zulip-export/stream/395097-compiler-development/topic/atomic.20refcounts.html); Lean [tasks](https://lean-lang.org/doc/reference/latest/IO/Tasks-and-Threads/), [counting immutable beans](https://ar5iv.labs.arxiv.org/html/1908.05647); [Trio's nurseries](https://vorpus.org/blog/notes-on-structured-concurrency-or-go-statement-considered-harmful/); [FoundationDB](https://apple.github.io/foundationdb/testing.html), [TigerBeetle](https://docs.tigerbeetle.com/concepts/safety/), [turmoil](https://raw.githubusercontent.com/tokio-rs/turmoil/main/README.md).
