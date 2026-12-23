# Serving many requests at once: one page (SW-7772)

Nothing here is decided. The long paper is [concurrency.md](concurrency.md);
its measurements are real and its recommendation is only that. Marks:
**[read]** our code, **[ran]** tonight on this Mac, **[paper]** measured in
the long paper and not rerun, **[web]** a cited source.

## 1. Now

`Http.serve` takes one connection, reads its request, answers, closes, and
only then accepts the next (`std/Http/Serve.sw:7-10`, `loop` at 149)
**[read]**. A request has 30 s to arrive (`requestTime`), and its answer
10 s to be taken (`sendTime`).

- 12:00:00 a phone on bad signal connects and sends half a request.
- 12:00:01 a healthy caller connects; its answer would take 2 ms.
- 12:00:30 the phone gets a 408. The healthy caller is answered now, 29 s
  late, and so is everyone behind it.

A service today has nothing else to wait for: std has no database or HTTP
client yet **[read]**. The slow caller is the whole problem, for now.

## 2. The two models, in Stitchwort

**The author writes the same direct code in both.** No callbacks, no
`async`:

```
-- `Sql` and `Courier` are illustrations: neither is built
def book (request: Http.Request): {Sql, Courier, Throw Http.ApiError} Http.Response :=
  let parcel := Sql.one (findParcel request)
  let pence := Courier.quote (parcel.postcode, parcel.weight)
  respond (parcel, pence)
```

That is the unusual part. Elsewhere an event loop forces callbacks or
`await`; here an ability already hands its handler "the rest of this
request" as a value, so a loop can put it aside at `Courier.quote` and pick
it up later. The models differ underneath.

**Threads.** Each request runs on its own thread. A slow computation
delays nobody else. The cost is in our runtime: every value is counted
with plain `Rc`, which only one thread may touch
(`crates/rt/src/value.rs:21`, and every variant from line 42) **[read]**.
So either counts become atomic, a cost every program pays (Lean's paper:
1.89 against 1.24 **[paper]**), or each thread gets its own copy of the
runtime and values never cross, which is separate processes in one address
space. A waiting request holds a thread and its stack.

**An event loop.** One thread; a request that waits is put aside and
another runs. No change to values. A waiting request held about 1 KB and
cost about 1,500 instructions to put aside and resume, in the paper's
experiment written in Stitchwort itself **[paper]**. A request that
computes for 200 ms delays every other by 200 ms. One core, until there
are several processes.

**What the author must know.** Threads: nothing, unless values are shared,
and then everything about locks. Event loop: don't compute for long
between waits.

**Shared data.** In both, a cache or a counter would be reached by asking
whoever runs the requests, one answer at a time; with an event loop that
is safe by construction, with threads it needs a lock inside.

## 3. What others did

- **Go:** direct code on cheap threads of its own, multiplexed onto system
  threads, stacks "a few kilobytes"; running code can be interrupted since
  1.14 ([FAQ](https://go.dev/doc/faq),
  [1.14 notes](https://go.dev/doc/go1.14)).
- **Java:** virtual threads leave their system thread when they block on
  I/O, so blocking code scales as written
  ([JEP 444](https://openjdk.org/jeps/444); read through a search
  summary, the page refused my fetch).
- **Node:** one event loop; "if the Event Loop spends too long at any
  point, all current and new clients will not get a turn"
  ([nodejs.org](https://nodejs.org/en/learn/asynchronous-work/dont-block-the-event-loop)).
- **Erlang:** a process per activity with its own memory, 327 words new,
  messages copied
  ([erlang.org](https://www.erlang.org/doc/system/eff_guide_processes.html)).
- **OCaml's Eio:** direct code over effects; "fibers are scheduled
  cooperatively within a single domain", more domains for more cores
  ([README](https://github.com/ocaml-multicore/eio)). The nearest to what
  Stitchwort has.

## 4. Side by side

| | Threads | Event loop | Processes on one port |
|---|---|---|---|
| Handler code | direct | direct | direct, unchanged |
| A slow caller | holds one thread | holds about 1 KB | holds one whole process for up to 30 s |
| A long computation | delays nobody | delays everyone on the loop | delays that process's queue |
| A waiting request costs | a thread and its stack | about 1 KB **[paper]** | a process: 3 MB and up **[paper]** |
| Cores | all | one a process | one a process |
| Shared data | locks | one answer at a time | none; a database |
| Our runtime | atomic counts, or a runtime per thread | a "wait for any of these" operation | one socket option |
| Tests | the order is the system's, so a test can't fix it | a test names the order **[paper]** | as today |

**Processes on one port** means starting N copies. Each must set
`SO_REUSEPORT` before binding; ours sets only address reuse
(`crates/rt/src/host/net.rs:283`) **[read]**. On Linux the kernel then
shares connections out, for processes of one user
([LWN](https://lwn.net/Articles/542629/)). On macOS it does not: of 300
connections to three such listeners, the last one bound got all 300
**[ran]**. So it works in a Linux container and not at a desk, and N slow
callers still stop N processes. Replicas behind a load balancer are this
already, with nothing built.

## 5. A first step that keeps both open

There is one. Today's only wait is the caller's own bytes, and
`Http.Reader` already takes a request in pieces (`reader.feed`,
`Serve.sw:130`) **[read]**. So the loop could hold many connections, feed
each reader as bytes arrive, and run a handler only when its request is
whole, still one handler at a time. It needs one host operation ("which of
these sockets is ready") and a send that reports how much went. Authors
change nothing, values stay as they are, and the 12:00:01 caller is
answered in 2 ms. What it doesn't do is help once handlers wait on a
database; that is the real choice, and it can wait until there is one.

## 6. The question

**Should two requests in one process ever run at the same instant?** If
yes, it is threads, and the price is on every value in every program. If
requests only need to *wait* at the same time, which is what an IO-bound
service does, the event loop is enough and more cores come from more
processes. My light lean is the second, after step 5.
