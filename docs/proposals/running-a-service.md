# Running a service somewhere real: what an operator meets (SW-7680)

**Status:** a design paper (SW-7680, 23 December 2026, Fable). Nothing is
built. It sits beside [microservices.md](microservices.md),
[host-abilities.md](host-abilities.md) (whose stage 1, SW-7670, is being
built), [request-pipeline.md](request-pipeline.md) and
[concurrency.md](concurrency.md), and takes D4166 (`main` performs `IO`
only) and D4168 (no user native code) as given. How requests share a program
isn't decided; everything here is written for one request at a time and
says where that matters.

**Read with [first-service.md](first-service.md)** (SW-7711, 23 Dec 2026),
which set the service papers side by side. Where they differed, the first
version takes one spelling; these are the orchestrator's choices for the first
version, easy to change, and not decisions of Matt's. Whether logging and
sign-in belong to the framework is undecided (D4181). In §3.3, the first
version has no database to reach before it listens; "listening is ready" stays
true. In §3.2, `Service.loop` is `Http.serve`'s loop. Settings in the first
version are `port := 8080` and whatever a service reads from `Env` itself.

Labels: **[run]** I ran it today, on this Mac (arm64), with a release
compiler of tonight's `main` (`e31688882b`); **[read]** from this
repository's code or docs, with the file; **[web]** from the page linked,
looked up on 23 December 2026, **[web, summary]** where only a summary of
the page was seen; **[guess]** an estimate with nothing measured behind it.
Sizes are agent time, in lane-hours. The probes are in
[running-a-service/](running-a-service/).

## 0. The page that stands alone

**The problem.** Once a Stitchwort program can answer a request, somebody
has to run it: put it in a container, give it its settings, start it, check
it is alive, read its logs and stop it without dropping the request it is
answering. None of the other papers covers that, and a service that loses
its last log lines or ignores `docker stop` isn't one anybody can run.

**What we have is most of it.** `stitchwort build` already makes the
executable an operator wants:

- **One small file.** A sample is 1.6 MB, links to nothing but the system
  library on a Mac, starts in about 3 ms and holds 3 MB of memory
  **[run]**. On Linux the executable is static (musl), so it runs in an
  empty container image **[read: standalone-executables.md, "Static Linux
  executables as built", tested 26 October 2026; not rerun today]**.
- **Exit statuses a supervisor can read:** 0 finished, 1 `main` failed, 2
  out of resources or an output error, 143 on SIGTERM **[run]**.
- **A thread that already catches SIGTERM and SIGINT** to tidy up before
  the process ends **[read: `crates/host/src/terminal.rs`]**: the place a
  graceful stop hooks in.

**What is missing, in order of need:**

1. **Two bugs in standard output as a log** (§3.1, findings 1 and 2). A
   built program holds what it prints in an 8 KiB buffer until it reads
   standard input or ends, and loses the buffer when a signal ends it
   **[run]**. A service waiting on a socket would show no log line for
   hours, and none at all after `docker stop`. Small fixes, wanted before
   the first service.
2. **A graceful stop** (§3.2): two host operations and one changed answer
   from `net.accept`, about 3 to 5 lane-hours **[guess]** on top of
   host-abilities.md's stages 3 and 4. A service author writes nothing: the
   runner's loop asks "have we been asked to stop?" between requests.
3. **A Linux build from a Mac.** There is no `--target` **[run:
   `build --help`]**. The smallest answer is to build on Linux (a CI job or
   a Linux machine), which works today; cross-building is later work.

**What a first service leaves out**, on purpose (Matt: keep the framework
simple and not doing too much): a settings file, a health-check feature (a
route written by hand does it), containing a request that runs out of stack
or memory (the program ends and the supervisor restarts it, as in Go
**[web]**), version stamping (a constant in the program), restart on change
(an outside tool), and anything for the playground beyond running the
tests.

**The table.** "By hand" means a few lines in the program, with nothing
added to Stitchwort.

| Need | Today | Smallest answer for a first service | Whose |
|---|---|---|---|
| A small executable | 1.6 MB, 3 ms to start, 3 MB resident, links only `libSystem` on macOS **[run]** | Nothing | — |
| A static Linux build | Static musl on Linux, both architectures **[read]** | Nothing | — |
| A Linux build from a Mac | Not possible: no `--target` **[run]** | Build on Linux. Later: `build --target` (§2.2) | the compiler, later |
| A container image | The executable is the whole image **[guess: no container started]** | `FROM scratch`, one `COPY` ([Dockerfile.untested](running-a-service/Dockerfile.untested)) | by hand |
| Settings | Arguments only (`IO.args`); no environment yet | `Env` from host-abilities.md stage 1; `Config.read` by hand, all mistakes in one message, exit 1 before listening (request-pipeline.md §4) | host op (in hand), then by hand |
| A settings file | `Files` reads one today | Leave out | nobody |
| Ready | — | Listening *is* ready: listen after the settings and the database, print one line | the runner |
| Port in use | — | `Net.listen` answers `Err`; `main` fails with the system's reason, exit 1 | the runner |
| SIGTERM | Ends the program at once, status 143, in 2 to 8 ms **[run]** | Finish the request in hand, take no more, end with 0; a time limit after which today's behaviour applies (§3.2) | 2 host ops + the runner |
| Health check | — | A route by hand; a TCP probe needs nothing | by hand |
| A request fails | `Fail` is an ordinary handler | `Fail.recover` around each request gives a 500 (host-abilities.md §5.2) | the runner |
| Out of stack | `E-RESOURCE`, exit 2, at 16 million pending calls, after about 5 GB of real stack **[read, run: 4 million took 1.3 GB]** | End the program; the supervisor restarts it. Let a built program lower the ceiling (finding 3) | the runtime (small) |
| Out of memory | No limit of ours; the system ends it (137 in a container **[web]**) | The same: end and restart | nobody |
| Logs | Lines on standard output, held and sometimes lost **[run]** | Fix findings 1 and 2; one JSON line a request (request-pipeline.md §2) | the runtime (bugs), a library |
| Exit statuses | 0, 1, 2, 128 + signal, or `ExitStatus` **[run]** | A stopped service ends with 0 | the runner |
| Which version | The runtime's build marker is in the file; nothing about the program **[run]** | A constant, printed at start and served on a route | by hand |
| Restart on change | A warm build takes 0.4 s **[run]** | An outside file watcher around `stitchwort run` | nobody |
| A request from a test | Tests call the handler with fakes (layered.sw) | Nothing: no socket in a test | — |
| The playground | Runs tests; has no sockets | Nothing: "this runner can't perform `net.listen`" (host-abilities.md §4.1) | — |

**The cost.** About 1 to 2 lane-hours for the two output bugs, 3 to 5 for
the stop, 2 to 3 for a guide page and a container check on a Linux machine
**[guess]**. No new syntax, no change to the kernel, nothing for either
formatter.

**The one question that is Matt's** is §7: whether the first place a
service runs is a Linux container. It decides whether the container check
and the Linux build path are built next or wait.

## 1. What was run

Two programs stand in for a service. [echo-service.sw](running-a-service/echo-service.sw)
answers each line of standard input with a line of output, and says `ready`
first. [failing.sw](running-a-service/failing.sw) ends in a way its
argument picks. Both were built with `stitchwort build` (native code, the
default) and run under a memory and time cap.
[signals.py](running-a-service/signals.py) starts one, waits a second,
sends a signal and reports.

| Question | Result **[run]** |
|---|---|
| How long does a build take? | 0.36 s and 0.44 s with the library cached, of which linking is 0.3 s |
| How big is the executable? | 1,613,632 and 1,767,384 bytes; 1,969,456 for `build --machine` |
| What does it link to? | `otool -L`: `/usr/lib/libSystem.B.dylib` only |
| How long to start and end? | 9.7 ms a run in a shell loop of 200, against 6.4 ms for `/usr/bin/true` in the same loop: about 3 ms of its own |
| How much memory at rest? | 2,981,888 bytes resident at most (`/usr/bin/time -l`) |
| Does piped output arrive as it is printed? | Yes when the program reads between prints: each answer arrived within 10 ms of its request. No when it computes: `started`, printed before a loop, had not arrived a second later |
| SIGTERM, SIGINT, SIGHUP | The program ends in 2 to 8 ms, killed by the signal (a shell sees 143, 130, 129). Whether computing or waiting for input, to a pipe or a file |
| Is output kept when a signal ends it? | **No.** `started` never reached the pipe or the file. Under `stitchwort run` the same program's `started` is in the file |
| `main` fails | `error: the database is not there` on standard error, status 1 |
| Standard output closed (`\| head -1`) | `[E-IO] Error: can't write standard output: Broken pipe`, status 2 |
| A recursion 4 million calls deep | Answers; 1,284 MB at its peak. 1 million: 110 MB |
| A recursion past the limit | `build --machine`, 3 million deep: `[E-RESOURCE] Error: ran out of resources: it recursed more deeply than allowed`, naming the function, status 2, 93 MB. Native code's limit (16 million) wasn't reached: it would need about 5 GB |
| A loop that never ends | Ran for two minutes at full speed until I stopped it; no step limit ended it |
| A program that keeps everything | 682 MB within a second, until my cap killed it (status 137). No limit of its own |
| `STITCHWORT_NATIVE_FRAMES`, `STITCHWORT_WORK_LIMIT` | A built program ignores both: the deep recursion and the endless loop ran the same with them set |

Not run: anything on Linux, any container, any socket (there are none yet).

## 2. The executable

### 2.1 What we have

The file is already what Go's is without cgo: one static file on Linux
**[read]**, nothing to install beside it. Its size is the runtime (1.6 MB)
plus the program; a service with an HTTP reader, JSON and a Postgres client
written in Stitchwort will add to it, by how much I can't say (not
measured). A start in
3 ms means a container is ready as soon as it listens, and a restart after
a failure costs nothing worth designing around. That shapes the rest of
this paper: *ending the program and starting it again is cheap enough to be
the answer to most failures.*

### 2.2 A Linux build from a Mac

Cross-building needs three things we don't ship: native code for the other
target (Cranelift can), the runtime library built for it, and a linker for
it **[read: standalone-executables.md §7.1]**. The smallest answer needs
none of them: run `stitchwort build` on Linux of the wanted architecture.
The flake builds `stitchwort` for both Linux architectures with the musl
runtime library **[read: `flake.nix`]**.

Later, if building on a Mac for Linux turns out to be wanted daily:
`stitchwort build --target aarch64-unknown-linux-musl`, with the runtime
libraries for the Linux targets shipped beside the Mac compiler and a
linker that needs no Linux system files (the executable is static, so
`rust-lld` or `zig cc` would do). 6 to 10 lane-hours **[guess]**. Not for
the first service.

### 2.3 The image

Because the executable is static, the image is `FROM scratch` and one
`COPY` ([Dockerfile.untested](running-a-service/Dockerfile.untested)): no
shell, no libc, nothing to patch. Two things to know:

- **Use the exec form** of `ENTRYPOINT`. With the shell form the program
  is a child of `/bin/sh -c`, "which does not pass signals", and never sees
  `docker stop`'s SIGTERM **[web, summary:
  [Dockerfile reference](https://docs.docker.com/reference/dockerfile/)]**.
- **Process 1 is special.** Linux ignores a signal's default action for a
  container's first process, so a program that does nothing about SIGTERM
  isn't stopped by it **[web, summary:
  [docker run](https://docs.docker.com/reference/cli/docker/container/run/)]**.
  Ours catches the signal on a thread, tidies up, raises it again and then
  calls `exit(128 + signal)` in case that did nothing **[read:
  `crates/host/src/terminal.rs`, `wait_for`]**, so it should end with 143
  as process 1 too **[guess: not run in a container]**.

An HTTPS client, when there is one, needs CA certificates in the image;
`gcr.io/distroless/static` has them, with time zones and `/etc/passwd`
**[web: [distroless](https://github.com/GoogleContainerTools/distroless/blob/main/base/README.md)]**.
Not needed while the service only answers.

## 3. Starting, logging and stopping

### 3.1 Standard output as the log

A container's log is whatever the program writes to standard output and
standard error. Two things are wrong today, both in built programs only.

**Finding 1: a signal loses what was printed.** `stitchwort run` writes
the program's output through a buffer the signal thread can flush
(`ProgramOutput`, added for SW-1635). A built program uses a plain
`BufWriter` owned by the main thread (`crates/standalone/src/lib.rs`,
`with_terminal`), which the signal thread can't reach, so `docker stop`
would discard up to 8 KiB of the newest log lines **[run, read]**.
Reproducer, from `running-a-service/`:

```
stitchwort build failing.sw -o failing
./failing forever > out.txt &        # prints "started", then loops
sleep 1; kill -TERM $!; cat out.txt  # empty; `stitchwort run failing.sw -- forever` leaves "started"
```

**Finding 2: a line printed before a long wait isn't written.** The buffer
is written when it fills, when the program reads standard input, and at the
end **[run]**. A service prints `listening on 8080` and then waits in
`net.accept`, which is none of those: the line would sit in the buffer.
The rule that fixes it, and needs no decision from a service author:
*every host operation that can wait flushes standard output first*, as
reading standard input does now. Then a log line is never older than the
request that wrote it. `IO.write` already flushes at once **[read:
`core/IO.sw`]**, so a `Log` handler can use it today, by hand.

What neither fix covers: a program killed outright (SIGKILL, the kernel's
out-of-memory kill) loses its buffer. A log handler that writes each line
with `IO.write` loses nothing, at one system call a line; that is the
library's choice (request-pipeline.md §2), not the runtime's.

### 3.2 Stopping

**What a container runtime does.** `docker stop` sends SIGTERM, then
SIGKILL after 10 seconds by default **[web:
[docker stop](https://docs.docker.com/reference/cli/docker/container/stop/)]**;
Kubernetes does the same with a grace period that "defaults to 30 seconds"
**[web: [pod lifecycle](https://kubernetes.io/docs/concepts/workloads/pods/pod-lifecycle/)]**.
A service is expected to stop taking requests, finish the ones in hand,
and end before the limit.

**Today** SIGTERM ends the program within milliseconds **[run]**: a
request in hand gets a closed connection.

**The proposal: two host operations and one changed answer.** In the style
of host-abilities.md §5.1:

```rust
// crates/rt/src/host/table.rs
op!("stop.heed",  never_waits, …),   // Number graceMillis → Absent: from now on, the first SIGTERM or SIGINT
                                     //   doesn't end the program; it is remembered, listeners are closed, and a
                                     //   timer starts. A second signal, or the timer, ends it as today.
op!("stop.asked", never_waits, …),   // Absent → Number 0 or 1
// and "net.accept" answers Words "stopping" once a stop has been asked, at once if it is waiting.
```

A program that never calls `stop.heed` behaves as today, so scripts and
the formatter are untouched. In std, an ordinary ability with fakes, as
`Clock` is:

```
ability Stopping where
  asked: () → {Stopping} Bool

def Stopping.real (graceMillis: Nat) (prog: () → {Stopping | e} a): {IO | e} a :=
  let _ := IO.host ("stop.heed", Number graceMillis)
  handle prog() with
    | return result => result
    | Stopping.asked _, resume => resume ((IO.host ("stop.asked", Absent)).asNat == 1)
```

The runner's loop (host-abilities.md §5.2) needs one line more than it
has, since it already ends when `Net.accept` answers `Err`:

```
def Service.loop … : {Net, Stopping, IO, Fail, Partial} () :=
  let Ok connection := Net.accept listener else _ => ()      -- Err "stopping": leave the loop
  …
  Http.write connection response
  if Stopping.asked () then () else Service.loop db listener respond   -- NEW
```

So `main` returns, standard output is flushed, and the program ends with 0.
The service author writes nothing. A program with its own loop calls the
same two things by hand.

[stopping.sw](running-a-service/stopping.sw) has the ability, two fakes
and the loop's shape, and its tests pass today **[run]**: nobody stops it
and every request is answered; asked during the second request, that one
is finished and the third never starts. That test is the reason for an
ability over a bare host call: "finishes the request in hand" is checked
without a signal.

- **The time limit** is the runtime's, not the program's: a program stuck
  in a request can't be trusted to count. Default 8 seconds, under Docker's
  10, settable by `Service.Config` **[guess at the number]**. When it
  passes, the signal thread does what it does today: flush, status 143.
- **Refusing new requests** is closing the listener, which the host does
  when the signal arrives. Connections the system had queued but nobody
  accepted are reset; a load balancer retries them elsewhere. Telling the
  balancer first (failing a readiness check for a few seconds before
  closing) is left out, to be looked at when a service first sits behind
  a balancer.
- **With requests in parallel later,** the same host state serves:
  concurrency.md §7.3's `IO.next` would deliver the stop as one more
  answer, and "the requests in hand" becomes the runner's table. Nothing
  here has to be undone.
- **Under `run --js` and in the playground** the operations are absent;
  the wrapper reads `Absent` as "not asked".

Size: 3 to 5 lane-hours **[guess]**, after host-abilities.md stage 3
(`Net`), with a test that sends a real SIGTERM to a built program in the
middle of a slow request and reads the whole answer.

**Built (SW-7696, 23 December 2026),** smaller than the sketch above:

- **No `Stopping` ability and no `stop.asked`.** `Net.accept` answering
  `Err Stopping` already tells a loop all it needs: `Http.serve`'s loop
  goes back to `accept` after each request, so the request in hand is
  finished and the next never starts. A second way to ask the same
  question would be one more thing for a loop to get wrong. "Finishes the
  request in hand" is tested without a signal by `Net.scriptedWith`, whose
  `stopAfter` asks the program to stop while it serves a caller.
- **One host operation, `stop.heed`** (`Number millis`), behind
  `Net.stopCleanly (within: Duration): {IO} ()`, which `Http.serve` calls
  with `settings.stopTime` (8 seconds). A program with its own loop calls
  it and leaves on `Stopping`. A program that never calls it is ended at
  once, as before.
- **The signal thread** (`crates/host/src/terminal.rs`), on the first
  SIGTERM or SIGINT of a program that heeds, writes to the stop pipe of
  net.md §3 and waits for a second signal or the time limit; either ends
  the program as a signal always did (143 for SIGTERM). Otherwise `main`
  returns and the status is its own.
- **The listener closes when the loop next reaches `accept`,** not when
  the signal arrives: the table of sockets is the main thread's. Until
  then the system still queues callers, who are refused when it closes.
- **A request in hand is not hurried.** `receive` and `send` keep their
  own limits, and the drain after an answer its second. A client that
  trickles a request for longer than the stop's limit is cut off with the
  program, status 143: the limit is the runtime's, as above, so nothing a
  client does holds the stop past it.
- **Under `run --js` and in the playground** `stop.heed` is absent, and
  `Net.stopCleanly` stops the run in the ordinary words, as `Net.listen`
  would a moment later.

### 3.3 Starting

- **Ready means listening.** `Service.run` reads the settings, reaches the
  database, and only then listens (host-abilities.md §5.2 has this order).
  A probe of the port can't succeed before the service can answer, so no
  separate readiness signal is needed. It prints one line when it listens,
  which finding 2's fix gets out of the buffer.
- **A port already in use** is `Net.listen` answering `Err why`. §5.2's
  sketch drops `why` (`.orFail "can't listen on ${config.port}"`); keep it,
  since "address already in use" and "permission denied" send an operator
  to different places. `main` fails, status 1.
- **A bad setting** stops the service before it listens, with every
  complaint at once (request-pipeline.md §4), status 1. A supervisor that
  restarts it will loop; that is the supervisor's back-off to handle, as
  for any program.

### 3.4 Settings

Environment variables only, read once at the start through `Env`
(host-abilities.md stage 1) into a typed record. A settings file is left
out: `Files` can read one today, so a program that wants a file writes
that itself, and nothing in the framework has to choose a format. Secrets
come the same way (`Secret`, request-pipeline.md §4).

### 3.5 Health checks

The four kinds of Kubernetes probe are a command, gRPC, an HTTP GET
answering 200 to 399, and "is the port open" **[web:
[probes](https://kubernetes.io/docs/concepts/workloads/pods/probes/)]**.

- The port-open probe works with no code at all.
- An HTTP one is a route by hand, `GET /health` answering 200, in the
  program's own router. The framework offers nothing: what "healthy" means
  (is the database reachable?) is the application's to say, and a route
  that always says yes is three lines.
- **One request at a time matters here.** A probe waits behind a slow
  request, and a probe that times out a few times gets the container
  restarted. Until requests run side by side, a service with slow requests
  should use the port-open probe or a generous timeout. This is one more
  reason the concurrency decision matters, not a reason for machinery now.

## 4. When things go wrong

**A request fails.** `Fail.recover` around each request turns a failure
into a 500 and the loop goes on; typed errors become their statuses
(request-pipeline.md §1). Nothing new.

**A request runs out of stack, steps or memory.** Today the program ends:
`E-RESOURCE` with status 2, or the system's kill. For a first service that
is the right behaviour, not a gap:

- With one request at a time, the request that ran out is the only one in
  hand. Ending the program loses nothing else, and it is back in
  milliseconds (§2.1).
- It is what Go does: a stack past its limit "crashes" the program, and
  out of memory can't be recovered **[web:
  [runtime/debug](https://pkg.go.dev/runtime/debug),
  [issue 7871](https://golang.org/issue/7871)]**. Go's server recovers a
  handler's *panic*, which is our `Fail.recover`.
- Containing it needs `IO.limited` (concurrency.md §7.3), which only pays
  once many requests share a process. Matt has put no weight on runaway
  computation.

Two things an operator should know, and one small fix:

- **The stack limit is far above a container's memory.** Native code
  allows 16 million pending calls **[read: guide chapter 11]**; 4 million
  took 1.3 GB **[run]**. In a container limited to 512 MB the kernel kills
  the program (137, `OOMKilled` **[web:
  [Kubernetes](https://kubernetes.io/docs/tasks/configure-pod-container/assign-memory-resource/)]**)
  long before `E-RESOURCE` can say which function recursed. **Finding 3:**
  a built program ignores `STITCHWORT_NATIVE_FRAMES` **[run]**, so the
  ceiling can't be lowered to fit. Letting a built program read it (or a
  `build` option) gives a service the message instead of a bare 137.
- **Memory has no limit of ours** **[read: `Limits` in
  `crates/rt/src/shared.rs` has steps and frames only]**. Set the
  container's. What our allocator does when the system refuses memory I
  didn't test.
- **Steps:** an endless loop in a built program was not stopped in two
  minutes **[run]**, though the guide says a build has "the same … step
  limit". Either way a service wants no limit that adds up over the
  process's life; `Limits.steps` is documented as counted "between two
  operations" **[read]**, which would be per request. Which of these a
  built program does is unverified (§8); finding 4.

**Exit statuses**, as a supervisor sees them:

| Status | Meaning | Today |
|---|---|---|
| 0 | `main` returned: for a service, it was asked to stop and did | **[run]**; the stop is §3.2 |
| 1 | `main` failed: a bad setting, the port, the database at start | **[run]** |
| 2 | Out of resources (`E-RESOURCE`) or an output error (`E-IO`) | **[run]** |
| 0 to 255 | `main` returned an `ExitStatus` | **[read: guide chapter 11]** |
| 129, 130, 143 | Ended by SIGHUP, SIGINT, SIGTERM (128 + the signal, the shell's convention **[web: [POSIX](https://pubs.opengroup.org/onlinepubs/9699919799/utilities/V3_chap02.html)]**) | **[run]** |
| 137 | Killed by SIGKILL: the container runtime's own time limit passed, or the container ran out of memory | **[web]**; my cap's kill gave 137 **[run]** |

Nothing to add. A restart policy of "unless it ended with 0" does the
right thing with these.

## 5. Which version, and working at a desk

**Which version is running.** The file carries the runtime's build marker
(`stitchwort-runtime-build=…` **[run: `strings`]**) and nothing about the
program. By hand: `def version: Text := "1.4.0"`, printed in the
`listening` line and served on a route; or the image sets a `VERSION`
variable that `Config` reads. Go stamps the commit into the binary
(`debug.ReadBuildInfo`'s `vcs.revision` **[web:
[runtime/debug](https://pkg.go.dev/runtime/debug)]**); a host operation
answering the compiler's version and the commit it built from would be our
equivalent. Left out until somebody misses it.

**Restart on change.** A warm build is 0.4 s **[run]** and `stitchwort
run` checks and runs in one step, so an outside watcher that reruns it on
a change to a `.sw` file is all a desk needs; with §3.2 the old copy ends
cleanly and frees the port. Nobody's: no `--watch` of ours.

**A request from a test.** Tests are pure, so none opens a socket. A test
calls the service's function with a `Request` value and fakes for its
abilities, as layered.sw's tests do, and the HTTP reader and writer are
tested as plain functions over text. The socket itself is covered once, by
std's loopback test for `Net` (host-abilities.md stage 3) and the stop's
own test.

**The playground** has no sockets, and says so if a program listens. It
runs a service's tests, and a `main` that passes sample requests to the
handler and prints the answers. A request box in the page is left out.

## 6. What others do

| | What ships | Stop on SIGTERM | A failing request | Out of stack or memory |
|---|---|---|---|---|
| **Go** | One file; cgo is off by default when cross-compiling, and `GOOS`/`GOARCH` pick the target **[web: [cgo](https://pkg.go.dev/cmd/cgo), [install](https://go.dev/doc/install/source)]**; static programs suit `distroless/static` **[web: distroless]** | By hand: `signal.NotifyContext`, then `Server.Shutdown`, which closes listeners and waits for active connections or a deadline **[web: [os/signal](https://pkg.go.dev/os/signal), [net/http](https://pkg.go.dev/net/http)]** | The server recovers a handler's panic and logs it **[web: net/http]** | Fatal, the process ends **[web: runtime/debug, issue 7871]** |
| **Elixir, Gleam** | `mix release` bundles the Erlang VM; build and target must match in system, architecture and libc **[web: [mix release](https://mix.hexdocs.pm/Mix.Tasks.Release.html)]**. `gleam export erlang-shipment` gives a folder of bytecode and a start script, run on an Erlang image **[web: [CLI](https://gleam.run/documentation/command-line-reference/), [deployment](https://gleam.run/deployment/linux-server/)]** | Built in: SIGTERM becomes `System.stop`, stopping applications in reverse order **[web: [Application](https://elixir.hexdocs.pm/Application.html)]** | The request's process dies and a supervisor restarts what is needed **[web: [supervisors](https://www.erlang.org/doc/system/sup_princ.html)]** | A per-process heap cap exists but is off by default; a VM out of memory writes a crash dump **[web: [erl](https://www.erlang.org/doc/apps/erts/erl_cmd.html)]** |
| **Haskell** | Dynamic against libc by default; cabal's `--enable-executable-static` links libc too **[web: [cabal](https://cabal.readthedocs.io/en/stable/cabal-project-description-file.html)]** | Warp installs no handler by default; `setInstallShutdownHandler`, `setGracefulShutdownTimeout`, which waits for ever unless set **[web: [warp](https://hackage-content.haskell.org/package/warp-3.4.22/docs/Network-Wai-Handler-Warp.html)]** | Warp answers 500 and prints the exception **[web: warp]** | `StackOverflow` is an exception in the thread; `HeapOverflow` only with `-M` set **[web: [RTS](https://downloads.haskell.org/ghc/latest/docs/users_guide/runtime_control.html)]** |
| **OCaml** | Static with musl by passing linker flags on Alpine; no static libc on macOS **[web: [OCamlPro](https://ocamlpro.com/2021/09/02/generating-static-and-portable-executables-with-ocaml)]** | By hand, `Sys.signal` **[web: [Sys](https://ocaml.org/manual/5.3/api/Sys.html)]** | An uncaught exception ends the program **[web: [runtime](https://ocaml.org/manual/5.3/runtime.html)]** | `Out_of_memory` is "not reliable" for small allocations **[web: [Stdlib](https://ocaml.org/manual/5.3/api/Stdlib.html)]** |
| **Unison Cloud** | Nothing: `deployHttp` uploads the code, "no building containers … no YAML files" **[web: [2023 post](https://www.unison-lang.org/blog/cloud-teaser)]** | The platform's; not found | Not found | Not found |
| **Lean** | An executable with Lean's runtime linked in statically; libc static not confirmed **[web, summary: [Lake](https://lean-lang.org/doc/api/Lake/Config/LeanExe.html)]** | `Std.Async.Signal.Waiter` waits for a signal **[web: [Signal](https://lean-lang.org/doc/api/Std/Async/Signal.html)]** | — | A stack overflow prints a message and aborts **[web: [source](https://raw.githubusercontent.com/leanprover/lean4/master/src/runtime/stack_overflow.cpp)]** |

What to take from them:

- **Go is the model for the executable**, and we already match it on
  Linux. Its graceful stop is library code every service copies by hand;
  ours can be the runner's default because the runner owns the loop.
- **The BEAM is the model for stopping**: SIGTERM means "stop in order" by
  default, and nobody writes it. §3.2 gives the same for one loop. Its
  supervisors and per-process isolation are what `IO.limited` and workers
  would approach later; they are not a first-service need.
- **Warp's default waits for ever** when asked to stop gracefully. The
  time limit belongs in the default.
- **Standard output:** OCaml buffers and flushes at exit **[web:
  [Out_channel](https://ocaml.org/manual/5.3/api/Out_channel.html)]**;
  Haskell's default buffering depends on what the output is **[web:
  [System.IO](https://hackage-content.haskell.org/package/base-4.22.1.0/docs/System-IO.html)]**.
  Both make services set it by hand. "Flush before waiting" (§3.1) spares
  ours that.

## 7. Stages, and the question that is Matt's

Sizes are lane-hours, **[guess]**.

| # | Stage | Ends in | Size | Needs |
|---|---|---|---|---|
| A | **Output of built programs.** Findings 1 and 2: the built program writes through the buffer the signal thread can flush; a waiting operation flushes first. Tests: the reproducer of §3.1; a line printed before a wait is on a pipe before the wait ends | `docker stop` loses no log line | 1 to 2 | nothing; can go now |
| B | **Frames ceiling in a built program** (finding 3), and the answer to finding 4 | an `E-RESOURCE` message inside a small container | 1 | nothing |
| C | **`Stopping`.** The two operations, `net.accept`'s answer, the ability and fakes in std, the line in `Service.loop`, the test with a real signal | SIGTERM mid-request: the answer arrives whole, status 0; a stuck request: 143 at the limit | 3 to 5 | host-abilities.md stages 3 and 4 |
| D | **A guide page and a container check.** "Running a service": the table of §0 for users, the image, exit statuses, probes. The Dockerfile run for real, on Linux, with `docker stop` timed | the page; a checked sample | 2 to 3 | C; a Linux machine with a container runtime; Matt's answer below |
| E | Later, each on demand: `build --target`; `IO.limited`; version stamping; a health route in the runner | | 6 to 10 for the first | |

**The question.** Is the first place a service runs a Linux container?

- *Yes* **[recommended]**: stage D runs the image for real on the Linux
  machine and the rolling check gains one container test, so the static
  Linux path, process 1 and `docker stop` are tested where they matter.
  Building is done on Linux; `--target` waits.
- *No, the Mac will do for now*: stages A to C are the same, D is the
  guide page only, and everything about containers here stays untested.

Everything else in this paper I have taken as the recommendation, being
easy to change later: environment only, no health feature, the 8-second
limit, and ending the program on a resource failure.

## 8. What I couldn't verify

- **Anything on Linux or in a container.** The static build, the image,
  process 1 and `docker stop` are from the repository's notes and Docker's
  pages. The two Docker quotations are from a summary of each page, not
  the page's own text.
- **The size and start-up time of a real service.** The samples have no
  HTTP, JSON or database code in them.
- **Whether a built program has a step limit at all** (finding 4). I saw
  an endless tail-recursive loop run for two minutes; I didn't find where
  native code charges steps.
- **`E-RESOURCE` from native code**: reached only in the machine build;
  native code's 16 million frames need more memory than this lane's cap.
- **What the allocator does when memory is refused.** macOS doesn't
  enforce a limit to test it with.
- **Whether the signal thread can interrupt a main thread blocked in
  `accept`.** §3.2 assumes closing the listener from another thread wakes
  it; on Linux that isn't guaranteed for a blocking `accept`, and the host
  may need a poll with a wake-up pipe instead. Stage C's first hour.
- **Other languages' pages** were read by a research agent and are quoted
  from its report; Unison Cloud's current documentation returned 404, so
  that row rests on a 2023 post.

## 9. Findings worth tickets

1. **A built program loses buffered output when a signal ends it** (§3.1,
   with reproducer). `stitchwort run` doesn't. Bug.
2. **A built program holds output until it reads standard input or ends.**
   A line printed before a long computation or wait isn't visible on a
   pipe a second later **[run: signals.py, "computing" rows]**. For a
   service: flush before any operation that waits.
3. **A built program ignores `STITCHWORT_NATIVE_FRAMES`**, which
   `docs/testing.md` lists for `run`. Reproducer: `STITCHWORT_NATIVE_FRAMES=50000
   ./failing climb 100000` prints `climbed 100000`.
4. **Does a built program have a step limit?** The guide says so
   (chapter 11, "the same … step limit"); `./failing forever` ran two
   minutes. `STITCHWORT_WORK_LIMIT=1000000 ./failing forever` also runs on.
   Either the guide or the program is wrong; for a service, a limit that
   added up over the process's life would be the bug.
5. **host-abilities.md §5.2's `Service.run` drops the reason** a listen or
   connect failed. Keep `why` in the message.
