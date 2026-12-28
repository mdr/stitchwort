# `Net`: listening sockets as host operations (SW-7709)

**Status:** the design to build step 5 of [first-service.md](first-service.md)
from (23 December 2026, Fable); nothing is built. It settles that paper's
rows 13 and 14 for the first service. **[run]** checked today, **[read]**
from the code or papers named, **[guess]** not verified; nothing is from
the web. Sizes are lane-hours.

## 1. What a service or a test sees

[net/net.sw](net/net.sw) has this section and §4; its four tests pass on
lane SW-7669's compiler and `Bytes` **[run]**.

```
abstract type Socket        -- an open connection
abstract type Listener      -- a port being listened on

type Net.Interface = | Loopback | Everywhere
type Net.Listening = { listener: Listener, port: Nat }
type Net.Received = | Arrived (bytes: Bytes) | Closed | TimedOut
type Net.Error = | PortInUse | NotAllowed | Stopping | PeerGone | TooSlow | Stale | TooMany | Other (why: Text)

ability Net where
  listen: (Net.Interface, Nat) → {Net} Result Net.Listening Net.Error    -- port 0: the system picks; the answer says which
  accept: Listener → {Net} Result Socket Net.Error                       -- waits for a caller
  receive: (Socket, Duration) → {Net} Result Net.Received Net.Error      -- waits, at most that long
  send: (Socket, List Bytes, Duration) → {Net} Result () Net.Error       -- all the pieces, or an error
  finishSending: Socket → {Net} ()                                       -- we send no more; the caller can still be received from
  close: Socket → {Net} ()
  stopListening: Listener → {Net} ()

def Net.real (prog: () → {Net, IO | e} a): {IO | e} a
def Net.scripted (callers: List (List Net.Step)) (prog: () → {Net | e} a): {e} (a, List Net.Caller)
```

(As built, §9: `finishSending` was added, and `Net.real` takes a program that
also performs `IO`.)

- **`receive` gives what has arrived**, at most 64 KiB, and never waits for
  a whole message (http.md §10). `Closed` (the caller hung up in order)
  and `TimedOut` are ordinary answers, not errors: a reader expects them.
- **`send` has a time limit too**: a caller that stops reading would hold
  a one-at-a-time server for ever, row 13's argument again. After
  `TooSlow` some bytes may have gone; the socket is only good for `close`.
- **`close` and `stopListening` answer `()`**: closing twice, or a handle
  that was never open, does nothing.

**Each failure:**

| Error | From | When |
|---|---|---|
| `PortInUse`, `NotAllowed` | `listen` | another program has the port; a port under 1024 without the right |
| `Stopping` | `accept` | the service has been asked to stop (§3); the scripted fake has no caller left |
| `PeerGone` | `receive`, `send` | the connection was reset, or written to after the caller left |
| `TooSlow` | `send` | the caller didn't take the bytes in time |
| `Stale` | all but `listen` | the handle is closed, was never open, or is the other kind |
| `TooMany` | `listen`, `accept` | 1,024 handles are open, or the system refused another |
| `Other why` | any | anything else, with the system's own words, for a log |

**Who may see a handle.** `Socket` and `Listener` are opaque: only `Net`'s
handlers make or read one. The serve loop holds them; a route handler never
does (first-service.md §5.3). `Net.real` handles `Net` into `IO` and
nothing else, so a serve loop over it is `{Net, Partial | e}`.

## 2. The host side

**Operations**, rows in `crates/rt/src/host/table.rs` beside `clock.now`
**[read: lane SW-7670]**, bodies in a new `host/net.rs`:

| Name | Argument | Answer |
|---|---|---|
| `net.listen` | `Items [Number interface, Number port]` | `Items [Number handle, Number port]` |
| `net.accept` | `Number handle` | `Number handle` |
| `net.receive` | `Items [Number handle, Number millis]` | `Bytes`, or `Number 0` closed, `Number 1` timed out |
| `net.send` | `Items [Number handle, Items [Bytes…], Number millis]` | `Absent` |
| `net.finish` | `Number handle` | `Absent` |
| `net.close` | `Number handle` (either kind; as built, §9: a socket's, and `net.stopListening` takes a listener's) | `Absent` |

A failure is `Items [Words code, Words why]`. The wrapper's `match` maps
anything it doesn't know to `Other`, so a wrong answer can't become a wrong
value (host-abilities.md §0, point 2).

- **`Wire` gains `Bytes`**, in std and in Rust (the review of SW-7670, §6)
  **[read]**; the built-in type's hashes change. It waits for SW-7669.
- **A handle is a number, not a new kind of value**: a slot in
  `HostState`'s table in the low bits, the slot's generation above them.
  All three and the kind are checked on every call, so a closed, invented
  or wrong-kind handle is `Stale`, never another connection.
  *This differs from host-abilities.md §4.3*, which closes a handle when
  its last reference goes: that needs a value with a release hook in the
  machine and native code, the largest part of its stage 3. The first
  service closes each socket in its loop, `closing` (scopes.md §6.1)
  covers libraries, and the limit turns a leak into `TooMany`. `Socket` is
  opaque, so counted handles can replace the number later with no program
  changed. Orchestrator's call.
- **The sweep.** `HostState` is one per running program **[read]**; when
  it is dropped, however `main` ends, every handle still open is closed,
  newest first (scopes.md §6.2), silently at first.
- **Waiting is `poll`, never a blocking call.** Sockets are non-blocking;
  `accept` polls the listener and the stop pipe (§3), `receive` and `send`
  their socket with the time left. A later `Net.await` over many sockets
  (http.md §10) is one more row calling the same `poll` with more entries,
  which keeps many connections from being a rewrite. `crates/rt` has
  `libc` already **[read]**.
- **Interrupted calls** (`EINTR`) are retried with the time left. SIGPIPE
  is ignored already **[read: `crates/standalone/src/lib.rs`]**, so writing
  to a caller who left is `PeerGone`, as a reset is. A cable pulled is
  silence, which the time limit turns into `TimedOut`.
- **Addresses.** `Loopback` is 127.0.0.1, `Everywhere` 0.0.0.0, and there
  is no default: the safe choice at a desk is unreachable in a container.
  IPv4 only at first; IPv6 is two more interfaces later.
- **Address reuse** is on, so a restarted service can listen at once
  (Rust's listener may do this already **[guess]**; a test holds it).
  **Limits:** 1,024 open handles; 64 KiB a `receive`; a day's wait at most.
- **Which runners.** The reference runner, the machine and native code,
  on Unix, share the Rust bodies. Node (`js: None`) and the playground
  (rows left out on `wasm32`) stop with the ordinary message, "this runner
  can't perform `net.listen`". Tests need no sockets (§4).

## 3. Stopping a waiting `accept`

Added with SW-7758: `Net.askedToStop ()` (host operation `stop.asked`, a
zero-time poll of the same pipe) says whether the stop has been asked,
for a loop that is reading a request and won't reach `accept` soon.
`Http.serve` uses it to bring a slow request's deadline forward.

running-a-service.md §8 left open whether another thread can wake a
blocked `accept`. With `poll` the question goes away: `HostState` owns a
pipe that `accept` polls beside the listener. Stage C's `stop.heed` gives
its writing end to the signal thread, which writes a byte on the first
SIGTERM; `accept` then answers `Stopping`, at once if it was waiting, and
on every later call. `receive` ignores the pipe, and `send` heeds it as
below, so the request in hand is finished. In this step nothing writes to the pipe; stage C adds
the writer and no rewiring. The fake answers `Stopping` when its callers
run out, so loops are tested against it from the start **[run]**.

**A `send` and the stop** (SW-7803). A program that asked for a clean stop
of `within` (`Net.stopCleanly`) must be done that long after the signal, so
no `send` waits past that moment:

- **Until a stop is asked for, nothing changes**: a `send` has its own
  limit, measured from when it is called.
- **Once it is asked for, the `send` ends at the sooner of two moments**:
  its own limit, and `within` after the signal came. That holds for each
  `send` under way at the signal, however many there are, and for each one
  begun later.
- **The stop itself doesn't fail it.** It goes on sending, and is `Ok` if
  the caller takes every byte by then. If not it is `TooSlow`, as for its
  own limit: some bytes may have gone, and the socket is only good for
  `close`. As for its own limit, only a wait is cut short: bytes the system
  takes at once are sent, even after that moment.
- **What is left is the margin**, a second after `within` before the
  program is ended (a quarter of one until SW-7803, which a loaded machine
  used up in the process's own exit), for closing up and for `main` to
  return. So a loop that has seen a `send` fail while stopping does nothing
  more with that caller but close it; `Http.serve` does so, and ends its
  drain by the stop's limit too.
- **The clock** is the machine's monotonic one, read by the thread that
  catches the signal just before it writes to the pipe. A program that
  never called `stopCleanly` has no such moment: the signal ends it.
- **`connect` too, but not `receive`.** A connect is `TimedOut` by the same
  moment (§10; SW-8175). A `receive` still has only its own limit: a loop
  asks `Net.askedToStop` between short ones.
- **The scripted `Net`** isn't told `within`: `Net.stopCleanly` is `IO`,
  outside it. A test says it, as `Net.Faults.stopWithin` (SW-9009), and
  under `Net.scriptedTimed` the rule is then the one above: no `send` or
  `connect` waits past `within` after the asking, which is at `stopAt`, or
  when the caller of `stopAfter` connects. Without it a `send` that must
  wait takes its own whole limit, stop or no stop.

## 4. The scripted `Net`

A test lists the callers; each is what that caller does at each `receive`:

```
type Net.Step = | Says (bytes: Bytes) | HangsUp | Resets
type Net.Caller = { left: List Net.Step, got: List Bytes, open: Bool }

test "the peer sends these bytes, then goes silent: the time limit closes it" :=
  let callers := (Net.scripted [[Says "GET /".utf8]] echoService).snd
  callers.map heard == ["GET /"] ∧ callers.map (.open) == [False]
```

- **Going silent is running out of steps**: every later `receive` answers
  `TimedOut`, so "sends these bytes, then goes silent" is the `Says` and
  nothing after. `HangsUp` answers `Closed`, `Resets` `PeerGone`, for good.
- **No time passes**: a time limit is met only by a silent caller. Callers
  connect in order; then `accept` answers `Stopping` and the loop ends.
- **Afterwards** the test reads what each caller was sent, what it never
  said, and whether it was closed. A closed handle is `Stale` here too.
- `listen` always succeeds and `send` never answers `TooSlow`; a step for
  each is a few lines when a test wants one. Services are still tested
  through `Http.Test.overBytes` (http.md stage 2); this is for the loop.

## 5. What is trusted, and how it is tested

Trusted: `host/net.rs` (about 300 lines of Rust **[guess]**) and the
`Bytes` conversion in each runner. Not trusted: the wrapper, total
Stitchwort over plain data, and the fake. No operation claims to be pure.

- **Loopback, on each of the three runners:** a Stitchwort echo program on
  port 0 prints its port; the test connects from Rust, sends, reads the
  echo and hangs up, twice. The same bytes are expected on every runner.
- **The fake agrees with the real thing:** §4's scripts played by a Rust
  client against `Net.real` give what `Net.scripted` gives.
- **Hostile cases**, each a test against a built program: a caller that
  says nothing (`TimedOut`, and the next caller is served); one that never
  reads while 1 MB is sent (`TooSlow`); one that resets mid-send
  (`PeerGone`, and no signal ends the program); a handle used after
  `close`, a listener given to `receive`, invented numbers such as 2^64 or
  a reused slot's old generation (`Stale`); 1,025 accepts without a close
  (`TooMany`, then a close frees one); the port taken (`PortInUse`), then
  freed and taken again at once; an argument of the wrong shape straight
  through `IO.host` (an error answer, no panic); the program ending with
  sockets open (the client sees them closed).

## 6. What a waiting operation needs from `IO.host`

Nothing in its type: the Rust body blocks inside the call as `readLine`
does (host-abilities.md §4.4). `Operation` gains one field, `waits: bool`:

- **A runner writes out standard output before a waiting operation**, as
  before a read **[read: `before_read` in `crates/rt/src/run.rs`]**: under
  `stitchwort run` a "listening on 8080" printed before `accept` would
  otherwise stay in the buffer (built programs show it anyway, SW-7695).
- It is the mark the review of SW-7670 asked for: the operations that
  become "a request answered later" under concurrency.md §7.3, and that
  must never be performed in place (SW-7583).

## 7. The build

| # | Step | Ends in | Size | Needs |
|---|---|---|---|---|
| 1 | `Bytes` in `Wire`, in the three conversions, with `wire.echo` tests | bytes round every runner unchanged | 1 to 1.5 | SW-7669 and SW-7670 merged |
| 2 | The handle table, the five operations, `waits` and the flush, the sweep, the stop pipe unwritten | Rust unit tests of the table; the hostile handle cases | 1.5 to 2.5 | 1 |
| 3 | std: `Duration` (new, beside SW-7670's `Instant`), `Net`, `Net.real`, `Net.scripted` with its tests, docs; the guide and `docs/syntax.md` | net.sw's tests in std; an echo program reached with `nc` | 1 to 1.5 | 2 |
| 4 | The loopback and hostile tests on each runner; fake against real | §5 passing | 1 to 1.5 | 3 |

4.5 to 7 hours **[guess]**; first-service.md's 3 to 5 left out step 1 and §5.

## 9. As built (SW-7709, 23 December 2026)

Where the code differs from the sections above:

- **`Net.real (prog: () → {Net, IO | e} a): {IO | e} a`**, the shape
  `Clock.real` has. With §1's type a program that also performs `IO` (a
  serving loop that prints) can't be run: `e` would hold `IO`, and the
  result row would have it twice.
- **`Net.finishSending`**, host row `net.finish`: shuts the sending half, so the
  caller sees the end of the answer while its bytes can still be received.
  Closing with a caller's bytes unread resets the connection, and the
  caller can lose the answer just written (RFC 9112 §9.6); the serving loop
  finishes, reads to the end or a time limit, then closes. A stale handle,
  a caller already gone and a second finish are nothing; a `send`
  afterwards is `PeerGone`. In the fake the caller stays open with its
  steps readable, and its record says `finishedSending`.
- **`Net.sendWatching`**, host row `net.sendWatching` (SW-8643): `send`, but
  where it has to wait for room it also stops once there is something to
  receive, and answers how many bytes went. An operation of its own, so
  that `send` keeps its meaning for a server and for PostgreSQL, which
  must send to the end whatever arrives. It looks only when it has to
  wait, so a short message is one write and no `poll`, and a script whose
  peer speaks first still hears the whole of it. In the fake,
  `Net.Faults.room` is how many bytes a caller takes. With TLS under the
  same functions, "something to receive" must be something for the
  program: the host reads and handles the records that carry none (a
  session ticket, a key update) and goes on sending, and bytes it has
  already decrypted count without a `poll`. The count is then of the
  program's bytes that the TLS layer took.
- **A handle's number** has a third part above the slot and the count: a
  64-bit key the table draws at random. Without it the first listener is
  always 1024, and a number made up, or from another table, could be a
  live handle.
- **`Socket` and `Listener` are `abstract type`s in their own namespaces**
  (a home seals every function in it, so `Net` can't be their home). The
  handlers, which are in `Net`, go through `Socket.fromNumber` and
  `toNumber` (and `Listener`'s), public for handler writers, with the law
  that the number comes back. The key is the guard against a made-up one.
- **`Byte` and `Bytes` in the core** took their six instances with them
  (an instance sits beside its type or its interface): `core/Bytes.sw` and
  `core/BytesInstances.sw`.
- **The stop pipe** is made by the first `net.listen`, not with every
  program's state. `clock.pause` waits on it too.
- **`Net.scriptedWith faults`** makes `listen`, `accept` and `send` fail.
- **`Clock.elapsed` and `Clock.pause`** (host rows `clock.elapsed`,
  `clock.pause`), for the serving loop's deadlines and retries.

Changed after the review (SW-7754, docs/reviews/SW-7709-net.md):

- **A handle's key is its own**, drawn for each handle, so one handle's
  number doesn't give another's. **`net.close`** closes only a socket and
  **`net.stopListening`** only a listener.
- **`net.send` answers `Number 0`**, so `Absent`, which `IO.simulate`
  answers for everything, is never a success.
- **`send` is one vectored write** of the pieces (again for what is left
  after a partial one), and accepted sockets have no delay, so a short
  answer is one packet at once. On Apple systems `EPROTOTYPE` from a write
  is `PeerGone`.
- **The fake**: `Net.Step.inPieces`; a `receive` gives at most 64 KiB of a
  `Says`, and an empty one is skipped; `Waits length`; a caller closed with
  bytes unsaid has `reset`; a `send` to a caller whose next step is
  `Resets` is `PeerGone`; `listen` gives a port from 49152 when asked for
  0 (the first no listener has) and `PortInUse` for a port it has, and
  `Other` for one over 65535; `accept` on a listener that has been stopped
  is `Stale` (one never made still accepts, for tests that write
  `Listener.fromNumber 0`); `reset` counts only bytes before the caller's
  next `Waits`; `Net.scriptedTimed` pauses the program's clock for as long
  as each `receive` waited.
- **`accept` ignores a failure to set no delay** (macOS refuses it for a
  caller who has already reset), answers `Stopping` before `TooMany`, and
  `receive` and `send` look at the clock when a wake is followed by "would
  block".
- **macOS** lets a listener on 0.0.0.0 and one on 127.0.0.1 share a port
  when both allow address reuse (checked by hand on macOS 27: either order
  is allowed, the same address twice is refused), so `PortInUse` isn't
  reported there.

## 10. Connecting (SW-7964, SW-7989, 24 December 2026)

Added after the sections above, for clients (postgres.md §9,
http-client.md §6).

- **The operation.** `connect: (Net.Address, Duration) → {Net} Result
  Socket Net.Error`, with `Net.Address = { host: Text, port: Nat }`. The
  socket is the kind `accept` gives. `Net.Error` gains `NoSuchName`,
  `Refused` and `TimedOut`.
- **The host operation.** `net.connect`, argument `Items [Words host,
  Number port, Number millis]`, answer `Number handle` or a failure as
  §2's. It waits, so it is marked as the operations of §6 are.
- **One limit for all of it.** In order: a malformed argument and a port
  over 65535 are `Other`; a full table is `TooMany`; a limit of no time is
  `TimedOut`, before any lookup; then the lookup; then the addresses.
- **The lookup** is the system's (`getaddrinfo`), which has no time limit
  and can't be interrupted, so it runs on a thread that owns only the
  name; at the limit the thread is left to finish and its answer dropped.
  At most 32 may be under way in the process, given up on or not;
  past that the answer is `TooMany`. A host that parses as an address
  isn't looked up. The lookup itself reads the short IPv4 forms (`127.1`,
  `2130706433`) as addresses. Any failure of the lookup is `NoSuchName`:
  the standard library gives the reason only in words.
- **The addresses** are tried one at a time in the system's order, each
  with the time left divided by the addresses left, but at least two
  seconds while that much is left (Go's rule, `net.partialDeadline`). The
  answer when none connects is the first address's failure; one that used
  up its share failed with `TimedOut`.
- **The socket** belongs to the host's `connect_one` until it is
  connected, which closes it on any failure, so no descriptor exists that
  is neither in the table nor closed. It does what the standard library's
  `connect_timeout` does, through `rustix`, with no unsafe code, but its
  `poll` watches the stop pipe too.
- **Stopping.** `send`'s rule (§3): a request to stop doesn't end a
  connect, which the request in hand may need, but the connect then has no
  longer than the stop allows, and is `TimedOut` at the end of that
  (SW-8175). The lookup is waited for on a channel, which can't be watched
  beside the pipe: one under way at the signal runs to the connect's own
  limit.
- **`Net.listenOnly`** is `Net.real` with a `connect` that answers
  `Other` and asks nothing of the host; both are `Net.onHost` with a
  function for connect. `Http.serve` runs on it, so `stitchwort audit`
  lists `net.connect` only for a program that puts `Net.real` on itself.
- **Scripted.** A `connect` reaches the next peer of the script, as
  `accept` does, whatever address it names (kept in `Net.Caller`'s
  `connectedTo`), and is `Refused` when none is left; `Net.Faults.connect`
  makes the first ones fail. A port over 65535 and a limit of zero answer
  as on the real network, in that order (`Net.World.connect`, with its
  laws `connectNoPort`, `connectNobody` and `connectReaches`).
- **Tests.** Loopback only: a program that connects to its own listener
  (`crates/cli/tests/running/net/connect.sw`), and for the time limit a
  listener whose queue is full, which answers nobody.

## 8. What I couldn't verify

Rust's listener defaults (address reuse, its queue); how each runner's
dispatch reaches `HostState` (I read only the table); `abstract type`, under
repair (SW-7679): until then `Socket` is a record std's docs say not to open.
