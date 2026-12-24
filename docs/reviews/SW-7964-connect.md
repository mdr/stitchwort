# Review of `net.connect` (SW-7964, SW-7865)

Branch `origin/lane/SW-7964`, commits 0df3a9eefe and f2740779f7 (the second only re-records the
prelude's hashes), against 60584dc4bc. Reviewed on macOS (Darwin 27.3, the lane was built and tested
on Linux only), 24 Dec 2026, with the compiler built from lane/SW-7979 at 3af2bff00f, which has this
branch merged, and that worktree's std.

## Verdict

**Merge.** In the host code I found no leaked descriptor, thread or table slot, no socket used after a
failure, no wait past the limit, no panic and no overflow, and it behaves on macOS as its docs say on
every runner I tried. Nothing needs fixing before the merge. Three things are worth a follow-up
ticket each (M1 to M3 below), one of them a decision for Matt (M3: every `Http.serve` service now
says in `--trust` that it can connect out). The rest are small.

## What I ran on this Mac

| What | Result |
|---|---|
| The lane's `crates/cli/tests/running/net/connect.sw` under `run`, `run --machine`, `run --reference`, `run --native --verbose` ("the machine executed 0 instructions"), and executables from `build`, `build --native`, `build --optimize` (clang) | the seven lines of `CONNECT_SAYS`, identical on all seven; `localhost` gives `::1` first here, is refused, and 127.0.0.1 then connects |
| The same under `run --js` | refused before running, `E-JS-HOST` (wording: L4) |
| `stitchwort test --std Net/Net.sw`, `Bytes/BigEndian.sw`; the guide's `net-client.sw` (`test` and `run`) | 39 passed; 3 passed; 2 passed, and `run` prints "the service is down" |
| My probe `try/probe.sw` (edge cases, below) | see the findings |
| My probe `try/pipe.sw`: send on a connected socket after the peer closed, under `run` and in a `build --optimize` executable | "sent, PeerGone, PeerGone; still running", status 0: no SIGPIPE death on macOS |
| My probe `try/stop.sw` in a built executable: SIGTERM one second into a 12 s connect to a listener whose queue is full | without `stopCleanly`: ended 0.08 s after the signal, status 143. With `stopCleanly (within := 3 s)`: ended 3.34 s after, status 143 |
| `probe/p.rs`, `probe/q.rs` (std only, no Stitchwort): what macOS's lookup and `connect_timeout` do | below |
| The rt unit tests `test(/host::net/)` in a worktree of the branch | see the end of this file |

Not run: the CLI test binary itself (`connecting_in_optimized_native_code`,
`sockets_in_optimized_native_code`): I ran what the first one runs by hand, as above, and did not run
`serve.sw` optimized.

All the probes are in `/private/tmp/claude-550/s/318779087158/scratchpad/lane-7964r/` (`try/`,
`probe/`). They reach loopback only; `nowhere.invalid` is answered by the system without a resolver
(23 ms here).

## The author's four open points

1. **Optimized native code with clang:** `build --optimize` of `connect.sw` and of my `pipe.sw` run
   correctly here.
2. **A real connect that times out, off Linux: yes, there is a loopback way on macOS.** A listener
   that never accepts answers the first 128 connects (std's backlog) and then drops the request, as
   Linux does: the 129th `connect_timeout` returns `TimedOut` at its limit (`p.rs`: "first TimedOut at
   connect 128 after 300.47 ms"; through Stitchwort, 200 connects with 300 ms each gave "connected
   x125, TimedOut x75"). So the test that is `#[cfg(target_os = "linux")]` can run on both: connect
   until the first failure instead of `listen(fd, 0)`, which also removes its `unsafe`. Forty
   timed-out connects left the lowest free descriptor where it was (132 before, 132 after, `q.rs`).
3. **A stop signal while a connect hangs:** measured, above. A service is not held past its stop
   time: the signals thread ends it at the stop limit plus the quarter-second margin whatever the
   connect's own limit. What is lost is the clean end (L5).
4. **32 lookups:** the number is fine as a cap; the way places are spent is not quite (M1).

Its two claims: *nothing is issued a handle on failure* is true by reading (`insert` is reached only
in the `Ok` arm, after `set_nonblocking` succeeded) and by running (1,100 refused connects in one
program never reached `TooMany`). *`connect_timeout` owns the socket until it returns* I could not
read: this toolchain (rustc 1.99.0) has no library source installed. It is what I remember of std,
and the descriptor counts above and the lane's own 500-refusals test agree with it on macOS.

## Findings

### Medium

**M1. A connect by name with no time left still starts a lookup, and abandoned lookups lock out
other names.** `connect` looks at the time left only after the lookup (`net.rs`, `within` is called
before the `left.is_zero()` test). With a limit of zero `within` spawns the thread, waits no time,
answers `TimedOut` and leaves the thread holding one of the 32 places until the system answers it.
From `probe.sw`:

```
40 zero-limit lookups of a slow name: TimedOut x31,TooMany x9
1 ms by name: TooMany
```

The second line is a connect to `localhost`, straight afterwards: refused `TooMany` because lookups
of *another* name, which nobody is waiting for, hold the places. The docs promise "`TimedOut` at
once, for a limit of zero" and the scripted network always gives it, so this is also a place the two
disagree. Fix: answer `TimedOut` before the lookup when no time is left. The wider effect stays, by
design and documented: the cap is the process's, so a client that retries one unresolvable name with
short limits can make connects to every other name `TooMany` for as long as the system's lookup
takes. That is the right trade against threads without end, and 32 is enough for one retry a second
against a lookup that takes half a minute. A test: the zero-limit loop above, expecting no `TooMany`.

**M2. A name's first address can take the whole limit.** Each address gets all the time left, so if
the first swallows packets the second is never tried. On this Mac `localhost` is `[::1, 127.0.0.1]`,
and a name with an IPv6 address that goes nowhere and a working IPv4 one is the ordinary case of
this: the connect is `TimedOut` every time, although one address works. What others do (pages read
24 Dec 2026):

- Go divides one limit among the addresses. `Dialer.Timeout`: "When using TCP and dialing a host
  name with multiple IP addresses, the timeout may be divided between them"; `DialTimeout`: "the
  timeout is spread over each consecutive dial, such that each is given an appropriate fraction of
  the time to connect" (https://pkg.go.dev/net#Dialer). It also starts a second family's attempt
  after `FallbackDelay`, 300 ms by default.
- libpq gives every address the full time: `connect_timeout` "applies separately to each host name
  or IP address", and "all the hosts and addresses will be tried in order, until one succeeds"
  (https://www.postgresql.org/docs/current/libpq-connect.html). So its total is the limit times the
  number of addresses.
- Rust's `TcpStream::connect` and Python's `socket.create_connection` try each in turn, with no
  limit shared between them (https://doc.rust-lang.org/std/net/struct.TcpStream.html: "`connect`
  will be attempted with each of the addresses until a connection is successful";
  https://docs.python.org/3/library/socket.html#socket.create_connection).
- RFC 8305 (Happy Eyeballs v2, §5) starts the next attempt after a delay without waiting for the
  last to fail: "One recommended value for a default delay is 250 milliseconds"
  (https://www.rfc-editor.org/rfc/rfc8305.html).

None of them lets the first address use all of a shared limit. For this client I would take Go's
rule: each address gets the time left divided by the addresses left. It stays one socket at a time,
no more threads, "one limit for all of it" still holds, and a dead first address costs half the
limit instead of all of it. Racing the addresses (RFC 8305) is more than a database client on a
private network needs. This changes no types, so it can follow the merge; the sentence in the docs
("each tried ... with what is left of the limit") changes with it.

**M3. For Matt: every service now lists `net.connect` in its trust report.** `Net.real` handles the
whole ability, `Http.serve` runs on `Net.real`, and the report counts every operation a handler
could perform. So chapter 12's sample service, which calls nobody, goes from 15 things to 16, and
the lane added a paragraph to the guide explaining why `net.connect` is there. The report is weaker
for it: "this service can't connect out" was something a reader could see before, and can no longer
be seen for any service on the network. Options: (a) leave it, as merged; (b) `Http.serve` runs on a
handler that answers `connect` with an error and performs no `net.connect`, and a service that calls
out puts `Net.real` on itself; (c) connecting becomes an ability of its own. I'd recommend (b): it
keeps one `Net`, and the report says "connects out" exactly for the programs that do. It is a
question of what is trusted and what users read, so his.

### Low

**L1. Where the pretend network and the real one differ.** Order of answers and values, found by
reading both and checked (`try/scripted.sw`, `try/probe.sw`):

| Call | Real (macOS) | `Net.scripted` |
|---|---|---|
| port 65536 | `Other "65536 is not a port…"` | connects (its `listen` does refuse such a port) |
| port 65536 and a limit of zero | `Other` (the port is looked at first) | `TimedOut` (the limit is looked at first) |
| port 0 | `Other "Can't assign requested address (os error 49)"` | connects |
| a limit of zero, by name, with 32 lookups under way | `TooMany` (M1) | `TimedOut` |
| a limit over a day, with a `TimedOut` fault | waits a day | pauses the whole limit on the clock |
| 1,024 handles open | `TooMany` | connects |

The first two are worth making agree (check the port first in `scriptedOn`); the rest are the
script's nature and fine. No type of error is lost on the way: `Net.errorOf` has all ten codes, the
host sends only those ten names, an unknown code or a wrong shape becomes `Other`, and a number that
isn't a handle's (negative) is `Other` too. Where `errorOf` is lossy is in the host, by choice: every
failure of the lookup is `NoSuchName`, a resolver that could not be reached included (the docs say
"or couldn't ask"), so a program can't tell "no such name" from "try again"; std gives the reason
only in words.

**L2. The time limit on a real connection is tested on Linux only**, and needn't be: point 2 above.

**L3. Some "names" are addresses to the system.** `127.1`, `2130706433` and `0x7f.1` don't parse as
Rust addresses, so they go to the lookup, which reads them as 127.0.0.1 and connects (`probe.sw`:
"127.1 …: connected", "2130706433: connected"). The docs say an address is `127.0.0.1` or `::1` and
"isn't looked up". Harmless for a client of a fixed database; it matters to a program that decides
by the host's text where it may connect. A sentence in `Net.Address`'s doc would do.

**L4. The `--js` wording in the docs is not what is printed.** `Net.sw`'s doc, the guide and
`docs/syntax.md` say a program stops with "this runner can't perform `net.listen`" (or
`net.connect`). What `run --js` prints for `connect.sw`, before running anything:

```
[E-JS-HOST] Error: this program can't run under `--js` yet
  `Net.real` calls the host operation `net.listen`, which Node has no code for
```

It names `net.listen` for a program that only connects (the first operation in `Net.real`), which is
why the lane's test asserts only "`net.". The wording for `listen` predates this lane.

**L5. A clean stop is lost to a long connect, and the guide's sentence is half the story.** Chapter 8
now says a program that asked for a clean stop "finishes its `connect` first, within the connect's
own limit". True only when that limit is shorter than the stop time: measured, `stopCleanly (within
:= 3 s)`, a 12 s connect, SIGTERM: ended 3.34 s later with status 143. With `Http.serve`'s 8 s stop
time, a handler that connects to a database with a limit of 8 s or more turns a clean stop into a
kill whenever the database is unreachable at that moment. Not a fault in the host (the same holds
for `receive`); the guide should say "if the limit is shorter than the stop time", and a client
library should keep its connect limit well under it.

**L6. The docs of the design.** `net.rs` cites docs/proposals/net.md §2 and §3 for `net.connect`,
and net.md says nothing of connect; its design (one limit, addresses in order, which failure is
reported, the lookup thread) is only in the code's comments and postgres.md §9's one line.
host-abilities.md still sketches `connect: (Text, Nat)` with no limit.

**L7. No law covers connect.** `Net` has no theorems but the two about handle numbers. The scripted
counterpart of "a failed connect leaves nothing open" (a `connect` that answers `Err` leaves
`world.callers` as it was) would be a short one.

### Checked and found right

- **Leaks and use after failure (`net.rs`).** The table is checked for room before the lookup and
  nothing can fill it in between (`&mut self`, one thread). The lookup thread owns only the name and
  its place; the place is given back when the thread ends, when it can't be spawned (the closure is
  dropped), and if it panics. A stream that connects and then fails `set_nonblocking` is dropped. No
  argument reaches an index, `unwrap` or `expect`; the limit is capped at a day before it is added to
  the clock; ports go through `u16::try_from`.
- **Hostile names.** The empty name, a name with a space, 5,000 letters, and a NUL byte all come
  back `NoSuchName` in microseconds to milliseconds on macOS, without a panic (`p.rs`).
- **The lookup thread at exit.** The program returns and the process ends with the thread still in
  the system's lookup; nothing joins it. Seen in the zero-limit runs above, which ended at once.
- **macOS.** `::1` to the IPv4 listener is `Refused` (61) and the next address is tried; a full queue
  drops, as on Linux; a write after the peer closed is `PeerGone`, not a signal, in a built
  executable too; EINTR can't reach the connect, since signals are blocked outside the signals
  thread, and std's wait starts again if it did.
- **Big-endian (question 3).** `toNatBigEndianBigEndian` needs `fits: n < Nat.pow 256 width` and
  says the number comes back; `bigEndianToNatBigEndian` has no condition and says the bytes come
  back, leading zeros included; `lengthBigEndian` and `toNatBigEndianLt` give the sizes. Each says
  what its name and doc say. A number that doesn't fit is cut to its low bytes without a word:
  `(Bytes.bigEndian (width := 4) 4294967301).toNatBigEndian == 5` (`try/scripted.sw`). The doc says
  so and tells the caller to check; nothing makes the caller do it, and "what is written is
  `n % 256 ^ width`" is tested, not proved. For a protocol's length field a silent cut is a frame the
  other end reads wrongly, so the Postgres encoder must hold the proof or check. Worth a small
  ticket: a writer that takes `[auto fits: n < Nat.pow 256 width]` or answers an `Option`, for
  callers whose number comes from outside, and the `%` sentence as a theorem.
- **Question 4: nothing was missed.** Every exhaustive match on `Net.Error` in the repo has the three
  new constructors (`std/Net/Net.sw`, `std/Http/Serve.sw`, `crates/cli/tests/running/net/serve.sw`
  and `connect.sw`), and every handler of std's `Net` has the new operation (`Net.real`,
  `Net.scriptedOn`, `docs/reviews/postgres-session-probe/session.sw`). `docs/proposals/net/net.sw`
  declares an ability `Net` of its own and is untouched, rightly. Nothing in `aoc/`, `games/` or
  `tools/` uses `Net`. The trust report's list in guide chapter 12 was updated (M3).

## Tickets I would file

1. M1: no lookup when no time is left; test with the zero-limit loop.
2. M2: share the limit among a name's addresses (Go's rule), with the doc sentence.
3. M3: a D question for Matt on `net.connect` in every service's trust report.
4. L1 and L2 together: the scripted network refuses a port over 65535 before looking at the limit;
   the timed-out connect test on macOS too.
5. L3 to L6: doc sentences (addresses the system reads, the `--js` wording, the clean stop, net.md).
6. Big-endian: a checked writer and the `%` theorem.

## The rt unit tests on macOS

`cargo nextest run --release -p stitchwort-rt -E 'test(/host::net/)'` at f2740779f7: 33 run, 33 passed, among them every new test but the one compiled out off Linux (L2), including `a_name_with_no_address_is_no_such_name` (the empty name and "not a name") and `a_name_is_looked_up_and_its_addresses_tried_until_one_answers` (`::1` first here).
