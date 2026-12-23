# Review: listening sockets as host operations (SW-7709)

23 December 2026. Reviewed `192768da32..origin/lane/SW-7709` (`fb5500570a`,
34 files) by reading. Nothing was built or run: the lane's checkout had no
`target/release/stitchwort` during the review, so every statement below
about behaviour is from the code, and the ones about macOS are marked.

**Verdict: merge, once the lane's socket tests have passed on macOS.** I
found nothing that must change in the code first. The author worked on
Linux, and three things only a Mac exercises (below, "Run on macOS"); the
verifier should run them on Speedwell before the merge. Then the follow-ups,
the first four before `Http.serve` (SW-7710) leans on them.

## What holds

Checked against the code, in the order the brief asked.

- **The unsafe call** (`net.rs` `poll`): the pointer and length are one
  exclusively borrowed slice's; a negative descriptor is skipped. Sound.
- **Panics.** No index, arithmetic or `expect` outside tests can be reached
  with a bad argument. `slot_of` masks then `get`s; `find` indexes only what
  `slot_of` returned; deadlines are capped at a day before `Instant + Duration`;
  ports go through `u16::try_from`; a `Bytes` answer is cut to
  `bytes::MAX_LEN` before `Bytes::whole`. The reference runner's
  `record[0]`/`byte[0]` rely on the program being type-checked, as the
  neighbouring arms do.
- **Handles.** The whole number is compared (slot, count, key), so a closed,
  reused, wrong-kind, negative, huge or non-number handle is `Stale`. The
  count stops at `u64::MAX` (`has_room`), and from then on every `listen`
  and `accept` is `TooMany`: no wrap. 1,024 at once, checked before `bind`
  and before `accept`.
- **Descriptor leaks.** Every path that opens one either inserts it or drops
  it: `listen` checks room first; `accept` checks room first and drops the
  stream if `set_nonblocking` fails; `close` drops the `Open`. The stop pipe
  is made once. `Net::drop` closes the rest.
- **Waits.** `EINTR` restarts with the time left; `Instant` can't go back;
  a limit of zero reads once and answers; negative is a wrong-shape error;
  huge is a day. The timeout is rounded up to a millisecond, so no spin.
  `POLLHUP`/`POLLERR` wake the wait and the following `read`/`write`/`accept`
  turns them into `Closed`, `PeerGone` or an error answer; `POLLNVAL` can't
  arise, as the table owns every descriptor it polls.
- **Partial sends** loop on the rest; the limit covers the whole call.
- **SIGPIPE.** `stitchwort` has a Rust `main` (ignored at start-up) and the
  built executable's C `main` ignores it itself
  (`crates/standalone/src/lib.rs`). On Linux Rust's `write` also sends with
  `MSG_NOSIGNAL`; on macOS it doesn't (`MSG_NOSIGNAL` is 0 there, in the
  toolchain's `std/src/sys/net/connection/socket/mod.rs`), so on macOS the
  ignored signal is what the built program relies on.
- **Close-on-exec.** Rust's sockets, accepted sockets and `io::pipe` are all
  close-on-exec (`accept4(SOCK_CLOEXEC)` on Linux; `accept` then
  `set_cloexec` on macOS, not atomic, which matters only if another thread
  forks, and none does). Nothing inherits them.
- **Signals while waiting.** SIGINT/SIGTERM are blocked on the program's
  thread and taken by the signal thread, which flushes and re-raises
  (`crates/host/src/terminal.rs`), so Ctrl-C ends a program stuck in
  `accept`. Callers mid-request are reset; that is stage C's to improve.
- **accept's loop** goes round only on `WouldBlock`, `EINTR` and
  `ECONNABORTED`, each of which consumes its cause; `EMFILE` and the rest
  are answered, so a repeating error is the program's loop to pace
  (`Clock.pause`).
- **Output** is flushed before the four operations marked `waits`, on the
  machine, the reference runner and Node.
- **The kernel's view.** A `Bytes` built by the host is a list of `u8`s, so
  each `Byte`'s `small` holds (the reference runner's `Refl` is a true
  proof). `IO.host` answers `Absent` in `IO.simulate`, and nothing is stated
  about `Net.real` or `Clock.real` beyond that. `Socket.toNumberFromNumber`
  and `Clock.fixedPause` are by computation about definitions with no
  native. `crates/rt/src/natives.rs` is untouched, so every Bytes native and
  `BYTES_DATA_HASH` are bound by the same content hashes as before the
  move: a definition whose content changed would simply lose its native.
  The verifier should run the Bytes pin test once to confirm none did
  (`crates/cli/tests/extraction/extract.rs`, the test beside
  `binding.data.is_some() && binding.bound`). `Bytes.instOrd` is new text
  for the order the derived instance gave; `Bytes.instShow` prints the same.

## Run on macOS before merging

Not defects found, but the places where Linux passing says nothing:

1. `running::net::sockets_in_a_built_executable` and
   `sockets_on_the_machine`: the "rude" caller is the only test of SIGPIPE
   that can fail, and only on macOS.
2. `host::net::tests::a_caller_who_resets_is_gone` (rt): expects `PeerGone`;
   see F2.
3. `host::net::tests::the_table_is_full_at_its_limit_and_a_close_frees_a_place`:
   it returns early, having tested nothing, if the process's descriptor
   limit comes first. This shell's limit is 1,048,576, so it should run in
   full here; under a 256 limit it would not.

## Findings, ranked

None blocks the merge. F1 to F4 are worth doing before SW-7710 is merged.

**F1. Under `--js`, `Clock.elapsed` doesn't count from the first reading.**
`table.rs`: the Node body is `process.hrtime.bigint() / 1000n`, time since
an arbitrary moment, where the native body starts at zero and `Clock.real`'s
doc says "counts from the program's first reading of it". Differences agree;
a program that prints or compares a single reading doesn't. No test sees it
(`pause.sw` only subtracts). Fix: keep the first reading in the JS body and
subtract; add "first reading is under a second" to `pause.sw`.

**F2. macOS can answer a write to a departing caller with `EPROTOTYPE`,
which becomes `Other`, not `PeerGone`.** `system_failure` maps reset,
aborted, broken pipe and not-connected. On macOS `send` on a socket being
torn down is reported to fail with `EPROTOTYPE` now and then (Go issue
51538; Ruby bug 14713, whose fix treats it as the peer leaving; Python
issue 33450). A service would log "Protocol wrong type for socket" for an
ordinary hang-up, and the "rude" test could flake. Fix: on Apple targets,
`EPROTOTYPE` from `write` is `PeerGone`. Unverified here: one web search,
not reproduced.

**F3. Small answers go out as several packets and can stall about 40 ms.**
`send` writes each piece with its own `write` and the socket has Nagle's
algorithm on, so headers-then-body to a keep-alive caller is the classic
write, write, read stall against delayed acknowledgements. Not a
correctness problem. Fix: `set_nodelay(true)` on accepted sockets and one
`write_vectored` per call (or join small pieces).

**F4. The fake is kinder than the network** (item 3, below): the first
three differences there will let `Http.serve` pass its tests and fail in
use.

**F5. With one handle a program can make the others.** The key is the same
for every handle of a table and is in the number `Socket.toNumber` gives,
and counts run in order, so code handed one `Socket` can compute the
listener's number and `fromNumber` it. Since any code with `IO` can call
`IO.host "net.close"` directly, this is not a boundary today; it becomes
one if a library is ever given `{Net}` without `IO`. Cheap end state: draw
the 64 random bits per handle (kept in the `Slot`), not per table. Also:
`close` doesn't check the kind, so `Net.close (Socket.fromNumber
listener.toNumber)` stops the listener.

**F6. `Net.real`'s `send` succeeds in `IO.simulate`.** `net.send` answers
`Absent` for success and `IO.simulate` answers `Absent` for everything, so
a `send` to a made-up socket is `Ok ()` there, while `listen` and `receive`
fail. Harmless (no socket can exist), but the doc's "nothing is ever open"
suggests otherwise. End state: success is `Number 0`, so `Absent` is never
a success.

**F7. On macOS and the BSDs, `PortInUse` may not be reported when the two
listeners differ in interface.** Rust turns address reuse on; with it, BSD
systems are said to allow `0.0.0.0:p` beside another program's
`127.0.0.1:p`, which Linux refuses. Unverified (from memory, not run: it
needs a non-loopback bind). Worth one manual check and a line in
`Net.Error.PortInUse`'s doc if true.

**F8. The stop pipe is never written**, as the design says; so `Stopping`
can't happen on a real network yet, and `Clock.pause`'s "returns early once
the program has been asked to stop" is true of nothing a user can do. The
docs of `Net.Error.Stopping` and `Clock.pause` could say "(not yet)".

**F9. Small things.** `receive` allocates and zeroes 64 KiB a call, then
reallocates down: fine now, a reusable buffer in `Net` later. `waits(&name)`
searches the table on every host call. After a reset the real second
`receive` may answer `Closed` where the first said `PeerGone`; the docs say
only `close` is good after an error for `send`, and should for `receive`.

## 3. The fake against the real one

Where a service passes on `Net.scripted` and fails on a network, most
costly first; "cheap" means a few lines in `Net.sw`.

1. **Pieces arrive whole.** A `Says` is one `Arrived`; a network splits and
   joins anywhere, and caps at 64 KiB. A parser that assumes a request line
   in one piece passes. Cheap: a helper that turns bytes into one-byte
   `Says` steps (and one that joins a caller's steps), and a fake that cuts
   a `Says` over 64 KiB. An empty `Says` gives `Arrived` of nothing, which
   the real one never does: refuse or skip it.
2. **No time passes, and the fake clock doesn't know.** A silent caller is
   `TimedOut` at once, every time, and `Clock.fixed`'s `elapsed` doesn't
   move, so a loop that retries `receive` until a total deadline never ends
   under the fakes, and a slow-drip caller (each piece inside the limit,
   the whole past the deadline) can't be scripted. Not cheap inside `Net`
   alone: the end state is a scripted `Net` that performs `Clock.pause
   limit` on a timed-out `receive`, so the two fakes move together. This is
   a design point for SW-7710's deadlines.
3. **Closing with bytes unread costs nothing.** The real caller can lose
   the answer (the reason `finish` exists); the fake's caller hears
   everything. Cheap: on `close` with `Says` steps left and no `finish`,
   mark the caller (`reset: Bool`), so a test can assert it never happens.
4. **`send` never fails per caller.** After `HangsUp` or `Resets` is next,
   a real `send` soon answers `PeerGone`; the fake accepts it. `Faults.send`
   fails every send of every caller. Cheap: `send` to a caller whose next
   step is `Resets` is `PeerGone`; a fault that starts at the nth send.
5. **The listener is ignored.** `accept` works on any listener, never
   listened or already stopped (real: `Stale`), which is why the guide's
   test writes `Listener.fromNumber 0`, the function its doc says is for
   handler writers. `listen` twice gives the same listener and never
   `PortInUse`; port 0 comes back as 0. Cheap: the world keeps whether it is
   listening; tests call `Net.listen`.
6. **Never `TooMany`**, however many sockets are left open: a loop that
   leaks one socket per caller passes. The caller records show `open`, so a
   test can assert it; a limit in `Faults` would be cheap.
7. `Resets` is `PeerGone` for ever; the real one may say `Closed` next.

## 4. The public face

- **`Net.finish`** reads as "finish with this socket". It is half-closing
  the sending side: `finishSending` says so. A name users write is Matt's
  call; easy to change now, less so after `Http.serve`.
- **`Net.close` and `Net.stopListening`**: fine. **`Net.Received.Closed`**
  beside **`Net.close`** is a little confusable (theirs and ours);
  `HungUp` would match the docs' own words and `Step.HangsUp`.
- **`Duration`** has no order and no arithmetic: a deadline is written
  `(Clock.elapsed ()).toMicros - start.toMicros >= limit.toMicros`. It
  wants `Ord`, `plus`, `minus` (stopping at zero) and perhaps
  `Clock.since start`. Its field is public, so `{ micros = 5 }` works beside
  `ofMicros`.
- **What a user would get wrong:** expecting a whole message from one
  `receive` (the docs say not, twice: good); calling `close` straight after
  `send` (the guide explains `finish`: good); retrying on `TimedOut` in a
  test and hanging (the fake's doc says "no time passes", but not that such
  a loop never ends); treating a time limit of zero as "no limit" (it is
  "don't wait"; say so on `receive`).
- **`clock.pause` on a malformed argument**: right. `Clock.pause` returns
  `()`, the library's wrapper can only send a natural number, and the other
  `()` operations (`finish`, `close`) are silent in the same way. Only a
  direct `IO.host` call can be malformed.
- **Weaker runners.** `Net`'s doc and the guide say `--js` and the
  playground stop at the first operation. `Clock.real`'s doc says the
  playground can't pause. Not said: under `--js`, `elapsed`'s origin (F1),
  and that a pause there is whole milliseconds, rounded up. `Net` is IPv4
  only, which only `Interface`'s constructor comments show.

## 5. Tests that would pass if the code were wrong

- **Time limits have no lower bound.** `receive(…, 20)` answering `TimedOut`
  at once passes `a_silent_caller_times_out…`, and `send` answering
  `TooSlow` at the first full buffer passes `a_caller_who_never_reads…`.
  Assert the time waited is at least the limit, as the pause tests do.
- **Leaks.** No test opens and closes more than a handful, so a descriptor
  leaked per connection, or slots never reused, passes. A loop of 3,000
  accept-and-close with `slots.len()` asserted small would catch both.
- **Exhaustion of the count** (`opened == u64::MAX`) is untested; a unit
  test can set the field.
- **SIGPIPE** can't fail on Linux (above). **Close-on-exec** has no test,
  and no program can start a child yet.
- **`Everywhere`** is never listened on: a wrong address for interface 1
  passes. A unit test can bind it at port 0 and read the local address.
- **`EMFILE` in `accept`, `ECONNABORTED`, `EINTR`**: untested, and hard to
  test.
- **`Bytes` as a list on the machine** (`bytes_buffered == 0`, a changed
  `Bytes` declaration): `wire_of`'s and `wire_value`'s list arms are run by
  no test I found.
- **The browser's `Elapsed`** (`wasm32`) is compiled by no test here.
- **The fake against the real** agree on one friendly session, chosen so
  they would; it doesn't show the differences in section 3.
- The stop pipe is driven only by a test-only writer, which is all there is
  to drive.

## Sources

- Go issue 51538, "net: EPROTOTYPE surfaced from write() on macOS due to
  kernel bug": https://github.com/golang/go/issues/51538
- Ruby bug 14713 (retry on unexpected `EPROTOTYPE` on macOS):
  https://bugs.ruby-lang.org/issues/14713
- Python issue 33450, "unexpected EPROTOTYPE returned by sendto on MAC OSX":
  https://bugs.python.org/issue33450
- Rust 1.99.0 standard library, read in the toolchain's sources:
  `std/src/sys/net/connection/socket/mod.rs` (`MSG_NOSIGNAL`, `write`),
  `socket/unix.rs` (`accept`, `SO_NOSIGPIPE`), `sys/pal/unix/mod.rs`
  (SIGPIPE at start-up).
