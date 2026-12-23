# Review: the sockets' follow-ups (SW-7754), and the clean stop's host code (SW-7696)

Reviewed by reading: 3f9e4e9949 and 5787af5672 on `lane/SW-7754` against
fb5500570a, and 33059fa22b on `origin/lane/SW-7696` (`stop.rs`,
`terminal.rs`, and its changes to `net.rs` and `table.rs`). A paper review:
no cargo builds, no cargo tests, nothing of Stitchwort's run. One thing was
run: a 30-line Python script on this Mac (Darwin 27.3.0) for finding 1.

**Verdicts.** SW-7754: **merge after one fix** (finding 1). SW-7696's stop
code: **merge**; nothing found that is wrong, three notes. The two branches
both start at fb5500570a and will conflict (finding 9).

## SW-7754: fix first

1. **High, macOS: a caller who resets before it is accepted makes `accept`
   fail.** `accept` now sets no-delay on the new socket and returns the
   system's error if that fails (`net.rs`, `Net::accept`). On macOS,
   `setsockopt(TCP_NODELAY)` on an accepted socket whose peer has already
   reset fails with `EINVAL`. Seen: a Python listener on 127.0.0.1, a caller
   that connects and closes with `SO_LINGER` 0, then accept and set
   no-delay: `EINVAL` 200 times of 200; a caller that closes or shuts down
   in order: no error, 200 of 200. So any remote caller can make `accept`
   answer `Err (Other "Invalid argument…")` at will. `Http.Serve.loop`
   (on SW-7696) pauses `settings.retryPause` and tries again, so each such
   caller stalls the service for a pause; a loop written as the std's own
   `Net.serveEcho` (`Err _ => Net.stopListening listener`) stops serving.
   Before this commit the socket was handed over and the first `receive`
   said `PeerGone`. The stream is dropped on the error path, so no
   descriptor leaks. Fix: ignore a failure of `set_nodelay` (it is a
   tuning, and the socket is good or will say `PeerGone` itself); a test
   that resets before `accept` (the present `reset` helper resets after).
   Not checked on Linux, where I know of no such failure.

## SW-7754: can follow

2. **Medium-low: more pieces than the system takes in one write is
   untested.** `send` passes every non-empty piece to one `write_vectored`.
   Whether that is right for more than `IOV_MAX` (1,024) pieces rests on the
   standard library passing only the first 1,024 and reporting a partial
   write, after which the loop is correct. I believe it does, but could not
   read its source here; if it did not, the write would be `EINVAL` and the
   answer `Other`. The largest test has 300 pieces. A test with 2,000
   one-byte pieces settles it.
3. **Low: a write that reports "would block" straight after `poll` says
   "ready", repeatedly, spins without looking at the clock.** The time
   limit is only consulted inside `wait`. I know of no system that does
   this for a TCP socket; a check of `until` at the top of the loop in
   `send` and `receive` would make the limit hold whatever the system does.
   The limit is otherwise kept across retries: `until` is one moment for
   the whole call, an interrupted wait goes on with the time left, and
   after the limit a write goes on only while it doesn't have to wait.
4. **Low: where the 64 bits come from.** `host::random_seed()` is the
   output of a hasher keyed by `std`'s `RandomState`: the system's entropy
   once per thread, the key then stepped for each new state, so later keys
   are a keyed hash of a counter, not fresh entropy. That is enough for
   what the module claims (a number made up or worked out is not a handle),
   and correctness never rests on it: the count alone makes a number name
   at most one handle. Two things to know. `set_random_source` replaces it
   process-wide (two tests install constants, the playground its own);
   with a constant, every key is equal and only the count separates
   handles. And if the system can't give entropy, the standard library
   panics; that would be at the process's first hash map, long before a
   socket.
5. **Low: `net.stop` is the listener's close, and `stop.heed` is the clean
   stop.** Two meanings of "stop" one row apart in the table once both
   branches are in. `net.unlisten`, or `net.stopListening` as std says it.

Checked and right: zero-length pieces are dropped before the write, so
`advance_slices` never leaves an empty piece at the front and a write of 0
can only mean the connection takes no more; a send of nothing answers
`Number 0` without touching the socket; a malformed piece is refused before
anything is sent. `close` and `net.stop` reach a slot only through
`slot_of`, which compares the whole number, and then only if the kind is
theirs; a second close finds nothing, so a slot is never freed twice.
`EPROTOTYPE` is read as `PeerGone` only for `send` and only on Apple, which
is where it is documented to occur. Early returns: `listen` keeps the stop
pipe it made if `bind` fails (reused by the next), and the listener and the
accepted stream are owned locals dropped on every error path.

## The fake (`Net.scripted`): where a test would be misled

6. **Medium-low: `accept` ignores its listener.** The fake gives the next
   caller whichever listener is named: one never made, or one already
   stopped. The real network answers `Stale`. The std's own test does it
   (`Net.accept (Listener.fromNumber 0)` with no `listen`). A service that
   accepts after `stopListening`, or loses its listener, passes its test and
   fails for real. `world.ports` already knows which listeners are live.
7. **Low: port 0 can be `PortInUse`.** `listen 0` picks 49152 + the number
   of listeners so far, so `listen 49153` then `listen 0` is refused; a real
   port 0 never is. Pick the first port from 49152 that no listener has.
   Also a port over 65,535 succeeds in the fake and is `Other` for real.
8. **Low: `reset` is marked for bytes that haven't arrived.** A close is
   marked a reset if any later `Says` remains, even behind a `Waits`. For
   real, only bytes already received and unread reset the connection; a
   keep-alive caller closed at its idle limit, scripted as `[Says …, Waits
   an hour, Says …]`, is marked reset though it would have its answer.
   Conservative, but a test that asserts `reset == False` can't script that
   caller. Counting only `Says` before the first `Waits` would match.

Checked and right: `Waits` shorter than the limit is passed and the rest of
the limit applies to what follows, and the time waited adds up to the whole
limit on a timeout, so `Net.scriptedTimed` moves the clock as a real
receive would; a limit of zero still gives bytes that are there; the cap is
65,536, the host's `MAX_RECEIVE`; `Resets` is `PeerGone` for `receive` and
`send` from then on; a `send` after `finish` is `PeerGone`, as `EPIPE` is.
Only `receive` moves the fake clock (`accept` and `send` take no time),
which the doc says.

## SW-7696: the clean stop's host code

What a signal does, by moment:

| Moment | What happens |
|---|---|
| The program never heeds | `ask()` finds nothing and `end_by` runs the same steps, in the same order, as the code it replaced. Unchanged, but for the `ENDING` flag, which only matters with two enders |
| Before `stop.heed` | The same: ended at once |
| Waiting in `accept`, or in a pause | The byte wakes the `poll`; `Stopping`; the program has its limit |
| In `receive`, `send`, or computing | Not woken (they don't watch the pipe): the request goes on under its own limits, and the timer ends the program at the limit |
| A second signal | `end_by(second)` at once, without asking again |
| The limit passes | The timer thread ends it with the first signal's status |
| As `main` returns | If the table is dropped first, `forget()` leaves nothing to ask: ended by the signal. If `ask` took the writer first and the reader is then closed, the write fails (`SIGPIPE` is ignored: by Rust's start-up, and by `crates/standalone` for a built executable) and it is ended by the signal. If the write got in, the process exits with the program's own status while the timer sleeps. All three are a fair answer |
| The table already gone | `forget()` ran in `Net`'s drop: ended at once |

The signal thread touches only the `HEEDED` mutex (held elsewhere for an
assignment, poison ignored) and one byte to a pipe that at most one byte
per `heed` ever enters, so it cannot block. It is a thread in `sigwait`,
not a handler, so the lock is allowed. The timer thread inherits the
blocked signals and unblocks only the one it raises.

Notes, none blocking:

- **Low: the registration is the process's, the flag is the table's.** With
  two programs in one process, the first to end forgets the other's
  registration. Only tests do this today.
- **Low: the timer outlives a clean stop.** If the process goes on for
  longer than the limit after `main` returns (a profile report, say), the
  timer ends it by the signal. The user did send one.
- **Low: once asked, every pause returns at once** (the byte is never
  read), so a program that pauses in a retry loop of its own, not behind
  `accept`, spins until the limit.

## Both

9. **The branches conflict.** Both change `Net` in `net.rs` (SW-7754 moves
   the key into each slot; SW-7696 adds `heeds` beside the old `key`), add
   a row at the same place in `table.rs`, change `Net.Faults` and the
   scripted handler in `Net.sw` (`stopAfter` against `scriptedOn` and
   `Net.World`), and re-record the prelude snapshot. The second to merge
   needs a careful hand; `Http.Serve.loop`'s handling of `accept` errors is
   what finding 1 lands on.

Not done: 5787af5672's docs were not checked against the code line by line;
nothing was run on Linux; the standard library's `write_vectored` was not
read.
