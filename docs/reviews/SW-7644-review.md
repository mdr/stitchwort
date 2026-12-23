# Review of SW-7644: a large loop keeps its registers in variables

Reviewer: Fable, 23 Dec 2026, independent of the builder (Opus). Branch
`lane/SW-7644` at `889aed7ce2`; base is `main` at the branch point. Both
compilers were the builder's release builds (the branch's is byte-identical
to the worktree's `target/release/stitchwort`, built after the last edit of
`n1.rs`). No code was changed.

## Verdict: merge after fixes

The idea is right and it does what the ticket asks: every loop I tried runs
faster, and 100 random programs give the machine's answers. Two things should
be fixed first: the compile budget doesn't bound what it is there to bound
(F1), and with `--optimize` the wide frames do count, so recursion gets
shallower and builds slower (F2).

## Findings

### F1 (high): a straight-line function of a few hundred lines builds in gigabytes

The budget (`ONCE_UNWOUND`, `LOOP_UNWOUND`) counts registers handed over at
exits. A body with many registers and few exits passes it at any size up to
`ONCE_REGISTERS` (1,536), and Cranelift's cost for it grows with about the
square of its length (each arithmetic operation has a fast and a slow path,
so there are a few blocks an operation, and every variable is carried
through them). Arithmetic has no exits any more, so such bodies are exactly
the ones the change lets through.

One function, `let a1 := a0 * 3 + n + 1` and so on, then one call, then the
sum (`SW-7644-probes/stack.py 1 N 5 5`); `build --native`, fresh cache:

| lets | base: code generation, peak memory | branch |
|---:|---|---|
| 150 | 0.10 s, 365 MB | 0.33 s, 394 MB |
| 300 | 0.19 s, 392 MB | 1.33 s, 1,024 MB |
| 450 | 0.28 s, 317 MB | 3.15 s, 1,543 MB |
| 600 | 0.38 s, 326 MB | stopped at 2,260 MB after 4 s |

A list literal of arithmetic, a data table (`table.py N`):

| elements | base | branch |
|---:|---|---|
| 350 | 0.22 s, 337 MB | 1.65 s, 1,050 MB |
| 700 | 0.44 s, 391 MB | stopped at 2,582 MB after 5 s |
| 760 (1,525 registers) | 0.50 s | stopped over 2,000 MB |

The register file was introduced for long list literals (`large.rs`'s module
doc: 18 GB before it); this brings that back for the ones whose elements
aren't calls. Past about 767 elements the body has over 1,536 registers and
is cheap again, so the cost has a cliff on both sides. Several such
functions in one program are compiled one after another (12 of 200 lets:
6.8 s, 616 MB), so the count of them matters less than the size of one.

Wanted: a budget that also bounds registers times instructions (or blocks),
set from a measurement, so that no body the change newly keeps in variables
costs more than, say, twice its build on base. The performance log's "A
budget on registers times exits stops there" is true only of bodies whose
cost is in their exits.

### F2 (medium): with `--optimize` the wide frame is counted, so recursion is shallower

`n1::emit` leaves a once-pending body's frame out of `max_frame`, but the
clang route replaces that figure with clang's own (`aot.rs`, `frames.body`
from `Frames::add`), which is the widest of every body, the large ones in
variables included. So under `--optimize`:

- `stack.py 2 200 0 5000000` (two functions of 200 lets, then recursion five
  million deep): base `--optimize` runs it (frames of at most 1,472 bytes,
  stack 22,477 MiB); the branch says frames of at most 20,528 bytes, reserves
  the cap (65,536 MiB) and stops with "it recursed more deeply than allowed
  ... (3346775 frames pending)". The branch's `--native` build runs it.
  The log's "no program's recursion gets shallower" is false for this route.
- The same two functions take 15.0 s to build (clang 14.6 s) against 2.7 s
  on base, and twelve of them pass 2,000 MB (base: 9 s, 1,606 MB).

It is safe (the frames are counted, never under-counted). Either give clang's
report a kind for these bodies and take them out of `frames.body` while
their sum fits `ONCE_ROOM`, as `emit` does, or keep their register file on
the clang route. Clang's compile time for them needs its own look.

### F3 (low): the megabyte comes out of the host's room, not the helpers'

`floor_depth` is now `ONCE_ROOM` deeper, and `NativeExecutor::stack_floor`
still requires `HELPER_ROOM + max_frame` below that floor. Worked through
for a stack of exactly `native_stack`: the lowest address it asks for is
`HOST_ROOM - ONCE_ROOM` below the top less what the host used, so a crossing
made with more than 7 MiB (less `STACK_MARGIN`) of host stack above it now
fails with a depth error where it ran before. Below the floor the helpers
keep 8 MiB when the frame counter stops the run (the once-pending frames
fit above the floor then: `counter_fires_first` adds them), and 7 MiB when
the stack-pointer check does. So the safety argument holds, with at least
7 MiB for helpers in every case, but the comments on `HELPER_ROOM`,
`ONCE_ROOM` and `floor_depth` and the performance log describe a different
split, and `HOST_ROOM`'s doc should say 7. I didn't find a host that uses
7 MiB before crossing, and didn't measure what helpers use.

### F4 (low): tests

Read, not run (no cargo in this review). `a_large_loop_keeps_its_registers_in_variables`
fails without the change at `in_files(..) == []`, the right reason;
`a_large_recursive_body_has_a_register_file` passes either way, as a guard
should. Missing: a test that several once-pending bodies nested in each
other stay within `ONCE_ROOM` and that the one past it is counted in
`max_frame` (`n1.rs`, `once_frames + bound <= ONCE_ROOM`, the line the stack
argument rests on); one for `--optimize`'s frame (F2); and in
`a_large_loop_stops_where_the_machine_does...` the `number_words: true`
half doesn't assert that the loop is still kept in variables when compiled
with exits (`in_files` asks `registers_kept` with `false`), so it may be
testing the register file there.

## What held up

- **At most one frame pending.** `pending_once` walks everything reachable by
  `Call`, `TailCall` and `Global` and refuses any `Apply`, `TailApply`,
  effect operation or `Text.fold` in any of it, and any call back to the
  body. Closures, dictionaries, partial applications and `Delay` all run
  through `Apply`; handlers and resumptions through effect operations;
  nothing in the runtime calls back into native code below a helper
  (`frames.rs`: "Nothing nests", every crossing is from the runner). A body
  it only tail-calls replaces its frame, with no more parameters. Several
  different such bodies nested: their measured frames are summed and the
  first that doesn't fit `ONCE_ROOM` is counted as an ordinary frame.
  I found no hole by reading. `ONCE_ALL_REGISTERS`' "under 100 bytes a
  register" is not what the bound rests on (clang used 51).
- **Near the limit.** With a frame ceiling of 200 (`STITCHWORT_NATIVE_FRAMES`
  at build), twelve large functions nested in each other under and over
  plain recursion: 90 levels above and 90 below runs; 400 below stops with
  the ordinary message, natively and with `--optimize` (two functions).
- **The assertion** in `Crossing::context` can't be reached by a command:
  the only place outside tests that sets `number_words: true` is
  `crates/driver/src/counterexample.rs`, which builds a `Machine`.
- **Stops kept.** `Array.replicate`, `Text.repeat`, text building and
  `%tick` keep their exits whatever the option; number operations charged
  nothing without `number_words` before either (`charge_prim`).
- **Answers.** 100 random programs (`rand.py`, seeds 1 to 100: 117 large
  bodies, all kept in variables; big numbers, pairs and lists used several
  times, arrays, small helpers, in a line and in loops): `run --native`
  equals `run --machine` on all 100, and `build --optimize` on the 8 sampled.
- **Run time.** Nothing slower: two random loops at 100,000 turns ran 5.72 to
  3.26 G and 7.34 to 5.61 G instructions; a 400-arm `match` in a loop 0.186
  to 0.087 G; a chain of 120 conditionals (still a register file) unchanged.

## Not checked

- The new tests and any other cargo test weren't run.
- Step and frame limits inside a once-pending body from the command line
  (frees on every exit): only the lane's test covers it.
- What the helpers actually use of their room (deep values freed or compared
  at the bottom of the stack).
- Recursion at the real default depth (millions of frames) through a large
  body natively: 5 million deep ran; the limit itself needs tens of GiB.
- Linux and x86-64; the editor and `check` paths beyond reading.
- The native code cache across programs that decide differently for the
  same body; within one program, cached builds gave the same answers.

## Probes

`SW-7644-probes/`: `stack.py` (nested large functions between two
recursions), `table.py` (a list literal of arithmetic), `rand.py` with
`diff.sh` (the 100 programs), `bench.sh` (build and run on both compilers).
The shell scripts name the review's scratch folder and the builder's
compilers; change the paths at their tops to rerun them.
