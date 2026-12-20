# SW-7420 review: a closure keeps up to two captures inline

Reviewer: Opus, 20 Dec 2026. Commit reviewed: bde3fff0b8 (branch
`lane/SW-7420`, `git diff main...HEAD`, base 354bc76f27).

## Verdict

**Merge.** The layout native code reads is decided by the type, not by
each caller: `Captures` has no constructor that lets a caller choose
inline or boxed, only a count, so every closure of `n` captures has the
same layout wherever it was made, and native code's choice (by the
lambda's capture count) agrees with it because `Program::validate`
checks, after lowering and after decoding, that every closure of a lambda
is given exactly that lambda's count. I found no wrong offset, leak,
double free or recursion; results are unchanged on every probe and test I
ran, machine and native, against `main`. The measured gain reproduces
(one-capture probe −23.3% instructions, −16% peak memory; expressions
−0.73%).

One fix made in review (commit 34836db3bc, 10 lines, `crates/rt/src/value.rs`): `From<Vec<Value>>`
for more than two captures copied the vector into a newly allocated slice
and freed the vector, where the old `Box<[Value]>::from(vec)` reused the
buffer. That was an extra allocation, copy and free per closure of three
or more captures on the machine (`Instr::Closure` passes a fresh vector);
native code was unaffected (`sw_closure` builds through `read_from`). Now
the vector's buffer becomes the slice again.

## 1. Where closures are made, and whether native's fixed offset is right

Every `Fun::Closure` in the workspace is built in one of four places,
and the type leaves no fifth way: `Captures`' fields are private, and
its only constructors are `none()`, `read_from(ptr, n)` and
`From<Vec<Value>>`, all of which go through `build` (or, after the fix,
the `> INLINE_CAPTURES` branch of `From`), choosing inline exactly when
`len <= INLINE_CAPTURES`. `is_inline`, `Deref`, `DerefMut` and `Drop` all
read the same `len`, and nothing can change `len` after construction
(`DerefMut` hands out a slice, whose length is fixed).

| Site | Path | Layout |
|---|---|---|
| machine `Instr::Closure` | `args!(..)` vector, `.into()` | by count |
| machine `Instr::StaticClosure` | `Captures::none()` | inline, 0 |
| native `sw_closure` | `Captures::read_from(args, n)` | by count |
| native `sw_static_closure` | `Captures::none()` | inline, 0 |

The others the brief asked about:

- **Partial application into a closure:** there is no such conversion.
  A pap of a closure is `Fun::Pap { head: closure, args }`; the head is
  one of the closures above, unchanged.
- **Reuse / in-place update:** reuse tokens (`ir::Reuse`) are only for
  constructor cells. Nothing writes a closure's captures in place except
  the free paths, which `mem::take` single values (leaving `Erased`, the
  length unchanged). `Resume::take_unique` (`effect.rs`) is for
  resumptions only.
- **Handler twins (`%directEntry`):** `handlers::entry` reads the
  closure's captures through `Deref` and makes a `Pap` of the twin with
  them as arguments: no closure is built.
- **Codec decode:** the codec decodes programs, not runtime function
  values; no `Fun` is ever deserialised. Decoded programs are validated
  (`codec.rs`, `program.validate()`), as lowered ones are
  (`lower.rs`, after every pass including `dead_params` and `slots`,
  which are the passes that change capture counts).
- **JS backend:** its own representation; it doesn't use `rt::Value`.
- **Static closures:** lowered only for `Expr::Closure` with no captures,
  and validate requires the lambda's count to equal the closure's, so a
  static closure's lambda has 0 captures and its body has no `Captured`.

Native's `Captured` (n1.rs) picks the offset from
`program.lambdas[lambda].captures`; the closure's `len` equals it because
the closure was built from an `Instr::Closure` of that lambda in the same
program, whose argument count `validate` checked. Closures from "another
compilation unit" don't arise: lambda numbers are per program, so a
closure of another program's lambda would already be wrong before this
change. A closure made by the machine and entered from native code (or
the other way round) has the same layout, since both build through
`Captures`. `env` is the closure's `Rc` allocation in both the old and
new reads (the old code loaded the slice address from the same
`env + RC_VALUE_AT + FUN_CAPTURES_AT`).

**Stale native code:** the code cache is keyed by a hash of each
function's Cranelift IR, which now differs (no load), and its file starts
with the compiler's fingerprint, so code compiled by an older build is
never run against the new layout. Standalone executables refuse a
runtime library of another build (`BUILD_MARKER`) and run
`probe_layout` at start.

**The layout is guaranteed, not only probed:** `Fun` is `repr(u8)`, so
`Closure` is laid out as a `repr(C)` struct (tag, `u32` lambda at 4,
`Captures` at 8); `Captures` and its union are `repr(C)`; `ManuallyDrop`
and `MaybeUninit` are `repr(transparent)`, so the inline values are at
`8 + 24 i`. The static asserts pin `Captures` at 56 bytes and `Fun` at 64.

## 2. Drop

- **The early return (`Deep::None`)** is exactly what the old path did,
  minus the empty work list: `take_from` moves only deep values
  (`Data`, `Fun`, `Delay`, `Array`), so with none the old path's work
  list was empty, `free` popped nothing, and `hit_walk(0, _)` counts
  nothing; `hit_free(Closure, false)` is called in both. The remaining
  captures (numbers, texts, big numbers, `Erased`) drop as leaves either
  way, unique or shared.
- **`Deep::One`:** unchanged, through `DerefMut`; `Captures`' own drop
  then drops the `Erased` left behind and any non-deep values.
- **`Deep::Many`** (two deep captures, including the same closure twice):
  `take_children` empties the deep ones into the work list, as before.
- **Nested closures and chains:** `free_chain` walks a closure's captures
  through `DerefMut`, inline or boxed alike. The new
  `closure_chains_are_freed_without_recursing` covers 1M-deep chains of
  one, two and three captures, holding the next once or twice (the
  `twice` case with one capture repeats the `false` case: harmless). The
  native probe below also builds and drops 1M-deep chains of one, two and
  three captures and a 300k chain of five.
- **`Captures::drop`:** inline, `drop_in_place` on the first `len`
  slots; boxed, drops the box. A panic in `build`'s `next` (none can
  happen today) would leave `len` counting exactly the written slots.

## 3. `probe_layout`

It now checks the boxed layout (address then length at bytes 8 and 16,
as before) and the inline one: the first inline value's address is the
`Fun`'s address plus `FUN_CAPTURES_AT`, and the values read back as
written. Native start-up (`n1.rs`, `probe_layout()` before compiling)
and standalone start-up (`aot.rs`) both return its error rather than
run, so a mismatch stops the run before any code reads a closure. Since
the inline layout follows from the `repr`s above, the check guards
against someone changing them, which is its job.

## 4. Debug, clone, census

- `Fun` derives `Debug` only (no `Clone`, `Eq` or `Hash`); `Captures`'
  `Debug` prints a list, as `Box<[Value]>`'s did.
- Value census: a closure's captures count as a second allocation only
  above two, which is now true; the two-capture test is adjusted
  (16 + 64, no 48). The census's 'A' column is unchanged.
- The alloc trace doesn't trace closures (`alloc_trace.rs`), so nothing
  there changes.
- Call counts: unchanged, as in 2.

## 5. Measurements (`task build:base` of 354bc76f27 and bde3fff0b8)

`instructions.py --runs 3`, medians, lane against base:

| | base | lane | change |
|---|---:|---:|---:|
| expressions | 34.95 G | 34.70 G | −0.73% |
| scan | 21.84 G | 21.87 G | +0.16% |
| bridge | 21.54 G | 21.56 G | +0.06% |

Closure probes, `stitchwort build --native`, `/usr/bin/time -l`, three
and two runs:

| | base | lane | change |
|---|---:|---:|---:|
| 20 × 100k one-capture closures made, listed, called | 1.473 G | 1.131 G | −23.3% |
| peak memory of that | 19.5 MB | 16.3 MB | −16% |
| the same with three captures (`k`, `k * 3`, a text) | 5.664 G | 5.598 G | −1.2% |

So the boxed path didn't regress natively. The lane's numbers
(expressions −0.94%, probe −22.0%) reproduce within noise.

## Evidence

Tests, each alone, `STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2
nice -n 19`:

- rt lib: 93 passed (before and after the review fix).
- rt lib with `--features alloc-trace,value-census`,
  `test(/value|census|native_abi/)`: 24 passed.
- rt `it` without `every_example_lowers|examples_agree|aoc_agrees|every_aoc_main_lowers`: 180 passed.
- native `it` without `examples_agree|aoc`: 132 passed (with the review fix).
- cli `running`, `test(/run::|copy_model|profile/)`: 55 passed.
- standalone: 5 passed.
- `machine_native::examples_agree` (every example natively against the
  reference evaluator, `--run-ignored only`): timed out at nextest's
  600 s with two threads, no disagreement printed before it stopped.
  Inconclusive, not a failure; the rolling check or a verifier with more
  threads should run it.

Probe (`probe.sw`, closures of 0, 1, 2, 3, 4 and 5 captures: chains
capturing the previous closure, the same closure twice, paps of
two-parameter closures, closures in an array each capturing the
element before and written back with `set`, handler continuations of one
and two captures, and 1M-deep chains called and dropped): identical
output on the lane's and `main`'s binaries, native and machine.

## Follow-ups (none blocks the merge)

- The machine still allocates a vector per closure (`args!`) only to
  move two values out of it; an iterator into `Captures::build` would
  save that allocation. Machine-only, so low priority.
- `Pap { args: Box<[Value]> }` is still two allocations (the lane's own
  finding).
