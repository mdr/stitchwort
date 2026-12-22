# Review of SW-7442: a constant of closed data takes no step or frame on its first use

Branch `lane/SW-7442` (8aea926a35 and the perf log entry a5b7a644b9),
reviewed 22 Dec 2026 against `main`. Follows "Low: frame and step limits"
in [SW-7433-review.md](SW-7433-review.md).

**Verdict: merge.** The classification is sound, both runners treat the
constant the same way, the coverage claims hold, and the pin moves down
only. There is one low-severity finding: native code's stack-pointer
backstop is skipped on the uncounted path. It is worth a follow-up ticket
but doesn't block the merge. Nothing here needs Matt: the change only
lowers step and frame counts (D3447), with results, messages and hashes
unchanged.

## 1. The classification

`code::data_constants` accepts `Lit`, `Erased`, `DoneK`, `Ctor` of such,
and `Global` of a function, a native, or a constant already marked. Every
other form returns false, including `Call`, `Prim`, `PartialApp`, `Apply`,
`Closure`, `Let`, `Match`, `NumSwitch`, `If`, `Unreachable`, `Local` and
`Captured`. Each accepted form compiles to an instruction that can't call
code, run an effect, fail or check a limit:

- `Lit` becomes `Instr::Const` from the pool (`code.rs`, `Expr::Lit`).
  Texts, big numbers and `Chars` lists are built once at compile time, so
  a literal costs nothing per word under `number_words` either.
- `Erased` and `DoneK` are pool constants (`ERASED`, `DONE_K`). A `Ctor`
  holding `DoneK`, such as a suspended `Call o DoneK`, is a value. Building
  it performs nothing: the request only runs when a handler loop meets it.
- `Ctor` becomes `Instr::Ctor`, or `Const` of a tag when it has no fields.
  A constant body has no parameters and so no reuse tokens, so
  `CtorReuse` can't occur there. Allocation is bounded by the size of the
  body.
- `Global` of a function or native is `function_value` on the machine and
  the `global` helper's non-constant path in native code. Both build or
  fetch a `Fun::Global` value (`Erased` for a native of arity 0) and call
  nothing. Every global with no runtime parameters is a `Constant`
  (`lower.rs` maps `params == 0` to a constant), so no function
  referenced this way is a hidden thunk.
- A `Global` of a constant is accepted only when that constant is already
  marked. The loop computes a least fixpoint starting from all false, so
  a cycle (two constants waiting on each other) is never marked, and a
  constant referring to itself never is either. The comment's "constants
  are acyclic" isn't needed for this to be sound. The nested first uses
  inside a data body are therefore only of other data constants, so a
  data frame never reaches `enter_frame`, `count_step` or `push_frame`.

On the machine, `push_uncounted` pushes onto `frames`, so `frames.len()`
is one higher while the body runs, but nothing inside the body reads it.
`note_deepest` runs only on a limit error, which a data body can't raise.
Native code passes the caller's `frames` into the body, which is
equivalent. `Ret::Const` stores and pops the frame the same way in both
cases.

No other route enters a constant's code on first use in the guest:
`Ret::Const` appears only in `Instr::Global`, and native code's only
first-use site is `Gen::global`. The host's `Machine::global`
(`Ret::ConstHost`) and native's `Trampoline::Constant` still count the
root constant's frame, and they do so on both runners. That is
consistent, and is noted under Nits.

## 2. Physical stack (Low)

On the machine, frames are a heap `Vec`, so no host stack is involved.
In native code, each nested first use is a real Cranelift call. The
lane's data path skips `push_frame`, and **the stack-pointer check
(`STACK_LIMIT_AT`, the backstop behind the frame counter) lives in
`push_frame`**, so the uncounted chain has no stack check at all. Its
depth is bounded by the longest chain of data constants, each referring
to the next, that are first used inside one another. Since cycles are
excluded (§1), this depends on the size of the source and is not
otherwise limited. The space it uses comes out of `HOST_ROOM +
HELPER_ROOM` (16 MiB) beyond the counted frames.

Probe: a chain of `def c_i: List Nat := [i, ..c_{i-1}]` with
`STITCHWORT_NATIVE_FRAMES=20`. At 3,000 links, main fails with out of
frames, which is misleading for plain data, and the lane prints 3001. At
200,000 links the lane still prints 200001 (55 s, mostly elaboration),
so each frame is small (under about 80 B). A chain of several hundred
thousand hand-written or generated `def`s, or fewer with large frames,
would run past the guard page and crash instead of exiting with
out-of-frames. That is unrealistic, and before this change the same
program failed at the frame limit anyway, so the lane is a net
improvement. Still, a run that crashes is worse than a clean error.
Follow-up options, either of which is small:

- (a) In `data_constants`, mark a constant only when its depth in the
  chain of data constants is at most a small bound, such as 64. Deeper
  ones keep their counted frame. This is deterministic and the same on
  both runners, and it bounds the extra native stack at 64 × `max_frame`.
- (b) Keep the stack-pointer check alone on the native data path. It
  fires only where the alternative is a crash, but it would be a native
  exit the machine doesn't have, so (a) is cleaner.

## 3. Runners agree, and EXITS still covers a constant's computation

Both `the_allocation_traces_are_the_same` and
`resources_run_out_at_the_machines_points` pass. So do the n2b error-trace
sweeps.

`EXITS`'s `big` is now `count 40 18446744073709551616`. I dumped its IR
(`STITCHWORT_DUMP_IR=Main.big,Main.keep`) to check that the optimiser
doesn't fold it: it is `const Main.big = Main.count(40,
18446744073709551616)`, a `Call`, so it isn't data and its first use
enters a counted frame. It is first used inside `keep`'s `Succ` arm, from
inside non-tail recursion. The steps sweep runs out inside `count`'s
41-step loop under `big`'s frame. The frames sweep runs out at `big`'s
push or at `count`'s call inside it. So the error exits inside a
constant's first computation, with values live in `keep`'s frame, are
still swept.

Relaxing `k > 2` to `k >= 2` matches the explanation in the comment. A
tail shape's literal constant no longer takes a frame, so its least frame
limit drops to 2. The bound still demands at least two swept exits.

The new n1 test is a real regression test. The constant form
`Some (1, On)` is lifted, and the built form `Some (n + 1, On)` stays a
`Prim` in the IR. It is not folded to `1` by knowledge of the `0` arm, so
it is not a constant. CLI probe at depth 51, least
`STITCHWORT_NATIVE_FRAMES` that runs:

| | constant form | built form |
|---|---:|---:|
| main | 54 | 53 |
| lane | 53 | 53 |

So on main the test's equality fails.

## 4. The nat_shaped pin

The step pin moves from 254 to 242 and frames stay at 11. That is lower
than main's pre-SW-7433 value of 252: all data constants are now free,
not just SW-7433's. The test pins only these two numbers, both of which
are lower or equal. In the lane's own instruction table, no measure rises
beyond noise apart from the per-program moves in §5. No hash snapshot,
message or result changes.

## 5. Instruction moves

The moves are octopus +0.55%, expressions +0.3% and scan −1%, repeatable
across two rounds, with a geomean of about −0.25%. The work saved (a
dozen steps per run) is far too small to explain them. The lane's
explanation is plausible: the data first-use block loses two exits, which
changes Cranelift's liveness and block layout in cold and hot paths of
the functions involved. No program moves in a systematic direction, so
the change is neutral, and I didn't remeasure.

## Nits

- `Machine::global` and `Trampoline::Constant` (a constant evaluated as
  the host's root) still count a step and a frame for a data constant. It
  is consistent across runners and harmless. A one-line doc note on
  `Image::data` that "first use" means the guest's `Instr::Global` would
  make this explicit.
- The `data_constants` comment "Constants are acyclic" is an assumption
  the code doesn't need (see §1). Saying the fixpoint starts from false so
  that cycles stay unmarked would document why it is safe.

## Tests and probes run

- `cargo nextest run --release -p stitchwort-native -E
  'package(stitchwort-native) & binary(it) & (…)'`: 8 passed.
  - `n1::a_constant_of_closed_data_takes_no_step_or_frame`
  - `n1::the_allocation_traces_are_the_same`
  - `n1::resources_run_out_at_the_machines_points`
  - `nat_shaped::nat_shaped_types_agree_on_every_runner`
  - `n2b::{error_exits, tail_call_error_exits, closure_error_exits,
    text_fold_error_exits}_make_the_machines_allocation_trace`
- Probes on the worktree release binary (12:40, newer than the last
  source edit at 12:37) and on main's: the IR dumps of `EXITS` and of the
  deep probe, the depth-51 frame sweep in §3, and the 3k, 30k and 200k
  constant chains in §2.
