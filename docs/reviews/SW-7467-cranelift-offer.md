# SW-7467: offering the arm64 entry and exit change to Cranelift

22 December 2026. A draft for Matt. **Nothing has been posted.** Upstream was
read at `main` ff72488937.

## For Matt: is it worth offering?

**Not as an issue or a patch of our own. Someone got there two days ago.**
[Pull request 15767](https://github.com/bytecodealliance/wasmtime/pull/15767),
"aarch64: Reduce SP updates in prologues and epilogues", opened 20 December by
azihsoyn, is open and in review. It moves the stack pointer once for the
callee saves and the frame together, which is most of our change. It reports
1.8% less time over the Sightglass benchmarks on an M5 Pro (17% on one).

It differs from ours in one way: it keeps `stp x29, x30, [sp, #-16]!` and its
`ldp` as separate moves, so an entry and an exit move the stack pointer twice
where ours does once. We have not measured whether that costs anything. We
measured 1.84 times faster on one program, far more than their figures, so
that number may be useful to them.

**Recommendation:** open nothing. Let 15767 land. If you want to add something,
first have us measure its shape (our rewrite changed to leave the frame record
alone, on binary-trees; a small ticket), then post a short comment on the pull
request with both numbers. If it stalls or is closed, use the issue below.

**What it would ask of you**

- A GitHub account. A comment or an issue needs nothing more.
- For a patch: an introduction issue first, and a maintainer's `/vouch`.
  Until then automation closes your pull requests
  ([contributing](https://github.com/bytecodealliance/wasmtime/blob/main/docs/contributing.md)).
  The introduction must be written by you, with **no AI-generated text**
  (translation excepted).
- The [AI tool policy](https://github.com/bytecodealliance/governance/blob/main/AI_TOOL_POLICY.md):
  AI help is allowed, but a person reads everything before asking for review,
  answers questions and is accountable. No agent may post. AI may **not** be
  listed as co-author, so our `Co-Authored-By` lines must not go upstream.
  The policy strongly recommends writing descriptions yourself. Treat the
  drafts below as notes to rewrite.
- A patch needs approval from a core reviewer
  ([code review](https://github.com/bytecodealliance/wasmtime/blob/main/docs/contributing-code-review.md)).
  Expect at least one round on unwind information and on updating the
  expected output of about two dozen test files (15767 touched 23).
- I found no contributor licence agreement in the contributing guide. The
  code is Apache-2.0 with the LLVM exception.

**For us, whatever you decide:** two changes upstream will break
`crates/native/src/prologue.rs` at an upgrade. `main` now reloads x29 into a
temporary register when a tail call grows the argument area (0.136.2 used x29
itself), which our matcher does not expect. And 15767, if merged, removes the
pushes we look for, so the rewrite would have to be retired or cut down to
folding in x29 and x30. The test
`cranelift_still_writes_the_entries_and_exits_the_rewrite_knows` should catch
both.

## What upstream does now

- **arm64**
  ([abi.rs](https://github.com/bytecodealliance/wasmtime/blob/ff72488937/cranelift/codegen/src/isa/aarch64/abi.rs)):
  `gen_prologue_frame_setup` pushes x29 and x30 and sets x29.
  `gen_clobber_save` pushes each pair with `[sp, #-16]!`, then does one
  `sub sp` for the rest of the frame. `gen_clobber_restore` mirrors it. Still
  so on `main`; the changes to these functions since 0.136.2 are about tail
  calls, branch target protection and unwind records.
- **It is deliberate.** The comment in `gen_clobber_save` says a single
  subtraction with offsets might be more efficient, but that a slot may be
  beyond the 504 bytes a pair's offset reaches, that two-stage adjustment is
  more complex, and that they want it simple. It dates from
  [pull request 2710](https://github.com/bytecodealliance/wasmtime/pull/2710).
  Speed on out-of-order cores is not discussed there.
- **x86-64**
  ([abi.rs](https://github.com/bytecodealliance/wasmtime/blob/ff72488937/cranelift/codegen/src/isa/x64/abi.rs)):
  `push rbp; mov rbp, rsp`, one `sub rsp` for clobbers and frame together,
  then stores at offsets. So the arm64 form is not a shared design choice.
- **Related, none the same:**
  [13055](https://github.com/bytecodealliance/wasmtime/pull/13055) (draft,
  saves only lr in some functions),
  [7727](https://github.com/bytecodealliance/wasmtime/issues/7727) (let the
  register allocator place callee saves),
  [15378](https://github.com/bytecodealliance/wasmtime/issues/15378) and
  [14939](https://github.com/bytecodealliance/wasmtime/issues/14939) (open
  bugs in the same code: compact unwind with a pinned register, Windows
  unwind).

### Why the pushes might matter beyond simplicity

| Concern | What it means for a single move |
|---|---|
| Unwinding, SysV | The canonical frame address is defined from x29 before the saves, so save records keep their offsets. 15767's author confirmed this and added tests. |
| Unwinding, x29 | Folding x29 and x30 into the single move means x29 is set after the move. Until then the unwind records must define the frame from sp. This is the hard part of going further than 15767. |
| Windows arm64 | Its unwind codes describe instructions one for one. 15767's author found its change wrong in mid-prologue there; open. |
| macOS compact unwind | Needs adjacent register pairs at fixed places ([13586](https://github.com/bytecodealliance/wasmtime/pull/13586)). Locations don't change, so by reading this is unaffected; untested. |
| Signals, red zone | Safe if sp moves before any store and after the last load. Apple has a [128-byte red zone](https://developer.apple.com/documentation/xcode/writing-arm64-code-for-apple-platforms); we don't rely on it. |
| Stack probes | Emitted before the saves for large frames; unchanged. |
| Large frames | Offsets reach 504 bytes. 15767 keeps the pushes above 512 bytes in all. |
| Pointer authentication | `paci`/`auti` use sp at entry and exit, outside the changed stretch. |

## Draft issue (only if 15767 stalls)

**Title:** aarch64: prologues and epilogues update SP once per saved register pair

#### Feature

Allocate the frame record, the callee saves and the fixed frame with one SP
update on aarch64, and access the slots at fixed offsets, as the x64 back end
does for clobbers and frame.

This CLIF (`%f2` in `filetests/isa/aarch64/prologue.clif`) takes one integer,
builds 36 sums from it so that x19, x20 and x21 are needed, and returns the
last. Shortened here:

```
function %f2(i64) -> i64 {
block0(v0: i64):
    v1 = iadd.i64 v0, v0
    v2 = iadd.i64 v0, v1
    ;; ... v3 to v35, all live together; see the filetest
    v36 = iadd.i64 v34, v35
    return v36
}
```

Today:

```
stp x29, x30, [sp, #-16]!
mov x29, sp
str x21, [sp, #-16]!
stp x19, x20, [sp, #-16]!
...
ldp x19, x20, [sp], #16
ldr x21, [sp], #16
ldp x29, x30, [sp], #16
ret
```

Wanted (same registers at the same addresses, same number of instructions;
written by hand, not produced by Cranelift):

```
sub sp, sp, #48
str x21, [sp, #16]
stp x19, x20, [sp]
stp x29, x30, [sp, #32]
add x29, sp, #32
...
ldp x29, x30, [sp, #32]
ldr x21, [sp, #16]
ldp x19, x20, [sp]
add sp, sp, #48
ret
```

#### Benefit

Each push or pop needs the SP the previous one produced. We rewrote Cranelift
0.136.2's machine code into the form above and measured on an Apple arm64
machine, taking the least cycles of 5 runs. The programs are compiled to CLIF
by our own language's compiler.

| Program | Cycles before | after | Ratio |
|---|---:|---:|---:|
| binary-trees (short recursive calls) | 5.291 G | 2.882 G | 1.84 |
| constant folding | 3.681 G | 3.475 G | 1.06 |
| pattern matcher | 3.899 G | 3.698 G | 1.05 |
| Dijkstra | 2.139 G | 2.042 G | 1.05 |
| spectral-norm | 6.595 G | 6.475 G | 1.02 |

The change adds and removes no instructions. Not measured on other cores.

#### Implementation

Keep the current sequences where the save area is beyond a pair's offset
range or a stack probe is needed. Open questions about unwinding:

1. With x29 set after the SP update, should the records between define the
   CFA from SP, or is it better to keep the frame record as a separate push
   and combine only the rest?
2. Windows arm64 unwind codes would need to describe an allocation followed by
   saves at offsets. Extend `winarm64.rs`, or keep pushes there?
3. Does macOS compact unwind care about anything besides where the pairs end
   up?

#### Alternatives

Combine only the callee saves and the fixed frame, leaving the frame record
alone (simpler, two SP updates). Or rewrite the code after compilation, as we
do now, which depends on the exact instructions Cranelift emits.

## Sketch of a patch (untested, never compiled)

On top of 15767, which already stores the saves at offsets:

1. One predicate, used by all four functions: a frame record exists, there is
   something besides it, no incoming-argument resize
   (`tail_args_size == incoming_args_size`), and `16 + clobber_size +
   fixed_frame_storage_size + outgoing_args_size <= 512`. Exclude Windows.
2. `gen_prologue_frame_setup`: when it holds, emit only the landing pad or
   `paci`. All four functions already receive the `FrameLayout`.
3. `gen_clobber_save`:

   ```rust
   let below = stack_size + frame_layout.clobber_size; // under the frame record
   insts.extend(Self::gen_sp_reg_adjust(-((below + 16) as i32)));
   // stp x29, x30, [sp, #below]
   // add x29, sp, #below
   // then 15767's stores at [sp, #(stack_size + clobber_offset)]
   ```

   Unwind records: the hard part. `PushFrameRegs` and `DefineNewFrame` assume
   the frame record is pushed by the first instruction. Either a new
   `UnwindInst` that gives the CFA from SP until x29 is set, or restrict this
   path to `unwind_info=false` as a first step (13055 does the like).
4. `gen_clobber_restore`: `ldp x29, x30, [sp, #below]`, the other loads, then
   `add sp, sp, #(below + 16)`. `gen_epilogue_frame_restore` then emits
   no `ldp`, only the callee-pop adjustment it has now.
5. Filetests: update the expected output; add unwind tests at the 512-byte
   boundary.

Given step 3, I would not expect upstream to take this without a measured gain
over 15767 alone.

## Not verified

- The [Zulip discussion](https://bytecodealliance.zulipchat.com/#narrow/channel/217117-cranelift/topic/aarch64.3A.20Reduce.20SP.20updates.20in.20prologues.20and.20epilogues/with/652253024)
  linked from 15767 was not read.
- Neither 15767 nor the sketch was built or run; no CLIF was compiled here.
- The speed of 15767's shape on our programs.
- The GitHub searches were by keyword, over issues and pull requests, not
  every open item.
- Web use was read-only requests to GitHub and Apple's documentation;
  no request mentioned this project.
