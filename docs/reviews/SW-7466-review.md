# Review of SW-7466: one stack-pointer move per entry and exit

22 December 2026, Opus. Of fc9e2378b0 on `lane/SW-7466`, against Cranelift
0.136.2's source (`Cargo.lock`; paths below without a crate are in
`cranelift-codegen-0.136.2/src`).

**Verdict: merge.** I found no way for the rewrite to change what a program
does. Two small things are worth fixing, before or after merging (1 and 2 below).

## Findings

High and medium: none.

**Low**

1. **A forgotten version bump would serve old code from the cache.** The cache
   file is stamped with the driver's fingerprint, which doesn't cover
   `crates/native`, and the key holds `prologue::VERSION`, raised by hand
   (`prologue.rs:45`). A fix to a wrong rewrite without a bump would leave
   users running the wrong code. Hashing `include_str!("prologue.rs")` into the
   key instead of the number would remove the step to remember, at the cost of
   a cold cache after a comment edit.
2. **The module's doc is wrong about arm64 Linux.** It says the runtime's
   trampolines are left alone because they sign with the stack pointer
   (`prologue.rs:31-33`). `cranelift-native` turns signing on only for macOS
   (`lib.rs`, `cfg!(target_os = "macos")`), so on arm64 Linux they are
   rewritten. That is correct: I compiled 50 shapes of the unsigned `SystemV`
   convention, and the 36 rewritten functions all passed the
   symbolic machine (the other 14 have no saves or a probed
   frame). No test in the branch covers that convention unsigned.
3. **The symbolic machine doesn't check that sp stays 16-byte aligned.** It
   does stay aligned: I added the assertion and every prologue test passed. Two lines in
   `Machine::run` would keep it so.
4. **x29 is set later.** In an entry it is set after all the saves instead of
   second, so a profiler that walks frame pointers and stops there misses the
   caller for a few more instructions. Harmless to the program: x29 always
   holds either the caller's or this function's value.

## 1. Matching

- **Encodings are exact.** Nothing is decoded with a mask. Each candidate word
  is compared whole with an instruction built from its own fields
  (`pushed_by`, `sub_sp`, the reload), so every fixed bit is checked. They
  agree with `isa/aarch64/inst/emit.rs:233-255`. A shifted immediate
  (`lsl #12`) or a size in a register doesn't match.
- **Ranges.** One move is used only if the highest offset is at most 504, the
  limit of a pair's; then the whole move is at most 520. Otherwise the push
  and pop are of at most 96 bytes (five saves of x19 to x28, and x29 with x30).
- **Entry.** It must be all the words before the first block, and its size must
  be the frame layout's. A probe, a vector save, a stack-limit test or an
  island inside it leaves extra words, so nothing is touched.
- **Exits.** The pattern is the whole undoing of this entry, down to
  `ldp x29, x30, [sp], #16`. What follows (freeing a tail call's room, checking
  the signature, the return or jump) is outside it and unchanged. Returns and
  tail calls restore with the same code (`abi.rs`, `gen_clobber_restore`;
  `emit.rs:3730`), and a tail call's arguments are in place before it.
- **Data is never matched.** Jump tables follow a `br`; far names sit behind a
  `b` over them (`emit.rs:3377`); islands come after a jump round them
  (`machinst/vcode.rs`, `do_emit`); constants come after the last block. The
  walk stops or jumps at each. An island inside an exit splits it, so it isn't
  matched.
- **Branches into the middle** can only go to a block start or a label inside
  one instruction's expansion. The first is in `bb_starts`, the second is
  tracked in `targets`. Only forward branches are tracked, which is enough:
  Cranelift's backward branches inside a block are loops within one
  instruction, and hold no exit.

If an exit were matched wrongly but ran from its top, it would still mean the
same: each stretch is equal to the one it replaces, whatever the other
stretches are.

## 2. Meaning

- Registers, sp, x29 and memory are the same, by the symbolic machine and by
  reading. Nothing live is ever below sp: the entry moves sp before it stores,
  and the exit loads before it moves.
- sp takes only values it took before, all multiples of 16.
- Return addresses: on macOS our own code signs with a zero modifier
  (`abi.rs`, `select_api_key`), and signing and checking are outside the
  stretches anyway.
- The stack test is ordinary code that reads sp after the entry. We don't use
  Cranelift's own `stack_limit`. x21, the step counter, is never saved
  (`is_reg_saved_in_prologue`), and the rewrite only copies registers it read.
- No word in a stretch has a relocation: all are sp-relative. The number of
  instructions is the same, so the pc map's stretches hold.
- No unwind information is written: `aot.rs` doesn't ask for it, and the JIT
  is built without the unwinder.

## 3. What it trusts from Cranelift

| | Sound? | If absent or changed |
|---|---|---|
| `bb_starts` | Yes. A start is dropped only when the block was emptied, and another at the same offset replaces it (`vcode.rs:878-890`). The list isn't in address order because of cold blocks; `finished` sorts it. | Empty: the entry is `Unknown`, nothing is rewritten, four tests fail (mutant 8) |
| `frame_to_fp_offset` | Yes: saves + fixed frame + outgoing arguments (`machinst/abi.rs:2477`, 1132) | Absent or different: `Unknown` |
| `machine_code_cfg_info` | It only records; no emission depends on it | Off: two tests fail on arm64 (mutant 12) |

## 4. The cache

- The key has the rewrite's version, or none. An older compiler's keys differ
  too, because the new flag is in the settings they hash. So neither reads the
  other's code.
- Every function of a program goes through `code_cache::define` (`n1.rs`, six
  calls). The other two `define_function` calls are `spike.rs` and a unit test.
- Code from the cache is defined as it is, not rewritten again. A second
  rewrite would do nothing: the new entry isn't the known pattern.

## 5. Do the tests catch a wrong rewrite?

Yes. I built one binary with ten switchable mutants of `crates/native`, plus
one of the cache key; all eleven were caught, and with none switched on
everything passed.

| | Mutant | Caught by |
|---|---|---|
| 1 | a pair's two registers swapped, in store and load alike | symbolic machine, shapes and programs |
| 2 | exit moves sp first, then loads from below it | the same ("reaches below the stack") |
| 3 | offset limit 512, not 504 | shapes only |
| 4 | branches into an exit ignored | unit test only |
| 5 | walk steps on through data | unit test only |
| 6 | frame size not compared | unit test only |
| 7 | only the first exit rewritten | shapes and programs |
| 8 | block starts missing | four tests |
| 9 | the key leaves out the rewrite | `native_code_with_and_without_the_rewrite_are_apart_in_the_cache` |
| 11 | `define` skips the rewrite | both program tests |
| 12 | `machine_code_cfg_info` not set | both program tests |

An upgrade that changes the pattern fails
`cranelift_still_writes_the_entries_and_exits_the_rewrite_knows`. It compiles
for arm64 whatever the host (the `arm64` feature is on in dev builds), so it
should fail on Overmind too.

## 6. Other targets

- **x86-64: no change.** `applies` is false, `define` takes its old path, and
  the new flag isn't set. Only the cache keys change, once.
- **arm64 Linux: it applies, and is right.** Our code there isn't signed, a
  form the shapes test covers; for the trampolines see finding 2. By reading
  and compiling only; nothing was run on arm64 Linux.

## 7. The instruction counts

Not the rewrite. const-fold (`20 5`) built by one compiler with the rewrite on
and off, five runs each, at a load that reached 23:

| | instructions |
|---|---:|
| rewritten | 18.417 to 18.449 G |
| as Cranelift writes it | 18.410 to 18.446 G |

One binary varies by 0.2% between runs, and by 0.8% on a run a fifth as long.
The lane compared two separately built compilers, each with its own runtime
library. The noise explains part of its 0.7%; I didn't find what explains the
rest.

## Not checked

- Nothing was run on Linux, and the speeds weren't measured again.
- No function large enough to have an island in it was compiled; that case is
  from reading.
- I didn't rerun the benchmarks' answers or any wider suite.
