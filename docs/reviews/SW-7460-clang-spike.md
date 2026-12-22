# `build --native` through clang: a spike (SW-7460)

22 December 2026, Opus. Stage 1 of
[native-gap.md](../proposals/native-gap.md) §5 (D4144). The question: three
programs' hand-picked bodies ran 1.2 to 2.1 times faster when clang compiled
the Cranelift IR we emit. Does that hold for whole programs on the real
runtime?

Everything here is **[measured]** on Speedwell (Apple M1 Pro, macOS) unless it
says **[estimated]**. Times are cycles from `/usr/bin/time -l`, least of 5 runs
in alternating order, at a load of 3.2 to 6.1.
rbmap-ck comes from a run of its own, 11 times at a load of 5, because one of its
figures in the main run was noisy.

It shipped as `build --optimize` (SW-7469). `STITCHWORT_NATIVE_C`, below, was
the spike's switch and is gone, so `SW-7460-probes/bench.py` needs the branch's
commit 9785ef2905.

## 1. The answer

**Yes, it holds.** From the same IR, on the same runtime, clang `-O1` makes
the six plain programs 1.50 times faster and the core ten 1.33 times. `-O2`
gives the same speed as `-O1`.

**But part of it has a cheaper cause.** Cranelift's function prologues on
Apple silicon move the stack pointer 6 or 7 times in a row where once would do.
Rewriting only those instructions, in place, makes binary-trees **1.84 times**
faster with no C compiler. On the other 17 programs it gives 0 to 5%.

| Times faster (geometric mean) | prologue fix over today | clang over today | clang over the fix |
|---|---:|---:|---:|
| plain six | 1.14 | 1.50 | 1.31 |
| plain, without binary-trees | 1.03 | 1.34 | 1.29 |
| core ten | 1.09 | 1.33 | 1.23 |
| wide five | 1.02 | 1.27 | 1.25 |
| all 18 | 1.06 | 1.31 | 1.24 |

**What clang costs:** 0.7 to 23 s to compile a program on one thread, where
Cranelift takes 0.04 to 1.4 s, or 0.004 to 0.14 s from its cache.

**Recommendation:** ship the prologue fix now: it is small and needs no
decision about a C compiler. Then decide clang on what it adds to the fix:
1.23 times on the core ten and 1.31 on plain programs, for builds that take
seconds. §8 has the detail.

## 2. Against the predictions

| Prediction (native-gap.md §5) | Result | |
|---|---|---|
| binary-trees at least 1.8 times | 2.62 | held |
| rbmap at least 1.2 | 1.52 | held |
| const-fold at least 1.2 | 1.35 | held |
| each plain twin at least 1.2 | expressions 1.22, dijkstra 1.45, **scan 1.19** | scan-plain just missed |
| their geometric mean at least 1.4 | 1.50 | held, but 1.34 without binary-trees |
| core ten between 2.3 and 2.7 times Lean | 2.25 | slightly better |
| stop line: plain mean under 1.25 | 1.50 | not reached (1.31 against the fixed Cranelift) |

The prediction's 3.15 for today is in seconds with start-up taken off. These
figures are raw cycles, on which today is 3.00. Scaling 3.15 by the measured
1.33 gives 2.37, inside the predicted range.

"Plain six" is this report's name for the programs the prediction names:
binary-trees, rbmap, const-fold and the three twins.

## 3. The table

Cycles in thousands of millions. "Fixed" is Cranelift's code with the prologues
rewritten (§5). Every run's output was compared with `expected.txt`.

| Program | today | fixed | clang -O1 | clang -O2 | Lean | today / fixed | today / O1 | fixed / O1 | today / Lean | fixed / Lean | O1 / Lean |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| pidigits | 3.52 | 3.52 | 3.51 | 3.51 | 3.20 | 1.00 | 1.00 | 1.00 | 1.10 | 1.10 | 1.10 |
| binary-trees | 5.30 | 2.88 | 2.02 | 2.02 | 1.77 | 1.84 | 2.62 | 1.42 | 3.00 | 1.63 | 1.15 |
| memory-game | 5.10 | 5.05 | 4.59 | 4.60 | 2.46 | 1.01 | 1.11 | 1.10 | 2.07 | 2.05 | 1.86 |
| dijkstra | 2.07 | 1.97 | 1.60 | 1.56 | 0.34 | 1.05 | 1.29 | 1.23 | 6.11 | 5.82 | 4.73 |
| octopus | 1.40 | 1.37 | 0.97 | 0.97 | 0.44 | 1.02 | 1.44 | 1.40 | 3.15 | 3.08 | 2.19 |
| disk | 6.95 | 6.89 | 5.76 | 5.78 | 1.42 | 1.01 | 1.21 | 1.20 | 4.90 | 4.86 | 4.06 |
| expressions | 7.27 | 7.08 | 6.12 | 6.08 | 1.41 | 1.03 | 1.19 | 1.16 | 5.14 | 5.01 | 4.32 |
| scan | 3.16 | 3.12 | 2.59 | 2.59 | 1.15 | 1.01 | 1.22 | 1.20 | 2.74 | 2.70 | 2.25 |
| matcher | 3.88 | 3.69 | 2.54 | 2.49 | 1.54 | 1.05 | 1.53 | 1.45 | 2.52 | 2.40 | 1.65 |
| bridge | 4.63 | 4.46 | 3.73 | 3.89 | 1.77 | 1.04 | 1.24 | 1.20 | 2.61 | 2.52 | 2.10 |
| **core ten** | | | | | | **1.09** | **1.33** | **1.23** | **3.00** | **2.77** | **2.25** |
| spectral-norm | 6.59 | 6.60 | 5.79 | 5.77 | 6.91 | 1.00 | 1.14 | 1.14 | 0.95 | 0.95 | 0.84 |
| const-fold | 3.76 | 3.59 | 2.79 | 2.81 | 1.81 | 1.05 | 1.35 | 1.29 | 2.08 | 1.99 | 1.54 |
| rbmap | 4.32 | 4.21 | 2.85 | 2.96 | 1.96 | 1.03 | 1.52 | 1.48 | 2.20 | 2.14 | 1.45 |
| rbmap-ck | 2.86 | 2.80 | 2.53 | 2.56 | 0.78 | 1.02 | 1.13 | 1.10 | 3.64 | 3.57 | 3.23 |
| mapops | 2.50 | 2.46 | 1.95 | 1.93 | 0.78 | 1.02 | 1.28 | 1.26 | 3.23 | 3.17 | 2.52 |
| **wide five** | | | | | | **1.02** | **1.27** | **1.25** | **2.20** | **2.15** | **1.72** |
| expressions-plain | 2.31 | 2.22 | 1.90 | 1.89 | 1.41 | 1.04 | 1.22 | 1.17 | 1.64 | 1.57 | 1.35 |
| scan-plain | 0.72 | 0.72 | 0.61 | 0.61 | 1.15 | 1.01 | 1.19 | 1.17 | 0.63 | 0.62 | 0.53 |
| dijkstra-plain | 0.82 | 0.78 | 0.56 | 0.56 | 0.34 | 1.04 | 1.45 | 1.39 | 2.41 | 2.31 | 1.66 |
| **plain six** | | | | | | **1.14** | **1.50** | **1.31** | **1.80** | **1.58** | **1.20** |

Instructions, in thousands of millions, and what each build costs. Clang is on
one thread. "Cranelift" is with an empty code cache. Sizes are in MB, and
"frame" is the bound on one level of recursion, in bytes.

| Program | instructions today / O1 / Lean | Cranelift ms | clang -O1 ms | clang -O2 ms | size today / O1 / O2 | frame today / O1 |
|---|---|---:|---:|---:|---|---|
| pidigits | 13.34 / 13.33 / 11.58 | 63 | 1,476 | 1,279 | 1.75 / 1.69 / 1.69 | 3168 / 2432 |
| binary-trees | 20.83 / 14.02 / 9.63 | 36 | 656 | 693 | 1.69 / 1.64 / 1.64 | 3008 / 2368 |
| memory-game | 12.88 / 9.52 / 2.08 | 387 | 7,224 | 7,957 | 2.49 / 2.16 / 2.15 | 4528 / 3040 |
| dijkstra | 10.27 / 7.82 / 1.43 | 614 | 11,332 | 12,041 | 3.06 / 2.53 / 2.50 | 4920 / 2896 |
| octopus | 9.05 / 6.46 / 2.27 | 435 | 8,109 | 8,623 | 2.63 / 2.25 / 2.23 | 3976 / 2768 |
| disk | 31.04 / 25.17 / 6.19 | 437 | 7,935 | 8,511 | 2.62 / 2.28 / 2.26 | 4528 / 2960 |
| expressions | 31.37 / 27.26 / 6.57 | 666 | 11,863 | 12,701 | 3.11 / 2.53 / 2.50 | 3688 / 2800 |
| scan | 15.70 / 13.19 / 6.56 | 612 | 10,838 | 11,761 | 2.93 / 2.45 / 2.43 | 4552 / 3008 |
| matcher | 20.85 / 14.30 / 8.34 | 1,365 | 23,334 | 25,149 | 4.41 / 3.37 / 3.31 | 4912 / 3216 |
| bridge | 21.28 / 17.22 / 10.10 | 309 | 5,792 | 6,352 | 2.31 / 2.06 / 2.04 | 4688 / 3152 |
| spectral-norm | 44.34 / 36.61 / 48.25 | 46 | 817 | 872 | 1.70 / 1.65 / 1.65 | 2720 / 2032 |
| const-fold | 18.09 / 13.85 / 4.80 | 63 | 1,100 | 1,179 | 1.75 / 1.69 / 1.69 | 2816 / 2160 |
| rbmap | 23.30 / 15.30 / 11.13 | 59 | 1,046 | 1,090 | 1.72 / 1.67 / 1.67 | 2784 / 2064 |
| rbmap-ck | 10.27 / 9.15 / 2.92 | 73 | 1,196 | 1,259 | 1.75 / 1.69 / 1.69 | 2784 / 2064 |
| mapops | 8.50 / 5.72 / 1.83 | 89 | 1,491 | 1,584 | 1.78 / 1.72 / 1.72 | 3392 / 2272 |
| expressions-plain | 11.39 / 9.67 / 6.57 | 61 | 1,030 | 1,074 | 1.74 / 1.69 / 1.69 | 2656 / 1968 |
| scan-plain | 3.59 / 2.91 / 6.56 | 69 | 1,196 | 1,234 | 1.72 / 1.68 / 1.67 | 3272 / 2368 |
| dijkstra-plain | 4.50 / 3.15 / 1.43 | 138 | 2,258 | 2,436 | 1.88 / 1.80 / 1.80 | 3152 / 2240 |

The two "ms" columns come from separate builds, clang's with other work on the
machine, so read them as about 17 times, not to the digit.

**Where clang's time goes.** `expressions` is 565,000 lines of C in 362
functions, and clang takes 10.8 s over it. The largest function is 27,000
lines, and the 20 largest hold 62% of the lines.
- By clang's `-ftime-report`: machine code 46%, the optimiser 30%, reading the
  C 16%. No single pass stands out, so it is the amount of code. `-O0` still
  takes 6.5 s.
- Splitting it by function into 8 files compiled at once takes 2.8 s. The
  speed of that build wasn't measured.

native-gap.md estimated 1 s per 25,000 lines. Clang does about 52,000 lines a
second here, but whole programs have far more lines than the bodies tried
there.

## 4. How it works

`STITCHWORT_NATIVE_C="clang -O1"` turns it on (`crates/native/src/c_backend.rs`,
whose module comment has the details). Without it the object file is unchanged,
byte for byte, on the four programs compared (binary-trees, const-fold,
dijkstra, expressions).

- **Same IR.** The emitter takes each function's IR from memory, where
  Cranelift would have been given it, and writes one C statement for each
  instruction. The tables and the manifest still go in Cranelift's object. The
  two objects are linked with the same runtime.
- **Calls** are `swiftcall`, which returns three words in registers. Tail
  calls are `musttail`, which wants both functions to have the same
  parameters. So functions that can tail-call each other take the same number
  of words, at most 8, and further words go through a small array in memory.
- **The step counter** stays in x21, as with Cranelift. This needs x22 left
  unused too: clang saves registers in pairs, and with x22 in use it saved and
  restored x21, which would undo the count at every return. Keeping the
  counter in memory instead cost 5% on binary-trees and on rbmap (3 runs, load
  8).
- **No undefined behaviour intended.** Arithmetic is unsigned and cut to its
  width, shifts are masked, a division tests for zero, and loads and stores go
  through types that may alias and be unaligned; `-fno-strict-aliasing
  -fwrapv` as well. One gap: reading a stack slot nobody wrote would be
  undefined in C. I know of no body that does, and nothing checks it.
- **Lost in C:** Cranelift knows some loads never change and may share them.
  C has no way to say so, which slightly favours Cranelift.
- **Stack sizes** come from clang's own report (`-fstack-usage`), so the frame
  limit and the reserved stack are sized as before.

## 5. The stall on binary-trees

clang's version ran a third fewer instructions in 38% of the cycles, so today's
code mostly waits. The cause is in the prologues and epilogues:

```
stp x29, x30, [sp, #-16]!      sub sp, sp, #0x180
mov x29, sp                    stp x26, x27, [sp, #0x150]
str x28, [sp, #-16]!           ...
stp x26, x27, [sp, #-16]!      stp x29, x30, [sp, #0x170]
...                            add x29, sp, #0x170
sub sp, sp, #0x120
```

On the left, each instruction needs the stack pointer the one before made. On
the right (abridged, and not in order), one instruction moves it. Both are the
same number of instructions, with the same registers at the same addresses.
`one_sp_update.py` makes this change in the object file and nothing else, and
binary-trees goes from 5.30 to 2.88 G cycles at the same 20.83 G instructions.

- What is measured is that this rewrite removes the wait. That the serial
  chain through `sp` is the reason is my reading of it. The saving is larger
  than a count of one cycle a link would give, and I didn't look further.
- It matters here because binary-trees is nearly all short recursive calls.
- Loads of values just stored to the stack, native-gap.md's suspect, are still
  there after the rewrite, so they aren't this stall. They may be part of the
  1.42 that clang still gains.

**Is the rewrite right?**
- `check_sp.py` disassembles both objects and runs every changed stretch on a
  symbolic machine. In five programs (binary-trees, rbmap, matcher,
  expressions and the deep recursion) all 7,617 stretches leave the same
  registers, stack pointer, x29 and memory, and never touch memory below the
  stack pointer.
- **What it covers:** in matcher, 458 of 483 functions. 133 of those make room
  for a tail call's arguments before saving; the saves are rewritten and the
  move that makes the room stays. My first version missed them; adding them
  took matcher from 1.04 to 1.05, and nothing by more than about 2%.
- **The 25 left alone** save only x29 and x30, so there is no chain to
  shorten. They are 5 to 31 instructions long: constants, wrappers that jump
  on, and bodies that only trap. Sampling 17 of the 18 programs three times
  each at 1 ms (dijkstra-plain wasn't reached) never listed one. The list
  leaves out functions with under 5 samples in a run.
- All 18 benchmarks and every limit case in §6 behave as today's build, with
  the same peak memory (507 MB for a recursion a million deep).
- What could read the frame layout:
  - the stack test reads `sp` after the prologue, where it is unchanged;
  - return addresses are signed with a zero modifier in the `tail` convention
    (`abi.rs` 1366-1379), not with `sp`; in the trampolines, which use `sp`,
    signing comes before the change and checking after it;
  - stack probes, which a frame of 4 KiB or more gets, are written between
    the save of x29 and the other saves (`machinst/abi.rs`, `gen_prologue`).
    The script doesn't know that shape, so by its code it leaves such a
    function's prologue and exits alone; I didn't test one;
  - x29 has the same value, so walking frame pointers works outside a
    prologue;
  - Cranelift's `unwind_info` is on by default and we don't turn it off, so it
    does work out unwind information for the old prologue. But
    `cranelift-object` never writes it: `program.o` has no unwind section
    (checked on one program). So none goes stale today; anyone who starts
    writing it must update it too.

**How it could ship** (Cranelift 0.136.2, `cranelift-codegen`,
`src/isa/aarch64/abi.rs`). Costs are **[estimated]**.

| Way | Possible? | Cost |
|---|---|---|
| a Cranelift setting | No. `gen_clobber_save` (line 774) always writes the pushes; the comment at line 840 says it is for simplicity, "rather than the possibly more efficient" single move | |
| another calling convention | No. `is_reg_saved_in_prologue` (line 1389) saves x19 to x28 for every convention, and `preserve_all` saves more | |
| our own rewrite of the code | Yes, for `run --native` too: `code_cache::define` already takes the finished bytes and relocations and defines the function from them. The instruction count doesn't change, so relocations and source maps stay valid | one lane; about 100 lines of Rust and the symbolic check as a test; tied to the pattern Cranelift emits, so a test must fail if an upgrade changes it |
| a patch upstream | Yes. `main` still has the same comment today, and the x86-64 back end already moves the stack pointer once (`src/isa/x64/abi.rs`, `gen_clobber_save`) | their review and a release; also must handle vector registers and unwind information. It would replace our rewrite |

It is an arm64 fix only. On x86-64 (Overmind) Cranelift already does the right
thing, so I expect no gain there, and binary-trees' gain from clang is likely
smaller there too **[estimated; nothing here was run on Linux]**.

## 6. What behaves differently

Compared with today's build, in output, error text and exit code:

| Case | clang -O1, -O2 | fixed prologues |
|---|---|---|
| recursion a million deep | same; 308 and 324 MB of stack for 507 | same; 507 MB |
| recursion past the limit (limit lowered to 100,000) | same message and depth | same |
| out of steps | same message | same |
| the least step limit that finishes a tree walk | the same, 1,572,865 | the same: 1,572,864 fails, 1,572,865 finishes |
| `Fail` 50,000 calls deep | same | same |
| 30 million tail calls, eight shapes | same; 3 MB, constant | same |
| numbers past 64 bits | same | same |
| code compiled in parts of 3 instructions (six programs) | same | same |
| example and native benchmark programs, effects and `Partial` among them | same (25) | same (10) |

**One difference expected.** clang's frames are a fifth to two fifths
smaller. A program whose frames are too wide for 16 million of them in 64 GiB
gets a lower limit today, and a higher one with clang: dijkstra's goes from
13.97 to 16 million **[computed, not run: it would touch gigabytes]**. So such
a program recurses deeper before it stops.

A program that loops for ever under `Partial` does so in Cranelift's build as
well: each tick renews the steps. I didn't run clang's.

## 7. What a shippable version would need

- **Finding a compiler.** `build` already needs a C compiler, as the linker
  (`$CC` or `cc`). But this C needs clang: `swiftcall`, `musttail` and
  `-ffixed-x21` are used as clang has them. gcc wasn't tried. Only clang
  21.1.8 from nixpkgs was; Apple's wasn't. The spike also clears Nix's
  hardening options, which among other things zero registers at every return.
- **x86-64 Linux.** Untested. The step counter would be in memory there, since
  I know of no clang option to reserve a register on x86-64; 5% is what that
  cost here. Six argument registers, not eight, would want a different width.
- **Build time.** Split the C by function and compile the parts at once, and
  cache them as `code_cache` does for Cranelift.
- **The fallback.** Cranelift, for no clang and for `run --native`. The two
  would have to be kept agreeing, so the native tests would run on both.
- **Debug names** already work: the symbols are the same names. `--pc-map`
  doesn't, and is refused.
- **Trust.** Neither compiler is in the kernel's trust. The C must stay free
  of undefined behaviour, which today rests on review.

## 8. Recommendation

1. **Do the prologue rewrite in our own code first.** It is worth 1.84 times
   on call-heavy code on Apple silicon and nothing is lost elsewhere: the worst
   of the 18 is unchanged within noise. No new dependency, no slower builds,
   and it helps `run --native`. Offer it upstream as well.
2. **Then decide clang (D4145) on the smaller number**: 1.23 times on the core
   ten and 1.31 on plain programs, not 1.33 and 1.50. That is still real, and
   it is broad: every program but pidigits gains about 10% or more. The price is
   builds of seconds and a second code generator to keep in step.
   If it ships, I would make it an option for release builds, at `-O1`, not
   the default.
3. **Better templates help both.** With clang the core ten are still 2.25 times
   Lean, and the instruction counts (disk 25 G for Lean's 6 G) say most of that
   is the code we hand over. That work also shortens clang's compile time.

I wouldn't merge the emitter before that decision. If it isn't going to ship
soon, keep the branch and merge only this report and the probes.

## 9. Not checked

- Linux, x86-64, Apple's clang, gcc, and `run --native` with the rewrite.
- Default-depth recursion (16 million frames), which needs gigabytes.
- Undefined behaviour by a tool: the C wasn't run under a sanitizer.
- Whether the parts compiled separately run as fast as one file.
- The prologue rewrite on a frame of 4 KiB or more, which has stack probes.
- That the new test fails when x22 isn't reserved: I saw that fault while
  building the spike, and didn't put it back to check.
- Why the stack pointer chain costs as much as it does, and what makes up
  clang's remaining 1.42 on binary-trees.

## 10. Running it again

In [SW-7460-probes](SW-7460-probes/): `bench.py` (builds and times), `table.py`
(the tables), `one_sp_update.py` with `one-sp-cc.sh` (the rewrite, as the C
compiler `build` links with) and `check_sp.py` (its check).

```
(cd bench/compare/lean && lake build null pidigits binary_trees …)   # in `nix develop .#compare`
export SW=…/stitchwort CLANG=…/bin/clang OUT=…                       # `task build:base`'s build
python3 -I docs/reviews/SW-7460-probes/bench.py build
python3 -I docs/reviews/SW-7460-probes/bench.py run --runs 5
python3 -I docs/reviews/SW-7460-probes/table.py $OUT
```
