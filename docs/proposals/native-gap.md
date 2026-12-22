# Why compiled Stitchwort trails Lean, measured (SW-7456)

22 December 2026, Fable, a lane with experiments. Matt's question: "a
six-x performance delta with Lean is probably not going to be fixed by
chipping away at small five to 10% improvements, right? Do we understand at
a fundamental level what is causing that performance gap? And can we address
it? ... Is it just hundreds of small optimizations? Or is it something more
fundamental?"

Every number is **[measured]** (today, on Speedwell, an Apple M1 Pro, with
the build users get of `main` at `aa6e7e59d2`, made by `task build:base`) or
**[estimated]**. Times are noisy (the machine's load was 4 to 50 during the
day), so the ladders use **cycles** and instructions from `/usr/bin/time -l`,
least of 3 or 5 runs, which moved under 3% between a load of 4 and a load of
50. The commands are in
[docs/reviews/SW-7456-probes/README.md](../reviews/SW-7456-probes/README.md).

## 0. The answer in half a page

**The gap is 3 times now, not 6.** With effect handlers compiled away, the
ten core programs take 3.15 times Lean's time (3.31 times its instructions),
and the wide five 2.21 times **[measured]**. The 6.06 of 18 December was
before that work, on another machine.

**It is not hundreds of small things, and Lean is not doing something we
can't.** The 3 times is two factors, each with one cause:

1. **The last step of our compiler, from its internal code to machine
   code, loses about 3 times on plain code.** I wrote binary-trees and
   Lean's own red-black-tree benchmark by hand in C, keeping every design
   choice of ours (three-word values, big cells, the limit checks on every
   call, the same reference counting). Compiled by an ordinary C compiler,
   our design runs binary-trees at Lean's speed (1.00 times) and the tree
   benchmark faster than Lean (0.77 times). Our real executables take 3.0
   and 2.2 times Lean on the same two programs **[measured]**. So the
   design is fine, and what loses the time is how we turn it into machine
   code.
   - Part of that is the code generator itself. I translated the exact
     code we hand to Cranelift (the library that writes our machine code)
     into C, instruction for instruction, and gave it to clang: the same
     code ran **2.1 times faster on binary-trees, 1.4 on the tree
     benchmark and 1.2 on const-fold**, with nothing else changed
     **[measured]**.
   - The rest (1.4 to 2.0 times) is the shape of what we hand over: each
     step of our internal code becomes a fixed template that re-tests what
     kind of value it has, calls the runtime to reuse a cell, and keeps
     everything alive for an error exit.
2. **Idiomatic programs do more work than Lean's ports.** The Lean
   programs we compare with are plain hand-written loops over arrays and
   bytes. Ours use `Std.Parse`, `Graph.distances` and records. Written the
   plain way in Stitchwort, dijkstra is 2.6 times faster, expressions 3.2
   and scan 4.8 **[measured]**. That work is already under way (handler
   removal); this note adds nothing to it.

**What it is not** **[measured]**: the limit checks on every call cost 0 to
4% today; three-word values and big cells cost 6 to 19% (Lean itself,
rebuilt with cells of our size); signing return addresses costs nothing.
These only become visible once the code is tight, where the checks are 8 to
30% and the wide values 11 to 49%.

**Can we fix it?** Yes, and the first step is cheap to test: keep the
compiler as it is and send its output through a C compiler instead of
Cranelift for `build --native`. Three programs' hot code say 1.2 to 2.1
times.
Then make the templates smarter. No rethink of the value representation,
the runtime or the reference counting is needed to reach Lean's range.

**How fast could we get?** On plain code, to about Lean's speed: the
hand-written versions of our design are at 0.77 and 1.00 times Lean, and
real generated code is always somewhat worse than hand-written, so 1.0 to
1.5 times is the honest range **[estimated]**. We are already ahead of Lean
on two programs (scan written plainly 0.61, spectral-norm 0.95). On
idiomatic programs the abstraction factor comes on top until it is compiled
away.

**An earlier conclusion was wrong.** The strategy survey and SW-6654 said
"the code generator is not the gap", from Lean's C running as fast at `-O1`
as at `-O3`. That shows a light optimiser is enough; it never tested
whether *our* machine code is as good as `-O1`. It is not: it sits between
`-O0` and `-O1`.

## 1. Where we are

`bench/compare/compare.sh --runs 3 --runners native,lean --instructions`,
22 December, load 5 to 17 while it ran; the report is
`target/compare/2026-12-22T152820-speedwell.md` **[measured]**. The
18 December column is Overmind's, a different machine, so only the large
changes mean anything.

| Program | native | Lean | time ratio | instruction ratio | 18 Dec, Overmind |
|---|---:|---:|---:|---:|---:|
| pidigits | 1.31 s | 1.08 s | 1.21 | 1.16 | 0.65 |
| binary-trees | 1.80 s | 0.57 s | 3.14 | 2.18 | 2.30 |
| memory-game | 1.99 s | 1.13 s | 1.76 | 6.30 | 2.97 |
| dijkstra | 0.74 s | 0.11 s | 6.87 | 7.54 | 8.75 |
| octopus | 0.48 s | 0.14 s | 3.40 | 4.11 | 4.86 |
| disk | 2.72 s | 0.48 s | 5.70 | 5.10 | 8.22 |
| expressions | 2.46 s | 0.47 s | 5.20 | 4.82 | 34.2 |
| scan | 1.09 s | 0.37 s | 2.98 | 2.42 | 40.1 |
| matcher | 1.26 s | 0.49 s | 2.58 | 2.52 | 3.54 |
| bridge | 1.52 s | 0.57 s | 2.69 | 2.12 | 8.91 |
| **core ten, geometric mean** | | | **3.15** | **3.31** | 6.06 |
| spectral-norm | 2.14 s | 2.24 s | 0.95 | 0.92 | |
| const-fold | 1.22 s | 0.58 s | 2.10 | 3.82 | |
| rbmap | 1.40 s | 0.63 s | 2.22 | 2.11 | |
| rbmap-ck | 1.02 s | 0.29 s | 3.49 | 3.70 | |
| mapops | 0.96 s | 0.28 s | 3.40 | 4.84 | |
| **wide five, geometric mean** | | | **2.21** | **2.66** | 2.57 |

The twins (same input and answers, written as plain functions): expressions
0.79 s, 1.66 times Lean; scan 0.23 s, 0.61 times Lean. Start-up is 4 ms
against Lean's 12 ms, so start-up is not part of the gap.

## 2. The ladders

Each row changes one thing from the row above. Cycles in thousands of
millions (G), least of 5 runs at a load of 4 to 5 for the first two
programs **[measured]**. The factors of each ladder multiply to the whole
gap, because the rows are real programs printing the benchmark's answer.

### 2.1 binary-trees

| Step | Cycles | Instructions | Factor |
|---|---:|---:|---:|
| our executable | 5.34 G | 20.84 G | |
| the same Cranelift IR, translated to C line for line, clang `-O1` | 2.53 G | 17.88 G | **2.11**: the code generator |
| written by hand in C with our design (three-word values, 64-byte cells, limit checks, `check` owns and frees) | 1.77 G | 11.26 G | **1.43**: the shape of the code we hand over |
| *Lean's executable* | *1.78 G* | *9.63 G* | *we are level here* |
| … without the limit checks | 1.36 G | 8.18 G | 1.30 |
| … with one-word values and 24-byte cells | 1.22 G | 6.28 G | 1.11 |

2.11 × 1.43 = 3.02, against a whole gap of 5.34 / 1.78 = 3.00. Nothing is
left unexplained on this program.

Cross-checks on the real systems **[measured]**:
- Our compiler with the three limit checks switched off (a throwaway
  switch, `switches.patch`): 5.21 G, 1.03 times. Instructions fall 17%;
  time barely moves, because the checks are cheap, well-predicted work
  beside slow code.
- With return-address signing off: instructions −2%, no gain in cycles
  (5.61 G at a load of 18, inside the noise).
- Lean's own generated C with its node padded from 24 to 64 bytes
  (`lean-padded.sh`): 1.88 G, 1.06 times.
- The hand-written version at `-O0`: 7.31 G; at `-O1`: 1.84 G; at `-O3`:
  1.77 G. Ours, at 5.34 G, is between `-O0` and `-O1`.
- The hand-written version with only variables put in registers and
  helpers inlined (no other optimisation), through LLVM's quick code
  generator: 5.60 G, about where we are. Through its full code generator:
  3.38 G.

### 2.2 rbmap (Lean's red-black tree, from its own benchmark suite)

| Step | Cycles | Instructions | Factor |
|---|---:|---:|---:|
| our executable | 4.39 G | 23.34 G | |
| the same Cranelift IR as C, clang `-O1` | 3.07 G | 17.24 G | **1.43**: the code generator (see the caveat) |
| written by hand in C with our design (136-byte nodes, limit checks, reuse in place) | 1.53 G | 8.77 G | **2.00**: the shape of the code we hand over |
| *Lean's executable* | *2.00 G* | *11.14 G* | *we would be at 0.77* |
| … without the limit checks | 1.42 G | 7.50 G | 1.08 |
| … with Lean's layout (40-byte nodes) | 0.95 G | 4.49 G | 1.49 |

1.43 × 2.00 = 2.87 from our executable to our design well compiled; the
gap to Lean itself is 2.19.

- Caveat on the first step: this program's hot path calls the runtime to
  reuse a cell (`sw_drop_reuse`, once per rebuilt node), and the translated
  version runs a 20-line C copy of that helper and `malloc` where ours runs
  the Rust runtime. So some of the 1.43 is a lighter helper, not clang.
  binary-trees' hot path calls no helper, so its 2.11 is clean.
- Lean with nodes padded from 40 to 136 bytes: 2.37 G, 1.19 times.
- Ours with the limit checks off: 4.23 G, 1.04 times.
- The last row is Lean's design written by hand, and it is 2.1 times
  faster than Lean's real executable. Hand-written code flatters both
  sides: Lean's real code calls its allocator (mimalloc) and bumps a
  counter on every allocation (`lean.h` 482-492) where the model pops a
  free list. Read the hand-written rows as what a design permits, not as
  what a compiler will produce.

### 2.3 const-fold (from Lean's suite; a third check of the first step)

| Step | Cycles | Instructions | Factor |
|---|---:|---:|---:|
| our executable | 3.65 G | 18.00 G | |
| the same Cranelift IR as C, clang `-O1` | 2.94 G | 16.85 G | **1.24** (see the caveat) |
| *Lean's executable* | *1.79 G* | *4.80 G* | *1.64 still to go* |

- Caveat: this program's leaves are 40-byte cells, which our inline cache
  doesn't take, so they are allocated and freed through the runtime
  (mimalloc) in ours and through macOS's `malloc` in the translated
  version, about ten million times. The 1.24 mixes clang with a different
  allocator, in an unknown direction.
- We run 3.75 times Lean's instructions here, the most of the three. One
  visible reason: `eval` owns its argument, and the tree is used again
  afterwards, so the first `eval` walks a shared tree, counting every
  node's children up and the node down, where Lean's `eval` borrows. No
  hand-written version was made of this program, so its remaining 1.64 is
  not split.

### 2.4 dijkstra and expressions (load 34 to 39, so cycles only)

| Program | ours | plain twin in Stitchwort | Lean | different program | same program, our compiler |
|---|---:|---:|---:|---:|---:|
| dijkstra | 2.19 G | 0.84 G | 0.34 G | 2.61 | 2.47 |
| expressions | 7.53 G | 2.34 G | 1.42 G | 3.22 | 1.65 |
| scan (seconds, from §1) | 1.09 s | 0.23 s | 0.37 s | 4.84 | 0.61 |

- **dijkstra.** Ours is std's `Graph.distances` over `Position` records,
  with each level looked up in O(log n) and the graph a closure. Lean's port
  keeps levels in a flat array and the queue as an ordered set of packed
  numbers. `dijkstra-plain.sw` is that algorithm in Stitchwort, with std's
  `Set` and `Array`. The first factor is our library and the abstraction
  the optimiser leaves in; the second is the compiled-code factor of §2.1
  to §2.3 again, plus std's `Set` against Lean's `TreeSet` (not split).
- **expressions.** The plain twin walks a list of characters where Lean
  indexes bytes, and Lean's port is itself loose (it rebuilds a byte array
  to compare each operator), which is why the same-program factor is only
  1.65, and why scan's is under 1.
- Limit checks off, on both plain twins: 1.01 and 0.98 times. Nothing.
- const-fold, another same-algorithm program: 3.82 G against Lean's 1.81 G,
  2.11 times; limit checks off, no change.

### 2.5 What the machine code looks like

`Tree.check` is six lines of Stitchwort. Lean's C for it is 15 statements
(`bench/compare/lean/.lake/build/ir/Compare/BinaryTrees.c`, after `lake
build`), and the tree is *borrowed*: no reference counting in the walk, and
the caller frees the whole tree afterwards by one call into Lean's runtime.
Our IR for it is 880 lines and Cranelift's machine code about 780
instructions (`STITCHWORT_NATIVE_DUMP=1`). From the same IR clang writes
436 instructions with 95 references to the stack; Cranelift's has 266. On
the path for one node our code:

- saves and restores ten registers and a 288-byte frame, for a leaf too;
- loads the node's six words, stores three of them to the stack and loads
  them back after the first call;
- tests the kind of both operands of each addition from the stack (eleven
  instructions for one such test), then tests each of three numbers again
  to see whether it needs freeing;
- dispatches a two-way `match` through a jump table (an indirect jump; not
  itself a cost, see below);
- counts a step, tests the frame limit and the stack pointer before each
  call, and an error flag after it.

None of these is wrong, and each is small. Together they are the 3 times,
and they share one cause: the native compiler is, by design, "an executor
for the machine compiler's decisions, not an optimiser"
(`crates/native/src/n1.rs`, module comment), in front of a code generator
built for quick compiles.

**Checked in review (orchestrator, 22 December) [measured].** clang's version
of binary-trees runs only 14% fewer instructions in under half the cycles,
so ours mostly waits. One instruction causing the wait would have been a
far cheaper fix than a new back end, so two suspects were tested on the
built executable. There is no speculation barrier (`csdb`) in it. Patching
`check`'s jump table into a compare and branch gives the same answer in the
same cycles (5.32 G and 5.32 G, five runs each, load 3 to 4). What the
wait is remains open; values stored to the stack and loaded straight back
are the next suspect (105 `stur` and 93 `ldur`/`ldp` in `check`), not
tested.

## 3. Verdict on the three options

**Many small things?** No. On plain code one layer, bytecode to machine
code, is 2.9 to 3.0 times on both programs taken apart, and a single
change of tool removes 1.2 to 2.1 of it. The layer's cost is made of many
small inefficiencies, but they are symptoms; fixing them one by one inside
the present scheme is the chipping away Matt doubts.

**One or a few fundamental choices?** Yes, two, and neither is a choice
Lean made differently on purpose:

| Choice | Lean | Us | Why we do it | Measured | Can it change? |
|---|---|---|---|---:|---|
| Who writes the machine code | emits C; `lake` runs `clang -O3` (the build trace in `.lake/build/ir/Compare/*.trace`) | Cranelift, from per-instruction templates | fast compiles, no C toolchain, one translation shared with the JIT | 1.2 to 2.1 | yes: §4 (c) |
| What the code generator is given | C from a typed IR: a constructor's tag and field types are known, a borrowed parameter has no counting | bytecode templates on untyped three-word values: kinds re-tested, generic drops, reuse through the runtime | native code must do exactly what the machine does, in the same order, so the two agree | 1.4 to 2.0 | yes: kind-aware templates; agreement is kept if counts and results are |
| Abstractions left at run time | ports are plain code; Lean specialises closures and instances | `Std.Parse`, `Graph`, records, closures left in | idiomatic code is the point of the language | 2.6 to 4.8 where a twin exists | under way (handler removal, specialisation) |
| Value and cell size | 8 bytes a value, 8-byte header (`lean.h` 151-156) | 24 bytes a value, 16-byte header | one layout for the machine and native code; numbers and tags unboxed | 1.06 to 1.19 now; 1.11 to 1.49 in tight code | yes, at a high cost (compact-values.md); not first |
| Limits on every call | none in the generated C; it is compiled with `-fstack-clash-protection` (the trace) | a step count, a frame limit, a stack test, an error flag | clean exits, deep recursion that stops with a message, the same stopping point on both runners | 1.00 to 1.04 now; 1.08 to 1.30 in tight code | Matt's (Q3) |
| Return-address signing | off | on (Cranelift's default on Apple silicon) | not chosen | 1.00 | no need |
| Allocation | a call of mimalloc and a counter per allocation (`lean.h` 482-492; `config.h` defines `LEAN_MIMALLOC`) | inline, from a cache of freed cells | SW-2363 | in our favour | keep |
| Start-up | 12 ms | 4 ms | | in our favour | |

**A different strategy that will always be 5 times faster?** No. Lean's
strategy is ours (its own reference-counted runtime, reuse in place,
functional IR), and our design, compiled well, matches or beats it on the
two programs modelled. The difference is that Lean's last step is an
optimising C compiler and ours is not.

## 4. Strategies

Speeds are for plain, same-algorithm code against Lean (today 2.1 to 3.1).

| | (a) Keep Cranelift, fix causes in order | (b) Change values and runtime | (c) An optimising back end (C through clang, or LLVM) |
|---|---|---|---|
| What | kind-aware templates, reuse inline, fewer live words; perhaps a cleanup pass of our own | one- or two-word values, our own cell header | the IR we already build goes to clang for `build --native`; then (a)'s template work on top |
| Reach **[estimated]** | 1.5 to 2.1 times Lean: the template factor (1.4 to 2.0) can go, the code generator's (1.2 to 2.1) stays | 1.06 to 1.19 better than today; more once code is tight | 1.4 to 1.6 times Lean from the swap alone **[measured on three programs' hot bodies]**; 1.0 to 1.5 with the templates |
| Evidence | §2.1 and §2.2, second rows | Lean rebuilt with our cell sizes; the model's last rows | §2.1 to §2.3, first rows |
| Cost **[estimated]** | 6 to 10 lanes, each worth a few percent on its own | compact-values.md: the largest refactor on the list, both runners | a spike of 1 lane; 3 to 6 lanes to ship; build time about 1 s per 25,000 lines of generated C **[measured]** against 0.3 to 0.5 s for a small program today |
| Trust | none added | none added | clang in place of Cranelift for executables. Neither is in the kernel's trust; C's undefined behaviour must be kept out of the emitted code (`-fwrapv`, no aliasing assumptions, unsigned arithmetic only) |
| Playground, machine | unchanged | every runner changes | unchanged: `run` is the machine and the playground has no native code. `run --native` keeps Cranelift |
| Cheapest experiment that could prove it wrong | none cheaper than doing a piece | done: it is small today | stage 1 below |

**Could we be faster than Lean?** In places, yes. We allocate inline where
Lean calls its allocator; a function that owns its argument frees as it
walks where Lean walks twice; scan written plainly is already 0.61 and
spectral-norm 0.95. The ceiling on plain code is about Lean's speed, a
little either side by program; with limit checks kept and three-word
values, expect 1.0 to 1.5 **[estimated]**.

## 5. Recommendation

**(c), staged, with (a)'s template work after it and (b) last if ever.**
The abstraction work continues beside it: it is the other half of the gap
and nothing here replaces it.

- **Stage 1, the cheap test (one Opus lane, a spike on a branch).** Extend
  this note's translator (`clif2c.py`, 190 lines, already covering every
  instruction the two programs' bodies use) to whole programs: the native
  compiler writes its Cranelift IR as C beside the object file, clang
  compiles it at `-O1`, and it links the real runtime. Behind a flag. Run
  all fifteen programs and the twins.
  - **Prediction:** binary-trees at least 1.8 times faster than today,
    rbmap, const-fold and the plain twins at least 1.2, their geometric
    mean at least 1.4; the core ten from 3.15 to between 2.3 and 2.7 times
    Lean (the parsers and dijkstra spend much of their time in the runtime,
    which doesn't change).
  - **Stop line:** if the plain programs' geometric mean improves by less
    than 1.25 times, stop and write up why; the two-body measurements were
    then not representative.
- **Stage 2, if it holds:** Matt's decisions on shipping it (Q1, Q2), then
  the emitter proper: tail calls, the pinned step counter as a register,
  stack sizing, error exits, finding a compiler.
- **Stage 3: the templates.** Values whose kind is known at compile time
  (a number just tested, a cell just matched) skip their tests and drops;
  cell reuse inline. Each piece predicted by a hand-written twin first, as
  the rethink note requires. Worth up to 1.4 to 2.0 on plain code.
- **Stage 4: the limits and the value width,** when they are the largest
  thing left, with their numbers (Q3).

## 6. Questions for Matt

- **Q1: May `build --native` use a C compiler (clang) to write the machine
  code, behind a flag for stage 1?** [rec: yes]
  - The problem: our machine code is about 3 times slower than our own
    design allows, and half of that is the code generator.
  - The change: the compiler's output goes through clang instead of
    Cranelift for built executables. Stage 1 is a flag-gated spike; nothing
    ships.
  - What it should do: plain programs 1.2 to 2 times faster **[measured on
    three programs' hot code, estimated for the rest]**.
- **Q2: If stage 1 holds, may shipped Stitchwort depend on a C compiler
  being present (or carry one), as Lean does?** [rec: decide after stage
  1's numbers; lean yes, with Cranelift kept as the fallback and for
  `run --native`]
  - It is a toolchain and trust decision: builds get slower (seconds, not
    tenths), and executables are then made by clang.
- **Q3: Keep the per-call limits (step count, frame limit, error flag) as
  they are, knowing they will be 8 to 30% of tight code?** [rec: keep for
  now; revisit at stage 4 with cheaper forms that keep the guarantee]
- **Q4: State the goal as two numbers: plain code within 1.5 times of
  Lean, idiomatic code within 2 times of its plain twin?** [rec: yes;
  today 2.1 to 3.1, and 2.6 to 4.8]

## 7. Not explained, not measured

- Only two programs were taken apart to the bottom, and a third halfway,
  all allocation-heavy tree code. A loop over arrays or text was not. memory-game runs 6.3
  times Lean's instructions for 1.76 times its time; I did not look at why.
- Whether Cranelift, given better IR, would close its factor was not
  tested: the experiments changed the tool, not the IR. The LLVM rows in
  §2.1 suggest a quick code generator on unoptimised code lands where we
  are, whatever its name.
- rbmap's first step includes a lighter runtime helper (§2.2), and
  const-fold's a different allocator (§2.3). Only binary-trees' is clean.
- disk, octopus, matcher and bridge have no plain twin, so their gaps are
  not split between the two factors.
- The translated C keeps the step counter in memory where ours has a
  register, and was built with nixpkgs' hardened clang (stack protector
  on): both make clang's rows a little slow, not fast.
- No timing on Overmind; the 18 December column is not comparable.
- The hand-written programs are mine, checked only by printing the
  benchmark's answers.

## 8. Sources

- This repository: `crates/native/src/n1.rs` (module comment, `host_isa`,
  `count_step_with`, `push_frame_untagged`, `call_result_untagged`),
  `crates/rt/src/native_abi.rs` (`sw_drop_reuse`, the kind tags),
  `bench/compare/README.md`, `docs/proposals/native-performance-rethink.md`,
  `native-strategy-survey.md` §0, `compact-values.md` §1 and §7,
  `docs/reviews/SW-6654-stage0-specialisable.md`,
  `docs/research/lean-runtime-speed.md`.
- Lean 4.34.1 as the `compare` shell provides it: `include/lean/lean.h`
  (object header 151-156, allocation 482-492, freeing 545-553,
  `lean_nat_add` 1543), `include/lean/config.h` (`LEAN_MIMALLOC`), the C
  and the build traces `lake` wrote for our ports.
- Tools: clang and LLVM 21.1.8 from nixpkgs; Cranelift 0.136.2.
