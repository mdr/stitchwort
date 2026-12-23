# Where our extra instructions go, and which few changes remove most (SW-7470)

22 December 2026, Opus. A study and a plan; nothing here is built. It follows
[native-gap.md](native-gap.md) (SW-7456) and
[SW-7460-clang-spike.md](../reviews/SW-7460-clang-spike.md).

**[measured]** is today, on Speedwell (Apple M1 Pro), least of two runs.
Instructions ("G" is thousands of millions) hold steady under load. Cycles move
by about 3%, and more on memory-game. The edits measured are throwaway: they
show what a change would save, and are not safe to merge. Probes and the edits
are in [SW-7470-probes](../reviews/SW-7470-probes/README.md). "Clang" is
`build --optimize`.

## 1. The answer

**One small change is worth more than everything else we could do to the
compiled code, and it was on nobody's list: how a dead cell is freed.** When the
last use of a list cell or tree node goes, we usually hand it to a general
routine that spends 155 to 205 instructions on each cell, then ask the memory
allocator for a new one. Freeing is 20 to 26% of disk, dijkstra and const-fold.
A 60-line routine that puts the dead cell straight on the free list we already
keep makes the core ten **1.09 times faster, and 1.13 times with clang**
[measured, every program's output checked]. Its cost is memory, since
freed cells wait on our list: scan's peak rises by 31%. With the list held to
16 MB rather than 64, that falls to 8% and nearly all the speed stays (1.08
times on the ordinary build). One 16 MB limit turned out to cost another
program memory, so it was built with two: see stage 1 in §6.

**Knowing each value's kind from its type is worth less than we hoped.** On the
core ten it adds another 1.05 times (1.03 with clang). It matters on tree code:
Lean's own red-black-tree benchmark gains 1.13 times (1.28 with clang).

**The largest part of the gap on disk and dijkstra isn't in the compiled code at
all.** Those programs do more work than Lean's versions: they build lists where
Lean loops over an array, and look positions up in a tree where Lean indexes.
Written Lean's way in Stitchwort, dijkstra runs 2.3 times fewer instructions and
disk and memory-game 1.5 to 1.6 times fewer.

| Core ten, times Lean's cycles | ordinary build | with clang |
|---|---:|---:|
| today | 2.68 | 2.20 |
| 1. free cells by a short path | 2.45 | 1.95 |
| 2. and use known kinds | 2.33 | 1.90 |
| 3. and numbers as cheap as they could be (a ceiling) | 2.15 | 1.76 |

The first two rows are **[measured]** in one session, against Lean's cycles in
SW-7460's table. The last two apply the gains **[measured]** in an earlier
session. Stage 2's figure uses more knowledge than types alone give (§5). So
clang and the first two stages together end near **1.9 times Lean**, and no change to the compiled code that I
could find gets the core ten below about 1.75. The rest is in the programs and
in the size of our values.

**Recommendation:** build stage 1 now, with the list held to 16 MB, then stage 2.
Test stages 3 and 4 with the cheap probes in §6 before committing to them.

## 2. The split, by program

Each row starts from today's instructions and makes one more change, so the
parts add up to the gap. The order matters: a later change has less left to
remove. [measured], in G; negative means it got worse.

| | disk | dijkstra | memory-game | const-fold | rbmap |
|---|---:|---:|---:|---:|---:|
| **today** | 31.0 | 10.3 | 12.8 | 18.1 | 23.3 |
| freeing through the runtime (c) | 5.6 | 1.0 | -0.1 | 2.1 | -0.3 |
| counting, tests and switches a known kind makes needless (c) | 2.9 | 0.7 | 0.6 | 1.8 | 4.7 |
| asking whether numbers are small, constant words (c) | 1.2 | 0.5 | 3.3 | 0.3 | 3.4 |
| the program does more than Lean's (a) | 7.9 | 5.3 | 3.3 | 0 | 0 |
| Cranelift rather than clang | 3.7 | 1.1 | 1.5 | 4.4 | 6.1 |
| left over | 3.6 | 0.3 | 2.2 | 4.6 | -1.7 |
| **Lean** | 6.2 | 1.4 | 2.1 | 4.8 | 11.1 |

const-fold and rbmap are the same program in both languages, so their (a) is 0.
rbmap ends below Lean.

**(b), bytecode that does more than it must, is small.** I found four cases by
reading the bytecode, and measured each by itself, before the other changes:

| Case | Saves |
|---|---|
| A match on a constructor just built, when one of its fields is computed, isn't resolved (disk's search builds and takes apart a `Some` three times an entry) | disk 1.1%, const-fold and rbmap 0, dijkstra 1.4% worse |
| const-fold's `eval` counts every node of a tree that is used again (SW-7464) | const-fold 1.8% |
| memory-game's turn hands its whole record to a helper, so the record can't be reused | memory-game 5% |
| `Map.alter` changes a set while the map still holds it, so the set's path is copied (disk's `insertIn`, `removeIn`) | disk 13%, but only 3% once freeing is cheap |

### What the traces show

I single-stepped 46,000 to 75,000 instructions of each program, in samples
spread over the run, and matched each to its bytecode. The samples are spaced by
time, so shares are good to a few points, not to the digit.

| Share of all instructions | disk | dijkstra | memory-game | const-fold | rbmap |
|---|---:|---:|---:|---:|---:|
| the runtime, freeing | 26% | 20% | 0 | 21% | 2% |
| the runtime, making cells | 10% | 4% | 0 | 9% | 3% |
| the runtime, the rest | 3% | 6% | 8% | 2% | 1% |
| compiled code, asking a value's kind | 12% | 14% | 23% | 11% | 11% |
| compiled code, loads and stores on the stack | 19% | 22% | 23% | 16% | 33% |
| compiled code, the rest | 30% | 34% | 46% | 41% | 50% |

"Asking a value's kind" is counted by the shape of the machine code; by hand on
one loop I got 39% where the count gave 37%. A few of its loads are also in the
stack row.

## 3. Our hot loops beside Lean's

**memory-game.** Lean compiles the turn to one loop (`MemoryGame.c` 120-221)
over one two-field cell it reuses: a read, a write, two comparisons, a
subtraction and an addition. That is about 66 instructions a turn [measured].
Ours runs 359.

| | instructions a turn |
|---|---:|
| ours | 359 |
| ours without the `Game` record (the plain twin) | 201 |
| ... of which ask whether a value is a number or needs counting | 78 |
| Lean | 66 |

The record costs 158 a turn: it is built, passed to `nextAfter`, taken apart
and freed. In what remains, one subtraction takes 15 instructions after its
kinds are known and 10 to know them. Lean's takes a test of both operands' low
bits, a subtraction and a comparison (`lean.h`).

A further 2.0 G is outside the loop: making and freeing one array of 30 million
numbers [measured alone]. Filling it is 21 instructions an element, because
each element is cloned. The array is 720 MB, where Lean's is 240.

**disk.** Part 2 looks for the leftmost free span once per file.

| Lean (`Disk.c` 5384-5579) | Ours |
|---|---|
| Walks the map's tree in place, borrowed | Copies the map to a list: a pair and a list cell an entry |
| Keeps one best span, rebuilt in place when beaten | Filters that list to a second list of spans, then walks it for the least |
| Allocates only for a first or better span | Frees all of it again, mostly through the runtime |

Writing the search as a fold saves 13% of disk [measured]. Part 1 is similar:
Lean fills and indexes arrays (`Disk.c` 465-578), and we make, filter, reverse,
measure and fold lists of blocks. Lean's port copies a set's path on each
insertion too, so that isn't a difference between the programs.

Lean frees through its runtime as well, at a lower price: freeing and making
cells is about 2.2 G of its 6.2, and 11.3 G of our 31 [measured, sampled].

## 4. The changes worth making

Saving in instructions, then cycles; each against the row before it.

| Change | ordinary build, core ten | clang, core ten | best cases (ordinary) |
|---|---|---|---|
| **Free cells by a short path** | 8%, 8% | 10%, 11% | disk 18%, bridge 13%, const-fold 12%, expressions 11% |
| **Use known kinds** | 6%, 5% | 4%, 3% | rbmap 20%, const-fold 11%, disk 11% |
| **Cheap numbers** (ceiling) | 10%, 7% | 12%, 8% | memory-game 27%, octopus 26%, rbmap 18% |

**Free cells by a short path** (the runtime). Compiled code calls
`sw_drop_words`, which goes through Rust's general drop: a scan for fields that
own something, a second for how many, perhaps a work list, then the allocator.
Meanwhile the inline free list (`cell_cache.rs`) stays empty, because only a
cell taken apart by a match goes on it. The new path takes the cell, gives up
its fields, and puts it on that list. It needs no recursion and no extra
memory: waiting cells are chained through their own dead count words.

- *Agreement with the machine:* results, steps and allocation counts don't
  change. Code built to record allocations keeps today's path, as it does for
  the free list.
- *With clang:* it gains more there, since clang can't improve the runtime.
- *Memory:* the list may hold 64 MB, and a cell on it serves only cells of its
  own size. Peak memory, ordinary build [measured]: scan 251 to 329 MB,
  expressions 418 to 457, dijkstra 108 to 111, bridge 356 to 362, the other
  eight programs unchanged or lower. With the list held to 16 MB: scan 251 to
  271, dijkstra 108 to 111, no other rise in the eight programs run.
- It also makes the `Map.alter` copying above nearly harmless.

**Use known kinds** (the templates in `n1.rs`). A value that can't hold a
reference is never counted. One that surely does is counted without a test. A
two-way switch is a compare and branch, not a jump table. A cell about to be
refilled isn't cleared first.

- *Agreement:* counting a number or a plain tag does nothing in the machine
  either, so leaving it out can't be seen.
- *Risk:* a wrong kind is a use after free. So the machine, in tests, should
  check every register against its claimed kind.

**Cheap numbers.** A number is small or big, and its type can't say which. The
measured figure simply assumes small, so it is a ceiling. The honest version
remembers what a body has already tested, and packs the test of two operands
into one, as Lean does.

**The three tickets**

- **SW-7461** (inline `sw_drop_reuse`): that routine is 0.8% of rbmap and 1.3%
  of const-fold. Fold it into stage 1.
- **SW-7462** (one-field cells miss the free list): the premise is wrong. The
  list takes cells of 1 to 8 fields. What misses it is any cell freed through
  the runtime, which stage 1 fixes. Close it.
- **SW-7464** (`eval` should borrow): 1.8% of one program. Leave it, low.

## 5. The larger change: every value's kind known from the types

**What it would take.** The bytecode carries no types today. Lowering knows
each constructor's field types and each function's parameter types, but keeps
none. They would have to be carried to each register, through every optimiser
pass that makes new code, and checked. A field of a type variable stays unknown,
so a `List Nat`'s elements are known only where a copy was made for `Nat`. My
probe instead works the kinds out from the whole program's bytecode, given only
each constructor's type. That finds more than declared types can, but then one
function's code depends on the whole program, which the code cache doesn't allow
for.

**What it is worth.** The two parts are quite different:

- *Skipping counts and tests* is stage 2 above: 1.05 times on the core ten.
- *Passing fewer words* (one for a plain tag, a number's payload alone) I could
  only half test: known words became constants, but calls and cells kept three
  words. Beyond the number tests that saved rbmap 8% and most programs 0 to 3%;
  with clang, rbmap 10% and dijkstra and octopus 7%.

native-gap.md's hand-written C for rbmap, with our own three-word layout, ran
8.8 G. With everything here and clang, the real one runs 9.4 G [measured]. So on
that program little is left to win without changing the layout.

**Verdict:** worth doing for what types give directly, as stage 2. Not worth a
redesign of the bytecode around types.

## 6. The plan

Predictions are for the ordinary build, then with clang. Cycles for the core
ten, instructions for single programs.

**Stage 1: free cells by a short path.** Cost: small. Closures and arrays may
join it.
- Core ten 1.09 and 1.13 times faster. disk -18% and -24%, const-fold -12% and
  -14%, dijkstra -9% and -13%, memory-game and rbmap within 1%.
- *Stop line:* under 1.06 on the core ten with no program's peak memory up by
  more than 10%.
- *Cheapest disproof:* run, and it passed. With the list held to 16 MB (letter
  `f` of `kinds.patch` and one constant) the ordinary build is 1.08 times faster
  and, of the seven programs run, scan's memory rises most, by 8% [measured].
  disk's saving falls from 18% to 14% of instructions, scan's from 8% to 4%. Not
  run through clang at 16 MB.
- *Corrected (SW-7476):* the other three of the ten weren't run at 16 MB; their
  figures came from the 64 MB run. That hid binary-trees, whose peak rises 37%
  (35 to 48 MB) with one 16 MB limit [measured]. Compiled code already puts the
  cells its matches take apart on this list, and binary-trees uses 33 MB of
  them again.
- *Built with two limits:* 64 MB for the cells a match takes apart, and the new
  routine adds a cell only while the list holds under 16 MB. No program's peak
  then rises by more than scan's 9% [measured]. disk saves 12% of instructions
  rather than 14%. A likely cause, not tested: both kinds of cell share one
  count of bytes, so once compiled code's own cells hold over 16 MB, cells freed
  in bulk go back to the allocator. Results are in the
  [performance log](../performance/log.md).
- A list, a tree, and chains through tuples, closures, arrays and delays, all a
  million cells deep, are freed on a 128 KB stack (`crates/native/tests/cell_cache.rs`).

**Stage 2: known kinds in the templates.** Cost: medium.
- Core ten 1.05 and 1.03 more. rbmap -20% and -22%, const-fold -11% and -18%,
  disk -11% and -7%, dijkstra -8% and -5%, memory-game -5% and -4%.
- *Stop line:* rbmap under 10%.
- *Cheapest disproof:* restrict the patch to kinds that declared types give and
  count again: half a day at most, before any design is written.
- *Trial, 22 December 2026 (SW-7477): passed, with a catch.* Instructions saved
  by the letters `k`, `s`, `r`, `e` on today's `main` (stage 1 in), every
  output checked [measured; least of two runs, but one for matcher, bridge,
  scan, expressions and pidigits]:

  | | ordinary: study's kinds | declared types | of which needs no kinds | clang: study's kinds | declared types | of which needs no kinds |
  |---|---:|---:|---:|---:|---:|---:|
  | rbmap | 17.3% | **17.4%** | 11.5% | 19.0% | **19.2%** | 7.0% |
  | const-fold | 9.3% | **8.2%** | 4.6% | 12.1% | **9.9%** | 4.1% |
  | mapops | 7.3% | **6.8%** | 6.4% | 6.0% | **5.5%** | 3.6% |
  | binary-trees | 6.4% | **7.5%** | 5.4% | 2.1% | **4.0%** | 1.0% |
  | matcher | 7.0% | **7.5%** | 4.4% | 7.8% | **9.2%** | 2.6% |
  | dijkstra | 6.9% | **6.9%** | 3.6% | 4.5% | **4.7%** | 2.2% |
  | disk | 7.4% | **6.2%** | 4.6% | 5.4% | **6.1%** | 3.3% |
  | bridge | 4.9% | **5.6%** | 3.2% | 4.9% | **7.7%** | 2.6% |
  | scan | 4.3% | **5.4%** | 3.3% | 2.8% | **3.7%** | 1.9% |
  | memory-game | 4.6% | **5.1%** | -0.3% | 5.6% | **5.6%** | -0.4% |
  | octopus | 6.1% | **4.8%** | 1.8% | 2.4% | **1.7%** | 1.2% |
  | expressions | 3.6% | **4.3%** | 3.2% | | not run | |
  | pidigits | 0.1% | **0.1%** | 0.1% | 0.0% | **0.0%** | -0.1% |

  Declared types lose almost nothing: 2.2 points at most (const-fold with
  clang), and often they do better, since a match also says its value's type
  and constructor, which the study's probe didn't use. The catch is the "no
  kinds" columns. The two-way switch, the reuse token and the unerased fields
  need no types, and are two thirds of rbmap's saving on the ordinary build.
  Kinds themselves add 5.9 points there and 12.1 with clang; elsewhere 0 to 5.4,
  and 0 to 6.7 with clang. On the core ten, the ordinary build saves 5.4% in
  all, 2.9% without kinds.
  Cycles on rbmap fall 11%, and 14% with clang. const-fold's hardly move on the
  ordinary build, and with clang they rise by 3 to 5%, each of the four times it
  was measured; I can't explain that.
  The switch and the token are built (SW-7490): 2.2% of the core ten, 7.7% of
  rbmap. The unerased fields were left out, for 0.1% more
  ([performance log](../performance/log.md)).
  The design is [known-kinds.md](known-kinds.md).

**Stage 3: cheaper number tests.** Cost: medium.
- Half the ceiling [estimated]: core ten 1.04 and 1.04 more, memory-game -13%,
  octopus -13%.
- *Stop line:* memory-game under 8%.
- *Cheapest disproof:* edit the templates for `Nat` addition, subtraction and
  comparison to test both operands at once, and count memory-game-plain. Its
  loop spends 78 of 201 instructions on such questions.
- *Tried, 23 December 2026 (SW-7478): stopped, not to be built.* That edit alone
  (a) saves 1.4% of memory-game-plain's instructions. Two more were tried with
  it: (p) the test a `NatCase` makes also serves the `NatPred` straight after
  it, and (r) an array and its index are tested at once. Change against `main`
  on the ordinary build, least of 5, interleaved on a quiet machine, every
  output checked [measured]; `main` against itself moved by at most 0.3%:

  | | instructions: p | a, p and r | cycles: p | a, p and r |
  |---|---:|---:|---:|---:|
  | memory-game-plain | -8.2% | -14.0% | -3.6% | -4.4% |
  | pidigits | 0.0% | 0.0% | 0.0% | -0.1% |
  | binary-trees | -1.9% | -3.1% | -1.5% | -3.4% |
  | memory-game | -1.0% | -4.7% | +0.8% | 0.0% |
  | dijkstra | -0.2% | -2.0% | -0.5% | -1.2% |
  | octopus | -3.4% | -6.4% | -2.2% | -6.2% |
  | disk | -0.5% | -1.8% | +0.1% | -1.5% |
  | expressions | 0.0% | -0.2% | +0.3% | +0.4% |
  | scan | -0.2% | -0.4% | +0.2% | -0.1% |
  | matcher | -0.3% | -1.7% | -1.0% | -1.7% |
  | bridge | -0.3% | -1.2% | -0.3% | -1.0% |
  | **core ten** | **-0.8%** | **-2.2%** | **-0.4%** | **-1.5%** |
  | rbmap | -0.1% | -2.8% | -0.3% | -2.1% |
  | const-fold | -0.4% | -0.6% | -0.1% | +1.6% |

  The bar, set before the cycles were measured, was 2% of cycles on the core
  ten, or 5% on both memory-game programs, with nothing over 1% worse. All
  three edits together miss each part of it. Not run through clang.
- *Testing both operands at once gives little.* Cranelift doesn't merge the two
  tests: it makes each a 0 or 1 and joins them, nine instructions with the
  branch. Asked at once they are five. But few operations in the loop test two
  unknown numbers: where one operand is a literal, Cranelift already drops its
  test.
- *On memory-game-plain most of the saving is in a test repeated straight after
  another, and most of that isn't time.* p removes about 6 instructions a turn
  by the machine code but saves about 20: the rest is fewer loads and stores on
  the stack, from registers being allocated differently, so it can't be counted
  on elsewhere. 14% of instructions became 4% of cycles; the likely cause, not
  tested, is that the processor predicts these branches and runs the tests
  beside other work. The core ten differ: p is a third of the saving there, and
  about two thirds of the instructions saved show as cycles.
- The code is on `lane/SW-7478-trial`, not for merging.

**Stage 4: a loop's record carried as its fields.** Cost: unknown.
- memory-game -33% [estimated from the twin, 12.1 to 8.1 G]. Others unknown.
- *Stop line and disproof in one:* count, in the core ten's traces, the loops
  that rebuild a record every turn. If fewer than three programs spend 5% there,
  don't build it.

**Where that ends:** the core ten at about 2.45 times Lean, and about 2.0 with
clang. That is today's 2.68 and 2.20 less what was built: stage 1 (1.07 and 1.08
times faster) and the part of stage 2 that needs no kinds (1.02 and 1.01)
[measured apart and multiplied; Lean not run again]. Stage 4 is left out. The
plan said 2.25 and 1.85. Without stage 3 that is 2.33 and 1.90, and those need
the known kinds, which won't be built either
([known-kinds.md](known-kinds.md)).

**Measured since, Lean run beside it (23 Dec 2026):** 2.35 and 1.90, with the
night's library and optimiser work as well (performance log, that date).

**Not in the plan**
- The limit checks. With everything else done, removing them saves 1 to 11%
  of instructions, and 0 to 3% of cycles except on const-fold (8%). That buys nothing worth the guarantee.
- Smaller values. This is what is left of memory-game and part of const-fold.
  It changes the machine and native code together, and should wait until the
  stages above are in.
- Rewriting the benchmark programs. That would hide the gap, not close it.

**Small tickets worth filing**
- `Array.replicate` clones each element, 21 instructions apiece.
- `Map.alter` copies the value it changes. A tree walk that takes it out first
  would fix that for `insertIn` and `removeIn`.
- dijkstra spends about a fifth of its instructions changing balanced-tree
  maps, which include `Graph.distances`' queue. I didn't split them further.

## 7. Small results, and the reuse copies (SW-7501, 23 December 2026)

Measured on `main` at `19a5807ecb`, before loop records (SW-7484). Cycles are the
ordinary build's, least of 3, alternated on a quiet machine; the same executable against
itself moved by at most 0.4%. Every output was checked.
[Probes](../reviews/SW-7501-probes/README.md).

**Returning small results without a cell: don't build it.** The line was 3% of cycles on
the core ten, or 10% on two natural programs.

- *How often* [counted on the machine]: cells a function has just made, which the
  immediate caller takes apart, are 6.8% of the core ten's cells on average: scan 22%,
  dijkstra 19%, expressions 16%, bridge 10%, disk 2.5%, the rest none. Of twenty AoC days the
  median is 4.6% and the highest 2025 day 9, 27%. The formatter has 6 to 10%.
  About half the core ten's come from a function known at the call.
- *What it saves:* a prototype hands the fields over in fixed slots, for known functions;
  a caller that needs a cell builds one. Over the same build without it, both with no
  reuse copies: core ten -0.1%, 2025 day 9 -0.4%, scan 0.0%. Two hand-specialised twins
  gain more: scan-mechanical -6.4%, scan-specialised -5.0%.
- *Left out:* functions called as values; results handed to a match's own helper
  function (55% of matcher's cells); functions that also return a constant.
- *Why so little:* a cell from the free list is nearly free. A loop that takes an
  `Option` apart costs 42.2 cycles a turn with no reuse copies, and 42.7 when the call
  returns a plain number instead.

**What the joined loops of [walker-copies.md](walker-copies.md) lost was the reuse copy,
not the cell.** The loop takes the `Some` apart, keeps its emptied cell, and passes it to
its own next turn. That turn is a second function, `loop[reuse]`, so a jump becomes a real
tail call with every carried value moved, and the way back is another.

| cycles a turn | today | the copy jumps to itself | no copies | the call returns a number |
|---|---:|---:|---:|---:|
| nothing carried | 54 | 49 | 42 | 43 |
| 6 values carried | 82 | 59 | 52 | 53 |

(The second column is from an earlier run, under load.)

**Two steps blamed on parameter counts are the inliner's size limits.** SW-7484's
`call-3-12` keeps its helper as two calls a turn, where `call-3-11` has it inlined: 206
cycles against 120, and 129 with `CONTEXT_SIZE` raised from 80 to 140. SW-7491's loop of 13
parameters stays two functions where the narrower one became one; raising that limit didn't
change it, so it is probably the other limit, `INLINE_SIZE` (read from the code, not tested).

**The reuse copies no longer paid on the core ten** (mended since: "What was built"
below). They were built (SW-2391) when a new
cell was dear; since SW-7476 it isn't. Change in cycles:

| | no copies | copies only of functions that build the cell themselves |
|---|---:|---:|
| **core ten** | **-3.0%** | **-2.1%** |
| bridge | -9.3% | -9.4% |
| dijkstra | -8.4% | -5.0% |
| octopus | -5.3% | -5.5% |
| matcher | -4.8% | -0.3% |
| expressions-plain | -11.6% | -5.3% |
| scan | +0.6% | +1.4% |
| rbmap | +3.1% | +0.1% |
| scan-mechanical | +3.3% | +0.9% |
| const-fold | -1.5% | **+53%** |
| 2025 day 9 | **+14.6%** | +0.8% |

So neither can simply be switched. Why const-fold slows by half with 0.6% more
instructions isn't known; its peak memory rises 7%. What becomes of the emptied cells
passed fits most rows, though not const-fold's [counted]:

| | cells passed | filled | passed on | freed unused | calls passed nothing |
|---|---:|---:|---:|---:|---:|
| rbmap | 71.3 M | 54.6 M | 16.8 M | 0 | 0 |
| 2025 day 9 | 4.18 M | 0.50 M | 3.56 M | 0.12 M | 0.01 M |
| scan-mechanical | 12.0 M | 7.8 M | 2.1 M | 2.0 M | 0.1 M |
| dijkstra | 6.1 M | 0.8 M | 0.1 M | 5.1 M | 0.01 M |
| const-fold | 5.2 M | 0 | 0 | 5.2 M | 0 |
| bridge | 1.3 M | 0.8 M | 0.3 M | 0.3 M | 50.5 M |

**What was built (SW-7508, 23 December 2026).** The options listed here were: the copy jumps
to itself (1), free an unused token in line (2), copy a function only if every path uses the
token (3), no copy where a loop carries many values (4), no copies (5). Built instead is a
softer 3, and a mend for a cause none of them named.

- *Option 3 as written fails* [counted]: rbmap keeps none of its 3 copies, and 2025 day 9
  not the one that matters. scan-mechanical keeps 2 of 13, with 1.9 of its 7.8 M cells.
- *A cause:* cells went to the wrong call. In
  `balance (insert x left) key right` the emptied node was kept for a later constructor, but
  not for a later call, so it went to `insert`, which runs first, and `balance` built a new
  node. With this mended, dijkstra makes 25% fewer new cells.
- *Rule 1:* **a cell is kept for whatever later can fill it, a call as well as a constructor,
  as long as that can still reach it** (a cell taken apart inside a branch is gone after it).
  A later `if` or `match` counts as its arm that can use fewest cells: counted by the
  hungriest, a call made once in 1,024 turns kept the cell from the one made every turn, and
  two loops of the [review](../reviews/SW-7508-review.md) ran 26% slower. Now they run as before.
- *Rule 2:* **a function gets a copy only if more than half of its exits use the cell.** An
  exit fills the cell, passes it on, or leaves with it unused. Passing it to a function with no copy is no use, nor is
  passing it round a loop that never fills it.
- *Options 1 and 2 have nothing left to do:* in the eleven programs counted, on the
  build before last, no loop's turn crossed between a function and its copy. The table's loops now cost 42 cycles a turn with nothing carried
  and 53 with 6 values, as when the call returns a number.

| cycles, against `main` at `77cf2ce39d` | change | | change |
|---|---:|---|---:|
| **core ten** | **-3.0%** | rbmap | -4.2% |
| bridge | -8.6% | const-fold | -1.5% |
| dijkstra | -5.3% | scan-mechanical | -2.6% |
| octopus | -5.2% | 2025 day 9 | +0.5% |
| matcher | -4.6% | expressions-plain | -12.4% |
| expressions | -2.3% | 2024 day 6 | -9.8% |
| scan | -1.9% | the review's two loops | +0.1%, 0.0% |

Before the later `if` was counted by its fewest, bridge gained 10.0% and scan-specialised 3.0% (now
5.8%).

New cells, counted before that change, rise where a copy went: scan-mechanical +9.1%, scan +6.8%, 2020 day 21 +5.1%,
expressions +1.4%, disk +0.4%. Peak memory rises only in scan, from 284 to 286 MB. The other three
programs whose cells moved make fewer: 2024 day 8 -20%, expressions-plain -1.7%, 2024 day 6 -0.3%.

2025 day 9's 15% never came from the cells: the copy took the one caller that hands
`Map`'s lookup its own reference, so the other callers could go on lending theirs. The rule
keeps that copy, but the lending is decided by one caller for all. **Fewer copies make that
matter more:** a function that loses its copy can lose its borrowed parameter too, for every
caller. The review's program for this runs 16% slower than before SW-7508 (58% more
instructions). Mended since by a copy that lends (SW-7518, [borrow-inference.md](borrow-inference.md) §13).

## 8. What I couldn't explain

- **const-fold's last 4.6 G.** With every edit and clang it still runs 9.4 G
  to Lean's 4.8. The limit checks are 1.0 of it. The rest is not located.
- **disk's last 3.6 G,** even as the plain twin. Cells and arrays of 24-byte
  values are the likely cause; I didn't test it.
- **memory-game's cycles.** They moved between 4.3 and 6.0 G for the same
  program, so only its instruction counts mean much.
- **Freeing changes rbmap by +1% and memory-game by +0.5%.** Both free almost
  nothing through the runtime, so they should not have moved.
- **Today's distance from Lean** came out as 2.68 and 2.20 here, where SW-7460
  gives 2.77 and 2.25. I didn't rerun Lean, so read the ratios to about 4%.

## 9. Questions for Matt

- **D4148: build stage 1 now?** [rec: yes]
  - The problem: freeing a dead cell costs us about 155 to 205 instructions, a
    fifth to a quarter of three of the five programs.
  - The change: one runtime routine that puts it back on our own free list.
  - What it should do: core ten 1.09 times faster, 1.13 with clang
    [measured]; 1.08 on the ordinary build with the list held to 16 MB, which
    keeps the memory rise under 10%.
- **D4149: then stage 2, using only what declared types say?** [rec: yes, if
  its half-day test keeps at least 10% on rbmap]
  - The problem: compiled code asks what kind a value is when the type settles
    it.
  - The change: the compiler carries field and parameter kinds to the machine
    code, and the tests check them.
  - What it should do: trees 1.1 to 1.3 times faster, the core ten 1.03 to 1.05
    [measured with more knowledge than types give].
- **D4150: accept about 1.9 times Lean with clang as the core ten's target for
  work on compiled code, and count the rest as library and program work?**
  [rec: yes]
  - The problem: the plain versions of disk, memory-game and dijkstra get to
    1.5, 1.2 and 1.1 times Lean's cycles with clang and every edit,
    stage 3's ceiling included [measured]. The programs as written don't.
  - The change: the two halves get separate goals, as native-gap.md suggested.
  - What it should do: stop us chasing in templates what is in the lists.
