# Performance log

A paper trail of every optimisation: what was done, why, the reasoning, the
measurements, and what was rejected or dropped, so an attempt that failed
isn't tried again unknowingly (D3444, Matt, 9 Nov 2026). Speed lanes add an
entry as part of the work ("Speed work" in
[workflow.md](../workflow.md#writing-a-brief)); the orchestrator checks it in
review. Newest first. Dropped attempts and accepted regressions are entries
too.

## How things are measured

- **Instructions retired are the primary measure.** They are far more repeatable
  than time, which is noisier (about 0.5% on a quiet machine, more under load) and can move with no change in instructions (see
  SW-2523).
- `task bench:instructions` builds the `bench/compare` programs natively and
  runs each several times (default 5), checks the output, and prints
  min/max instructions and the change against a saved run (`--save`,
  `--against`). The core ten steer the work; the wide set adds Lean's own
  programs (`rbmap`, `rbmap-ck`, `const-fold`), `spectral-norm` and
  `mapops`.
- `task bench:aoc` runs every AoC day natively, checks its answer, counts
  instructions and diffs them against the previous run. Entries quote its
  **geomean** change and the number of days that moved more than 3%.
- Both build non-incrementally into `target/bench`. An incremental release
  build runs native code about 3% slower, so only like-for-like builds
  compare (SW-2474, below).
- **Overmind comparison runs** (native against CPython and Lean, instructions
  and counters) are written up in
  [../reviews/SW-2295-comparative-speed.md](../reviews/SW-2295-comparative-speed.md);
  the headline ratios per run are in
  [../../bench/compare/history.toml](../../bench/compare/history.toml).
- Each entry says whether a figure was **measured** or **estimated**.
  "Instructions" means native instructions retired. Merge-commit hashes are on
  `main`; `keep/...` branches hold work that was not merged.

### Measuring native code: one cache folder per binary

A project's native code cache (`<cache dir>/native-code`) belongs to one
build of the compiler: a file written by another build is ignored and
replaced (`crates/native/src/code_cache.rs`). If two binaries (main's and
a lane's) take turns in one folder, each run recompiles everything and
adds the compile's instructions to the count. SW-7250's lane 2 reported
296 G that was 256 G of running and 40 G of compiling (spike note §5).
`bench:instructions` and `bench:compare` use one `stitchwort`, so they
don't hit this; hand-run comparisons of two binaries do.

- **One `--cache-dir` per binary, and per variant** if the variants differ
  in what they compile: `main-bin run --native --cache-dir
  /tmp/me/cache-main FILE`, `lane-bin run --native --cache-dir
  /tmp/me/cache-lane FILE`. The flag is on `run`, `build`, `test` and
  `check`; `--no-cache` instead compiles every time and is no use here.
- **Warm each cache first**: run each binary once on a tiny input, or
  once on the real one, and throw that run away. A cache holds the code of
  every program it has compiled, up to a size limit, so the real program
  must have been compiled by that binary.
- **Confirm a measured run compiled nothing**: run with `--verbose` and
  read its `functions compiled` count (below, "What to trust"); discard a
  run that compiled any. The file's modification time is not a reliable
  check. A run's instruction count
  also drops by the compile's share once warm; a count that falls on the
  second run of the same binary means the first was compiling.
- Interleave the binaries as before, three rounds, median; the
  `/usr/bin/time -l` instruction counts are only comparable between runs
  that both compiled nothing.

**Which programs and inputs.** `bench/compare/programs.toml` names the
benchmark programs and what each is given (an `input` file, or a scaled
copy of a source file); `bench/compare/README.md` has the runners.

**Profiling native code on macOS** (SW-7276; replaces SW-7265's manual
matching of `STITCHWORT_NATIVE_DUMP`'s `@@` addresses, which are not the
ones `sample` shows):

1. Start the run with `STITCHWORT_NATIVE_PC_MAP=MAP` set, on an input big
   enough to run for 10 s or more: `STITCHWORT_NATIVE_PC_MAP=/tmp/me/map.txt
   stitchwort run --native FILE`. As the code loads it writes, for each
   body, its address in that process and size, its bytecode instructions,
   and which instruction and part (`work`, `check`, `inc`, `dec`, `call`,
   `return`, ...) each stretch of its machine code is
   (`crates/native/src/pc_map_file.rs`). It skips the code cache, so the
   run compiles (a few seconds on a big program); unset, nothing changes.
   The addresses belong to that one run.
2. From a second shell, `sample PID 10 -file REPORT` on the process (take
   the PID of your own run when you start it from a script; never signal
   or look up by name).
3. `task perf:native-annotate -- REPORT MAP` prints self samples by body,
   then by instruction and part for the top five bodies, and by function
   outside the bodies (runtime calls such as `sw_prim` and `Value`
   drops: candidates for inlining). Threads blocked in waits are left
   out of the shares.

For a built executable (`build --native`) the code sits at another address
every run; `--pc-map` writes `OUT.pcmap.json` with offsets from each body's
symbol, for tools that read the symbol and offset (`dev/perf_parts.py`,
Linux `perf`).

**Sampling a short native run, and finding the PID** (SW-6725, SW-7282).
A run under about 5 s is mostly compile, so a `sample` started at once
profiles Cranelift. Size the input so the run lasts 10 s or more, and
start `sample` after the compile: take the window from the middle of the
run (`sleep` first), not the start. To get the PID of a check or run
without `pgrep -f` on a path (which also matches other lanes' and the
editor's processes), start it from a script and use `$!`, or select it by
parent: `ps -axo pid=,ppid=,command= | awk -v p=$SCRIPT_PID '$2==p'`.
`task perf:sample-top -- REPORT` summarises a check's sample.

### Getting a "before" (SW-7292)

Never `git stash` or check out the base in your worktree.

- **A detached worktree of the base commit in scratch**: `git worktree add
  --detach SCRATCH/base BASE` (the commit you branched from, from
  `git merge-base HEAD main`). Build it there (it has no `.cargo/config.toml`
  for kache unless you write one, see "A 'before' binary" in
  [../testing.md](../testing.md#measuring-a-probe); a first build is
  minutes), with its own `--cache-dir` for every run (above). Remove it
  with `git worktree remove --force SCRATCH/base` when done.
- **In-process benches** (`crates/bench`): the baseline is a file, and a
  missing one reads as empty. On the base build, record a scratch baseline,
  `cargo run --release -p stitchwort-bench -- --update --baseline
  SCRATCH/before.toml NAME` (a name filter is positional; `--update` records
  only the benchmarks run, and writes no baseline if one failed), then on
  your build run the same filter with `--baseline SCRATCH/before.toml` to
  compare. Use the same `--jobs` (the baseline records it, and another value
  is refused), and for counters that need one thread, `STITCHWORT_JOBS=1`.
  Counts are exact, so one run says; times need the repeat below.
- **Native instruction counts** (`bench/compare` programs):
  `task bench:instructions -- --save before` on the base worktree, then
  `task bench:instructions -- --against before` on yours. Both write to
  `target/bench/instructions/` of the checkout they run in, so copy
  `before.json` into your worktree's folder of that name before
  `--against`.

### What to trust when comparing two compilers (SW-7292)

- **Don't compare `build --native` executables from two compiler
  binaries.** `build --native` links `libstitchwort_standalone.a` found
  beside the `stitchwort` that runs, or for a copy moved out of `target/`, in
  its build tree's `target/release/` (`find_library` in
  `crates/cli/src/build.rs`), and refuses one from other runtime sources. So
  a copied binary links whatever runtime its worktree holds now, not the one
  it was built with, and two executables can differ in the runtime, not
  only the compiled code (SW-7286, SW-7260). Use
  `run --native --cache-dir DIR` per binary, as above; if you need an
  executable, build each side's right after building that side, from that
  side's checkout.
- **"Native code unchanged"**: compile the probe with `STITCHWORT_NATIVE_SIZES=1`
  (one `size: SYMBOL regs=N instrs=N file=… lends=…` line per body on
  standard error) before and after, with no cache (`--no-cache`, or a fresh
  `--cache-dir`: a cached function isn't compiled and prints nothing).
  Equal listings mean the same bodies and sizes. For byte equality,
  `STITCHWORT_NATIVE_DUMP=1` writes each body's IR and machine code (large:
  about 1 GB in ten minutes on a big program; use a small probe), and the
  two dumps diff.
- **Did the run compile anything?** Don't use the cache file's modification
  time (SW-7286 found it unreliable). Use `run --native --verbose`, whose note
  ends `; N functions compiled, M from the cache` (`build --native
  --verbose` says the same): a measured run must say `0 functions
  compiled`. Instruction counts that agree over repeated runs are the second
  check.
- **Repeat a baseline timing once**: the first run of anything is cold
  (page cache, the library's check cache), so throw it away. Under load,
  interleave before and after (A B A B), not all of one then all of the
  other, and compare CPU time or instructions.

**Finding leftover effect-runtime fallbacks**: `stitchwort run --machine
--profile NAMESPACE.main` lists call counts per function; a function that
native code still hands to the effect runtime shows up with a large count
and a high share (SW-7250 lane 3's recipe).

Earlier work, recorded elsewhere: the first evaluator and Map fixes in
[../evaluator-speed.md](../evaluator-speed.md) and
[../proposals/interpreter-speed.md](../proposals/interpreter-speed.md); the
effect runtime's allocation counters and the plan these entries execute in
[../proposals/effect-runtime-allocation.md](../proposals/effect-runtime-allocation.md);
the 8 Nov wins listed at the end of this file. The design notes' own status is
in [../proposals/README.md](../proposals/README.md).

---

## 1 Jan 2027

### A rule that found nothing isn't looked for again in the same goal (SW-9306)

Steps of the checker, measured on Speedwell (before: 5129deb5d2).

- **Problem:** a proof whose `rewrite` names a rule that isn't in its goal took 144.3 M steps to be refused.
  The goal and its context compute to 287,000 nodes.
- **Cause:** the `match` around it was checked again in other ways, eight times in all. Each time the rule was
  looked for in the whole goal, and what the message says worked out.
- **Change:** a rule that found nothing is kept with all that its search and its message read
  (`rewrite/not_found.rs`), and its error given again where all of that is the same.
- **Measured:** 115.0 M steps. A smaller one (a named `match`, 80,000 nodes): 16.0 M to 12.0 M. Messages are
  the same.
- **Tried, not taken:** comparing only the goal, the variables and the rule, which gave 93.1 M. The message
  also says whether the proof after `then` works without the `rewrite`, and that goes by the rules in force,
  which the retries change.
- **Left:** most of the rest is the `match`'s own reading of that goal and context in each way.

### Numerals shown in a long definition are settled cheaply (SW-9321)

Steps of the checker, measured on Speedwell (before: 5129deb5d2).

- **Problem:** a program of one large `match` took 462 M steps and 62 s.
- **Cause:** not the `match`. A numeral in a text (`"${1}"`) waits for its type until the definition's end.
  There the numerals are settled one at a time, and after each one every instance still waiting was tried
  again, with an error written out and thrown away: quadratic in the numerals, and the `match` checks the
  numerals of its last arm at 324 leaves.
- **Change:** an instance whose type is still unknown is known to wait from its type's head alone. Its error
  is made only if it is the one reported.
- **Measured:** that program 55.7 M steps, 22 s. Definitions of `let x: Text := "${1}"` lines:

  | Lines | before | after |
  |---|---|---|
  | 100 | 306,108 | 49,308 |
  | 200 | 1,151,758 | 118,158 |
  | 400 | 4,433,058 (5.7 s) | 285,858 (0.65 s) |

- **Left:** the 22 s are in lifting the program's 325 helpers. By stack samples about a third is
  `specialise_fills`, which passes over every queued fill for each helper.

## 29 Dec 2026

### A mistake at the end of nested `if`s is found once (SW-8750)

**What.** Code that may perform operations is checked as a value and then run.
At the end of an `if` in an `else`, each level did both to all below it, and did
them again for each way of checking the call around it. The error of the whole is
now kept and given again where the same is asked in the same abilities, as that
of a lambda is (`known_arms::failing_once`). An error that shows an unknown is
kept too, for the same unknown.

**Measured.** Evaluation steps of the declaration at 1 to 6 levels, on Speedwell
(before: 8b475a78b9; `–`: not finished in 20 s). `M` is
`xs.map (x => x + "a")`, `F` is `xs.map (x => x.nope)`:

| Shape | | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| `if c then xs else (… M)` | before | 9,567 | 19,611 | 40,963 | 86,211 | 181,821 | 383,245 |
| | after | 9,571 | 10,327 | 11,093 | 11,869 | 12,665 | 13,461 |
| `idl (if c then xs else … M)` | before | 37,214 | 240,914 | 1,408,055 | 7,577,012 | 38,638,655 | – |
| | after | 37,573 | 69,826 | 80,948 | 93,607 | 107,803 | 123,536 |
| `idl (if c then xs else … F)` | before | 23,732 | 80,701 | 263,915 | 845,327 | – | – |
| | after | 23,943 | 34,421 | 43,344 | 48,361 | 53,880 | 59,901 |
| `idl (… M)` | before | 10,063 | 20,913 | 37,492 | 60,917 | 92,352 | 132,988 |
| | after | 10,079 | 18,788 | 25,728 | 32,974 | 40,516 | 48,359 |
| `xs.flatMap (q => … 5)` | before | 5,407 | 14,131 | 29,905 | 60,919 | 124,859 | 259,649 |
| | after | 5,369 | 11,605 | 23,051 | 39,539 | 61,715 | 90,195 |
| `(if c then f else f) (… 5)` | before | 1,845 | 4,611 | 13,674 | 33,434 | 67,046 | 114,852 |
| | after | 1,850 | 4,651 | 10,519 | 15,880 | 21,874 | 28,044 |

## 28 Dec 2026

### Catches inside catches take polynomial steps (SW-7643)

Steps of the checker, measured (`check --timings=all`).

- **Problem:** each `num (Fail.toResult (() => …))` inside another took 4.5 times the steps: 39.9 M for 5
  levels, over 60 s for 8.
- **Cause:** the function given was checked in the try as a plain call, in the try of the call around it and
  when run; and a row that ends in a row mentions it three times, at each level.
- **Change:** what a try inside a try found to be no plain value is known to the later ones; a row whose tail
  ends in another row is written as one; a row solved by one that ends in an unknown computes that once.
- **Measured:** 5 levels 39.9 M to 3.4 M, 6 levels 178.7 M to 5.6 M, 10 levels 23.8 M. 17 examples with
  handlers: 50.93 M to 50.44 M in all, 33 of 444 definitions up by at most 44 steps (0.43%).
- **Tried first, not enough:** the known tries and the rows written as one alone left the steps growing 2.9
  times a level. What was left was computing the solution of a row unknown, found by sampling stacks.

Details: [error-retry-cost.md](../proposals/error-retry-cost.md), section 30.

## 27 Dec 2026

### `cases` looks inside calls before it splits an unknown program again (SW-8870)

Steps of the checker, measured (`check --timings=all`, `STITCHWORT_TRACE_CASES`).

- **Problem:** `shownReads := rule => cases` in the guide's `pottery.sw` took 62.7 M steps. Three
  tries (`∨` first, the same under binders, `last, closing`) each took all their 20 M, and the
  fourth, which looks inside calls, closed the goal in 1.65 M. The three had split the call of the
  handler as data and then, up to 29 times on the way to one case, what was left of it
  (`rest y = Call o rest`), which has no end. The second such split came after 1.0 to 3.2 M steps.
- **Change:** where the first try would make a second such split, it stops, and the try that looks
  inside calls is made at once, in at most 5 M steps, apart from the declaration's. If that fails,
  every try is made as before, the first from the start and with all its steps.
- **Why not only stop:** `alwaysNought` in `cases-unknown-program.sw` is closed by a try that goes
  on past the second split, so a rule that ended tries there would refuse it.
- **A proof found another way** can be one that the theorem fails with: the kernel refuses the type
  of a split (`noughtInside`, same file), or `t` calls the theorem itself where the other try never
  needed `t` (`itself`). So a theorem that fails after a look closed a `cases` is checked again
  without looks, with all its steps (`no_early_looks` in the retry counts). Looks are made only in a
  theorem in no group with others, which can be checked again whole.
- **Measured**, before and after:

  | Proof | Before | After |
  |---|---:|---:|
  | `pottery.sw`, `shownReads` | 62.65 M | 3.38 M |
  | `cases-looks-inside-early.sw`, `shownReads` | 62.10 M | 3.33 M |
  | `cases-no-operations-left.sw`, `refusedAsCallerRefuses` | 33.31 M | 3.63 M |
  | `cases-inside-a-helper.sw`, `onlyNoToken` | 27.73 M | 0.86 M |
  | `cases-inside-a-helper.sw`, `onlyUnknownToken` | 28.58 M | 0.85 M |
  | `cases-inside-a-helper.sw`, `refusedAsVersionOfRefuses` | 33.70 M | 38.97 M |

  The last is a look that fails: 5 M steps of time, which don't count towards the declaration's
  limit. A theorem that fails both ways takes the steps of both. Among the guide's services and the accepted
  `cases-`, `sql-keeps` and `sql-steps` examples, 100 files, no other theorem met a second such
  split, and no try that met one closed its goal.
- **Not measured:** `tools/fmt`, AoC, the roguelike and the trials. `STITCHWORT_CASES_RESTS=count`
  prints each try that met one and whether it closed its goal.

### The search for a law that fits asks first whether one can (SW-8866)

Steps of the checker, measured.

- **Problem:** where an argument doesn't fit, other laws are tried to name one that does, also at an error that a later way of
  checking gets past. In fmt that was 1,490 searches and 59.5 M steps for 3 notes, all in proofs that are accepted (run by the
  coordinator).
- **Change:** no search without a law that proves the wanted kind of thing, and none of a law whose conclusion has another data
  type at a place that can't compute.
- **`Syntax.FollowsDeclData`:** its searches 46.7 M to 0.7 M, `followsFieldsAt` 120.5 M to 76.1 M. `Syntax.LexReadsProofs`: 3.7 M
  to about 2.3 M.
- **fmt**, run by the coordinator: searches 59.5 M to 7.8 M, with the same 3 notes; in all 1,411.9 M to 1,356.8 M, where it is
  1,348.6 M with no search at all.
- **The order alone** (does the namespace have such a law, before what the proof says) saved 0.003 M of the 46.7 M: it had one.
### `cases` reads a large fact once, not at every split (SW-8818)

Steps of the checker, measured (`STITCHWORT_TRACE_CASES`, `check --timings=all`).

- **Problem:** a fact in scope that no split could touch was written out twice at each split: to
  count the nodes of the case, and to look for the value being split. In
  `laws-across-abilities/one-law-moved.sw.txt` with `cases` for its `match`, the fact `kept` has
  522,000 nodes. Each split took about 4.9 M steps, 4.4 M of them on that, so 20 M steps ran out
  after four or five splits and the proof was refused.
- **Change:** a split leaves unread the facts that can't mention what it splits, as a written
  `match` has since SW-4635. The nodes of a fact of 10,000 or more are counted once a try. They
  still count, so the same cases are too large to split as before.
- **Measured:** a split there takes 0.7 M steps, and the proof is accepted, for 61.2 M in all (3
  tries; it was refused after 79.1 M). std: no hash moved. The guide's services and 15 `cases`
  examples: 0 to 4.5% fewer steps, `everyRequest` of the bakery 6.16 M to 4.95 M.
- **Not mended:** the search for a split reads what `kept` waits for, 11.6 M steps in the first
  case. And `pottery.sw`'s `shownReads := rule => cases` stays at 63 M, which isn't about facts:
  three tries of 20 M each take a program apart that has no end, `rest y = Call o rest`, before
  the one that looks inside the call closes the goal in 1.7 M.

### A solution with a literal in it is written with its calls as calls (SW-8757)

Steps of the checker, measured; the account is in
[folded-calls.md](../proposals/folded-calls.md), "Programs with a literal in them".

- **An unknown solved with `() => pages 5000`:** 390.9 M to 21 thousand (49.5 s to 2 ms). With
  1,000 rounds, 17.8 M to 21 thousand.
- **A lemma about `sync 1000`:** 154.7 M to 121.3 M. The rest is the handler run over both
  programs, which this doesn't change.
- **std:** four of the five theorems it moves get cheaper, `finiteUnitsBelow` 119 to 21 thousand;
  `mulWholeCross` goes from 435 to 486 thousand.

### A mistake deep in the receivers of dot calls is found once a level (SW-8780)

- **Problem:** a wrong argument under *n* computed calls, each with a dot call on its result
  (`((pick (Some lf) lf) (…)).reverse`), took about twice the steps for each level more.
- **Change:** the receiver of a dot call is inferred to find the call's function and, where that
  failed, was inferred again as the call's. Its error is now kept for that second time
  ([error-retry-cost.md](../proposals/error-retry-cost.md), section 20).
- **Measured, steps:** at 4 levels 151,217 to 75,237, at 8 levels 2,605,241 to 298,327, at 16
  1,491,863, where there was no verdict in a minute. A misspelt name instead: the same.
- **What is left** grows as the square of the depth, since each level is still tried plainly
  before it is run.
### An error that a signature makes certain ends the search (SW-8848, SW-8849)

Steps of the checker, measured; the account is in
[error-retry-cost.md](../proposals/error-retry-cost.md), section 22.

- **Problem:** a pattern on a value whose type has an error, and a field that a type hasn't, were found
  at once and then again in every other way of checking the proof.
- **Change:** both end the search where the type is what a signature or annotation says for all arguments.
- **Trial 17**, run by the coordinator: `receivedNeeded` 741.0 M to 14.5 M, `noticedKeeps` 476.2 M to
  18.1 M in each of two rounds. Small right proofs: unchanged.

### A proof that matches on a test since changed (SW-8809)

Steps of the checker, measured; the account is in
[error-retry-cost.md](../proposals/error-retry-cost.md), section 19.

- **A second check for nothing**, again. A field of an arm's name (`row.pieces`) counted as a call
  that can't be judged, and so did what the search for a better message elaborated. The trial's
  program: 681 M to 119.5 M; the guard: 47.4 M to 16.8 M. Right proofs: unchanged.
- **Tried and dropped:** more steps and size for the search that names the changed test. The
  project's message stayed as it was, for 28 M steps more.

### A mistake in the function a block starts with isn't run for (SW-8796)

- **Problem:** in a function that performs nothing, a mistake under *n* nested
  `let f := () => …` was found 3ⁿ⁻¹ times (`pure_first`): 9, 81 and 243 at 3, 5 and 6 levels.
- **Change:** such a lambda is elaborated alike whether its block is taken as plain code or run,
  so its error is marked as unavoidable, as SW-8704 does for a receiver's
  ([error-retry-cost.md](../proposals/error-retry-cost.md), section 20).
- **Measured:** no fires at those depths; with the type written, 511 to 0 at 5 levels.
- **Not mended:** lambdas that take their parameter apart (81 to 40 at 5 levels), and levels with a
  `let` before the nested one: two plain ones (1,875 to 512) or another `() => …` (1,875 to 1,375).
- **Tried and mended on the way:** the first version lost the errors of a function's other wrong
  arms, which only the run had reported.

### A mistake in nested local functions is found once (SW-8761)

- **Problem:** in a function that performs, each `let level := () => …` around a mistake had
  its body checked twice (`match_apart`): 7, 63 and 511 more checks at 3, 6 and 9 levels.
- **Change:** the second check is made only if the first looked at an unknown of the
  result's type. Otherwise nothing that differs between them was used
  ([error-retry-cost.md](../proposals/error-retry-cost.md), section 18).
- **Not mended:** `x => match x with …` nested so, still 63 at 6 levels. Each level reads its
  arms' goal, where what the unknown is applied to does show.
- **Measured:** none fire at 3, 6 and 9 levels. A mistake under nine levels takes 97,000 steps
  more than under three; it took 5.9 M more.
- **Tried and mended on the way:** the first version watched the unknown it had made, but
  narrowing the goal can solve that one by another, which was then compared unseen.
- **Not touched:** the right program's own cost, which grows too: 1.2 M steps more at six
  levels than at three, 14.5 M more at nine.

### A failed proof under matches, and a service's routes written out (SW-8766)

Steps of the checker, measured; the account is in
[error-retry-cost.md](../proposals/error-retry-cost.md), sections 14 and 15.

- **A second check for nothing.** SW-8527 checks a failed declaration once more if a call in
  it can't be judged. A name bound by an arm under a generic field counted as one, though its
  type can be read. The guard's mistake: 63.6 M to 18.8 M (18.5 M in batch 71). The right proof:
  1.772 M to 1.773 M.
- **Known rows first.** A body that fails with its rows unknown is checked with them known
  before the other retries. The trial's routes written out: 238 M to 124 M; the example's:
  659 M to 103 M; with `_`: 34.5 M to 29.3 M and 21.3 M to 15.3 M.
- **Tried and mended on the way.** The first version checked a wrong proof with its rows known
  twice, 382 M to 544 M; keeping that failure brings it back to 382 M.
- **Not enough by itself:** SW-8725's marks for unavoidable errors leave the guard at 63.6 M.

## 26 Dec 2026

### SW-8621: a call that fails isn't elaborated again where the second attempt is the first

- **Problem:** a call with a `_` that fails is elaborated again to learn the `_`
  from a later argument as written (`holes_by_arguments`). A lambda counted as such
  an argument, though lambdas are never compared that way, so every law about a
  handler was elaborated twice. No metric counted it.
- **Change:** the second attempt is left out where nothing in it could differ from
  the first (`fallback_with_holes` in `crates/elab/src/check/compare.rs`);
  `STITCHWORT_RETRY_METRICS` counts the ones made.
- **Steps:** a trial's `settledByKeeps` 343.5 M to 138.6 M; three laws around a
  false claim 7.6 M to 4.9 M; `handler-rule-false.sw` with three tests 200.9 M to
  200.1 M; the guide's bakery with a wrong write 313.4 M, unchanged; the trial's
  `paidKeeps` has no verdict, before or after. The errors shown and the library's
  hashes are the same.
- **Rejected:** remembering a lambda that failed in a check to be undone: a
  throwaway build took `settledByKeeps` to 292 M, and `paidKeeps` to a verdict in
  4,646 M steps, six minutes.
- **Why it's safe, and what is left:**
  [error-retry-cost.md](../proposals/error-retry-cost.md) §12.
### SW-8704: a misspelt name under nested calls is found once (26 Dec 2026)

**Why.** Since SW-8531, a call that can't be judged before it is elaborated
is tried, in a declaration's second check, as plain code and then run. Its
parts are tried both ways too, so an error under n such calls was found
about 2ⁿ times: `xs.nope.reverse…` with 8 calls took 15 s, and
`dot_prefix::long_dot_chains_are_cheap` timed out.

**What.** An error about the receiver of a dot call that performs nothing is
the same in the run, so it is marked with what it depends on, and an
expression that has all that before it doesn't run for it
(`crates/elab/src/unavoidable.rs`).

**Measured.** Evaluation steps of the declaration, one misspelt name (before:
batch 78's compiler; `–`: this size or a smaller one not finished in 6 to 8 s):

| Shape | Before, 4 / 8 | After, 4 / 8 |
|---|---|---|
| a chain of `.reverse` | 1,702 / 16,894 | 702 / 758 (1,094 for 32) |
| nested calls | – / – | 926 / 1,242 |
| an `if` in an argument | – / – | 2,221 / 6,528 |
| a `match` in an argument | – / – | 4,590 / 16,618 |

### SW-8725: so are a wrongly typed argument and an unknown field in a lambda (27 Dec 2026)

**What.** Three causes of the same doubling that SW-8704 left:

- The error of an argument of another data type than its parameter's
  (`xs.take "a"`) wasn't marked as one that a run can't avoid.
- An error in a lambda depends on the lambda's variable, so it was never found
  unavoidable around the lambda; and an error found under a lambda wasn't
  looked at at all in an argument with an `if` in it. What a call with nothing
  expected of it depends on is now read from the names in it.
- A call in a bare row (`xs.map f`) is tried both ways in a declaration's first
  check too, where nothing was marked.

**Measured.** Evaluation steps of the declaration, at 4, 8, 16 and 32 levels
(before: with SW-8704 and SW-8701; `–`: not finished in 5 s):

| Shape | Before | After |
|---|---|---|
| `xs.take "a"` under computed calls | 52,328 / – / – / – | 1,671 / 2,279 / 3,495 / 5,927 |
| `(xs.map (x => x.nope)).reverse` under lambdas applied in place | 81,651 / – / – / – | 2,222 / 2,686 / 3,806 / 6,814 |
| the same in the arguments of calls | 17,253 / 47,339 / – / – | 3,264 / 5,158 / 9,474 / 20,218 |
| the same under `if`s in arguments | – / – / – / – | 5,392 / 11,186 / 31,286 / 118,080 |
| the same under `match`es in arguments | – / – / – / – | 8,058 / 21,462 / 79,384 / 387,808 |

The last two still grow about as the square of the nesting, as a wrongly typed
argument there does: the type of each branch is compared again at each level.

**Still doubling with each level.** Any error in a lambda under other lambdas
(`xs.flatMap (q => …)`), and the call `List.map (x => x.nope) xs` under lambdas
applied in place: a call whose arguments fail with the expected type known is
elaborated again without it (`propagate_failed`, `check/compare.rs`), where the
lambda's type may be another. A lambda with an error, passed straight to a
call with something expected of it, under `if`s. And under computed calls an
argument that is a numeral, a list or a constructor's call where another type
is wanted.

### SW-8701: the effects memo rereads what a type was read through (26 Dec 2026)

A mend of a wrong answer, not an optimisation: the memo is asked as often, but
answers less. Over the whole library the pre-pass takes 2,765,796 walk steps,
10 more than before, and the 1,611 declarations of `Http` and `Json` take
138,137,360 evaluation steps, each as many as before.

### SW-8596: a wrong rule about a handler is refused in steps that don't double with each test

- **Problem:** two calls whose arguments differ were compared again by their
  unfoldings, which hold the same arguments, from the same state, at every
  level. The records of failed pairs skipped none of it, since each pair had
  solved something before it failed.
- **Change:** a pair that failed as the last of its run is recorded, and fails
  at once where `same_arguments`, which undoes what was solved, meets it again
  ("The last pair of a run" in `crates/elab/src/unify/run.rs`).
- **Steps:** `handler-rule-false.sw` 216.3 M to 82.0 M; with three tests
  582.1 M to 198.5 M; with one 14.64 M, unchanged; a trial's `settledByKeeps`
  325.4 M to 304.8 M; the guide's bakery with a wrong write 312.9 M, unchanged.
  The errors shown and the library's hashes are the same.
- **Rejected:** comparing a part put aside again only when an unknown it is
  stuck on is solved: counted first, 5% at most. Recording comparisons of 1,000
  steps rather than 20,000: 7% more steps on one law of the bakery.
- **Why it's safe, and what is left:**
  [error-retry-cost.md](../proposals/error-retry-cost.md) §11.

## 24 Dec 2026

### SW-8091, SW-8215: `cases` reads a large goal far less often to choose a split (24 Dec 2026)

Checking, not running: evaluation steps of one split, from
`STITCHWORT_TRACE_CASES`, each before and after on one library. The probes and
all figures are in
[SW-8091-handover/measurements.md](../reviews/SW-8091-handover/measurements.md).

- **First split of the opened lend proof: 16,081,899 steps to 9,272,569
  (SW-8091), then 9,273,004 to 1,419,804 (SW-8215, on a later library).** *Why
  it was slow.* The goal is a chain of about 18 stuck calls, each waiting for the
  next and each nearly as large as the goal, and the search for a split read
  every one of them back, more than once.
- **SW-8091.** What the last resort would split was worked out at every call of a
  chain, and only the last call's answer kept. It is now worked out once.
- **SW-8215.** The survey for chains that meet read every chain, and again from
  each call inside it. It now follows chains without reading them and reads only
  those that end at a value another chain ends at.
- **Rejected on the way (SW-8215).** Telling chains apart by reading their last
  values, with the same chain told only by the address of its arguments: 7,430,275
  steps of reading in place of 5,462,882 on `lendKeepsOneLoanEach`, whose values
  are made afresh each time. Comparing the values themselves (`alike_values`)
  leaves 3,305,629.
- **Not done.** The proof still runs out of steps: a split costs about 1.5 million
  outside the survey.
### SW-8257: handlers are removed under nine and ten abilities (24 Dec 2026)

Native code, processor time a round of `docs/reviews/SW-8257/loops.py
stops-in K`, a state's handler under K−1 abilities that only stop; the
median of three, 300,000 rounds, load 13. One compiler, the old way by a
switch.

- **9 abilities: 9,533 ns a round to 100; 10: 10,333 to 67.** *Why it was
  slow.* The handler stayed: the mapping between two rows of nine ran out
  of the 20,000 steps it may take to read, since each ability more names
  the rest's mapping twice and each name was worked out again. *The
  change.* The reader works a constant out when the code looks into it,
  once: 1,575 steps at 9 and 1,945 at 10. *The price.* The largest growth
  seen, a generated program, went from 293 to 1,682 KB of lowered code,
  10.2 to 12.1 MB of binary and 7.23 to 7.59 s of build; a service of the
  guide is the same code. *What is left.* From 11 abilities the reading
  stops at 64 levels of nesting, and the handler stays (11,167 ns).

### SW-8257: handler removal reads each row mapping once (24 Dec 2026)

Compiling, not running: the time of `direct::handlers::apply` on
`docs/reviews/SW-8257/grow.py`'s programs, one run each, in a counting
build with the answers kept or not.

- **At 6, 7, 8 and 9 abilities: 526, 1,044, 3,955 and 2,664 ms to 125,
  198, 418 and 170 ms**, the lowered code the same bytes. *Why it was
  slow.* `maps::rules` interprets a mapping's code for up to 20,000 steps,
  and was asked again at every call through it: 222 to 320 times for 26
  to 39 mappings. *The change.* `maps::Mappings` keeps each answer by the
  mapping's whole term for one translation of a program. One reading still
  cost about twice as much for each ability more: the entry above.
  mapping's whole term for one translation of a program. *What is left.*
  One reading still costs about twice as much for each ability more, and
  runs out of steps at 9; see `docs/reviews/SW-8257-handler-removal.md`.
### SW-7623: a row unknown's solution is read back once (24 Dec 2026)

Checking, not running. Programs of `docs/reviews/SW-7580/grow.py`: K
abilities that can only fail, F functions over shuffled subsets of them, and
a `main` that runs each function under its own nest of handlers. Load and
check, one run each on a shared machine, `main` near `d988c80421` against the
lane:

| K, F | before | after |
|---|---|---|
| 8, 30 | 18.0 s | 6.9 s |
| 8, 60 | 51.7 s | 17.2 s |
| 6, 120 | 74.7 s | 23.2 s |
| 8, 120 | not done at 120 s | 53.6 s, peak 2.95 GB |

- **Why it was slow.** An unknown is applied to every variable in scope,
  and each line of a block that performs adds one. A line of nested
  handlers makes some hundreds of occurrences of row unknowns (growing about
  as K²), and the last pass over the body (`zonk_solved`) applied and read
  back the solution at each: lines × occurrences × variables, so quadratic
  in lines. Nothing found is exponential. One line repeated 8, 16, 32, 64
  times with 6 abilities took 2.1, 5.8, 17.8 and 60.4 million steps; the
  last pass was 77% of them at 64.
- **The change.** A solution that turns out to mention no variable and no
  unknown is the same term everywhere, so it is kept by unknown until any
  solution is taken back or replaced, an opaque definition is opened or
  sealed, or a helper lifted from the body is defined
  (`MetaStore::closed_solution`, `open_only`). The four sizes now
  take 1.1, 2.4, 5.9 and 16.0 million steps. The terms are the same: the
  IR and JavaScript compared were identical, and so were 119,375 kept
  reads worked out afresh (docs/reviews/SW-7623-review.md). Starting over
  at each lifted helper costs 2.9% more reads and 2.1% more steps in
  `Http/Wire.sw` (115 helpers), 2.9% and 0.3% in `Graph/Search.sw` (117).
- **Not done.** Checking still grows faster than its lines (2.7 times from
  32 to 64), in the row mapping and row settling passes, and `build` of
  8, 120 still doesn't finish in 120 s. Lowering goes from 1.0 to 5.4 s
  between 6 and 8 abilities at 30 functions, 4.9 s of it in handler removal
  (`direct::handlers::apply`); 0.7 s with that off.
- **Test.** `nesting::rows_under_nested_handlers_are_read_back_once` counts
  the solutions read, not time.

### SW-7990, SW-7996: two errors that took minutes to get past (24 Dec 2026)

Checking, not running: evaluation steps of one declaration, from `check
--timings=all`; `main` at `88eee95cfa` against the lane. Each has a test
with a step limit (`tools`, `slow_failures::`).

- **Two stuck handler trees that differ deep inside (SW-7990):
  166,467,674 steps to 15,673,452** for `getChangesNothing` of
  `docs/proposals/stateful-service-laws/4-two-abilities.sw.txt` (51 s to
  2.6 s of elaboration, on a loaded machine). *Why it was slow.* Two calls
  of one definition are compared by their arguments, then by their
  unfoldings, which hold the arguments again; the record of pairs found
  different (`CallMemo`, SW-1521) keeps that linear. But a part that
  differs while one side is stuck on an unknown is put aside to the end
  of its run, and when it failed there, every pair of calls it was part
  of had left the work list, so none was recorded and each was compared
  again in full, at every level. *The change.* A part put aside keeps the
  pairs of calls open at that moment; when it fails for good, those that
  solved nothing since they were opened are recorded with the parts put
  aside under them, and such a pair met again has those parts put aside
  again instead of being compared (`unify/run.rs`, "Pairs that failed
  late"). The 13.5 million steps left in the unifier weren't looked at.
- **An arm that fails, in a `match` on text patterns (SW-7996): over
  300 million steps (stopped there) to 23,411,258** for `item` of
  `crates/cli/tests/tools/slow_failures/arm-of-many-cases.sw.txt`; the
  same with one arm fewer, which the old compiler finishes, 164,545,984
  to 8,563,336, with every declaration's hash the same. *Why it was
  slow.* Text patterns are split a character at a time, so one arm was
  the body of 112 cases. Its body failed the first way it was tried (the
  `let … <- match` had no stated type), and a failed branch's error is
  kept while the others are checked, so the same body failed 111 more
  times, each with its own nested retries (as plain calls, run in the
  empty row, without propagation), before the `match` was checked again
  another way and passed. *The change.* Once an arm's error has made the
  walk of the cases fail, its body isn't checked in its other cases of
  that walk (`FailedArms` in `lib.rs`). Not for an open goal, which is
  shown in every case, nor for the alternatives `cases` makes, which it
  counts: a first version without that changed two `cases` messages.
- **Not done.** The retries themselves still nest (`pure_first` inside
  `propagate_failed` inside `pure_first`: about 4 tries a level of nested
  `let <-` and `if`); and why the first way fails at all for a `match`
  that passes in a definition of its own.

### SW-8043: a `match` read by `<-` is checked once (24 Dec 2026)

Checking, not running: evaluation steps of one declaration, from `check
--timings=all`; `batch-40` at `45f9911a91` against the lane.

- **`item` of `slow_failures/arm-of-many-cases.sw.txt`: 23,412,028 steps
  to 8,912,838**, and 47 retries to none; the same with one arm fewer,
  8,563,336 to 3,423,353; a small parser of two nested `let p <- match`
  (the `examples/reject/arrow-match-*` files' program, without their
  mistakes), 52 retries to none.
  *Why it was slow.* `let p <- match tokens with …` is `Result.map` on the
  `match`, whose type `Result _a Fault` holds an unknown made where
  `tokens` is in scope, so it may depend on `tokens`. In an arm `tokens`
  is a pattern, and comparing `_a [x, ..xs]` with the arm's type solves
  nothing: every arm failed, and the block passed only when a retry
  around it inferred the `match`'s type. *The change.* A `match` on
  variables whose expected type holds such an unknown is first checked
  with the unknown made not to depend on them, as the type of a `match`
  with no expected type is; the old way follows only if that fails or
  leaves the unknown unsolved (`matching::apart_from_matched`). The step
  limit of `slow_failures::an_arm_of_many_cases…` is now 15 million.

## 23 Dec 2026

### SW-7582: a `State` loop that may not finish is plain code; 16,232 instructions a step to 194 (23 Dec 2026)

- **Why.** Handler removal covered code that finishes. With `Partial` in
  the row (`{State Nat, Partial}`: any `while`-like loop over a state) the
  handler stayed on the runner: 16,232 instructions a step, and a recursion
  under it that isn't a tail call took time quadratic in its depth (100,000
  deep: 31 s). Stage 3 of
  [open-row-handlers.md](../proposals/open-row-handlers.md) §2.3.
- **Predicted** 184 a step, from a loop written by hand (`partial-hand`,
  183 on the compiler before).
- **What.** A handler around partial code is a `Delay` the runner steps,
  not the fold the earlier stages read, so the pass first reads that shape
  (`direct/handlers/partial.rs`); then the same rules give direct code, in
  which a recursive call is `%tick()` and a call, so the step limit stops
  the same call. Such twins aren't total: the optimiser and the later
  passes leave them alone, as SW-7245's. It goes by the handler's shape:
  std's `State` and a program's own state-like ability are the same case,
  and a catch each step is a match as in SW-7581. There is no fallback
  inside a twin, so a handle site is rewritten only when all the code
  under it is direct; otherwise it is left exactly as it was.
- **Measured**, instructions a step (native `--optimize`, (201,000 steps −
  1,000) / 200,000; before is 468698c5c5 built by `dev/build-base`; probes
  in `docs/reviews/SW-7582-probes/`):

  | Probe | Before | After | Predicted |
  |---|---:|---:|---:|
  | `state-partial` (`modify.sw`): `State` with `Partial`, through `modify` | 16,232 | 194 | 184 |
  | `get-put`: through `get` and `put` in a helper that isn't partial | 33,155 | 180 | |
  | `catch-step`: `{State, Fail, Partial}`, `Fail.toResult` every step | 29,783 | 523 | |
  | `user-both`: the same with the program's own two abilities | 28,745 | 783 | |
  | `foreach`: `forEach` over two elements every step | 36,389 | 548 | |
  | earlier stages: `state-fail`, `modify`, `get-put`, `fail-inside-state`, `caught-each-step`, `handler-inside` | 255, 179, 179, 254, 266, 1,113 | 256, 178, 171, 254, 267, 1,111 | |
  | `foreach`, `list`, `foreach-state-fail`, `catch-step-today` (total code) | 437, 436, 565, 452 | 446, 448, 575, 466 | |

  The last row is 2 to 3% up with the same optimised code line for line
  (checked for `foreach`, `list` and `catch-step-today`): the runtime
  library is built from the crate this change is in, and its code moved,
  as SW-7580 and SW-7581 found.
- **Above the prediction.** `state-partial` is 10 over. The twins get no
  optimiser run, so the pass itself applies an operation's function in its
  clause and drops what nothing reads; what is left is a few copies of
  variables. The catch probes are further off their total twins (523
  against 452 to 466 for the same loop in code that finishes): a catch's
  result is built and matched at once, which the optimiser would remove.
- **Unchanged.** The optimised code of every `bench/compare` program with
  a `main.sw` (34) is the same, line for line. `interp`, which evaluates at
  `{Fail, Partial}`, is among them: it has no state handler, and a catch
  alone is not a convention (§2.2, "Not built").
- **Depth.** A recursion under the handler that isn't a tail call now
  holds real frames, as SW-7245 gave `{Partial}` recursion without a
  handler (D4112) and SW-7581 the total case. A million deep: over 60 s
  before (stopped; 154 MB), now 1 s, in 546 MB natively and 811 MB on the
  machine. Natively 3 million deep finishes (1.46 GB). On the machine past
  2 million it stops with "recursed more deeply than allowed ... deepest in
  `down` (1999999 frames pending)" (1.58 GB), where before it would have
  finished after hours.
- **Not covered**, left on the runner as before: a failure or any other
  ability's operation that leaves the handler; a recursive call inside a
  catch; a function value applied under the handler that isn't known where
  it is applied; and a handler straight inside `IO.print` in `main`
  (SW-7642).
- **Ordinary loops it misses too** (the review's findings; instructions a
  step, and what a small change to the program brings): a `forEach` or `map`
  callback that uses a variable of the loop, 38,615 (392 with a literal
  there); a loop whose result is dropped for a constant, `(let _ := spin 0 n;
  ())`, 16,738 (151); a program's own wrapper around `State.run` for any row,
  16,679 (151); a clause that resumes with a computed answer, `k (m + st) s`,
  15,177 (106 with a `let` for it); one computation given to two handlers.
  A loop left on the runner is up to 3.6% slower than before.
- **Checked.** 200 random programs with recursion at `{Partial}`
  (`gen4.py`) print on the machine, JavaScript, native and native
  `--optimize` what the compiler before prints with handler removal off;
  114 of them got a twin that ticks. `STITCHWORT_DIRECT_PARTIAL=0` turns the rule off.
### SW-7644: a large loop keeps its registers in variables (23 Dec 2026)

- **Why.** Native code keeps a body of more than 128 registers or 512
  instructions in a register file on the heap, compiled in parts, so that a
  long list literal compiles quickly in a small frame. A loop over the limit
  allocated and freed the file on every turn. Since SW-7627 leaves no call to
  split a loop, 18 steps of an `Option` chain or 40 `(a ∧ b)` parts reach it.
  Every jump in the table is where the loop crossed a limit
  (`STITCHWORT_NATIVE_SIZES`).
- **What.** (`n1.rs`, `registers_kept`, `runs_once`) A large loop that nothing
  it calls leads back to, and that applies no function, keeps its registers in
  variables if a budget on compiling allows. Its frame is wide (6 KB for 48
  `unless`), but at most one is pending, so it isn't counted in the widest
  frame, by Cranelift's figures or clang's, and recursion gets no shallower.
  All such frames share 256 KiB (`ONCE_ROOM`), taken from the 8 MiB kept for
  the host by putting the stack check's floor that much lower; one that
  doesn't fit is counted. In such a loop an operation on numbers has no error
  exit, as only a run that counts numbers' words can stop there, and only
  tests run native code so (`Options::number_words`; other code refuses such a
  run).
- **The budget.** Compiling costs memory by the registers held, summed over
  instructions (an operation compiles to several blocks, and each register is
  carried through them), and by those written out at error exits. `LoopBudget`
  bounds the first plus three times the second, for a loop and for a program;
  for clang it is a fifth of that, with a limit on instructions. A first
  version counted only the exits and took any body, not just loops: a list
  literal of 700 sums took over 2.5 GB to build.
- **Measured** (G instructions, whole program; the same answers on all three):

  | Program | Before SW-7627 | After it | Now |
  |---|---:|---:|---:|
  | `Option` chain, 16 steps | 0.081 | 0.084 | 0.084 |
  | 20 steps | 0.092 | 0.244 | 0.098 |
  | 24 steps | 0.240 | 0.278 | 0.113 |
  | 40 steps | 0.412 | 0.457 | 0.179 |
  | 80 steps (over the budget) | 0.763 | 1.228 | 1.229 |
  | 48 `unless (a \|\| b) (u => ...)` | 0.148 | 0.352 | 0.090 |
  | 100 (over) | 0.356 | 0.905 | 0.905 |
  | 24 `when2` | 0.097 | 0.143 | 0.041 |
  | 40 (over) | 0.098 | 0.203 | 0.204 |
  | 40 `step (pick c x)` | 0.371 | 0.399 | 0.165 |
  | 80 (over) | 0.747 | 0.985 | 0.986 |
  | 100 `app (x => ...) n` (over) | 0.457 | 0.560 | 0.560 |
  | 24 `(a ∧ b)` parts | 14.570 | 1.604 | 1.604 |
  | 48 | 41.884 | 19.989 | 2.900 |
  | 96 | 66.524 | 40.008 | 5.505 |

  The rows of SW-7627 sampled again are unchanged. The programs of
  `bench/compare` were all within 0.5% before the budget was tightened, which
  only gives loops back their register file.
- **With `--optimize`** (after SW-7627, now): `Option` chain of 20 steps 0.189
  and 0.065 G, 48 `(a ∧ b)` parts 18.72 and 2.14 G. 24 steps, 96 parts, 20
  `when2` and 48 `unless` are over clang's budget and unchanged; in variables
  they ran 3 to 8 times faster but took clang 0.7 to 1.7 s longer.
- **Cost: compiling.** One loop takes at most 0.08 s more and 1.2 times the
  memory; eight of 60 `let`s each, three of them in variables, 1.3 times the
  memory. With `--optimize`, up to about 0.5 s.
- **Not done: no exits for numbers in any body.** Smaller code, and 24 of 31
  programs ran fewer instructions (memory-game 3.1%), but countdown-plain ran
  5.1% more and SW-7627's `∨` rows 7% more, by register allocation alone.
- **Not done: one shared exit a call.** The built programs were 6 to 10%
  smaller, but took 1.1 to 1.7 times as long to compile.
- **Left.** A loop over the budget, or that applies a function, or that can be
  reached from what it calls, still allocates a register file on every turn.
  Those need a file kept from turn to turn, or a cheaper way to compile many
  registers in variables.

### SW-7627: a named condition of many parts makes no closure, and a test under a `let` makes no `Bool` (23 Dec 2026)

- **Why.** Since SW-7547 the right side of `∧` and `∨` in `if h:` is a lambda.
  Each part inlined a few levels deeper than the last, so inlining's depth
  limit (12) ran out at the eighth: a call of `Decidable.orElse` stayed, with a
  closure made for it on every turn. In `∧`s joined by `∨` the closures and
  the code around them were copied for each way the left could fail.
- **What.** (`opt.rs`, `Simp::used_up`) A small function that applies a
  parameter in one place, called with a lambda written there, is inlined
  without spending fuel or depth, and so is the lambda. Nothing is copied:
  the call and its closure are both gone. (`code.rs`, `jump_unless`) An `if`
  whose condition is a comparison under `let`s (`let m = n + 7; j == m`)
  jumps on it, as it did for one without; it used to make a `Bool` and test it.
- **No join point was needed.** The copies came from the calls left over. With
  none left, a test's parts nest inside one `let`, and the right side is there
  once: 260 lines of IR at 12 terms and 344 at 16.
- **Measured** (3 M turns, G instructions, native, Cranelift). "Before
  SW-7547" is today's compiler with that library; closures are those in the
  IR, before and after this change:

  | Condition | Before SW-7547 | Before | After | Closures |
  |---|---:|---:|---:|---:|
  | 6 equalities joined by `∨` | 0.935 | 0.974 | 0.728 | 0, 0 |
  | 7 | 1.070 | 1.303 | 0.819 | 0, 0 |
  | 8 | 1.193 | 2.966 | 0.908 | 1, 0 |
  | 12 | 1.691 | 3.777 | 1.316 | 1, 0 |
  | 30 | 3.962 | 12.619 | 2.937 | 5, 0 |
  | 9 clauses `(j ≠ c ∨ n = d)` joined by `∧` | 1.769 | 0.881 | 0.860 | 0, 0 |
  | 10 | 1.952 | 6.512 | 0.917 | 6, 0 |
  | 12 `(a ∧ b ∧ c)` joined by `∨` | 6.254 | 17.135 | 2.793 | 49, 0 |
  | 16 | 24.224 | 19.072 | 2.889 | 268, 0 |
  | 30 `j ≠ c` joined by `∧` | 2.367 | 2.031 | 1.929 | 0, 0 |
  | `(i, n, "a") = (i, n + 1, "a") ∨ (j, [n]) = (j, [n])` | 1.641 | 1.991 | 1.991 | 0, 0 |

- **Code that exploded.** The table understates it: the IR grew
  exponentially. "No end" is a build stopped at 30 s. The last shape has no
  named condition, so SW-7547 didn't cause it: `unless b (u => …)`, each inside
  the last, where `unless` is `if b then 1 else f ()`.

  | Shape | Parts | IR lines before | After |
  |---|---:|---:|---:|
  | `(a ∧ b)` joined by `∨` | 24 | 96,331 | 233 |
  | | 48 | no end | 449 |
  | `(a ∧ b ∧ c ∧ d)` joined by `∨` | 24 | 5,183,409 | 448 |
  | `(a ∨ b ∨ c)` joined by `∧` | 24 | 97,180 | 305 |
  | nested calls of `unless` | 12 | 9,119 | 285 |
  | | 24 | no end | 519 |

- **`bench/compare`** (all 35 programs): collatz takes 6.0% fewer instructions,
  the rest from 1.0% fewer (bridge-plain) to 0.1% more (deriv). No executable is
  more than 0.2% larger.
- **A test on big numbers is charged in native code too.** Where a limit
  counts their words (the counterexample search), the machine charged a `Test`
  for them and native code didn't; more tests are `Test`s now, so the two
  stopped at different steps. The call for big numbers charges and can stop.
  The path for small ones has no new instruction, but registers fall
  differently: ten programs of `bench/compare` run from 0.4% fewer
  instructions to 0.6% more (matcher), even on average.
- **Left: pairs beside another part.** The last row is still 21% dearer. The
  test now stops at the first difference, so a tail's two fields are read in
  different branches: each read takes the pair apart again (`match v7 { MkPair(fst)
  => fst }` as an operand), where the eager form took it apart once.
- **Big conditions in native code** were left here: 48 `(a ∧ b)` parts and
  nests of 20 or more helpers ran several times slower than half as many.
  SW-7644, above, is that.
- **Left: very deep nests build slowly.** 1,600 helpers applied inside each
  other build in 22 s and 726 MB, where they took 4 s and 221 MB; at 800 it is
  4 s against 2 s.
- **Left: about 200 parts.** The pushes of the condition use up the fuel, so
  `Decidable.elim` itself stays a call with two closures a turn, whatever the
  number of parts. At 150 there is none.

### SW-7547: `if h: a ∧ b` skips `b`, and `=` on lists and pairs stops at the first difference (23 Dec 2026)

- **Why.** A bug, not a speed lane: `Decidable.and` and `or` take both
  decisions as arguments, so native code and the machine computed the right
  side of a named condition whatever the left said. `List.decEq` and
  `Pair.decEq` were made with them, so they compared the whole tails of two
  lists whose heads differ.
- **What.** The search finds `Decidable.andThen` and `Decidable.orElse`, whose
  right side is a function of `()`. The optimiser removes the function in a
  condition of up to about seven operands, which is then nested `if`s.
  `List.decEq` makes a tail call.
- **Slower: wide conditions.** Past about seven operands a call stays, with a
  closure made on every evaluation: 3 M turns on 8 equalities joined by `∨`
  went from 1.193 to 2.966 G, and on 30 from 3.96 to 12.62 G
  ([review](../reviews/SW-7547-review.md), M1). SW-7627, below, removes it.
- **Measured** (native instructions, Cranelift, whole program, one run each):
  three loops of 3 M turns on `if h:` with `∧`, `∨` and both, 1.76 to 1.31 G;
  100 comparisons of equal lists of 100,000, 1.29 to 0.57 G; 100 each of lists
  and of pairs that differ at the front, 2.45 to 0.07 G.
- **Cost of checking.** Nesting a binder per operand made each unknown of the
  search take all the binders outside it: 300 conditions joined by `∧` went
  from 5.8 to 24.1 G instructions. Bound as a definition instead
  (`auto::decide_under`), the `()` isn't an argument: 6.5 G.
### SW-7591: a value only some branches read is built in those branches; a print that doesn't happen costs nothing (23 Dec 2026)

- **Why.** A loop with a print that never happens cost 707 instructions a step
  against 180 without it: the closure "what to do after the print" was built
  before the test, and freed when there was nothing to print
  ([SW-7583](../reviews/SW-7583-io-code.md), cause A). Pure code pays the
  same for a list or record that one branch reads.
- **What** (`crates/rt/src/sink.rs`, a pass of its own after `crate::direct`
  and `share_closed_data`). A `let` of a closure, partial application or
  constructor moves into the arms that read it, if another arm doesn't.
  Unlike the brief's rule it also follows the variable into another `let`'s
  value, where a `State` loop's twin has its branches: without that
  `state-pair` stayed at 370.
- **A constructor that fills an emptied cell stays.** The first version moved
  a pair in octopus's hot loop, built straight after a pair was taken apart,
  into the branch that reads it, and cost 0.33%: filling the cell at once is
  nearly free, and carrying it to a branch isn't. So a constructor of as many
  fields as its `match` arm took apart isn't moved, unless a branch stands
  between. With SW-7569 merged, in G instructions (the probe is the
  [review](../reviews/SW-7591-review.md)'s, finding 1):

  | | Without the pass | Without this rule | With it |
  |---|---:|---:|---:|
  | octopus | 5.2563 | 5.2727 (+0.31%) | 5.2557 (-0.01%) |
  | pair always read | 9.1050 | 9.1852 (+0.88%) | 9.1048 |
  | read half the time | 8.5648 | 8.6249 (+0.70%) | 8.5648 |
  | never read | 8.0251 | 8.0647 (+0.49%) | 8.0252 |

- **Compile time.** The first version was cubic in a chain of `let`s. Lowering
  one function of 360, 720 and 480 (nothing moves in the last): 3.8, 9.3 and
  7.3 ms without the pass; 52, 386 and 189 ms at first; 6.1, 18.1 and 10.1 ms
  now, which is quadratic at worst.
- **Measured**, instructions a step (`measure.sh`, native `--optimize`, both
  compilers built by `dev/build-base`, with SW-7569 in both; none of the 43
  probes is dearer beyond the noise):

  | Probe | Before | After |
  |---|---:|---:|
  | `tail-never` | 751 | 179 |
  | `tail-thousand` | 821 | 253 |
  | `two-notes` | 1,303 | 190 |
  | `helper-io`, `own-row`, `own-to-io` | 748 | 190 |
  | `pure-pair` | 432 | 178 |
  | `pure-record` | 271 | 106 |
  | `state-pair` (new) | 369 | 124 |
  | `rec-never` | 1,399 | 1,015 |
  | `fold-never` | 1,851 | 1,473 |
  | `map-never` | 3,526 | 3,180 |

- **No real program gains clearly.** Of the core ten and the rest of
  `bench/compare`, 33 of 43 IR dumps are the same text (pidigits,
  binary-trees, unionfind, countdown and n-body among them). The ten that
  change, mostly in parsers' twins, run from 0.48% fewer instructions
  (expressions-plain, one constructor moved) to 0.08% more (memory-game)
  (`cycles.py`, least of 3), which is no more than two such runs of one
  program have differed by.
- **Cost.** Building matcher takes 0.2% more instructions and gives a 0.8%
  larger executable.
- **Left.** If every arm of the first branch reads the variable, it stays,
  even where an arm goes on to a branch that doesn't: `foreach-never` (1,364)
  has this shape. A value isn't followed
  through a `match` with one arm (a field read). Computations aren't moved
  (`pure-eager`, 669).

### SW-7569: a `match` on `Array.get` makes no `Option`, `Array.copy` no list; fannkuch 3.2 times faster (23 Dec 2026)

- **Why.** `Array.swap` built two `Some`s inside the runtime and took them
  apart, 54% of fannkuch's gap to Lean, and `Array.copy` made a list and an
  array of it, 25% ([SW-7559](../reviews/SW-7559-floats-and-arrays.md), fix 2;
  covers SW-5951).
- **What** (`crates/rt/src/array_matches.rs`, after the optimiser and the
  direct pass): a variable bound to `%ArrayGet(xs, i)` and only matched
  becomes a test, `%ArrayInside(xs, i)`, and a read, `%ArrayGetLt(xs, i)`,
  where the `get` was. Both run in line, and clang joins their checks. A small
  function that only matches the `get` it is passed (the elaborator makes one
  of a `match` inside an expression) is inlined there. `%ArrayInside` is an
  operation of its own because a comparison charges steps for a big number,
  under `number_words`, and `get` doesn't. `%ArrayFromList(%ArrayToList(xs))`
  is `%ArrayCopy(xs)`, one clone of the buffer (`prim` in `opt.rs`).
- **Measured** (`cycles.py`, `--optimize`, two compilers, startup off;
  a quiet window, least of 5):

  | | G instructions | | G cycles | | |
  |---|---:|---:|---:|---:|---:|
  | fannkuch | 72.11 | 22.92 | 11.90 | 3.69 | -69% (7.7 to 2.4 times Lean) |

  Its peak memory went from 78 to 3 MB (the free list no longer fills).
  Predicted: -68% of cycles. A turn of a loop, less an empty loop's:
  `array.swap (i % 7) 9` 835 to 136 instructions, a `match` on
  `array.get (i % 7)` that sets an element 486 to 81, `array.copy.set 3 i` on
  10 elements 4,105 to 1,135.
- **The core ten's code doesn't change:** none of them calls `Array.get`, and
  their IR is the same text. Instructions are within 0.2% but for expressions,
  +0.4%, whose cycles are +2.4% in the same window (5.40 to 5.53 G): only the
  runtime library it links differs, and why that costs it wasn't found. In the
  general set, the code of fannkuch, unionfind (-0.6% of instructions) and
  n-body (one lookup, before its loop) changes.
- **Steps.** The same, but for one fewer, and a frame, where a matcher is
  inlined.
- **Tried and wrong at first:** inlining matchers that are part of a loop. One
  that calls itself with its next `get` was unfolded 50 times (unionfind-plain
  took 6.4 times the instructions), and functions that call each other became
  trees of copies (twelve of them: 1.13 to 3.37 G instructions, an executable of 1.8
  MB to 4.2; found in [review](../reviews/SW-7569-review.md)). A function that
  can come back to itself by any calls is now left alone.
- **Left:** those loops keep their `Option`s. That includes a `Partial` loop whose
  body is one match on a `get`: the loop and its matcher call each other. While
  such a matcher was inlined, one that follows and sets 3 million elements
  took 0.064 G cycles and 3 MB, where it takes 0.271 and 80, as before this
  change (shared machine).

### SW-7588: `Nat.bitLength` splits long numbers (23 Dec 2026)

- **Why.** It halved `n` once per bit and kept every half alive; `log2`,
  `ceilLog2` and `nextPowerOfTwo` rest on it.
- **What.** Above 64 bits it splits `n` at 2^64, 2^128, ... (the loop
  `Float.Model.bitLength` had, now in Nat/BitLength.sw). `Nat.and` takes its
  low bit from `m % 2 * (n % 2)`, not `m * n % 2`. Theorem statements are kept.
- **Measured** (native, Speedwell, instructions less the same run without the
  call): `log2 (2^100000)` 1,630 M and 755 MB peak to 3.5 M and 2.3 MB;
  10^6 bits 6 M and 4 MB (before: not run). `Nat.and n n` at 20,000 bits:
  705 M and 192 MB to 631 M and 107 MB (totals, still a halving a bit).
  Machine steps for `log2` of 1, 7, 255, 10^6 and 2^63: unchanged.

### SW-7567: the derived `Show` of a type held in lists of itself is linear in a list's length (23 Dec 2026)

- **Why.** `T.%m1%items` (`derive_show.rs`), left over from SW-7523, appended
  each element's text to the text of the elements after it.
- **What.** As `Show.itemsAfter`: it answers characters, ending in `]`, and
  `T.%m1%show` makes one text of them. The text printed is the same.
- **Measured** (Speedwell, `run`, warm cache, wall seconds, load not
  controlled), one node with many children:

| children | before | after |
|---|---|---|
| 5,000 | 0.32 | 0.09 |
| 10,000 | 1.02 | 0.10 |
| 20,000 | 3.83 | 0.11 |
| 40,000 | 15.03 | 0.14 |

- **Cost.** A deep chain of one-child lists (`Node [Node [..]]`) takes about
  twice as long as before: 0.34 to 0.67 s at 2,000 deep, 1.14 to 2.48 s at
  4,000. Each level now turns its child's text into a list of characters
  rather than copying the text whole.
- **Left:** depth is quadratic, before and after: each level copies its
  child's text.
### SW-7568: Float and small Int arithmetic, `Array.size` and a missed `Array.getOr` in line; n-body 4.3 times faster, spectral-norm 4.1 (23 Dec 2026)

- **Why.** Each was a call into the runtime, 25 to 40 cycles where the
  processor needs one to four: 70% of n-body's gap to Lean
  ([SW-7559](../reviews/SW-7559-floats-and-arrays.md), fix 1).
- **What** (`arithmetic` and `comparison` in `crates/native/src/n1.rs`):
  `Float` `+ - * /`, `sqrt`, `neg`, `abs`, `ofNat` of a small `Nat`,
  `ieeeLt`, `ieeeLe`, `ieeeEq`, `less` and `leq`; `Int` `+ - *`, `neg` and a
  `Nat` made an `Int`, while the result fits; `Array.size`; the default of
  `Array.getOr`. The rest still calls. After a call that only another kind of
  operand could reach, which panics, the code traps rather than join the fast
  path, so clang knows a `Float` result is one.
- **To the bit.** A NaN result is made the one NaN, by a branch, so that the
  next operation needn't wait for the test. clang is given
  `-ffp-contract=off`, and `-fno-math-errno`, so that a square root is an
  instruction where the C library's sets `errno` (Linux; not tried there).
- **Measured** (`cycles.py`, `--optimize`, two `dev/build-base` compilers,
  startup off; the first four in a quiet window, least of 5):

  | | G instructions | | G cycles | | |
  |---|---:|---:|---:|---:|---:|
  | n-body | 130.39 | 28.12 | 21.69 | 5.08 | -77% (15.1 to 3.5 times Lean) |
  | spectral-norm | 36.41 | 10.87 | 5.73 | 1.40 | -76% (level with Lean, 1.02 times in a rough run, since SW-7557 made its program convert Nat to Float the fast way) |
  | fannkuch | 73.68 | 72.11 | 12.17 | 11.91 | -2% |
  | octopus | 5.41 | 5.24 | 0.781 | 0.759 | -3% |

  The prototype gave -65% and -71%. It changed only the C, and only the Float
  operations. The other nine of the core ten: instructions within 0.1%.
  By Cranelift alone, instructions: n-body 141.03 to 37.21 G, spectral-norm
  43.51 to 17.60.
- **Cost.** 384 bytes more code in octopus and 320 in dijkstra, 16 KB less in
  n-body's executable; build times the same to within noise.
- **On arm64 the NaN test changes nothing** in the edge tests: its instructions
  already make the one NaN from operands that hold no other, so leaving the
  test out passes there. It stays: x86-64's make one with the sign set (not
  run here), and clang may rewrite an operation into one that flips a sign.

### SW-7523: showing a list takes time linear in its text, not quadratic (23 Dec 2026)

- **Why.** Two generated programs stopped at the depth limit on the machine
  and seemed to run without end natively. Neither recurses without end: each
  builds a list of 3,263,442 numbers (`o(n + 1) = o(n) * (o(n) + 1)` outcomes
  of a `fork`, five levels deep) and shows it. `Show.itemsAfter` recursed once
  per element, past the machine's 2 million calls but within native code's 16
  million; then, on the way back, `", " ++ (f x ++ rest)` copied the text of
  all the elements after each one.
- **What** (`std/core/Show.sw`): `itemsAfter` gives characters, each element's
  put in front of the rest without copying it, and `Show.list` makes one text
  of them at the end. `Show.items` had no other caller and is gone.
- **Measured** (Speedwell, `run --native`, one compiler with the old and the
  new library, user time, warm cache, load not controlled):

| shown | before | after |
|---|---|---|
| 2,000,000 lists of 1 | 0.42 s | 0.67 s |
| 400,000 lists of 5 | 0.50 s | 0.53 s |
| 40,000 lists of 50 | 1.77 s | 0.50 s |
| 2,000 lists of 1,000 | over 20 s | 0.60 s |
| one list of 20,000 | 2.65 s | 0.07 s |
| one list of 3,263,442 | over 10 s (stopped) | 0.67 s |

- **Accepted:** a list of one element costs about 0.13 µs more. The
  executables of dijkstra, expressions and memory-game are the same bytes.
- **Left:** the `Show` derived for a type held in lists of itself
  (`T.%m1%items`, `derive_show.rs`) still appends texts, so is quadratic:
  4.5 s for 20,000 elements, 17 s for 40,000.
### SW-7581: a catch inside `State` code is a match; a loop that catches each step 36 times fewer instructions (23 Dec 2026)

- **Why.** After SW-7580 a failure could leave a state's loop as an early
  return, but a catch *inside* the loop (`Fail.toResult` under `State.run`)
  was still a handler on the runtime: 15,658 instructions a step with one
  catch around the loop, 16,226 with a catch each step, and a loop that
  caught each step was left to the runtime whole
  ([open-row-handlers.md](../proposals/open-row-handlers.md) §2.2).
- **What.** A handler of another ability whose clauses never resume and
  which passes every other operation on doesn't change what the state's
  handler sees, so the code under it is direct code whose early return may
  also carry the catch's operation, and the catch is a `match` on it, going
  on from the state at the failure
  ([handler-removal.md](../proposals/handler-removal.md) §2.8). It goes by
  the handler's shape, read from its clauses: std's `Fail.toResult` and a
  program's own catching handler are the same case. Three smaller things
  came with it: a call or a row-moved computation bound by a `let` and read
  once is read where it is run; a handler's fold bound by a `let` likewise;
  and an operation the optimiser lifted out as a constant is read in place.
- **Measured**, instructions a step (`measure.sh`, native `--optimize`, both
  compilers built by `dev/build-base`, 57e701cd11 and 919cadd20b):

  | Probe | Before | After | By hand |
  |---|---:|---:|---:|
  | `fail-inside-state`: `State` outside, one catch around the loop | 15,658 | 253 | 215 (`catch-one`) |
  | `catch-step-today`: a catch each step | 16,226 | 453 | 394 (`catch-step`) |
  | `caught-each-step`: the same, the state changed through `modify` | 9,287 | 263 | |
  | `state-fail`, `modify`, `get-put`, `user-both`, `foreach-state-fail` | 257, 175, 179, 214, 567 | 257, 175, 179, 215, 565 | |
  | `foreach`, `list`, `catch-one`, `handler-inside` | 433, 432, 215, 1,105 | 439, 438, 221, 1,112 | |

  The last row is 0.6 to 2.8% up with the same optimised code, line for
  line, from both compilers: as SW-7580's review found, the runtime library
  is built from the crate the optimiser is in, and its own code moves.
- **Unchanged.** The optimised code of every `bench/compare` program with a
  `main.sw` (34, union-find among them) is the same, line for line.
- **Depth.** A recursion that isn't a tail call, under a catch inside a
  state, now has the ordinary depth limit, as SW-7580 and SW-7542 gave the
  same recursion without the catch: 3 million deep finished on the machine
  before (430 MB) and now stops with "recursed more deeply than allowed ...
  deepest in `Probe.down` (1999999 frames pending)" (1.6 GB at the limit).
  Native code finishes at 1.5 million deep, but takes 781 MB where it took
  87 MB, about 520 bytes a level.
- **At most three catches deep** (`MAX_CATCHES`). A fourth inside them puts
  the whole loop back on the runtime: 623 instructions a step with three,
  74,360 with four, as before (74,358).
- **Twins.** Each catch level is one more view of its convention, and each
  view in which an unknown function is applied asks for a table of every
  lambda of that arity. On a probe with eleven handlers of seven kinds the
  twins went from 88 (1,478 nodes) to 155 (2,966) beside 3,640 nodes of its
  own, its build from 1.40 s to 2.05 s and 141 to 149 MB, its executable up
  5%. The allowance bounds it as before; it is more of what SW-7623 is
  about.
- **Not built.** `Fail.toResult` alone, with no state handler around it,
  is still a fold on the runtime: it needs a convention without a state.

### SW-7580: a loop under `State` beside `Fail` runs as a plain loop; union-find 38 times fewer instructions (23 Dec 2026)

- **Why.** SW-7542 made a loop under `State` alone plain. One `Fail` beside
  it put the loop back on the runtime's tree of computations: 20,594
  instructions a step, and `bench/compare/unionfind` 105 G where its plain
  twin takes 3.3 G ([open-row-handlers.md](../proposals/open-row-handlers.md)
  §8).
- **What.** An operation whose answer type has no values never resumes, so at
  a row of only such operations a computation is its result or its first
  operation. A state handler there is lowered to the form of a handler at the
  empty row whose answer is a computation, and handler removal does the rest
  ([handler-removal.md](../proposals/handler-removal.md) §3.1). It goes by the
  operations' types and the handler's shape: nothing names `State` or `Fail`.
- **Less than the design had.** §8 asked for operations to be marked, with a
  primitive of their own for the fold's result. The type is at hand when the
  program is lowered, and the empty row's form with a computation for its
  answer is that primitive, so the runtime and std core are unchanged.
- **Measured**, instructions a step (`measure.sh`, native `--optimize`, both
  compilers built the same way):

  | Probe | Before | After | Predicted |
  |---|---:|---:|---:|
  | `state-fail` | 20,594 | 252 | 218 |
  | `foreach-state-fail`: the same through `List.forEach` | 11,838 | 568 | |
  | `user-both`: a state-like and a failing ability of the program's own | 12,843 | 214 | |
  | `user-state`: its own state, std's `Fail` | 20,995 | 263 | |
  | `user-fail`: std's `State`, its own failure | 12,848 | 215 | |
  | `bench/compare/unionfind`, 200,000 nodes, whole run | 105.0 G | 2.78 G | 2.7 G |
  | the same, 100,000 nodes | 48.5 G | 1.32 G | |

  With std's `Fail` a step costs 40 to 50 more than with the program's own
  `quit`, which the probe raises from an `if`, not through a function; why
  wasn't looked into.
- **Cycles** weren't measured: the one booking of a quiet window tried didn't
  open in two minutes.
- **Unchanged.** The optimised code of every other `bench/compare` program
  (33), of expressions, scan, dijkstra, bridge and buyers, and of every other
  probe is the same, line for line. Even so `foreach` and `list` measure 3 to
  4% more (425 to 441, 426 to 440, three runs each, all alike): the same
  optimised code in another build of the compiler and its runtime library.
  Which part of that build it comes from wasn't found.
- **Memory and size.** Union-find's peak went from 29 MB to 103 MB at 200,000
  nodes (its plain twin: 74 MB): its finds recurse, and pending calls are now
  native frames in place of heap cells. Its executable is 4% smaller; building
  it takes 6% fewer instructions, other programs' builds are within 1%.
- **The depth limit reaches these programs now**, as it did `State` alone: a
  recursion under the handler that isn't a tail call has the ordinary limit,
  16 million calls natively and 2 million on the machine, where its pending
  calls used to sit on the heap. 17 million deep (3 million on the machine)
  finished before and now stops with E-RESOURCE naming the function; a
  million deep takes 419 MB where it took 67 MB.
- **Left**: a catch inside the state's computation (stage 2); a clause that
  fails on some paths and resumes on others; a handler that captures; a state
  that might itself stop the run.

### SW-7542: a loop under std's `State` runs as a plain loop; 9 to 38 times fewer instructions (23 Dec 2026)

- **Why.** One `State.modify` in a loop cost 3,500 instructions
  ([SW-7542-slow-state-loops.md](../reviews/SW-7542-slow-state-loops.md)).
  Handler removal looked for one of the two forms a state handler is lowered
  to, and std's `State`, written for any row, has the other.
- **What** (`crates/rt/src/direct/handlers.rs`). `site` takes both forms. A
  convention never looks at `k`, the one thing they do differently.
- **Handle sites inside twins are rewritten too**, which the diagnosis didn't
  foresee. A twin is made from its original's own body, so a handler that was
  already compiled away went back to the runtime once the computation around
  it was handled here: `handler-inside` went from 7,000 to 63,000 before
  this, and is 1,110 with it.
- **Measured**, instructions a step (`measure.sh`, native `--optimize`, both
  compilers built by `dev/build-base`):

  | Probe | Before | After |
  |---|---:|---:|
  | `modify` | 3,496 | 175 |
  | `get-put` | 6,145 | 180 |
  | `update` | 7,660 | 208 |
  | `list` | 3,621 | 440 |
  | `foreach` | 3,927 | 442 |
  | `not-tail` | 9,446 | 792 |
  | `handler-inside`: a closed handler run in a `State` loop | 6,967 | 1,110 |
  | `array-state`: `modify` with `Array.set`, 5,000 elements | 307,708 | 258 |
  | `caught-each-step`: `Fail.toResult` once a step | 9,281 | 9,275 |
  | **`partly-applied`**: partial applications from a list | 9,485 | **13,124** |

  `array-state` was copying the array at every step; now it is written in
  place. The open rows (`state-fail`, `state-io`, `two-states`), clauses that
  capture and handlers without a state are within 0.5%.
- **Cycles**, SW-7538's `loop.sw`, **under load** (two bookings of a quiet window gave up), median of three: `state` 641 to 26 a step, the plain loop 28. Memory is unchanged at 3 MB.
- **A handler written inside another's** `State.exec` is removed too, which
  the first version missed: `nestlit` went from 3,310 to 65.
- **A loop that would start more runtime folds than it answers operations in
  place is left to one fold** (`losing`). Without this, `caught-each-step`
  was 31% slower than before. It applies per cycle of calls, and the
  translation is repeated without the refused loops, at most 8 times.
- **expressions and scan**: instructions +0.16% and +0.28%, executables 18 KB
  and 2 KB larger (medians of three). The optimised code is the same as that
  of another build of these rules, which measured +0.13% and -0.13%, so the
  difference between those two is not in the programs' code; its cause wasn't
  found.
- **Open: three shapes are slower**: `partly-applied` by 38%, and the
  review's `foreach-two` by 51% (8,802 to 13,248) and `stored-record` by 71%
  (3,795 to 6,484). Each step starts a runtime fold for a function value with
  no direct entry, and the rule doesn't catch them. Direct entries for
  partial applications should mend the first (not tried).
- **The depth limit reaches `State` now** (Q1 of handler-removal.md). A
  handled recursion that isn't a tail call kept its pending calls on the heap;
  now it has the ordinary limit, 16 million calls natively and 2 million on
  the machine, and past it stops with E-RESOURCE naming the function
  (`deep.sw`: 17 million deep finished before, natively).

### SW-7513, SW-7512: more ways to write a fold step are copied for its function and order; 27% to 76% fewer cycles on those (23 Dec 2026)

- **Why.** SW-7503's searches of a map were dear when the step was written the
  natural way: a `let` before the `match`, the key's value kept beside the
  entry, or an `Option` of the best so far. The loop stayed general: `f`
  was applied as a closure and `compare` read from the `Ord` record for every
  entry.
- **Causes**, in the optimised code of small programs. A copy of the loop for
  `f` and the order was not tried, or was made and refused, because:
  - it was refused for its applies: SW-7500 mends that, and with it the plain
    `let` before a `match` (this ticket's first shape);
  - a `match` lifted to its own function is given every variable in scope, so
    the copy built `f` each round for a `match` that never reads it (an
    accumulator of three);
  - the order of pairs is a record built where the loop is called, inside the
    step's partial application, and so wasn't known;
  - the step applies `f` itself and wasn't copied along with its loop.
- **What** (`crates/rt/src/opt.rs`): the last three are seen through. The rule
  that refuses a copy is SW-7500's, unchanged. An argument that the function
  called never reads is left out, but only where making it does no more than
  read and build.
- **SW-7512's cause was another.** Its ticket blames the `Some entry` built
  again for each element kept. That cell is the one just emptied, filled again
  in place. A pass that returned the matched value instead ran more
  instructions on all five `Option` probes (+0.5% to +13%): the fields are then
  counted up and down, where before they were moved. It was not kept. What
  the probes paid for was the step applying `f` as a closure, the last cause
  above. (The ticket's 43%, at 100,000 entries, was not measured again.)
- **Measured** in a quiet window, three runs each, 20,000 folds over a map of
  1,000 (Gc: billions of cycles, median):

  | step | main | SW-7500 | with this | against SW-7500 |
  |---|---|---|---|---|
  | `let`, `match` on the accumulator | 4.153 | 0.839 | 0.839 | 0% |
  | the same, keys in pairs | 7.470 | 1.691 | 1.692 | 0% |
  | accumulator of three | 1.685 | 1.693 | 1.231 | -27% |
  | the same, keys in pairs | 5.660 | 5.584 | 2.134 | -62% |
  | `Option` of the best so far | 2.252 | 2.252 | 1.329 | -41% |
  | the same, keys in pairs | 6.220 | 6.219 | 2.487 | -60% |
  | step partly applied to a built order | 7.331 | 7.360 | 1.733 | -76% |

  Those are against the main of that night. Again on the final code, against
  main with SW-7500 and SW-7508, in one window of three runs (median): the
  accumulator of three -27%, with pairs -61%; the `Option` -41% and -60%; the
  built order -76%; the least and the greatest by a key in one fold -80%. The
  core ten, `const-fold`, `rbmap`, `spectral-norm` and the twins are within 1%,
  or read up to 2% either way on unchanged instructions (`memory-game`,
  `mg-m2`, `mapops`, `expressions-plain`, `scan-plain`).
- **A loop may have 64 copies, and these must not use up its places.** The
  first version did: a fold ordered by a pair is copied for its function, then
  again for the order, and both counted, so past 31 such folds a later loop
  lost the copy it had (12,578 to 20,840 steps, found in review). The first
  copy now gives its place and size back when the second replaces it, and
  copies for an order built there are counted apart, up to 64 more. With 5 to
  70 folds, of one kind and mixed, a later loop keeps its copy (1,000 elements,
  50,000 times, after 35 folds: 9% fewer cycles than main).
- **Steps and frames** at the least limit under which a program finishes, on
  the machine: none higher than main in 590 generated programs, most with
  steps given arguments that compute; results equal, no leaks. This is a
  measurement, not a guarantee: the limits on copies and their size are still
  there, and a program that meets them can lose a copy it had.

### 23 Dec 2026: the core ten against Lean, before and after one night (SW-7482)
### SW-7518: a caller that keeps a value lends it, whatever the other callers do; a loop of lookups beside one owner 14% fewer cycles, const-fold 2% (23 Dec 2026)

- **Why.** Whether a parameter is borrowed was one decision for all callers, and one that hands over its own
  reference made it owned. SW-7508's review: tree lookups in a loop beside one cold owner, +58% instructions.
- **Counted first,** 27 programs: up to 32% of a program's calls (bridge) went to a function that owned its
  parameter for another caller's sake; the counting cost at most 2.3% of instructions (const-fold), mostly under 1%.
- **Changed.** Such a function gets a second body, `f[lend]`, that borrows what `f` takes apart
  (`crates/rt/src/lend.rs`); each call names it unless it hands over a value there. Nothing is dropped later
  than before, and no tail call ends. Design, and why each value has one owner: borrow-inference.md §13.
- **Measured** in a quiet window, ordinary build, least of 5, against `ba10bf0d02`: the review's loop **-14.2%**
  cycles (-37.4% instructions); const-fold -1.8%, expressions -1.3%, scan -1.2%, bridge -1.1%, scan-mechanical -0.6%; core ten
  -0.11% (-0.33% instructions), no more than a copy of the baseline moves (-0.10%); 2025 day 9, 2021 day 15, rbmap
  and binary-trees within 0.3%; memory-game +3.1% at the same instructions, +0.7% when timed again, least of 10.
- **Tried first, dropped:** a copy that borrows all it can: the loop's key, a number just made, counted as handed
  over, so no call could lend. And lending a value that had a second holder when it was read: that holder may be gone, and an
  array changed in place was then copied at every step (the review: 0.011 to 29 G cycles). And flags inferred afresh with
  the copies in place: sorting the calls sorted their marks, and one body borrowed what it owns on `main`, with the same
  cost; the inference now starts from the flags found without copies. And one cap shared with the reuse
  copies: 2020 day 21 kept 2 of 13.
- **2025 day 9** has nothing left to gain here: SW-7508 kept the reuse copy that separates its owner.
- **Compile cost,** everything cached: the self-hosted formatter +3.1% instructions (57.4 to 59.1 G), 2020 day 21 +0.3%.
  Executables +2.3% and +1.0%.

### SW-7508: an emptied cell goes to what rebuilds it, and fewer reuse copies; core ten 3.0% fewer cycles, rbmap 4.2%, 2024 day 6 10% (23 Dec 2026)

- **Why.** SW-7501: the reuse copies (SW-2391) cost the core ten 3.0% of cycles, but rbmap,
  scan-mechanical and 2025 day 9 gained from them.
- **Tried first, dropped:** a copy only where *every* path uses the token. By a count on the
  machine, rbmap would lose all three of its copies.
- **Changed.** (1) A cell is kept for a later call that can fill it, as it was for a later
  constructor, and only for what can still reach it: before, `balance (insert x l) k r` gave
  the node's cell to `insert`. (2) A function gets a copy only if more than half of its exits
  use the token (`crates/rt/src/reuse.rs`, `code.rs` `spare`).
- **Measured** in quiet windows, ordinary build, least of 2 or 3, against `77cf2ce39d`: core ten
  **-3.3%** cycles (-2.7% instructions): bridge -10.0%, octopus -7.6%, dijkstra -6.0%,
  matcher -5.1%, expressions -2.3%, scan -1.4%, the other four within 0.3%. rbmap -4.6%, scan-mechanical
  -2.8%, const-fold -1.4%, rbmap-ck -1.2%, 2025 day 9 +0.6%; from the build before the last
  refinement (same instructions on 14 programs), expressions-plain -12.1%, 2024 day 6 -10.1%, six more days and
  five more wide programs between -3.1% and +0.9%. mapops moved by +0.5%, a copy of the baseline by +1.1%.
- **New cells** [counted on the machine, steps the same in all 20 programs]: dijkstra -25%, 2024 day 8
  -20%; up where a copy went: scan-mechanical +9.1%, scan +6.8%, 2020 day 21 +5.1%, expressions
  +1.4%, disk +0.4%. Peak memory is up only in scan (284 to 286 MB); const-fold's falls from 503 to 487.
- **After the review:** a later `if` or `match` is now counted by its arm that can use fewest
  cells, not most. Its two loops with a call that seldom runs were 26.7% and 25.6% slower than `main`, and
  are now +0.1% and 0.0%. Timed again, least of 3: core ten **-3.0%** cycles (-2.7% instructions), bridge -8.6%
  (was -10.0%), rbmap -4.2%, scan-mechanical -2.6%, const-fold -1.5%, 2025 day 9 +0.5%, 2024 day 6
  -9.8%, scan-specialised -5.8% (was -3.0%). mapops and the review's `expire` first read +7.0% and
  +4.2% at unchanged instructions; over 12 rounds beside a copy of the baseline, the
  medians were +0.3% and -0.5%. The new cells above were counted before this.
- **Known loss, left for SW-7518:** a function that loses its copy can lose its borrowed
  parameter for every caller; the review's program for it is 16% slower.
- **Rejected on the way:** at least a third of the exits (scan-mechanical and disk +3%); any use
  at all with rule 1 (const-fold +58%, again at the same instructions: SW-7510); a loop's own next
  turn never given a cell it took apart (disk +5.6%). A copy that jumps to itself with an empty token (-0.0%) had nothing left to
  mend.
- **Compile cost:** the whole self-hosted formatter, everything else cached, 55.3 to 58.0 G
  instructions (+4.8%); 2021 day 15 slightly less than before.
### SW-7500: a copy isn't refused for the functions it applies; dijkstra 7.3% fewer instructions, 8.6% fewer cycles (23 Dec 2026)

- **Why.** `Graph.searchCells`, a `decreasing` definition, runs its step with
  a closure that calls it again; a `match` in the step is a function of its
  own, given the closure too (0.48 G of dijkstra's 7.85 G, SW-7485).
- **Cause.** The optimiser (`Simp::copy_for`) already made the copies that
  remove the closure, and refused them: a copy might not apply more functions
  than its original does as written. But a copy shows the applies of what it
  has inlined (`graph.edges`, in `searchCells`'s step), and the original makes
  those too, a call further away: 3 against 0.
- **What.** A copy is still refused if it builds more functions than its
  original; its applies no longer count. And where a loop is unrolled over a
  list written out, the copy for the list's end is inlined, so that unrolling
  takes no more calls than the loop did.
- **Tried first, and not kept.** Simplifying the original before comparing.
  It sped dijkstra up as much, but the review's loop of two matches went from
  117 to 179 steps ([review](../reviews/SW-7500-review.md)): the loop became
  four functions, and the copy of the last for a known function was refused,
  having inlined the other three and so their applies (2 against 1). Counting
  static calls with the applies gave 179 too.
- **Steps, frames, cells** (measured on the machine, 918 programs, most of
  them generated `decreasing` loops and mutual groups): steps rose in none and
  fell in 471, 11.5% on average over the 918; frames rose in none. One program
  allocates 150 cells for 147: it makes the same 221, and reuses three fewer
  in place. The review's loop takes 106 steps.
- **Speed** (measured, builds of `task build:base`, a quiet window, 5
  alternating runs, median cycles).

  | | cycles, G | change | instructions |
  |---|---:|---:|---:|
  | pidigits | 3.490 / 3.486 | -0.1% | +0.00% |
  | binary-trees | 2.749 / 2.748 | -0.0% | -0.00% |
  | memory-game | 3.602 / 3.669 | +1.8% | -0.01% |
  | dijkstra | 1.404 / 1.282 | -8.6% | -7.31% |
  | octopus | 1.235 / 1.254 | +1.5% | +0.00% |
  | disk | 5.676 / 5.684 | +0.1% | -0.04% |
  | expressions | 6.173 / 6.163 | -0.2% | -0.01% |
  | scan | 2.649 / 2.650 | +0.0% | -0.42% |
  | matcher | 3.156 / 3.151 | -0.1% | -0.00% |
  | bridge | 3.808 / 3.815 | +0.2% | +0.00% |
  | const-fold | 2.870 / 2.872 | +0.1% | -0.00% |
  | rbmap | 3.810 / 3.809 | -0.0% | +0.00% |

  octopus's optimised listing is the same before and after, so its 1.5% is
  noise. memory-game differs only in its parser's list helpers; timed again,
  18 runs each, main took 3.625 G, main again 3.613 and this 3.604.

### SW-7501: small results without a cell: measured, not to be built; the reuse copies cost the core ten 3% (23 Dec 2026)

- **Why.** SW-7491 found that a loop taking apart a cell a call returned loses 2 to 24
  cycles a turn, and guessed that returning the fields directly would help.
- **Measured** at `19a5807ecb`, ordinary build, cycles, least of 3, quiet machine; the same
  executable against itself moved by at most 0.4%. Results handed over in slots: core ten
  -0.1%, 2025 day 9 -0.4%, scan 0.0% (the line: 3%, or 10% on two natural programs).
- **The cause was elsewhere:** the loop's `[reuse]` copy (SW-2391) turns its self-jump into
  tail calls between two functions. Without the copies such a loop costs what it does when
  the call returns a number.
- **No reuse copies at all:** core ten -3.0% (bridge -9.3%, dijkstra -8.4%), but rbmap +3.1%,
  scan-mechanical +3.3%, 2025 day 9 +14.6%. **Copies only of functions that build the cell
  themselves:** core ten -2.1%, const-fold +53%, not explained.
- **Nothing changed yet.** Options in
  [leaner-native-code.md](../proposals/leaner-native-code.md) §7;
  [probes](../reviews/SW-7501-probes/README.md).
### SW-7503: map searches walk the tree; find with an early match costs nothing, minBy -37% instructions (23 Dec 2026)

- **Why.** `Map.find`, `findMap`, `minBy` and `maxBy` built the map's list
  first, so a search matching the first entry still cost the whole map.
- **What.** `find` and `findMap` are tree walks that stop at the first match
  (`find` with an effectful callback stays over the list); `minBy` and `maxBy`
  fold the tree from the smallest key's entry; `Set.find`, `Set.findMap`,
  `BiMap.any` and `BiMap.all` use them or `Map`'s. Public statements are
  unchanged.
- **Measured** (Speedwell, native, 100,000 entries, the same compiler with the
  old and new std, least of 3 interleaved, load 5 to 14, so cycles are rough;
  output the same). 300 to 2,000 searches a run.

  | | instructions, old / new G | cycles, old / new G |
  |---|---:|---:|
  | find, early match | 49.10 / 0.25 | 86.9 / 0.06 |
  | find, late match | 20.98 / 10.60 | 5.30 / 1.75 |
  | find, no match | 18.08 / 7.30 | 5.30 / 1.35 |
  | findMap, early match | 49.12 / 0.25 | 78.9 / 0.06 |
  | findMap, late match | 17.08 / 11.00 | 4.78 / 1.85 |
  | minBy | 16.72 / 10.54 | 3.92 / 1.67 |
  | maxBy | 16.62 / 11.16 | 3.67 / 1.79 |
  | Set.find, late match | 23.63 / 11.28 | 46.8 / 1.83 |
  | Set.findMap, late match | 23.61 / 11.78 | 41.3 / 1.92 |
  | BiMap.any, late match | 19.77 / 13.44 | 11.17 / 5.15 |
  | BiMap.all, all pass | 17.62 / 10.79 | 11.28 / 5.12 |

- **Dropped.** `minBy` as a fold with an `Option` accumulator: +43%
  instructions (23.9 against 16.7 G), since every entry kept rebuilt the
  `Some`. An accumulator holding the best key's value, to call `f` once: 37.9 G,
  since the step's `match` became a function of its own and the `Ord` stayed a
  record.
- **Not changed.** disk's search is a `minBy` over a `filterMap` of the map's
  list, which none of these replaces as it is.

### SW-7485: `Graph.distances` keeps one array of plain numbers, and searches by number; dijkstra 11.9% fewer instructions, 16% fewer cycles, 101 MB to 74 MB (23 Dec 2026)

- **Why.** The search kept two arrays of `Option Nat`, one for settled
  vertices ([natural-code-fast.md](../proposals/natural-code-fast.md), stage
  C). A hand edit of the benchmark (`dij-m4.sw` to `dij-m5.sw`) had made it
  11% cheaper.
- **What.** Two steps, with the public functions and theorems' statements
  unchanged. (1) One table, of the least costs found so far. A popped pair is
  stale when its cost isn't the table's. A cell holds 0 for no cost and the
  cost plus one otherwise, so no largest cost is assumed. (2) When every
  listed vertex and every source has a number, the queue holds (cost, number)
  pairs and the costs are one `Array Nat` with no map beside it. It is proved
  equal, step for step, to the generic search on the graph renumbered. Any
  other graph goes through the generic search.
- **Measured** (Speedwell, `task build:base` at 3c98ca5a1d with each std,
  ordinary build, output compared; instructions least of 2 or more, cycles
  least of 10 for dijkstra and its plain twin and of 6 for the others, old
  and new alternated, load 2).

  | | instructions, G | change | cycles, G | change |
  |---|---:|---:|---:|---:|
  | dijkstra (2021 day 15) | 8.909 / 7.851 | -11.9% | 1.671 / 1.404 | -16.0% |
  | small graph, numbered | 3.053 / 2.448 | -19.8% | 0.543 / 0.429 | -21.0% |
  | small graph, no numbering | 1.433 / 1.113 | -22.3% | 0.247 / 0.188 | -23.6% |
  | large graph, no numbering | 3.319 / 2.265 | -31.7% | 0.552 / 0.381 | -30.9% |
  | small graph, some vertices numbered | 2.791 / 2.686 | -3.8% | 0.492 / 0.472 | -4.0% |
  | large graph, some vertices numbered | 3.709 / 3.670 | -1.1% | 0.633 / 0.598 | -5.5% |

  The plain twin, which has its own search, is at 4.213 G instructions,
  0.735 G cycles and 11 MB. The queue does the same work before and after
  (2,546,495 inserts on dijkstra); array copies went from 4 to none, and the
  machine's calls, summed over the profile, from 29.7 M to 23.5 M.
  Checking `Graph/Search.sw` without the cache costs 56.6 G to 59.7 G
  instructions (+5.5%), 6.1 s to 6.4 s.
- **Unboxing alone gave no instructions.** In the hand-edited program, cells
  as numbers in two tables cost 5.343 G against 5.307 G, and only memory fell;
  one table as well, 5.211 G. The rest of the 11% was the table record, its
  map and the repeated numbering, which that edit dropped too. Step 1 by
  itself gave dijkstra 2.3%, under the lane's 8% line; step 2 gave the rest.
- **Left on the table: 0.48 G.** Reading the relaxed pair with `.fst` and
  `.snd` costs 7.373 G instructions and 1.338 G cycles, against 7.851 G and
  1.404 G for taking it apart with `match`. The `match` becomes a function of
  its own (`%match1`), which calls the search back through a closure. The
  faster form copies no array (counted by the rt test) but gives a false
  W-ARRAY-COPY, and std allows no warnings.

## 22 Dec 2026

### SW-7491: walkers copied for their producer, to remove pipelines' lists: measured by hand, not built (23 Dec 2026)

- **Why.** Intermediate lists are 42% of what natural code costs over plain code
  in three programs; a copy of the walker was the mechanism with the widest reach.
- **Measured** by hand-joined programs (cycles, least of 4, load 3; no compiler
  change). disk with its search's lists gone -9.6% (instructions -13.4%), but
  +2.4% in the form a pass would leave, with a stack over the map's tree.
  dijkstra +0.2% in one function, +4.3% in two. 2020 day 17 0%, 2021 day 12
  -4.3%. A list costs 21.8 cycles and 138 instructions an element.
- **When joining loses.** A loop that takes apart a cell returned by a call it
  makes loses 2 to 24 cycles an element, more with each value it carries. Loops
  of `map` and `filter` gain 10 to 32, at every width tried (12 parameters).
- **Not built:** under that bound it reaches at most 66 of 226 loop sites.
  [walker-copies.md](../proposals/walker-copies.md);
  [probes](../reviews/SW-7491-probes/README.md).
### SW-7484: a loop's record carried as its fields; memory-game -39% (23 Dec 2026)

- **Why.** A loop that keeps its state in a record takes it apart and builds it
  again every turn. memory-game spent about a third of its instructions on that
  ([natural-code-fast.md](../proposals/natural-code-fast.md), stage A).
- **What.** `crates/rt/src/loop_records.rs`: a self-recursive tail loop gets a
  copy that takes the record's fields, up to 8, and so does a helper that only
  takes the record apart. The rules and what they refuse are in
  [loop-records.md](../proposals/loop-records.md).
- **Counted first.** 15 of 89 AoC days have such a loop, but few are hot.
- **Measured** (Speedwell, the same compiler with the pass off and on, least of
  5 interleaved runs, the days other than 2021 day 17 least of 2; load 1.7 to
  2.6). Clang is `build --optimize`.

  | | instructions | change | cycles | clang: instructions | change | cycles |
  |---|---:|---:|---:|---:|---:|---:|
  | memory-game | 12.41 / 7.52 G | -39.4% | -13.7% | 9.24 / 4.82 G | -47.9% | -15.8% |
  | disk | 27.23 / 25.88 G | -5.0% | -2.6% | 21.65 / 20.36 G | -5.9% | -2.5% |
  | the other eight of the core ten, const-fold, rbmap | | 0.0% | -0.3 to +0.3% | | 0.0% | -0.1 to +0.2% |
  | 2018 day 6 | 10.37 / 9.74 G | -6.1% | -6.9% | | | |
  | 2024 day 9 | 0.482 / 0.467 G | -3.1% | -3.2% | | | |
  | 2021 day 17 | 0.711 / 0.708 G | -0.5% | +0.2% | 0.609 / 0.613 G | +0.7% | -1.0% |

  2020 day 12, 2025 day 6 and 2026 days 6, 7, 9 and 10: -0.5 to 0.0% in
  instructions. 2020 day 12 took 3.4% more cycles, of 11 million: too short a
  run to tell. Peak memory is unchanged everywhere.
- **After the review's fixes and with `main` merged in** (one run each):
  memory-game 12.55 / 7.59 G, disk 26.41 / 25.07 G, off and on.
- **No edge from many parameters.** Copies with 9 to 16 parameters in all took
  fewer cycles than the record in all 48 pairs measured, so SW-7491's dear
  helper of 13 sets no bound here (loop-records.md, "How many parameters").
- **Size and compile time.** The formatter, the largest program: 32 bytes more in
  88 MB; lowering 0.48 to 0.52 s without, 0.52 to 0.54 s with (two builds each).
- **Steps, frames and cells made** never rise; steps fall by one a turn where a
  helper is written in the loop. `loop_records::` in `crates/native/tests/it`
  compares them with the pass off, under every limit, against the reference.
- **Two traps.** (1) The copy builds a record where it ends, so `reuse` passed it
  each list cell it had just emptied, round every turn: disk gained 0.7% until
  the loop's own turns stopped taking them. (2) Writing a helper in the loop
  probably loses its borrowed parameters (inferred): 2021 day 17 ran 14% more. A helper that takes a
  field's fields apart is now called.
- **Predicted and wrong:** 2021 day 17, 7 to 21%, from the count of cells.
- **Not done:** loops that aren't tail calls (about 19% by hand), records in
  records, results as fields, two records in one loop.

### SW-7490: a two-way match is two compares, and a known reuse token isn't tested again; core ten 2.2% fewer instructions, rbmap 7.7% (22 Dec 2026)

- **Why.** SW-7477's trial found that much of what known kinds would save needs
  no kinds ([leaner-native-code.md](../proposals/leaner-native-code.md), stage
  2): a match on two constructors went through a jump table, and a constructor
  built in a kept cell tested the cell's tag, size and count again.
- **What.** Both are in the IR, so both back ends get them. A match on two
  constructors compares with the first tag, then the second; any other tag
  still traps, as the table's default did. `crates/native/src/tokens.rs`
  follows each reuse token from where it is made along every path, and where
  nothing else reads or writes it the constructor tests only whether there is
  one. `DropReuse` now carries the size wanted and keeps no cell of another
  size, and a call of a copy that isn't given a token of its size doesn't
  compile. The compare of a cell's size before a match takes it apart
  (SW-7476) stays: it is what makes a token's size known.
- **Measured** (Speedwell, `dev/compare-compilers`, least of 5, alternating,
  load 4 falling to 1.7; both compilers by `task build:base`, base
  ac474eca82). memory-game on the ordinary build is the least of 12: five runs
  gave 5% more cycles, which twelve didn't. Clang is `build --optimize`, both
  sides.

  | | instructions, G | change | times faster | clang: instructions, G | clang: change | clang: times faster |
  |---|---:|---:|---:|---:|---:|---:|
  | pidigits | 13.34 / 13.34 | 0.0% | 1.00 | 13.33 / 13.33 | 0.0% | 1.00 |
  | binary-trees | 21.00 / 20.17 | -3.9% | 1.04 | 14.60 / 14.60 | 0.0% | 1.00 |
  | memory-game | 12.83 / 12.83 | 0.0% | 1.00 | 9.66 / 9.66 | 0.0% | 1.01 |
  | dijkstra | 9.32 / 9.08 | -2.7% | 1.02 | 6.96 / 6.85 | -1.6% | 1.02 |
  | octopus | 8.40 / 8.29 | -1.3% | 1.02 | 5.84 / 5.80 | -0.6% | 1.01 |
  | disk | 27.24 / 26.25 | -3.7% | 1.02 | 21.65 / 21.39 | -1.2% | 1.01 |
  | expressions | 28.05 / 27.38 | -2.4% | 1.03 | 24.18 / 23.80 | -1.5% | 1.02 |
  | scan | 14.79 / 14.35 | -3.0% | 1.01 | 12.29 / 12.13 | -1.3% | 1.01 |
  | matcher | 19.19 / 18.62 | -3.0% | 1.03 | 12.76 / 12.53 | -1.8% | 1.02 |
  | bridge | 18.80 / 18.40 | -2.1% | 1.00 | 14.95 / 14.74 | -1.4% | 1.00 |
  | **core ten** | | **-2.2%** | **1.02** | | **-0.9%** | **1.01** |
  | const-fold | 16.33 / 15.74 | -3.6% | 1.03 | 12.18 / 11.81 | -3.0% | 1.02 |
  | rbmap | 22.88 / 21.11 | -7.7% | 1.05 | 15.32 / 14.94 | -2.5% | 1.00 |
  | mapops | 8.39 / 7.99 | -4.7% | 1.04 | 5.80 / 5.58 | -3.8% | 0.99 |

  Times faster is in cycles; through clang, rbmap and mapops save
  instructions but no measurable time. Peak memory is level or up to 2% lower.
- **Each alone**, instructions, one run each:

  | | two compares | known token | clang: two compares | clang: known token |
  |---|---:|---:|---:|---:|
  | rbmap | -2.8% | -4.7% | +0.5% | -2.1% |
  | const-fold | +0.1% | -3.5% | +0.3% | -2.9% |
  | binary-trees | -4.0% | 0.0% | 0.0% | +0.1% |
  | matcher | -2.4% | -0.3% | -0.1% | -0.8% |
  | disk | -2.1% | -1.5% | +0.2% | -1.6% |
  | dijkstra | -1.3% | -1.3% | -0.1% | -1.3% |
  | bridge | -1.0% | -1.4% | -0.1% | -1.5% |
  | scan | -1.1% | -2.1% | +0.4% | -1.7% |
  | expressions | -0.6% | -1.8% | -0.1% | -1.7% |
  | octopus | -0.4% | -0.6% | +0.5% | -0.5% |

  Single runs move by up to about 0.5%, so the two compares do nothing
  measurable through clang.
- **Less than the trial's 2.9% on the core ten**, for two reasons: its switch
  left out the test for a tag of neither constructor, which stays here, and it
  included the change below.
- **Left out: not erasing the fields of a cell about to be refilled.** Built
  and measured: alone 0.2% on the core ten, 0.8% on const-fold (1.5% through
  clang); on top of the other two 0.1% on the core ten and under 1% everywhere.
  Between the match and the constructor the cell would still hold fields moved
  elsewhere, so every exit there (a step or frame limit, a callee's error)
  must erase them before the cell is dropped. Not worth it for that.
- **Clang and const-fold.** The trial's rise in cycles there came with known
  kinds, not with these: 2.33 G at the base, 2.31 with both (least of four).
- **Tests.** `tokens.rs`: a token read, written, of another size, on one path
  only, and calls of copies. `crates/native/tests/cell_cache.rs`: cells given
  too many fields and shared cells, kept both ways; every step and frame limit,
  some between a cell's unpacking and its refilling; a tag of neither
  constructor, in a process of its own. Planted faults caught: that tag taking
  an arm, the arms swapped, a cell of another size kept, a shared cell kept by
  either instruction.
### SW-7486, SW-7479: `toMap` of 250,000 pairs in key order 1,790 -> 1,180 instructions a pair; `Array.replicate` 14 to 20 instructions less an element (23 Dec 2026)

- **Status:** kept (Sonnet lane). Results, errors and steps charged by
  `replicate` unchanged; `fromList` of ascending keys takes fewer steps.
- **Profile of `toMap`** (`docs/reviews/SW-7482-probes/tomap.sw`; samply,
  and variants of the builder in a probe program). Of 1,790 instructions a
  pair: the ascending check about 150 (the derived `Ord` of the record key
  is a small part of it, about 5% of samples in all, so deriving was left
  alone), counting the entries nothing measurable, the rest in
  `Map.Tree.buildFuel`: a closure for the right half, a result pair a call,
  and three calls for a leaf (itself and two empty subtrees).
- **SW-7486** (`Map/Spec.sw`): `buildFuel` writes out `joinBuilt` instead of
  passing it a closure, and makes a node of one key directly.
  `Map.Tree.buildStep` proves it is still `joinBuilt` of the halves, so
  `joinBuilt`'s lemmas and every statement about `buildFuel` stand. In the
  probe (250,000 keys, build only): 1,420 as before, 1,000 with no closure,
  950 with the leaf case, 800 with both. A two-key case as well saved
  another 70 and was left out.
- **SW-7479** (`rt`, `Value::repeated`): a value that holds no reference is
  copied bit for bit; one that does has its count raised once by `count`,
  which needs the layout `probe_layout` checks (without it, a clone each, as
  before).
- **Measured** (`/usr/bin/time -l` instructions, native, release without
  dev features, against `task build:base`):

  | Program | Before | After |
  |---|---|---|
  | `toMap` probe, less building the list (250,000 pairs) | 447 M | 296 M |
  | `Array.replicate 1000000 n`, 20 times | 1,133 M | 852 M |
  | `Array.replicate 1000000 [1, 2, n]`, 20 times | 3,116 M | 2,716 M |
  | `Array.replicate 3 n`, a million times | 1,513 M | 1,411 M |
  | `Array.replicate 3 [i]`, a million times | 2,008 M | 1,900 M |
  | dijkstra | 9.32 G | 9.15 G |
  | memory-game | 12.86 G | 12.44 G |

### SW-7476: a dead cell goes straight to the free list; core ten 1.07 times faster (22 Dec 2026)

- **Why.** Compiled code dropped a value's last reference through Rust's
  general drop, 155 to 205 instructions a cell, then asked the allocator for
  the next one ([leaner-native-code.md](../proposals/leaner-native-code.md),
  stage 1).
- **What.** It calls `sw_release_words` instead (`CellCache::release`), which
  empties cells one after another and puts each on the run's list of free
  cells. Cells still to be emptied are chained through their own count words,
  so depth takes no stack. Closures, arrays, texts and big numbers go to their
  own drops, as before. The interpreter and traced code are unchanged.
- **Measured** (Speedwell, `dev/compare-compilers`, least of 5, alternating,
  load 2 to 3.5; base: `task build:base` at 0da92f100a; peak memory in MB, on
  the ordinary build). Clang is `build --optimize`, both sides.

  | | instructions, G | change | times faster | peak | clang: instructions | clang: times faster |
  |---|---:|---:|---:|---:|---:|---:|
  | pidigits | 13.34 / 13.34 | 0.0% | 1.00 | 6 / 6 | 0.0% | 1.00 |
  | binary-trees | 20.83 / 20.89 | +0.3% | 0.99 | 35 / 35 | +0.9% | 1.00 |
  | memory-game | 12.78 / 12.84 | +0.5% | 1.00 | 690 / 690 | +1.0% | 0.99 |
  | dijkstra | 10.26 / 9.33 | -9.1% | 1.10 | 108 / 112 | -11.0% | 1.13 |
  | octopus | 9.05 / 8.43 | -6.9% | 1.08 | 4 / 4 | -9.9% | 1.13 |
  | disk | 31.02 / 27.29 | -12.0% | 1.10 | 957 / 957 | -14.8% | 1.12 |
  | expressions | 31.41 / 28.17 | -10.3% | 1.09 | 419 / 420 | -11.5% | 1.09 |
  | scan | 15.68 / 14.77 | -5.8% | 1.08 | 251 / 273 | -6.8% | 1.05 |
  | matcher | 20.86 / 19.15 | -8.2% | 1.12 | 40 / 40 | -11.4% | 1.15 |
  | bridge | 21.24 / 18.85 | -11.3% | 1.13 | 357 / 360 | -14.3% | 1.16 |
  | **core ten** | | **-6.4%** | **1.07** | | **-8.0%** | **1.08** |
  | const-fold | 18.05 / 16.50 | -8.6% | 1.12 | 480 / 465 | -9.3% | 1.20 |
  | rbmap | 23.27 / 23.28 | 0.0% | 1.00 | 309 / 309 | +0.2% | 1.03 |

  Predicted: 1.08, and more than that through clang (1.13 with a 64 MB list).
  Times faster is in cycles; memory-game's move by more than its change here.
- **Clang over the ordinary build** is now 1.25 on the core ten in cycles, 1.28
  in instructions; at the base, 1.23 and 1.26 (measured in the same two runs).
- **Two limits on the list, not one.** 64 MB for cells a match takes apart, as
  before, and the new routine adds a cell only while the list holds under
  16 MB. One limit of 16 MB raised binary-trees' peak from 35 to 48 MB; one of
  64 MB raised scan's from 251 to 329. The price: with one 16 MB limit disk
  saved 14.3%.
- **The order of a call's arguments mattered.** With the context first,
  rbmap ran 1.3% more instructions, though it never makes the call: the
  value's words moved along one register and other code was allocated around
  that. With the context last it is level. memory-game, which never makes the
  call either, keeps 0.5%; not looked into further.
- **Not done: `sw_drop_reuse` inline (SW-7461).** Counted: 4.9 million calls in
  expressions, 4.5 in scan, 1.1 in disk, under 0.3 in the other seven. At 100
  instructions a call (SW-7470's samples give 50 to 90) the whole routine is
  about 0.55% of the core ten, and inlining would save only part of it.
- **Tests.** `crates/native/tests/cell_cache.rs`: every kind of value, alone, in
  a cell and shared; weak references; a full list; a million cells deep on a
  128 KB stack. They count live bytes and check the list against its room. Five
  planted faults were each caught: a field not released, a shared cell freed, a
  count not lowered, a cell listed twice, the room not updated.

### SW-7469: `build --optimize`, native code through clang; core ten 1.23 times faster, all 18 programs 1.23, builds of 0.3 to 4 s (22 Dec 2026)

- **What.** `stitchwort build --optimize` writes each function's Cranelift IR
  as C and lets clang compile it (D4145, D4147; the spike is
  [SW-7460](../reviews/SW-7460-clang-spike.md)). The ordinary build and `run`
  are unchanged.
- **Speed, measured** (Speedwell, load 1.5 to 3.5, least cycles of 5,
  alternating, against the ordinary build with SW-7466's fix;
  [probes](../reviews/SW-7469-probes/)):

  | Times faster | cycles | instructions |
  |---|---:|---:|
  | core ten | 1.23 | 1.27 |
  | wide five | 1.23 | 1.32 |
  | plain six | 1.30 | 1.34 |
  | all 18 | 1.23 | 1.28 |

  From 1.00 (pidigits, all big-number work) to 1.46 (matcher). Predicted: 1.2
  on the core ten and 1.3 on the plain six.
- **Build time, measured, 8 at once.** Making the code of `expressions` takes
  2.1 s (0.6 by Cranelift), of `matcher`, the largest, 4.1 s (1.2), of small
  programs about 0.3 s. With every part kept from before, 0.01 to 0.4 s.
- **The C is split by function** into files of about 10,000 lines. One file
  takes 11.0 s for `expressions`. With 80,000, 20,000, 10,000 and 5,000 lines
  clang took 1.7, 1.8, 1.9 and 2.3 s. The program is as fast: within 1% in
  cycles and instructions on binary-trees, rbmap, dijkstra, matcher and
  expressions.
- **Tried and dropped: marking every stack slot as written.** Reading a slot
  nothing wrote is undefined in C, and an empty `asm` that claims to write it
  costs no instruction itself, but it kept clang from holding slots in
  registers: 0.5 to 6% more instructions on eight programs, and about a
  tenth more cycles on matcher (measured at a load of 8 to 17, so rough). Now
  an analysis (`crates/native/src/slots.rs`) finds the slots that might be
  read first, 127 of matcher's 1,416, and only those are marked: within 1%
  of marking none, in instructions.
- **A read of the step counter is kept from moving** past a call by an empty
  `asm` after it: clang takes a call to preserve the counter's register, and
  could give the count from after it (99 for 100 in the
  [review](../reviews/SW-7469-review.md)'s example). Measured in instructions
  against the same tree without it: binary-trees 14.17 to 14.44 G (+1.9%),
  matcher 14.75 G either way. The table above is from before this.

### SW-7466: the stack pointer moves once in each arm64 entry and exit (22 Dec 2026)

- **Why.** Cranelift 0.136.2 saves registers on arm64 with a chain of
  pushes, each needing the stack pointer the one before made. SW-7460
  rewrote them in the object file by a script and took binary-trees from
  5.30 to 2.88 G cycles
  ([section 5](../reviews/SW-7460-clang-spike.md)).
- **What.** `crates/native/src/prologue.rs` makes that rewrite on the
  finished machine code, before `code_cache::define` defines the function,
  so `build --native`, `run --native` and `test --native` all have it: one
  `sub sp`, then stores at offsets, and the same the other way round in the
  exits. Same registers at the same addresses, same frame, as many
  instructions. arm64 only. `STITCHWORT_NATIVE_PUSHES=1` turns it off.
- **Cycles** (**measured**, Speedwell, `/usr/bin/time -l`, least of 5, base
  and lane alternated, 1-minute load 5.8 to 6.5 as each program started).
  Base: `task build:base` at c5d8bec816; lane: the same build, no kache, no
  dev features.

  | | base | lane | faster | instructions, base / lane |
  |---|---:|---:|---:|---:|
  | binary-trees | 5.291 G | 2.882 G | **1.84×** | 20.83 / 20.83 G |
  | const-fold | 3.681 G | 3.475 G | 1.06× | 18.05 / 17.93 G |
  | matcher | 3.899 G | 3.698 G | 1.05× | 20.86 / 20.77 G |
  | dijkstra | 2.139 G | 2.042 G | 1.05× | 10.27 / 10.30 G |
  | spectral-norm | 6.595 G | 6.475 G | 1.02× | 44.34 / 44.34 G |

  Predicted: binary-trees at least 1.7×, none of the others over 1% slower.
  The rewrite changes no instruction count, so the differences of up to
  0.7% in the last column aren't from it; what they are from wasn't looked
  into.
- **Compile time** (**measured**, the time `build --verbose` gives, least of
  9, alternated, load 3 to 8): matcher −0.7%, dijkstra +0.1%, binary-trees
  +0.3%, spectral-norm +1.0%, const-fold +1.5% (under 1 ms on the last
  three).
- **Left alone.** In these five programs 77 of 1,002 functions: 57 save only
  x29 and x30, and 20 are trampolines from the runtime. Also any frame of a
  page or more, whose stack is probed (none here).
- **Tests.** `prologue::` in stitchwort-native: a symbolic machine runs every
  rewritten stretch before and after; entries and exits of 396 shapes
  compiled by Cranelift must be the known pattern, so an upgrade that
  changes it fails. SW-7460's `check_sp.py`, which reads a disassembly
  instead, agrees on all 7,943 stretches of the five programs.
- **Not tried.** x86-64, where Cranelift already moves the stack pointer
  once.

### SW-7442: a constant of closed data takes no step or frame on its first use

- **The problem.** SW-7399, SW-7421 and SW-7433 lift closed values to
  constant globals, and a constant's first use entered a frame of its own
  (the machine's `push`, native code's `count_step` and `push_frame`)
  where building the value in place took none: one more step and frame
  per constant, once per run. `nat_shaped`'s pin went 252 → 254 with
  SW-7433, and a 51-deep non-tail recursion whose base case returns
  `Some (1, On)` needed `STITCHWORT_NATIVE_FRAMES=54` instead of 53
  (SW-7433 review, "Q5").
- **The change.** `code::data_constants` marks each constant whose body
  is literals, constructors of them, and globals that are functions,
  natives or such constants (kept as `Image::data`). Building one runs no
  call, effect or limit check, so its first use takes no step and no
  frame: the machine pushes its frame with `push_uncounted`, and native
  code calls its body with the caller's frame count and no step count.
  The value is still kept in the global's slot. A constant computed by a
  call (`def big := count 40 …`, `Vec.tabulate 6`) keeps its frame.
- **Steps and frames** (measured). `nat_shaped`'s least step limit
  254 → 242: every constant of data, not just SW-7433's, is now free,
  including SW-7399's shared lists, the escape characters and the
  program's own `Main.digits`; frames 11, unchanged. The deep probe runs
  at 53 native frames again on both its forms (`Some (1, On)`, a constant,
  and `Some (n + 1, On)`, built), where main needs 54 and 53.
- **Instructions** (measured, `instructions.py --runs 3`, medians, base
  and lane alternated, two rounds). Base: main fc1bfa88f8 by `task
  build:base` (`dev/build-base`: its own checkout and target folder,
  `CARGO_BUILD_RUSTC_WRAPPER=""`, `CARGO_PROFILE_RELEASE_INCREMENTAL=false
  cargo build --release -p stitchwort-cli -p stitchwort-standalone`).
  Lane: 8aea926a35 built with `CARGO_BUILD_RUSTC_WRAPPER=
  CARGO_PROFILE_RELEASE_INCREMENTAL=false`, `CARGO_TARGET_DIR` a scratch
  folder of its own, the same cargo command, no dev features.

  | | base (round 1 / 2) | lane vs base, round 1 / 2 |
  |---|---:|---:|
  | scan | 15.75 / 15.77 G | −0.89 / −1.01% |
  | expressions | 31.44 / 31.48 G | +0.38 / +0.25% |
  | bridge | 21.31 / 21.32 G | −0.19 / −0.23% |
  | disk | 31.20 / 31.19 G | −0.64 / −0.74% |
  | octopus | 9.09 / 9.09 G | +0.55 / +0.55% |
  | matcher | 20.90 / 20.90 G | −0.38 / −0.43% |

  Geomean about −0.2 / −0.3%, every output matching `expected.txt`. The
  steps and frames saved are a few per run, far below these moves, which
  repeat across rounds: they are most likely code generation (the
  first-use block of a data constant has no out-of-steps or out-of-frames
  exit now, which changes what Cranelift keeps live and where it lays out
  the hot paths), not the work saved. Not investigated further; neutral
  overall.
- **Tests.** `n1::a_constant_of_closed_data_takes_no_step_or_frame`
  (the deep probe at depth 20, both forms: equal least step and frame
  limits on both runners, every limit's allocation trace the same; on
  main the constant form needs one more native frame, by the CLI probe).
  The `nat_shaped`
  pin. `n2b`'s `EXITS` computes `big` by a call, so its error-trace sweep
  still covers an exit inside a constant's first computation; the sweeps
  now need two exits, not three (a tail loop under `main` takes two
  frames once its literal constant takes none).

### SW-7436: read-backs with a fallback count big-number words

**Problem.** `def f (k: Nat) (h: ∀ (u: Nat) => (if k == 1000 then tower 6 3
% 7 else u) = u)` (`tower 6 3` = 3^(16^6)) took 19.6 s to check, all in
writing `f`'s equations (measured, `sample`): `probe_row_in`'s and
`performs_abilities`' `quote_or_written` read the hypothesis's type back in
full, computing the number each time (5.7 s and 3.9 s), and the equation's
type then held the computed remainder where `f`'s type held the call, so the
kernel's conversion (`compare_lazily`, a number against a call) computed it
again (6.8 s). Conversion compares two calls of one definition by their
arguments first, so it never needs the number when both sides keep the call.
The read-backs' 2 M step cap didn't stop them: a multiplication is one step
however big its numbers, and this one took 96 steps.

**Change.** `quote_or_written` and `quote_folded` (the read-backs whose
fallback, calls as written, is convertible) also stop at 2 G words of
big-number work (`READ_WORDS`, `Budget::limited_words`), counted apart from
the operation's steps, so no operation runs out that didn't. The unifier's
`within_read_steps` callers are unchanged. The allowance is sized by time,
since the word count is schoolbook's bound: squaring up to 3^(2^21) (0.9 G
words) took about 50 ms a read-back and 1.5 M steps of counting about 70 ms
(measured), so that read is unchanged and still writes its remainder.

**Result (measured, release, `STITCHWORT_JOBS=2 check --no-cache`).** The
probe: 19.6 s → 2.3 s. With `tower 7 3`: over 45 s (stopped) → 0.9 s.
A 2 M-word allowance gave 1.2 s but would have cut read-backs of numbers of
about 27,000 digits, which take milliseconds; rejected.

## 19 Dec 2026

### SW-7333: `refold` looks before it folds, and `same_in` compares outermost nodes first; deriving on 400 constructors elaboration 4.04 s to 3.86 s, same steps and terms; a 100-`let` match chain unchanged

- **Problem** (`docs/proposals/lazy-refold.md` §4.1). The zonk folds each
  solution back with one `fold_back` pass per `let` form in scope, and
  most forms occur nowhere in it, so most passes walk the whole term to
  change nothing. Each sub-term compared cost `same_in` a work list
  allocation, and for applications both spines and a scan of the proof
  arguments for unknowns, before the heads were compared.
- **Change.** `same_in` compares the outermost nodes' shapes
  (`matching::Shape`: variant, definition, data type, constructor and
  argument count, an application's head and argument count) before
  allocating, and scans a proof-position pair only when it reaches it.
  `refold` indexes the forms by shape and makes one walk
  (`first_occurring`) for the first form that occurs, comparing only
  forms of each sub-term's shape, then runs that form's pass, today's
  code; the walk stops once the earliest form left is found. After a pass
  that folded something it runs the next pass without looking (below).
  The passes that do run are today's passes on today's terms, in today's
  order; only passes that would have changed nothing are skipped.
- **Prediction** (the note's): −0.25 to −0.3 s of elaboration on the 400 ×
  3 deriving probe, steps unchanged.
- **Measured** (release, `check --no-cache --timings=all`,
  `STITCHWORT_JOBS=2`, `nice -n 15`, base and new alternated, 3 runs each,
  median; load 12 to 16). Deriving probe (`N400.Node`): elaboration
  4,041 ms to 3,863 ms (−0.18 s, −4.4%), steps 62,059,464 and nodes
  1,555,381 both runs. `sample`: `refold` 219 to 60 samples, `same_in`
  194 to 27, `proofs_skipped` 118 to 16. Under the prediction but over
  half of it: main had moved since the note (its 7.56 s is 4.04 s now),
  and what is left in `refold` is the walk itself and the passes that do
  fold. 100-line `let x := match …` chain (`Match100.f`, SW-7365's
  probe): 30,125/30,135 ms to 30,406/30,074 ms, unchanged; on `main` its
  time is in `quote_as_until` (SW-7365's fix), and `refold` there is a
  cascade where every form occurs.
- **Dropped on the way.** Looking before every pass, as the note proposed,
  made the chain probe 31 s to 41-43 s (measured, two pairs): in
  `Elaborator::around` each `let`'s forms are refolded against the ones
  before, form *k* occurs only once form *k−1* has been folded, so every
  pass folds and every look is an extra walk comparing every form of the
  same shape (the note's stop rule's case). Hence the rule above: look
  again only after a pass that folded nothing. A first version also
  walked the whole term even when the earliest form left matched at the
  root, where today's pass stops at once.
- **Visits.** The walk counts `Budget::nesting` visits as a pass does, so
  `total_visits` and the clock that `search --at`'s work caps read move
  with it: lower where passes are skipped, and higher only where a look
  finds the very form it starts from, by at most that pass's walk (a look
  that finds a later form walks no more than the skipped pass before it
  would have).

- **Problem** (SW-7335's stage 1, `docs/reviews/SW-7335-induct-kernel-remainder.md`).
  `Rebuild::read_back` (`crates/core/src/check.rs`), which reads a value
  back and evaluates it again when a context is refined, called `eval(g,
  rho, term)`, and `eval` copies the whole slice into a new environment.
  Under a derived `induct`'s 400-armed `case`, each branch re-reads the 400
  function-typed cases, and each re-read copied the 405-value context for
  the one closure it made: n² copies of n values, built and later freed.
- **Change.** `Rebuild` builds its environment at the first read-back and
  passes it to `eval_shared`, as `Ctx::eval` does; the closures it makes
  share it. No rule changes. A test
  (`rebuild::reread_function_types_share_one_environment`) checks that two
  function types substituted into, or re-read, hold the same environment;
  it fails with a copy per read-back.
- **Prediction.** Kernel time on SW-7299's 400 × 3 `List Node` probe
  2.78 s to about 2.4 s (−0.3 to −0.4 s); stop under 0.15 s.
- **Measured** (`check --no-cache --timings=all` under `/usr/bin/time -l`,
  `STITCHWORT_JOBS=2`, three interleaved pairs a probe, load 5 to 6; both
  binaries compiled in the lane's worktree, the "before" with the one call
  put back; the kernel time on this machine today is 3.8 s before, not the
  review's quiet 2.78 s):

  | probe | kernel ms before | after | user CPU s before | after | instructions before | after |
  |---|---|---|---|---|---|---|
  | `List Node` | 3,798, 3,943, 3,781 | 3,223, 3,313, 3,189 | 8.37, 8.41, 8.36 | 7.81, 7.88, 7.72 | 87.78, 87.78, 87.72 G | 81.95, 81.92, 81.85 G |
  | `List Nat` | 1,701, 1,777, 1,716 | 1,729, 1,711, 1,684 | 6.93, 7.04, 6.95 | 7.03, 6.98, 6.83 | 72.27, 72.31, 72.27 G | 72.32, 72.30, 72.23 G |

  `List Node`: kernel **−0.60 s** on the means (3.84 to 3.24 s), user CPU
  −0.58 s, instructions retired −6.7%: more than predicted. `List Nat`
  (no `induct`, so few such re-reads): unchanged within the spread. Peak
  memory unchanged on both (470 MB and 495 MB). Steps (73,895,422;
  60,813,522), nodes (1,869,302; 1,574,854), read-back sizes and frames are
  identical on every row of `--timings=all` for both probes, and the
  output is identical.
- **A trap on the way: a "before" restored from the compiler cache.** The
  first "before" was the base commit built in the worktree before the
  edit, which kache restored in 32 s from another checkout's compile; the
  "after" was compiled locally (2 min 20 s). Those two binaries differed by
  840 kB, and against that "before" `List Nat` looked 0.12 to 0.17 s
  *slower* in kernel time (1,552 to 1,577 ms against 1,678 to 1,742, four
  pairs) while retiring no more instructions and with identical
  environment counters (`STITCHWORT_ENV_METRICS=1`), and `List Node`'s gain
  looked like 0.40 s. With the "before" compiled the same way (the
  binaries then 20 kB apart) the difference went away. So a restored
  binary and a locally compiled one aren't like for like: for a timing
  comparison, compile both sides locally in the same checkout, or compare
  instructions.
- **Next.** SW-7335's stage 2 (`Unchanged` accepting a function type whose
  environment is clean) removes the n² re-reads themselves.

### SW-7331: the match compiler resolves each arm's constructor once per split; a 200-arm match 121,003 lookups to 1,603, deriving on 400 constructors 9.24 s to 8.11 s CPU, same terms and steps

- **Problem.** Stage 3a of the SW-7323 profile
  ([../reviews/SW-7323-derived-ord-profile.md](../reviews/SW-7323-derived-ord-profile.md)):
  to split a column, `compile_rows` looped over the type's constructors
  and, inside, over every row, asking `pattern_ctor` which constructor the
  row's pattern is, to keep the rows of that branch. A match of n arms on
  n constructors asked n² times (each a name resolution and an
  abstract-type check): 1.25 s of the 400 × 3 probe by samples, scaling
  4.1× from 200 to 400, and paid by any big match, written or derived.
- **Change.** The first constructor's pass resolves each row as it reaches
  it and sorts the rows by branch: a row that wrote another constructor
  waits with its resolved pattern for that branch, and a row that matches
  anything joins every later branch. Later branches read only their own
  rows, in row order. Nothing is resolved before the first branch reaches
  it, so a type with no constructors still resolves nothing and errors
  come in the same order (a later row's lookup error never comes before an
  earlier row's argument error). It relies on a pattern resolving the same
  way in every branch, which it did: `pattern_ctor` reads only the pattern,
  the column's type and the scope.
- **Prediction.** −1.2 s on the 400 × 3 probe (`List Node`).
- **Measured** (`check --no-cache --timings=all`, `STITCHWORT_JOBS=2`,
  SW-7299's 400 × 3 `List Node` probe, three interleaved pairs against a
  build of the same commit without the change, load 4 to 14; ranges over
  the three): user CPU 9.20 to 9.28 s before, 8.05 to 8.21 s after (means
  9.24 and 8.11: **−1.13 s**, prediction met); `N400.Node` elaboration
  5.2 s to 3.9 s, kernel time the same within noise (3.5 to 3.7 s). Steps
  (73,895,422), nodes (1,869,302) and output identical.
- **Counts** (`stitchwort_elab::CTOR_PATTERNS_RESOLVED`, a counter kept for
  the test): `def which (x: Node): Nat := match x with | K0 _ => 0 | K1 =>
  1 …` with an arm for each constructor: 30,503 lookups at 100 arms and
  121,003 at 200 before (3n² + 5n + 3: the match is compiled three times),
  803 and 1,603 after (8n + 3).
- **Guard.** `derive_cost::a_match_resolves_each_arm_once`: 200 arms take
  at most 2.2 times 100's lookups, and at most 2,000. It failed with the
  per-branch lookups put back (4.0 times).
- **Not done.** The `List Nat` probe wasn't rerun (predicted −1.3 s). Each
  branch still clones the rows it keeps, and a row that matches anything
  is copied into every branch: that is the size of the tree made, not a
  lookup cost.

### SW-7321: zonking a derived `==`'s decision `let` no longer reads its unfolding; deriving on 400 constructors 10.20 s to 9.32 s CPU, steps 86.0 M to 73.9 M, same terms

- **Problem.** Stage 1 of the SW-7300 profile
  ([../reviews/SW-7300-deriving-profile.md](../reviews/SW-7300-deriving-profile.md)):
  `zonk_let` reads each `let`'s value back in three forms (as written,
  folded, unfolded) so that solutions in the body fold back to the
  variable, the last two within `cheap_limits` (10,000 nodes). The profile
  saw 0.85 s of read-back under `derive_data_eq` and a read-back peak of
  10,001, but had not counted the attempts.
- **Counts** (a temporary counter, removed; SW-7299's 400 × 3 probe, one
  run): 10,881 `let`s zonked, 1.25 s in their read-backs in all. No attempt
  failed as a whole. 400 unfolded reads ran out of size (`Size(10000)`),
  all for `%d`, the `let` in `%sameIff` that holds one constructor's
  decision of `C %a… = C %b…` (`derive.rs`, `both_ways`): 0.71 s, 1.8 ms
  each, against about 50 µs for every other `let`. The `List Nat` variant
  is the same: 400 failures, all `%d`. The profile's guess of the field
  `let`s (`%b0 := T.%C%0%at %s %e`) was wrong: those read back in 50 µs.
  In ordinary code the read succeeds and is thrown away: in
  `examples/accept/derive-many-constructors.sw`, `derive-ord-data.sw`,
  `derive-ord-params.sw`, `derived-std-instances.sw` and `let-arrow-list.sw`
  (each with the std it loads: 237 `%d`s in all), every `%d` had two forms
  read and one kept by `worth_folding`, and with the unfolded read skipped,
  one read and one kept: the form as written. The unfolding (a `match` on
  the fields' decisions) was never a form to fold; 2 of the 237 already
  failed at the size limit.
- **Change.** `zonk_let` reads a `let` named `derive::DECISION` (`%d`,
  now a constant the generator and the zonk share) as written and folded
  only (`value_forms_reading` with `unfolded: false`). Nothing else
  changes: other `let`s, generated or written, are read as before.
- **Measured** (`check --no-cache --timings=all`, `STITCHWORT_JOBS=2`,
  user CPU, four interleaved pairs against `main`'s binary, load 3.5 to 6;
  ranges over the four):

  | probe | before | after | steps | read-back peak |
  |---|---|---|---|---|
  | 400 × 3, `List Node` | 10.20 to 10.23 s | 9.31 to 9.37 s | 86.02 M to 73.90 M | 10,001 to 526 |
  | 400 × 3, `List Nat` | 8.99 to 9.03 s | 8.04 to 8.10 s | 74.15 M to 60.81 M | 10,001 to 191 |

  Elaboration of `N400` 6.10 s to 5.23 s; kernel time unchanged. Predicted
  about 9.4 s: met. The saving (0.87 s) is more than the 0.71 s the counter
  timed, which left out freeing the 10,000-node partial terms.
- **Same terms.** Node counts of all 1,020 declarations are identical on
  both probes; `hash_stability::{prelude,examples,projects}` and
  `pinned_hashes::` pass with no snapshot moved.
- **Not done.** The skip is by the `let`'s name, not by a test of the
  value: a general rule (say, no unfolded read where the value's type is a
  data type whose constructors `type_fixed` never accepts) would also need
  the stuck forms ruled out, and no other `let` showed a cost. `<`'s
  `zonk_reporting` share (0.65 s in the profile) is not this path: `<` has
  no `%d`, and none of its `let`s failed a read.
### SW-7322: a nested type's derived `induct` passes one step function, not every case, between its helpers; deriving on 400 constructors 10.9 s to 9.5 s, values copied 45.2 M to 17.6 M, nodes 1.87 M to 1.56 M

- **Problem.** For a type that holds itself in a container (`List Node`),
  `Node.induct` and the container's helper `Node.%m1%induct` were defined
  together, each recursive call passing all n cases: n + 2 calls of n
  arguments, so n² argument nodes, and for the kernel n² comparisons of a
  case's type with its parameter's, each entering four binders under an
  environment about n long
  (the SW-7300 profile, `docs/reviews/SW-7300-deriving-profile.md`, section
  3). After SW-7117 that check was still about 2.0 s of the 400 × 3 probe's
  10.5 s.
- **Change** (`derive_induct.rs`, `define_inducts`). Four definitions in
  place of two, `T.induct`'s statement unchanged:
  - `T.%hyp%induct motive x : Prop`, by cases on `x`: the conjunction of
    that constructor's induction hypotheses;
  - `T.%step%induct motive step x : motive x` and `T.%m1%induct motive step
    xs : List.All motive xs`, defined together as before, but taking one
    `step: (x: T) → T.%hyp%induct motive x → motive x` where they took the
    n cases, so each call between them passes a fixed number of arguments;
  - `T.%cases%induct motive case₀ … : (x: T) → T.%hyp%induct motive x →
    motive x`, by cases on `x`: it takes the conjunction apart and applies
    that constructor's case (a definition of its own, since the kernel
    allows a `case` only at the top of a body);
  - `T.induct motive cases… x := T.%step%induct motive (T.%cases%induct
    motive cases…) x`: the n cases are passed once.
- **Prediction** (the profile's stage 2): about −1.0 s on the probe (the
  argument comparisons 0.67 s, result types 0.18 s, some frees), about
  −160 K nodes; the n-armed `case` under n hypotheses stays (its branch
  entries read back every case's type: 0.66 s).
- **Result** (release, `STITCHWORT_JOBS=2 check --no-cache --timings`,
  `STITCHWORT_ENV_METRICS=1` for the counts; "before" is main's binary with
  SW-7117; machine busy, load 12 to 29, so the times are the quietest of
  five interleaved pairs and the counters are the firm figures):

  | probe | | steps | nodes | values copied | kernel s | wall s | user CPU s |
  |---|---|---|---|---|---|---|---|
  | 400 × 3, `List Node` | before | 86.02 M | 1,869 K | 45.16 M | 3.88 | 10.91 | 10.75 |
  | | after | 74.16 M | 1,555 K | 17.59 M | 2.76 to 2.78 | 9.45 to 9.49 | 9.31 |
  | 100 × 3, `List Node` | before | | 355.6 K | 4.03 M | 0.43 | 2.37 | 2.28 |
  | | after | | 337.2 K | 2.77 M | 0.34 | 2.19 | 2.13 |
  | 400 × 3, `List Nat` (no `induct`) | before | | 1,575 K | 7.58 M | 1.71 | 9.51 | 9.35 |
  | | after | | 1,575 K | 7.57 M | 1.76 | 9.53 | 9.19 |

  So −1.4 s wall and user CPU and −1.1 s of kernel time on the 400 probe,
  against −1.0 s predicted, and −314 K nodes against −160 K: the probe with
  `induct` now takes as long as the one without. The induction principle's
  own nodes (every definition with `induct` in its name) are 13.6 K at 100
  constructors and 6.9 K at 50, from 32 K and 11 K; guarded by
  `derive_cost::derived_induct_grows_linearly_with_constructors`. With
  SW-7321 (stage 1) not yet merged, the two together are not measured here;
  the profile predicted about 8.5 s.
- **What's left in it.** The 10 M values copied over the `List Nat`
  probe's, and about 1 s of kernel time over its 1.7 s (not attributed
  here; the profile's candidates are `T.%cases%induct`'s `case` under the n
  cases and `T.inductMem`'s n adapters).
- **Probe.** The SW-7299 entry's generator, with `N` = 100 and 400, and the
  same with `(c: List Nat)`.

### SW-7117: closure environments are shared blocks of 32 values plus a tail; depth-400 `if` chain 25.1 s to 17.2 s CPU, deriving on 400 constructors 15.1 s to 10.4 s, same steps

- **Problem.** A closure's environment was one flat `Rc<[Value]>`, copied
  whole to add a variable, so opening k binders one at a time copied k²/2
  values (docs/proposals/persistent-environment.md; the SW-7101 entry's
  finding). With `STITCHWORT_ENV_METRICS=1` (measured): 740 M values copied
  on the depth-400 `if` chain, 565 M on the SW-7299 deriving probe.
- **Change.** `Env` (`crates/core/src/value/closure_env.rs`) is full blocks
  of 32 values, shared between every environment built on them and never
  copied again, listed in a flat spine, plus a tail of 1 to 32 values that
  an extension copies. The node is `Node<T: ?Sized> { spine, tail: T }`,
  built sized with `Rc::new` and coerced to `Rc<Node<[Value]>>` (a 33-arm
  `match` picks the tail's length): one allocation per extension as before,
  `Env` still 16 bytes and `Value` 56, and no unsafe code (the module is
  `#![forbid(unsafe_code)]`; the SW-7117 review found the design note's
  `Rc::from_raw` sketch to be undefined behaviour). `var(ix)` tests the tail
  first, and the innermost variable is always there. `eval_ends` evaluates
  each end in a fresh node on the same spine (at most 32 copies, where it
  copied the whole environment three times), so no closure is `ptr_eq` to
  one it wasn't before.
- **Prediction** (the review, §3): depth 400 29.7 s to about 21 s (19 to
  23.5), deriving 14.9 s to 11 to 12.5 s; 95% fewer values copied; steps
  identical.
- **Result** (measured; release, `check --no-cache --timings=all`,
  `STITCHWORT_JOBS=2`, `nice -n 15`, before and after interleaved, two runs
  each, load about 8; "before" is the lane's base commit built in scratch,
  since main's release binary predated SW-7008's merge and did 9% more
  extensions on the `if` probe):

| probe | user CPU before | after | kernel ms before | after | instructions before | after | peak memory before | after | values copied before | after |
|---|---|---|---|---|---|---|---|---|---|---|
| `if` chain depth 400 | 25.08, 25.04 s | 17.23, 17.23 s | 22,200, 22,183 | 14,585, 14,548 | 246.8, 247.1 G | 194.8, 194.8 G | 1,395, 1,264 MB | 1,382, 1,400 MB | 740,263,250 | 39,541,362 |
| 400 constructors × 3 fields | 15.17, 15.11 s | 10.27, 10.50 s | 8,229, 8,272 | 3,713, 3,905 | 150.2, 150.1 G | 114.2, 114.2 G | 483, 473 MB | 477, 470 MB | 564,844,995 | 45,140,163 |

  Depth 400 is 31% less CPU (the prediction's 29%, from a baseline that
  SW-7121 and SW-7008 had since moved from 29.7 s to 25.1 s) and 0.243 µs
  to 0.167 µs a step; deriving is 31% less (predicted 16 to 26%), its
  kernel time more than halved. Values copied fell 94.7% and 92.0%. Peak
  memory did not fall as the note guessed: unchanged within the runs'
  spread.
- **Identical.** Steps, nodes, read-backs and frames of every declaration
  (2,050 rows of `--timings=all`, the library's included) are the same
  before and after on both probes and at depth 100 (the tables diffed with
  the times stripped): `Probe.f (equations)` 103,123,266 steps, `N400.Node`
  85,064,452. So are the counters' extensions: the same number at every
  length, and the same share of them unshared (6,964,670 and 28.6% at depth
  400; 4,229,528 and 57.6% for deriving). The `hash_stability` and
  `pinned_hashes` tests pass with no snapshot changed.
- **Ordinary code** (instructions retired, `check --no-cache --exact`, two
  runs each, measured): `Aoc.Year2026.Day07` 101.5, 101.4 G to 100.0,
  100.1 G (−1.4%); `Fmt.BlankProofs` in tools/fmt 166.8, 166.8 G to 163.5,
  163.3 G (−2.0%). Not slower: the review's risk (73% of extensions are of
  0 to 3 values, which now carry a spine pointer and a compare) didn't
  show.
- **Checked by** a model test against a plain list at every length to 100
  and each side of every block boundary to 1,056, random histories of
  extend, prefix, copy, rebuild and drop, reference-count tests (blocks
  shared; every value released once, through the bounded free too), and
  one run of the soundness examples and the depth-100 probe with the
  `env-shadow` feature, under which every environment carries a flat copy
  and every variable read is compared with it.
- **Left.** Stage 3 (the checker's `Slots` on `Env`, about 6% more at
  depth 400). `enter_run` and a case tree's environment still copy the
  whole environment into a `Vec` (`to_vec`). The search test
  `a_long_chain_of_arrows_is_searched_promptly` bounds values copied by
  multiples of n²/2, which the linear copying now passes by a wide margin,
  so it no longer guards much (filed as a finding).

### SW-7299: derived field readers `T.%C%k%at` and `T.%C%pack` are casts of one shared getter; 400 constructors × 3 fields: nodes 8.26 M to 1.87 M, steps 140 M to 85 M, 18.7 s to 14.9 s (prediction 6.5 s missed)
### SW-7083: a run of `let`s is counted and substituted in one pass in the JS backend; `build --js` of 4,000 single-use `let`s from 5.55 s to 26 ms of generation, output byte-identical

- **Problem.** `Gen::inline_let` decided each `let` with `single_use` (a walk
  over the rest of the term) and substituted it with `Term::instantiate` (a
  rebuild of the rest): two passes over the body per `let`, n²/2 for a block of
  n. Reproduced on main (`build --js --no-cache --timings`, `STITCHWORT_JOBS=2`,
  the SW-7296 probe with `export def`, one run each): JS generation 0.33 s at
  1,000 `let`s, 1.41 s at 2,000, 5.55 s at 4,000, against 0.55 to 0.62 s to
  check: 90% of the 4,000 build.
- **Change.** `Gen::let_chain` takes the whole run of leading `let`s. Whether
  `xi` is used once depends only on the later values and the tail as
  written (the earlier values never mention it), so one walk counts every
  variable's uses (`count_uses`, the old `single_use`'s rules, for all the
  run's variables at once), and one `map_vars_with` per value and for the tail
  substitutes the replaced ones, sharing each substituted value
  (`Rc`) instead of copying it. Callers (`function_statements`,
  `Gen::expr`) write the kept `let`s in order, as before.
- **Prediction.** Linear: under 50 ms at 4,000 (the stop rule: under 50% off
  at 3,000).
- **Result** (release, one run each, machine busy): 4.2 ms, 9.8 ms and 26 ms
  of generation at 1,000, 2,000 and 4,000 `let`s (0.33 s, 1.41 s, 5.55 s
  before): 210× at 4,000. The generated JS is byte-identical for the three
  probes and for all 61 `examples/extract` snapshots
  (`extract::generated_code_is_stable`). A test counts the terms visited
  (`stitchwort_js::SUBSTITUTED`): four times the `let`s, under six times the
  work.
- **One difference in principle.** The old code decided each `let` after the
  earlier ones were substituted, so a variable passed to a definition that
  an earlier `let` had made the head of a call, in an argument that
  definition erases, no longer counted. Now it still counts, so a `let`
  may be kept (a `const`) where it used to be replaced. That is correct and
  slightly slower code; no example differs.
- **Probe** (zsh, `N` = 1000, 2000, 4000): `mkdir -p lN && printf 'sources: [.]\n' > lN/stitchwort.yaml && { printf 'namespace LN\n\nexport def f (a: Text): Text :=\n  let x0 := a\n'; for ((i=1;i<=N;i++)); do printf '  let x%d := x%d ++ "a"\n' $i $((i-1)); done; printf '  x%d\n' N; } > lN/LN.sw`,
  then `cd lN && STITCHWORT_JOBS=2 stitchwort build --js --no-cache --timings -o out LN`.

### SW-7272: tables of direct entries twin no continuations, and borrowing keeps sparse states; twins' code on 2021-11 10.9 k to 2.2 k IR nodes, peak 1.0 MB to 637 kB (2020-19 3.8 to 3.3 MB); native expressions −1.5%, scan −3.8%

- **Problem.** SW-7285: each `T.%C%k%at` matched on every constructor and
  refuted the n-1 others, so 3n declarations of n arms of 14 nodes: n²
  nodes, 82% of `==`'s at 200 constructors.
- **Change.** Stage 1 of docs/proposals/derived-linear.md (option 4.3),
  in `derive.rs`: a field family `T.%F t k` (a type, by `NumCase` on the
  tag and then the field number) and one getter `T.%get k s : T.%F (T.%tag
  s) k` (one `case` on `s`, a `NumCase` on `k` in each branch). Each data
  field's `at` is `J (y _ => T.%F y k) (T.%get k s) h`, nothing refuted;
  `%pack` is `%packSel default r (T.%tag r) byComputing`, a one-arm
  `NumCase` on the tag pairing up the casts. Every derived declaration's
  type is unchanged (printed types of all 72 shared declarations of a
  probe with parameters, a container, and one and two proof fields,
  identical before and after). Kept as they were: proof fields' `at`s (no
  `%PF`/`%getP` yet), fields above `Type`, and the field accessors `%C%k`
  (below).
- **`%C%k` stays a full match.** Built first as a cast plus a one-arm
  `%C%k%sel`, as the note proposed: a run of derived `==` and `<` (20
  constructors, 400,000 pairs compared, `run --machine --profile`) went
  from 0.67 s to 1.25 s (1.84x), and the checker's steps for `countEq
  (build 200) (build 200) = 400` by computing from 1.43 M to 2.17 M
  (1.52x): every field of the second value is read through `%C%k`, which
  became `tag`, a `NumCase`, a cast and `get`'s `case` and `NumCase`. Over
  the note's 1.5x bar, so `%C%k` is a `case` again (one node an arm, 3n²
  nodes); run time and those steps are back to the same as before (0.66 s,
  1,425,061 steps exactly). JS output for `examples/extract/derive-ord.sw` is
  byte-identical.
- **Result** (release, `check --no-cache --timings=all`, `STITCHWORT_JOBS=2`,
  the `NAME` row, one run each, before and after back to back, load 5 to 8):

| constructors × 3 fields | nodes before | after | steps before | after | kernel ms before | after | wall s before | after |
|---|---|---|---|---|---|---|---|---|
| 100 | 687 K | 320 K | 18.4 M | 15.9 M | 603 | 424 | 2.5 | 2.4 |
| 200 | 2,291 K | 737 K | 47.8 M | 35.3 M | 2,400 | 1,613 | 5.8 | 5.0 |
| 400 | 8,257 K | 1,869 K | 140.1 M | 85.1 M | 11,631 | 8,136 | 18.7 | 14.9 |

  Nodes fit 2,860 n + 4.5 n² (the n² is `%C%k`'s 3 and the 1.5 that `<`
  adds, stage 2 of the note); the predicted 1.0 M at 400 assumed `%C%k`
  linear too. The prediction for time missed: kernel time per M steps
  stayed at about 95 ms at 400 (the note assumed it falls with the node
  count, to 35), and elaboration (6.0 s) barely moved, so 14.9 s against
  the predicted 6.5 s. A sample of the 400 check (after) has
  `value::enter`'s copy of the environment (`Rc<[Value]>::from_iter`) as
  the top self time, 17% of the busy thread; not looked into here.
- **Guard.** `derive_cost::derived_nodes_grow_linearly_with_constructors`
  (50 and 100 constructors × 3): 149,752 and 320,402 nodes now (2.14x,
  bound 2.2x; under 350 K); before, 230,511 and 687,211 (2.98x), failing
  both bounds.
- **Probes** (generated into scratch at run time, zsh, with `N` set to 100,
  200 or 400), then `cd n$N && STITCHWORT_JOBS=2 stitchwort check --no-cache
  --timings=all`:

  ```
  mkdir -p n$N && printf 'sources: [.]\n' > n$N/stitchwort.yaml && { printf 'namespace N%d\n\ntype Node =\n' $N; for ((i=0;i<N;i++)); do printf '  | K%d (a: Nat) (b: Text) (c: List Node)\n' $i; done; } > n$N/N$N.sw
  ```

  The run-time probe is the same type with 20 constructors, `build n`
  making `2n` values and `countEq` adding up `x == y` and `x < y` over two
  such lists, run on `build 200000`.
### SW-7272: tables of direct entries twin no continuations, and borrowing keeps sparse states; twins' code on 2021-11 10.9 k to 2.2 k IR nodes, peak 1.0 MB to 637 kB (2020-19 3.8 to 3.3 MB); native expressions −1.5%, scan −3.8%

- **Problem.** After SW-7298, handler removal still raised
  `run-machine-aoc-2021-11`'s peak heap from 379 kB (handlers off) to
  1.0 MB, and 2020-19's from 3.0 to 3.8 MB: the twins nearly tripled the
  code image.
- **Profile (measured).** `STITCHWORT_DIRECT_SIZES` (new: each twin's size
  in IR nodes and whether anything but a table reaches it). 2021-11: the
  program's own code 7,666 nodes; twins something calls, 10 of 1,385
  nodes; twins only a table of direct entries reaches, 62 of 9,517 nodes
  (87% of the twins' code). Counting entries at run time (a temporary
  probe in `entry`), 61 of those 62 were never entered (the one entered:
  `parseCavern`'s λ103); on 2020-19, 146 of 155 (13,972 of 15,282 nodes).
  Most were the lowered program's bind continuations (`Std.Nat.add.λ…`,
  named after the first global because only other lambdas build them): a
  table asks for a twin of every lambda of the arity that may give a
  computation, but a continuation is never a value an `apply` meets.
  Second, the peak was not the image but the compile: split with a probe,
  2021-11's peak (916 kB once the tables were cut) was in
  `borrow::rewrite`, which kept a whole register state (8 bytes a
  register) for every instruction of a lending body: 430 instructions ×
  75 registers, about 260 kB for one twin. Third, `code::compile` grew
  its vector of bodies by doubling (536 bodies, room for 1,024).
- **Change.** (1) A table lists only lambdas whose closures may be applied
  as values (`applied_as_values`): a closure built only as a bind's or an
  operation's continuation, as what an `apply` applies, or as a fold's
  clause gets no direct entry. A lookup that misses still runs the
  residual fold, so nothing is refused. (2) `borrow::rewrite` keeps, per
  instruction, only the registers lent or plain (all it asks of a state).
  (3) The vector of bodies is sized up front.
- **Predicted.** (1) alone: twins' code on 2021-11 from 10.9 k to about
  2.5 k nodes, peak about 0.5 MB, machine instructions unchanged.
- **Result (measured, `stitchwort-bench --no-time`).** 2021-11: twins
  10.9 k to 2.2 k nodes (−79%); 72 to 15 twins with code; image 24.5 k
  to 13.2 k instructions. Peak 1.0 MB to 916 kB with (1) alone (the
  prediction missed: the compile's transient was the peak), 637 kB with
  all three; handlers off 379 to 378 kB. 2020-19: twins 18.5 k to 6.5 k
  nodes; peak 3.8 to 3.3 MB (its peak is the run's, image included);
  handlers off 3.0 to 2.9 MB. Allocations 1,860,441 to 1,813,736 and
  1,700,200 to 1,641,321. Machine instructions 134,852,855 to 134,852,785
  and 104,400,908 to 104,401,816 (+0.0009%: twins no table lists any
  more may now borrow); answers unchanged; the lookups that miss are the
  same (one lambda on 2020-19). Native (instructions retired, base
  `bf7ed35b49` against the lane, own cache folder each, warmed, 3
  interleaved rounds, medians, outputs identical): expressions ×180
  58.26 G to 57.40 G (−1.5%), scan ×200 55.33 G to 53.23 G (−3.8%);
  bodies compiled natively 405 to 284 and 525 to 288 (native code size
  9.3 k to 5.2 k and 19.5 k to 6.6 k bytecode instructions,
  `STITCHWORT_NATIVE_SIZES`). The speed-up is likely twins that were
  listed in a table (so their parameters were owned, `ValueUse`) now
  borrowing, e.g. `Std.List.find[Ops][Total][handled]`; not profiled.
- **Left.** 2020-19 still has 18 table twins never entered (about 1.9 k
  nodes): parser closures passed as values that this input never applies
  under the handler; telling those apart needs a flow analysis. The rest
  of 2021-11's gap (637 against 378 kB) is the called twins and the
  image's 24-byte instructions. SW-7257's reassociation growth (the
  ticket's first part) is not addressed here.

### SW-7298: the machine's image keeps no unused room, one copy of each text and no code for unreachable twins; peak heap with handler removal on 2021-11 1.5 MB to 1.0 MB, 2020-19 4.5 MB to 3.8 MB (not back to handlers-off)

- **Problem.** With handler removal (SW-7250) on, `run-machine-aoc-2021-11`'s
  peak heap went from 469 kB (`STITCHWORT_DIRECT_HANDLERS=0`) to 1.5 MB and
  2020-19's from 3.1 to 4.5 MB.
- **Cause (measured).** Not the run: the bench's measured part includes
  `code::compile`, the bytecode image built at the start of every run and
  kept to its end. Compiled on its own, 2021-11's image peaked at 443 kB
  with 49 k allocations handlers off and 1.48 MB with 141 k on; the run's
  own allocations were 7 k fewer on, and `--profile` shows no array copies.
  So hypotheses (a) and (b) (an extra reference to the state, garbage kept
  alive by slots) were ruled out. The image grew because the twins tripled
  the code: 99 twins of 12.0 k IR nodes beside 7.7 k nodes of the program's
  own (2020-19: 199 twins, 20.4 k nodes beside 9 k), 25.4 k instructions
  against 7.3 k. With entries off (`STITCHWORT_DIRECT_ENTRY=0`) 2021-11 had
  14 twins: 85 come from the tables of direct entries, which ask for a twin
  of every lambda of the arity that may give a computation. Three wastes
  on top: (1) each body's `instrs` and `ops` vectors kept the room they
  grew into (875 kB of capacity for 610 kB of instructions); (2) every
  lookup carried its own copy of the table's index text (61 copies, 39 kB
  on 2021-11; 91 copies of 2 kB on 2020-19); (3) twins a table asked for
  but left out (not wholly direct), which nothing calls, were compiled
  (26 twins, 1.0 k nodes on 2021-11; 19 and 1.7 k on 2020-19).
- **Change.** `code::compile` shrinks each kept body's vectors when it is
  compiled (so the room isn't held while the rest compile either) and
  again after borrowing; text literals are pooled by content; the direct
  pass gives every twin nothing reaches an `Unreachable` body
  (`empty_unused_twins`), keeping global numbers.
- **Result (measured, `stitchwort-bench --no-time`).** Handlers on: 2021-11
  1.5 MB to 1.0 MB, 1,867,246 to 1,860,441 allocations; 2020-19 4.5 MB to
  3.8 MB, 1,711,718 to 1,700,200. Handlers off: 2021-11 469 kB to 379 kB,
  2020-19 3.1 to 3.0 MB. Machine instructions and answers unchanged. Guard
  (native, instructions retired, base `fcbf601151` against the lane, one
  cache folder per binary, warmed, 3 interleaved rounds, medians):
  expressions ×180 58.24 G to 58.03 G (−0.4%), scan ×200 55.13 G to
  55.05 G (−0.1%), within noise.
- **Left.** The rest of the gap is the twins' code itself: 2021-11's image
  still holds 24.5 k instructions (879 kB) against 7.3 k (308 kB) handlers
  off, at 24 bytes an instruction. Ways to close it, not tried here:
  compile a body when it is first entered rather than all at the start;
  ask a table for twins only of lambdas whose closures can reach a lookup
  of that convention; a smaller budget for twins entered only from a
  table; a smaller `Instr`.

### SW-7296: the shadow lint finds the enclosing binding of a name through a name index; 8,000 `let`s from 196 ms to 87 ms to elaborate, steps unchanged

- **Problem.** `lint_shadow`'s `Scopes::find` walked every enclosing binding
  for each new binding (83 of about 400 elaborating samples at l8000 after
  SW-7278): n²/2 name comparisons for a block of n lets.
- **Change.** `Scopes` keeps, per name, the indices of its bindings. Scopes
  here form a tree (a scope is a node, not a stack top), so a candidate must
  be an ancestor of the scope asked about: each binding has a depth and a
  skew-binary jump pointer, which finds the ancestor at a given depth in
  O(log n). `find` takes the newest candidate that is an ancestor, which is
  the nearest. A name with no earlier binding (the common case) costs one
  hash lookup. Hints are unchanged; a unit test
  (`lint_shadow::tests::index_agrees_with_walk`) compares it with the old walk
  on random trees.
- **Prediction.** The walk was about 20% of elaboration at l8000; removing
  most of it: 15 to 20% faster (the stop rule was under 10%).
- **Result** (release, `check --no-cache --timings=all`, `STITCHWORT_JOBS=2`,
  `L<n>.f`'s elaboration ms, one run each, machine busy, so about 10% noise;
  steps, nodes and kernel time unchanged):

| probe | before | after | steps |
|---|---|---|---|
| l2000 | 23.9 | 15.3 | 68,129 |
| l4000 | 62.0 | 34.7 | 132,129 |
| l8000 | 195.5 | 87.2 | 260,129 |

  Faster than predicted (55% at l8000): the walk touched a cold 8,000-entry
  chain per binding, costing more than its share of samples suggested.
- **Probes** (generated into scratch at run time; `N` is 2000, 4000 or 8000):
  `mkdir -p lN && printf 'sources: [.]\n' > lN/stitchwort.yaml && { printf 'namespace LN\n\ndef f (a: Text): Text :=\n  let x0 := a\n'; for ((i=1;i<=N;i++)); do printf '  let x%d := x%d ++ "a"\n' $i $((i-1)); done; printf '  x%d\n' N; } > lN/LN.sw`
  (zsh), then `cd lN && STITCHWORT_JOBS=2 stitchwort check --no-cache --timings=all`.
### SW-7297: the variables that may hold a dictionary are kept per context; 8,000 `let`s with `+` from 0.49 s to 0.18 s to elaborate, steps unchanged

- **Problem.** For every interface method use (each `+`, to decide
  whether a local `Add` dictionary is in scope), `interfaces::locals` forced
  the type of every variable in scope: n²/2 for a block of n `let`s.
  `sample` of k8000 after SW-7278: `interfaces::locals` under
  `local_dictionary` 234 samples, the top item.
- **Change.** `Ctx` keeps a `DictionaryScan`: how many variables it has
  classified, and which of those may hold a dictionary. A variable is
  left out only if its type, as the value stored, is a data type that
  isn't an interface, a function type, a sort, an equation or a neutral
  stuck on a variable: `force` returns each of those as it is, whatever
  metavariables are solved later, and the interface table can't change
  while a `Ctx` borrows the elaborator. Everything else (a metavariable,
  a glued call, an interface) stays in and is looked at as before. Pushes
  are classified on the next lookup; `reset` cuts the scan to its level;
  every other change of `types` (a case split's narrowing, `set_type`,
  `restore_values`) drops it. So `locals` visits the same candidates in
  the same order, and skips only `force` calls that returned their
  argument. A debug assertion checks the left-out types still qualify; a
  driver test (`interfaces::a_local_dictionary_is_found_after_its_type_changes`)
  pins a variable typed by a metavariable solved later, one refined by a
  `match`, and a level reused by a sibling lambda.
- **Prediction:** the 234 samples of about 500 gone: k8000 about 45%
  faster, l8000 (no interface method) unchanged. **Outcome:** better
  than predicted, 63% (the walk also touched every slot's cold `Rc`).

Probes as SW-7133's, generated into scratch (`k`: `def f (m: Nat): Nat`,
`let xi := x(i-1) + 1`). Release `check --no-cache --timings=all`,
`STITCHWORT_JOBS=2`, `f`'s elaboration ms (measured, best of two warm runs
each, interleaved, load 7-12); steps, nodes, kernel time and the whole
output identical:

| probe | before | after | steps |
|---|---|---|---|
| k2000 | 40.0 | 20.3 | 60,807 |
| k4000 | 135.2 | 58.1 | 120,807 |
| k8000 | 489.1 | 183.1 | 240,807 |
| l8000 | 183.1 | 180.5 | 260,129 |

k growth from 2000 to 8000: n^1.82 before, n^1.65 after, now level with
`l`, whose remaining items are SW-7278's (`Slots::shared` in the kernel,
the shadow lint, fixed by SW-7296 on its branch).

### SW-7278: the checker evaluates a small term in only the innermost slots it reads; 8,000 `let`s from 0.48 s to 0.19 s to elaborate, steps unchanged

- **Problem.** `eval` copies the environment slice it's given into a new
  shared one, and the checker passed it the whole context: a `let` block
  of n lines copied (and later freed) n²/2 values in `Ctx::define`.
  `sample` of l8000 on the base binary (about 740 working samples, the
  rest the main thread waiting): `eval` under `Ctx::define` 236 in all,
  plus about 110 freeing the copies.
- **Change** (elaborator only; the kernel and its `Env` are untouched).
  `Ctx::eval` and `Ctx::define` pass `eval` just the innermost slots a
  term reads, when the context has more than 32 slots and the term is
  small (at most 256 nodes) and made only of forms whose evaluation reads
  the environment by index and keeps none of it (variables, globals,
  metavariables, literals, applications, constructors, types, equations,
  projections, annotations, locations). Binders (a closure keeps its
  environment, and walks such as `unknowns_met` look inside it), cases
  (their trees compute levels from the environment's length), `J` and
  quotient forms (a stuck one keeps its environment) get the whole
  context as before. So the values computed are the same values.
- **Prediction:** the define item gone from the profile, l8000 elaboration
  from about 480 ms to 200-250 ms, growth still above linear (the
  kernel's `Slots::shared` copy, SW-7118, and the shadow lint stay).
  **Outcome:** met: `eval` is gone from the profile; l8000 481 → 188 ms.

Probes as SW-7133's (`l`: `let xi := x(i-1) ++ "a"` on `Text`; `k`: `let xi
:= x(i-1) + 1` on `Nat`), generated into scratch at run time. Release
`check --no-cache --timings=all`, `STITCHWORT_JOBS=2`, `Probe.f`'s
elaboration ms (measured, one run each, machine shared with other lanes);
steps, nodes, kernel time and the whole output identical before and after:

| probe | before | after | steps |
|---|---|---|---|
| l2000 | 38.1 | 21.8 | 68,129 |
| l4000 | 128.7 | 60.8 | 132,129 |
| l8000 | 480.9 | 187.6 | 260,129 |
| k8000 | 788.6 | 499.5 | 240,807 |

Growth from l2000 to l8000: n^1.83 before, n^1.55 after. Kernel time on the
same probes is 15 → 56 → 210 ms (n^1.9), unchanged: `check_let_value`'s
`Slots::shared` rebuilds a shared copy per `let` (SW-7118). `sample` after:
l8000 `Slots::shared` 121 (kernel), `lint_shadow::bind_exempt` 83 (the
shadow lint's scope lookup walks every enclosing name per `let`),
`used_owning_lets` 24; k8000 adds `interfaces::locals` 234 (every local's
type forced for each `+`). Left as findings.

### SW-6725: native code reads a global from the run's cache with no call (octopus −9.5%, the others −1.5 to −3%)

- **Profile first** (`STITCHWORT_NATIVE_PC_MAP` + `task perf:native-annotate`,
  `sample` of a window after the compile; one run each, so a few hundred
  samples in the bodies). Octopus: `sw_global` 3.2% and `function_value`
  2.1% of all self samples, plus the `Global` instruction's own code
  (clone, store) about 4% in `Std.Nat.sumFrom[..][sum]`, which reads a global
  at every step: about 9% together, matching the 8% measured months ago.
  Bridge and expressions: no `sw_global` among the top outside functions,
  under 0.5% (expressions' `Global` instructions 0.1% each). The read matters
  where an inner loop reads a global, not generally.
- **Change.** `Gen::global` loads the global's slot from the run's cache
  directly (`Context::globals`, the cache's address, set when the context is
  made) and, when the slot isn't empty, takes the count inline as a clone from
  memory does (`clone_from`); the call to `sw_global`, and a constant's
  first computation, are on a cold block for an empty slot, as before, so the
  order of initialisation and any error are unchanged. An empty slot is
  recognised by `Option<Value>`'s niche tag (255), which Rust doesn't promise:
  the layout probe (`probe_layout`) checks it and refuses native code if it
  differs.
- **Results** (`task bench:instructions -- --runs 3`, native instructions
  retired, median, same commit before and after; outputs checked against
  `expected.txt`):

  | program | before | after | change |
  |---|---|---|---|
  | octopus | 10.18 G | 9.21 G | −9.5% |
  | bridge | 25.89 G | 25.51 G | −1.5% |
  | expressions | 58.25 G | 56.68 G | −2.7% |
  | scan | 54.40 G | 52.76 G | −3.0% |

  Prediction was octopus −3 to −8% and the rest smaller: octopus came out
  better, the others as predicted. Measured. The other core programs weren't
  run.
- **Test.** `partial_direct::a_global_read_calls_the_runtime_only_for_the_first_use`:
  no hot-path call with `sw_global`'s signature in a program whose function
  reads a constant (fails before: the call is on the hot path).

### SW-7079: profile of `deriving` on a type with 100, 200 and 400 constructors: no single hotspot, time and terms grow about n^1.7 (no fix; stopped by the stop rule)

- **Probe.** Generated at run time: `type Node` of N constructors, each
  `Kn (a: Nat) (b: Text)` ("two fields") or `Kn (a: Nat) (b: Text) (c: List
  Node)` ("three fields", the shape of `derive_cost.rs`'s second case). Every
  deriver that applies by default runs (`==`, `<`, `${…}`, finiteness, …).
  Release `check --no-cache --timings=all`, `STITCHWORT_JOBS=2`, one run
  each, machine otherwise quiet (steps and nodes are exact):

  | constructors | fields | wall s | elab ms | kernel ms | steps | nodes | kernel ms per M steps |
  |---|---|---|---|---|---|---|---|
  | 100 | 2 | 2.2 | 621 | 273 | 9.2 M | 0.44 M | 30 |
  | 200 | 2 | 3.2 | 1,457 | 935 | 23.3 M | 1.46 M | 40 |
  | 400 | 2 | 7.4 | 3,526 | 3,046 | 66.6 M | 5.24 M | 46 |
  | 100 | 3 | 2.4 | 1,123 | 608 | 18.4 M | 0.69 M | 33 |
  | 200 | 3 | 5.9 | 2,651 | 2,456 | 47.8 M | 2.29 M | 51 |
  | 400 | 3 | 18.5 | 5,997 | 11,657 | 139.9 M | 8.26 M | 83 |

  The ticket's 3 s / 12 s / over 58 s (from SW-1929, on the type's own
  budget before each deriver got its own) is not reproduced: the same sizes
  now take 2.4 / 5.9 / 18.5 s. The two-field type already meets the
  prediction (400 constructors under 10 s); the three-field one does not.
- **Growth.** Steps grow about n^1.4 (2.6x, then 2.9x per doubling), nodes
  about n^1.7 (3.3x, 3.6x), and the kernel's time per step rises with the
  node count (30 to 83 ms per M steps), so kernel time grows about n^2.2
  (4.0x, 4.7x). Nodes per constructor go from 6.9 K to 20.7 K: some
  derived term is bigger than linear in the constructors.
- **Profile.** `sample` of the 400 three-field run (12 s, the busy thread:
  6.5 K samples): flat. Self time is the evaluator (`run_on` 8%, `Rc<[Value]>`
  construction in `enter` 7%, `mi_free`/`mi_malloc` 10%, `Term` drop 3%,
  `quote_as_until`/`visit` 6%, `for_each_child` from `uses_parameter` and
  `mentions` 4%): no function over 8%. By phase, under `data_group`: `==`'s
  derivation 29% (`derive_data_eq`, `derive_rebuild` 27%), the kernel's
  `define_group` 25%, `lifted_body` of the other derivers 19%, `zonk_changed`
  10%.
- **Not done, why.** Stop rule: no top item that a contained change fixes;
  the time is spread over evaluation and term construction of several
  derivers whose output is larger than linear. Finding for a follow-up:
  measure the nodes of each derived declaration at 100 and 200 constructors
  (a per-deriver run with the others off) to find which term grows n^1.7,
  then change how that deriver builds it.

### SW-7285: which derived declaration grows n^1.7 with constructors: the `%K%k%at` accessors, n² nodes by construction (no fix; needs a design change)

- **Probe.** SW-7079's three-field `type Node` (`K (a: Nat) (b: Text) (c:
  List Node)`), 100 and 200 constructors, release `check --no-cache
  --timings=3`, `STITCHWORT_JOBS=2`. One deriver at a time came from a
  temporary switch in `Elaborator::derived` (a substring of the deriver's
  label; not kept), and each declaration's body size from a temporary
  print in the kernel's `define_group` (not kept). Nodes are the namespace
  row's "nodes" column (every declaration made), exact:

  | derivers on | nodes at 100 | nodes at 200 | growth | decls at 100 / 200 |
  |---|---|---|---|---|
  | none (the type alone) | 716 | 1,416 | 2.0x | 4 / 4 |
  | `${…}` only | 5,687 | 11,287 | 2.0x | 10 / 10 |
  | finiteness only, index only | 716 | 1,416 | 2.0x (they derive nothing for this type) | 4 / 4 |
  | `==` only | 528,200 | 1,934,700 | 3.66x | 833 / 1,633 |
  | `<` only | 558,796 | 1,975,696 | 3.54x | 630 / 1,230 |
  | all | 687,211 | 2,290,611 | 3.33x | 972 / 1,872 |

  `==` and `<` share the rebuild helpers (`derive_rebuild`), so together
  they cost far less than the sum.
- **Culprit.** By declaration, `==` only (body nodes, summed per family):

  | family | count at 100 / 200 | nodes at 100 | nodes at 200 | growth |
  |---|---|---|---|---|
  | `T.%C%k%at` (`derive_at_in`) | 300 / 600 | 397,200 | 1,594,400 | 4.0x |
  | `T.%C%k` (field accessors) | 300 / 600 | 30,900 | 121,800 | 3.9x |
  | `T.%C%pack` | 100 / 200 | 10,700 | 41,400 | 3.9x |
  | `T.%sameIff` | 1 | 68,303 | 136,603 | 2.0x |
  | `T.%same` | 1 | 9,103 | 18,203 | 2.0x |
  | `T.%view`, `%unpack`, rest | | about 3,000 | about 6,000 | 2.0x |

  The `at` accessors are 58% of all nodes at 100 and 82% of `==`'s at 200
  (the checker's cost follows the nodes: kernel ms 324 → 1,165 for `==`).
  Each `%C%k%at s h` is a `Case` on `s` with one arm for every
  constructor, and each of the n-1 arms that isn't `C` is a refutation
  `absurd {A} (Nat.equalFalse other c refl h)`: about 14 nodes. There are
  one `at` per field of every constructor, so 3n declarations of n arms
  each: n² by construction, 13.9 nodes per (constructor, constructor,
  field) at both sizes. The accessors `%C%k` and `%C%pack` are the same
  shape with 3-node arms. Steps stay about n^1.4 because only the arm
  matching the value is run; the nodes are the kernel's checking and
  hashing cost, and elaboration's zonk and `define_group` over them.
- **Not done, why.** Every contained change leaves it n² in nodes: a
  smaller arm (a shared helper for the refutation) saves about a third of
  the nodes; one tuple-valued `at` per constructor (through `%pack`'s
  `Pair` type, where no field depends on an earlier one) saves up to the
  number of fields, with the refutation arms then carrying the tuple type.
  Neither reaches the prediction (18.5 s to under 8 s). A linear form needs
  one shared case tree per type that every `at` reads, with the refutation
  once, which changes what the derived declarations are (the statement of
  `etaAt`, `view` and the proofs that use them), so it is a design change:
  filed as a follow-up.

### SW-7282: profile of a numeral `let` every ten lines: the time is the `let` zonk's in-context evaluation, which runs to its 100,000-step cap at each `let` (no fix yet; stopped by the stop rule)

- **Probe.** SW-7134's: a chain `let xI := x(I-1) ++ "a"` with `let nI := 3`
  every ten lines (generated at run time), release `check --no-cache
  --timings=all`, `STITCHWORT_JOBS=2`, `Probe.f`, one run each (steps are
  exact, the times are on a loaded machine):

  | lines | numerals | elab ms | steps | steps per numeral | steps per line |
  |---|---|---|---|---|---|
  | 500 | 50 | 2,689 | 36.7 M | 735 K | 73 K |
  | 1,000 | 100 | 6,817 | 86.8 M | 868 K | 87 K |
  | 2,000 | 200 | 15,594 | 186.9 M | 934 K | 93 K |

  So it is not the queue of waiting numerals: the steps per line rise
  slowly and level off near 100 K, the work limit of `cheaply`
  (`cheap_limits`, 100,000), not with the number of numerals waiting.
- **Profile.** `sample` of the 2,000-line run (8 s, the busy thread: 2.7 K
  samples): 97% under `zonk_let`'s `cheaply` closure that evaluates "the
  value as computed where the enclosing `let`s are their values" (SW-5953,
  `unify/zonk.rs`, `in_context`): 48% in `eval` and its callees (`run_on`,
  `unfold`, `def_call_args`, drops), the rest the closure's own loops.
- **Why.** `zonk_changed` descends only into nodes with a changed
  metavariable below them (`Changing`). With one numeral at the top, only the
  first `let` is on that path, and the zonk is cheap (86 ms at 3,000 lines).
  With a numeral every ten lines, every `let` above the last numeral is on
  it, and each one whose value reads the previous `let` (the chain does)
  evaluates all of the `let`s it transitively reads: a chain of up to `i`
  evaluations, about 90 steps each, so past about 1,000 `let`s each `let`
  uses the whole 100,000 and gives up (`unwrap_or_default`: no in-context
  forms). Work per `let` is bounded, so the total is linear in lines with a
  constant of 90 K steps a line (a plain chain: 0.1 M steps in all at 1,000
  lines).
- **Tried.** Indexing `lets` by slot and the `needed`/`seen` sets by array
  (the closure's own loops, which were quadratic per `let`): elab ms 2,679,
  6,384 and 14,203, steps unchanged. Not kept: 8% is inside the noise, and
  the remaining cost is the evaluation.
- **Not done, why.** Removing the evaluation needs either a cache of each
  slot's evaluated value across the `let`s of one zonk with its cost, so a
  `let` whose chain would exceed the cap still gives up exactly as now
  (otherwise the cap's exhaustion, which now yields no folds, would yield
  some and change terms and hashes), or a rule that skips the in-context
  forms when nothing in the body could use them. Neither is a contained
  change; filed as a finding.

### SW-7134: the effects memo's reuse continues across a `let` whose type is still an unsolved metavariable (`let n := 3`); pre-pass steps from quadratic to linear, elaboration time unchanged (the time is elsewhere)

- **Problem.** SW-7126's reuse stopped at any binding that isn't inert by
  type, and `let n := 3` has the type of a waiting numeral (a metavariable
  until the end of the declaration), so the rest of the block was walked
  again after each one.
- **Change.** The type is now let through while it is an unsolved
  metavariable: forced, a metavariable head is no function and no
  computation type, so a walk now answers as for a name that finds nothing.
  That holds only until the metavariable is solved (a numeral at a type with
  a user's `CommutativeRing` instance can be any type), so the memo keeps the
  type in `pending` and each reuse checks every pending type is still
  unsolved or inert (`effects::pending_binding_holds`), else the walk is
  done again, as before. Solving an older metavariable during a walk was
  already covered by the stamp; this covers one made after the walk began.
  The list is cleared when the memo is (a solution taken back).
- **Identical answers.** Shadow mode (`STITCHWORT_SHADOW_MEMO=1`, every
  reused answer worked out again, a difference panics) on the probes below
  and on `Aoc.Year2026.Day03.Proofs`, `Aoc.Year2024.Day13.Proofs` and
  `Aoc.Year2018.Day06.Proofs` (12 namespaces, `--no-cache`): no
  difference.
- **Measured.** Pre-pass steps (`work_counts::walked`, the test
  `nesting::a_numeral_let_does_not_stop_the_walk_being_reused`: a `let n :=
  3` every ten lines of a chain of `Text` lets): 1,000 lines 219,509 before,
  11,409 after; 2,000 lines 859,009 before, 22,809 after (steps per line
  as in SW-7126). Elaboration time did not move, release `check --no-cache
  --timings=all`, `STITCHWORT_JOBS=2`, `Probe.f` elab ms, two runs each,
  before and after: a literal at the top, 3,000 lines 86.5 and 87.9, then
  81.8 and 80.9 (as no literal at all, 79); a literal every ten lines,
  1,000 lines 6,435 and 6,422, then 6,334 and 6,329; 3,000 lines 27,972 and
  29,369, then 28,305 and 27,895. Prediction (pre-pass steps linear again:
  met; time down where the literal sits early: not met, because a single
  literal costs the walk once, a rewalk of the rest, which is already small
  at 3,000 lines).
- **Left.** The literal-every-ten probe takes 86.8 M evaluation steps at
  1,000 lines and 287 M at 3,000 (a plain chain: 0.1 M), unchanged by this
  (the pre-pass was 0.2 M of it at 1,000 lines): its cost is in something else the waiting
  numerals make linear per line (the queue's 100 or 300 waiting numerals, or
  a `let`'s zonk of them). Filed as a finding for a profile.

### SW-7133: a long `let` block's scope-name index is kept as names are added, and `whole_test` asks for a proposition before it walks the results; 8,000 `let`s from 1.94 s to 0.46 s to elaborate, steps unchanged

Probes as SW-7126's `l` (`let xi := x(i-1) ++ "a"`, result `x(n)`) and a Nat
one, `k` (`def f (m: Nat): Nat`, `let xi := x(i-1) + 1`), generated into
scratch at run time. `sample` of l8000 on the base binary (2,475 samples,
825 of them the main thread waiting for the elaborating one): `check::whole_test` 309,
`HashMap::insert` from `Ctx::scope_position` 265 (316 with its hashing),
`eval` under `Ctx::define` 137, then small items.

- `whole_test` is asked about every expression and, for an `if`, `let`,
  `match` or bracket, collected the whole rest of the block's results
  (`results`) before asking whether the expected type was `Prop`: a block of
  n lines walked n²/2 nodes though nothing here is a proposition. It now asks
  `Prop` first (`force` of the expected type; `results` is pure, so nothing
  else moves).
- `scope_position`'s index (SW-2021) was rebuilt from the whole scope at
  every new context identity, so each `let` of a block rebuilt it. It now
  keeps the index and adds the names pushed since it was last used; the
  places that cut the scope or put names anywhere but the end (`reset`,
  `suspend_names`, `restore_names`, `set_written_scope`) drop it.

Release `check --no-cache --timings=all`, `STITCHWORT_JOBS=2`, `Probe.f`'s
elaboration ms (measured, one run each, machine busy; steps and nodes the
same before and after in every row):

| probe | before | after | steps |
|---|---|---|---|
| l1000 | 23.1 | 12.0 | 37,065 |
| l3000 | 207.2 | 74.4 | 101,065 |
| l8000 | 1,937.4 | 460.3 | 261,065 |
| k3000 | 247.3 | 121.5 | 90,777 |
| k8000 | 2,125.9 | 779.6 | 240,777 |

Prediction: l8000 at least 2x faster (met, 4.2x), growth closer to linear
(only partly: l3000 to l8000 went from 9.4x to 6.2x for 2.7x the size; 3x
would be linear). `sample` of l8000 after: `whole_test` and the index are
gone; what is left is `eval` under `Ctx::define` (243 of about 380 elaborating
samples; building each `let`'s `Env` copies the whole environment, in
`stitchwort_core::value::eval`) and `used_owning_lets` (19). `sample` of k8000
adds `interfaces::locals`, under `local_dictionary` (144 of about 880: it
walks every local for each `+`). None is a contained change: the
environment's representation is the kernel's. Left as findings.

### SW-7260: building the bind continuation only in the branches that use it (dropped: no change in instructions)

- **Status:** dropped; no code merged. The patch (about 10 lines in
  `Simp::bind` and one `lower::` test) is not kept.
- **Problem.** SW-7257's rule that takes a bind into the leaves of a
  branching computation binds the continuation to a variable first, so its
  closure is built before the `if` or `match` even in a leaf that inlines
  it (the leaf then never reads it).
- **Change tried.** Where the continuation is a closure whose captures are
  all variables, copy it into each leaf instead of let-binding it: a leaf
  that inlines `Done` beta-reduces it, a leaf that doesn't builds it there.
  Result-preserving. The test (`picks`, a branch of `Counter.bump` or
  `m + 7`) showed `let v2 = λ4[..]` before the `if` without the change and
  none with it, so the mechanism worked.
- **How often it fires** (the rule firing on a closure of variables with
  more than one leaf; counted at lowering, once per site, not per run):
  bridge 10 sites, expressions 6, scan 13, each with at least one leaf
  inlining and at least one not.
- **Measured** (native instructions, medians of 3 after a discarded first
  run, interleaved, each binary with its own `--cache-dir`; output equal to
  `expected.txt` every run):

  | program | before | after | change |
  |---|---:|---:|---:|
  | bridge (Day 7 ×150) | 46.714 G | 46.719 G | +0.01% |
  | expressions (Day 18 ×180) | 145.168 G | 145.160 G | −0.005% |
  | scan (Day 3 ×200) | 159.797 G | 159.801 G | +0.002% |

  The prediction was bridge −1 to −3%; all three are inside the run-to-run
  spread (about 0.03%) and under the 0.5% stop rule. The allocation counts
  were not measured, since the instruction counts show nothing to chase.
- **Why so little** was not investigated: the sites are static counts, so
  they may sit off the hot paths (the hot loops are under handlers, SW-7250's
  cost), or the native code may not pay for the dead closure.

### SW-7265: native code takes a `{Partial}` tick inline (Collatz −23%, at 1.14× its fuel twin)

- **Status:** in review (`crates/native/src/n1.rs`, `Gen::tick`;
  `crates/rt/src/shared.rs`, `Ticks`; `Context::ticks` in
  `crates/rt/src/native_abi.rs`).
- **Profile** (`sample` on Collatz at N = 2,000,000 with SW-7245's
  release binary, its code's addresses from `STITCHWORT_NATIVE_DUMP`):
  13 to 15% of the samples were in `sw_prim` and the `Value` drop it calls
  when it writes its result, all from `%tick()`; the twin's machine code
  around the call (steps written out to the context and read back, the
  argument array, the result register's old value dropped) added more.
  The `[run]` wrapper is entered once per partial loop from outside (once
  in Collatz), so its frame costs nothing measurable. The rest of the gap
  to the fuel twin is the non-tail recursion: the fuel version's
  `collatzSteps` is a loop (`sums`), the twin keeps a frame per level.
  Expressions-partial: its partial code is `lineValue`, `{Fail, Partial}`,
  which has no twin (stage 3), so the profile is the runner and
  allocation, and the tick is a small part.
- **Change.** `%tick()` compiles to: load the run's `Ticks` through the
  context, compare the count with the limit, and if allowed add one and
  set the steps-left register to the step limit (a new stretch), writing
  unit to the result. A tick the limit refuses takes the generic
  `sw_prim` call on a cold path, which refuses it as before. `Ticks::max`
  became a plain `u64` with `u64::MAX` for no limit, so the check is one
  compare.
- **Why results can't change.** The inline path does what `Ticks::take`
  and `sw_prim` did for an allowed tick (count + 1, steps reset, unit);
  the refused tick is the same call. `partial_direct::` (ticks at every
  limit up to one past, natively, against the reference runner and the
  machine) and `tick_counts::` pass; every run below printed the same
  output (md5).
- **Measured** (`stitchwort run --native`, release binaries of
  `969cc68e23` and of the lane copied to scratch, each with its own
  `--cache-dir`, four interleaved rounds, the first dropped, medians of the
  other three, `nice -n 15`; instructions retired from `/usr/bin/time -l`;
  start-up not taken off):

  | program | before | after | change |
  |---|---:|---:|---:|
  | Collatz, N = 300,000 (`CollatzPartial.sw`) | 10.31 G | 7.94 G | −23.0% |
  | expressions-partial, input × 90 | 9.13 G | 8.90 G | −2.5% |
  | expressions (Day 18 ×180) | 147.54 G | 147.55 G | 0.0% |
  | scan (Day 3 ×200) | 161.52 G | 161.56 G | +0.02% |

  The fuel ceilings on the same binary: `CollatzFuel.sw` 6.98 G,
  `expressions-pure.sw` 7.79 G, so both now run at 1.14× (were 1.48× and
  1.17×). The prediction was Collatz toward 7 G: 7.94 G.
- **Not done.** Letting `sums` and `trmc` run on twins (keeping each
  tick before its call) would make Collatz's twin a loop like its fuel
  twin, about the last 1 G. It isn't result-preserving as D3447 means it:
  a runaway non-tail partial recursion (`down n := 1 + down (n + 1)`)
  would run forever, as a partial tail loop does, instead of stopping at
  the depth limit with its note (D4112), and a deep one that finishes
  past the depth limit would then finish. That is a decision for Matt.

### SW-7258: the specialiser follows closures into their lambdas, so an effectful loop's copy for a known function is kept (−23% on the probe, parsers unchanged)

- **Status:** in review (`crates/rt/src/opt.rs`: `Simp::specialise`,
  `copy_for`, `Reads`, `Redirect`, `Own::builds`).
- **Problem** (SW-7256, answer 3). December's specialiser copies a
  recursive function for a known closure argument, but its analyses
  (`calls`, `fixed`, `only_applied`, `redirect`, `Own::builds`) stop at a
  lambda's boundary. In effectful code the recursive call that passes the
  closure on is in a bind's continuation, which captures the closure, so
  `calls` said `each` wasn't recursive, `redirect` left the self-call
  generic, and the copy rebuilt the closure every round, was judged worse
  and was dropped. `Std.Parse.pick` → `NonEmptyList.find` failed the same
  way.
- **Change.** `Simp::specialise` and `copy_for` use `Cx::recursive`,
  which already follows lambdas (SW-253), in place of `calls`.
  `fixed`, `only_applied` and `Own::builds` follow a closure built in the
  body into its lambda, where the parameter is `Captured(j)` for the
  captures that are it (to `LAMBDA_DEPTH` 4). `redirect` is a `Redirect`
  that does the same and, for a lambda that captures all the known
  parameters and calls the function, makes a copy of the lambda without
  those captures: the shapes are put in, its open values are captured
  instead, and its self-calls call the copy. So `λ4[c0, c1 = f](v0) =>
  each(c0, c1)` becomes `λ8[c0](v0) => each[0](c0)`.
- **Why results can't change.** Every one of these checks only decides
  whether a copy is made, and whether a call calls the copy; the copy is
  the original with a known argument substituted, and each lambda copy is
  the original with that same substitution. Nothing about evaluation
  order or values differs. Outputs of every run below matched (md5).
- **Measured** (`stitchwort run --native`, release binaries of `main` at
  `20d0788f52` and of this change copied to scratch, each with its own
  `--cache-dir`, four interleaved rounds, the first dropped, medians of
  the other three; instructions retired from `/usr/bin/time -l`; inputs
  as in `bench/compare/programs.toml`; start-up not taken off, the probe
  has 0.76 G of it).

  | program | before | after | change |
  |---|---:|---:|---:|
  | probe (`spec.sw` `generic`, 2 M rounds) | 9.019 G | 6.935 G | −23.1% |
  | expressions (Day 18 ×180) | 147.63 G | 147.59 G | −0.03% |
  | scan (Day 3 ×200) | 162.87 G | 161.49 G | −0.85% |
  | bridge (Day 7 ×150) | 49.02 G | 49.04 G | +0.04% |

  The prediction was −4 to 5% on the probe (met, far exceeded) and less
  on the parsers (met). The prework measured 8.77 → 8.36 G for a copy
  with `f` known, because that copy still had two binds a round; here
  SW-7257's bind laws then join them (`bind (bind c k1) k2` with a
  `Done` at the end), so the loop becomes the one-bind form (`loopBump`,
  6.67 G). The parsers move little: their hot `pick` and `many` are
  under handlers whose cost is the handler machinery, which is handler
  removal's (SW-7250). Scan's 0.85% is outside the 0.2% spread of a
  session.
- **Not done.** `%applyDirect` (handler removal's stage 5) isn't counted
  by `only_applied` and `exploited`, as the prework says it must be
  later.

---

## 18 Dec 2026

### SW-7250: handler removal, stage 1: state handlers compiled as plain code, with the residual fold as fallback (−63.5% on expressions, −68.7% on scan)

- **Status:** lanes 1 to 3 and a spike, on `lane/SW-7250` (`crates/rt/src/direct/handlers.rs`;
  [../proposals/handler-removal.md](../proposals/handler-removal.md) §2,
  §6 stage 1; D4108, D4112, D4116).
- **Problem.** A parser written with `Std.Parse` spends about 72% of its
  instructions carrying operations to their handler (SW-7241's twins:
  3.59 times on expressions, 3.91 on scan).
- **Change.** A pass after the optimiser: a closed state handler whose
  clauses resume last or never (`Parse.runFrom`'s shape) is a
  *convention*; its handle site becomes a match on `T(c, s)`, the
  computation run directly from state `s`, giving `Done(v, s′)` or
  `Raised(o, s′)`. Known calls go to per-handler twins
  (`f[handled]`, the state their last argument), Tail clauses are inlined
  with their `jump` read as `Done`, Abort clauses are an early `Raised`,
  binds are matches taken at compile time when the first part is
  straight-line, transparent inner handlers (`optionalFrom`, read from
  their fold's `Forwards` table) are a match, and closures or computations
  bound once by a `let` are read through. Everything else is the
  *residual fold*: today's runtime from the current state.
  `STITCHWORT_DIRECT=0` turns the pass off.
- **Measured** (`stitchwort run --native`, main's release binary at
  `c4800c618b` against the lane's, copied to scratch; inputs as in
  `bench/compare/programs.toml`; four interleaved rounds under `nice -n
  15` at load about 20, the first discarded, medians; start-up is three
  lines of Day 18 or the first 200 characters of Day 3, taken off).
  Every run printed the same answers.

  | program | before, net | after, net | change |
  |---|---:|---:|---:|
  | expressions (Day 18 ×180) | 155.2 G | 150.0 G | −3.3% |
  | scan (Day 3 ×200) | 172.6 G | 167.5 G | −3.0% |

  Gross figures 157.65 / 152.41 G and 175.07 / 170.12 G; rounds within
  0.2% of each other.
- **Baseline re-measured.** SW-7241's 78.2 G was expressions ×90; at ×180
  it is now 155.2 G net (SW-7257 moved it about 2%), so stage 1's
  prediction (a third) is **about 52 G** and its stop (two thirds) **about
  103 G**. Lane 1 alone is not gated, as the design says.
- **Why so little.** Both benchmarks reach their parsers as function
  values: Day 18's handle site runs `apply c0(UnitValue)`, the parser
  closure `main` builds, and every combinator calls its parsers the same
  way. Without closures' second entry (`%applyDirect`, §2.6) those calls
  are residual folds, so nearly all parsing still runs on the effect
  runtime: on Day 18 no twin is made at all, and the direct code is the
  `mark`, `note` and `stop` that `whole` and `eachLine` wrap around each
  line. A probe whose parsers are called directly (`fw.sw`: `item` and
  `pair` with `optional`) runs with no residual fold left. The second
  entry is lane 2's, and is where the gain is expected.
- **First try at the second entry: four times slower, so off by
  default.** Lane 1 also built closures' direct entries
  (`%directEntry`, a constant table of lambda twins per arity; on with
  `STITCHWORT_DIRECT_ENTRY=1`). With them on, expressions took **646.2 G**
  gross (two runs, same answers), against 152.4 G off. 82 lambda twins are
  made, but most still hold residual folds (`chainLeft`'s lambda has 50),
  and each one now starts a new handler on every call, where the closure
  called on the effect runtime ran inside the one handler already there.
  Entries pay only for lambdas whose twins are wholly direct; choosing
  those is lane 2's first job.
- **Lane 2: the hot path reached, and slower natively; stopped at
  D4111's bar.** Lane 2 lists only wholly direct twins (a fixed point
  over the twins' calls), calls a bind's continuation through its
  lambda's twin past half the depth limit instead of inlining it (a
  parser's straight line of operations reached the limit and left a
  residual fold, which made `level`'s twin partial), puts row constants
  in first (`NonEmptyList.find[Ops][Total]`, §2.7), and reads a test's
  `apply` where it's used. With entries on, every lookup on Day 18 then
  finds a wholly direct twin (410 hits, no misses, on three lines), and
  on the machine the run is about a fifth faster (0.025 s against
  0.031 s on 60 lines, same call counts; small sample). Natively it is
  slower: same method as above, three rounds, the first discarded, every
  answer the same:

  | program | main, net | entries off (default), net | entries on, net |
  |---|---:|---:|---:|
  | expressions (×180) | 155.3 G | 149.8 G (−3.5%) | 296 G (+91%) |
  | scan (×200) | 172.6 G | 167.6 G (−2.9%) | 170.3 G (−1.3%) |

  Start-up (three lines or 200 characters) is 2.6 G on main and 5.5 G
  (expressions) or 4.3 G (scan) with entries on: the twins take longer
  to compile. The native profile (`--profile`, 600 lines) puts 60% of
  the samples in `level`'s own code: its twin has about 1,500 slots and
  frames of up to 7.7 KB (3.6 KB with entries off), as every inlined
  clause and continuation takes fresh slots. So entries stay off by
  default (`STITCHWORT_DIRECT_ENTRY=1` turns them on) and stage 1 is
  above the stop line (103 G); D4111 says to stop and write up, not
  polish. What would decide whether the design can pay: a second
  optimiser run over the twins (slot reuse, smaller frames) and a look
  at the native code `level`'s twin compiles to, before more coverage.
- **The spike (D4117, Fable): the twins were on native code's slow path
  for large bodies; kept small, expressions is 2.75 times faster than
  main with entries on.**
  [../reviews/SW-7250-native-spike.md](../reviews/SW-7250-native-spike.md).
  - *Problem.* Native code keeps a body's registers in machine registers
    only up to 128 registers and 512 instructions; past either they live
    in a heap array made, erased, walked and freed on every call
    (`n1.rs`, "Large bodies"). The twins inlined every continuation (to
    100 deep, copied into each branch) with fresh slots for each:
    `level`'s had 1,575 registers and 4,064 instructions, 14 hot twins
    were over the line, and 60% of the samples were that array's upkeep.
  - *Change.* Continuations are called, not inlined, past 8 binds deep
    (`OUTLINE`), and a last pass (`slots.rs`) renumbers a body of over
    100 slots by scope, so branches share. `STITCHWORT_NATIVE_SIZES=1`
    lists each body's size and whether it is on a register file.
    Entries still off by default.
  - *Measured* (four interleaved rounds, the first discarded, medians,
    **a cache folder per variant**; same answers everywhere):

    | program | main, net | entries off, net | entries on, net | lane 2's build, entries on |
    |---|---:|---:|---:|---:|
    | expressions (×180) | 153.1 G | 147.3 G (−3.8%) | **55.7 G (−63.6%)** | 256.2 G |
    | scan (×200) | 170.2 G | 164.7 G (−3.2%) | 131.9 G (−22.5%) | 153.2 G |

    Start-up 2.4 G on main, 3.4 G (expressions) with entries on. The
    hand-written twin (SW-7241) at ×180 is 41.1 G. Day 18's bytecode:
    2,340 instructions with entries off, 39,373 with lane 2's twins,
    8,763 now. Scan's `findAllFuel` twin is still over 512 instructions
    and 13% of its samples are still the effect runtime.
  - *The earlier figures above include recompiling.* A project's native
    code cache belongs to one build, so two binaries run in turn in one
    folder each recompile everything on their long run and nothing on
    the start-up run after it. That put about 2 G on ordinary runs and
    40 G on lane 2's entries-on figure (296 G is 256 G of running), and
    explains the 260 G. Measure with `--cache-dir` per binary.
- **Lane 3: a size rule, functions' entries, and entries on by default.**
  - *Size rule.* `OUTLINE` (a continuation called past 8 binds deep) is
    replaced by a budget per twin: `T` counts the body in IR nodes as it
    grows (what it started from, every lambda, clause and constant it
    inlines, 8 for each step it must match on and 25 for each lookup of
    an entry), and once a lambda (a bind's continuation, or one applied)
    would take it past 300, calls the lambda's own twin instead; past half
    the depth limit too. A continuation called that way gets a twin for
    the constructors without fields among its captures, as calls do
    (§2.7). Largest bodies, entries on (`STITCHWORT_NATIVE_SIZES=1`):

    | budget (nodes) | Day 18: largest, total instructions | Day 3: largest, total | bodies on a register file |
    |---:|---:|---:|---:|
    | depth 8 (the spike) | 366, 8,763 | 918, 19,294 | 7 (Day 3) |
    | 150 | 201, 6,981 | 306, 14,398 | 0 |
    | 300 (committed) | 405, 9,185 | 468, 16,635 | 0 |
    | 450 | 570, 10,683 | 664, 18,505 | 10 |

    About 1.5 bytecode instructions per node. 300 keeps every body of
    both benchmarks under 512 instructions and 128 registers; Day 3's
    largest (`findAllFuel`'s twin) is mostly its own code.
  - *Scan's fallback found.* 13% of scan's samples were still the effect
    runtime, and the machine's profile showed why: `Std.Parse.runFrom`'s
    dispatch ran 92,299 times on 20,000 characters, all from
    `findAllFuel`. `findAll instruction` passes a *function* as the
    parser, a `Fun::Global` value, and direct entries only looked up
    closures, so every `parser()` in `findAllFuel` was a residual fold.
    Now the table of entries lists the functions the program uses as
    values as well as the lambdas it makes closures of (the index has a
    second part, by function number), and a lifted constant computation
    (`bumpBy.%match1 = Done(UnitValue)`) is read in place rather than
    folded, when building it calls nothing. On the machine the 20,000
    characters then run with no dispatch call at all (0.262 s to 0.086 s).
    Scan has no residual fold left on its hot path; in D4116's scope.
  - *Tried, not kept:* pushing what follows a step into the arms of a
    `match` that builds it (so no `Done` is built and taken apart):
    expressions 55.7 → 56.0 G, scan 53.2 → 54.0 G, bodies a third larger
    and one past 512 instructions.
  - *Entries on by default* (`STITCHWORT_DIRECT_ENTRY=0` switches them
    off, `STITCHWORT_DIRECT=0` the whole pass), with the native `it`
    binary's `handler_direct::` and `partial_direct::` tests (on, off,
    and the pass off, against the reference runner) and `run_reference`
    on the examples with handlers passing. The heavy differential runs
    over every example and AoC day are Overmind's.
  - *Measured* (four interleaved rounds, the first discarded, medians of
    three, a cache folder per variant; every run printed the same
    answers; the long runs within 0.2% across rounds):

    | program | main `c4800c618b`, net | size rule (entries on) | + functions' entries (the default now) | entries off |
    |---|---:|---:|---:|---:|
    | expressions (×180) | 153.1 G | 54.7 G | **55.8 G (−63.5%)** | 148.2 G (−3.2%) |
    | scan (×200) | 170.1 G | 126.7 G | **53.2 G (−68.7%)** | 165.4 G (−2.8%) |

    Start-up (three lines, 200 characters): main 2.6 G and 2.6 G; now
    3.4 G and 4.4 G, the lowering of the twins. Bytecode with entries on
    against off: Day 18 9,185 instructions against 2,340 (3.9 times),
    Day 3 16,635 against 2,973 (5.6 times), against §4's "a quarter
    more"; the sizes stay under the backend's limits by the budget.
  - *Against the predictions.* Stage 1 predicted expressions at or under
    52 G at ×180: 55.8 G is 2.74 times main against the 2.94 predicted,
    so just short, and under the 103 G stop. Scan is 3.20 times main,
    which is stage 2's prediction (3.26 times) already. The hand twin is
    41.1 G on expressions; the gap (1.36 times) is unchanged by this lane.
### SW-7268: the machine's register stack grows by powers of two; SW-7257's peak-heap rise was its doubling, not liveness

- **Status:** in review (`crates/rt/src/machine.rs`, `grow_regs`).
- **Problem** (SW-7266). After SW-7257's bind reassociation the machine's
  peak heap rose on `run-machine-aoc-2021-15-part1` (8.3 → 9.5 MB) and
  `run-machine-aoc-2024-09` (18.3 → 20.7 MB), only when `main`'s own
  `bind (bind (IO.readAll ()) λ) k` was reassociated.
- **Cause, measured.** Nothing stays alive longer. The registers left in
  `main`'s continuation frame while the parser's `translate` runs (it is
  no longer in tail position) are only the input text (10 kB). What moved
  is the register stack, a `Vec<Value>` (24 bytes a register) that only
  grows: a frame's window is added with `resize`, so its capacity was the
  first window's size times a power of two, and the reassociation took
  `main`'s window from 22 to 14 registers. Both days reach their deepest
  point in a non-tail recursion over the input (2021-15:
  `Std.Numbering.entries`, about 10,000 frames of 12 registers): 2021-15's
  final capacity was 180,224 registers (22 * 2^13) before SW-7257 and
  229,376 (14 * 2^14) after, 2024-09 needs 131,075 and got 180,224 then
  229,376. 2021-15's rise is exactly that: (229,376 − 180,224) × 24 bytes
  = 1.18 MB; the "120 bytes per input character" was a coincidence of
  depth. 2024-09's 2.4 MB isn't accounted for register by register (the
  peak there comes before its deepest point), but the fix, which changes
  only the register stack, removes it. Found with
  temporary counters (the frame's live registers when `translate` starts,
  the register capacity at the end, a histogram of frames by body every
  2,048 frames deep), not kept.
- **Change.** The register stack's capacity is a power of two (the next
  one up whenever a frame's window doesn't fit), so its size depends only
  on the most registers the run needs at once, not on `main`'s frame.
  `Vec`'s own doubling on a push keeps it a power of two. The IR, results,
  allocations and instruction counts are unchanged (D3447); native code
  has no register stack, so it is unchanged too.
- **Measured** (`stitchwort-bench --no-time`, `STITCHWORT_JOBS=1`,
  deterministic counts):

  | row | green (19485ac10d) | head (SW-7257) | this |
  |---|---:|---:|---:|
  | 2021-15 peak | 8,259,195 B | 9.5 MB | 7,125,976 B (−13.7%) |
  | 2021-15 allocations | 1,072,443 | 1,039,573 | 1,039,572 |
  | 2024-09 peak | 18,317,045 B | 20.7 MB | 18,382,589 B (+0.36%) |
  | 2024-09 allocations | 1,955,792 | 1,839,847 | 1,839,847 |
  | 2024-09 machine instructions | 24,203,585 | 24,083,561 | 24,083,561 |

  2024-09 ends 64 kB over green: at its peak the powers of two round up a
  little more than 22 * 2^k did; its deepest point (131,075 registers, 3
  over 2^17) now takes 262,144 registers, but after the heap's peak. The
  five SW-7236 rows (text-split-join, text-literal-walk, text-nat-to-text,
  run-prints, run-proof-fields; the reference evaluator) are unchanged.
- **Not done.** Other machine rows' peaks may move either way by up to
  the rounding (a power of two against the old window-times-power-of-two):
  the verifier's baseline run shows them. A register stack that grew more
  finely (1.5x, or in chunks) would round less, but `Vec`'s doubling on a
  push would undo a non-power-of-two series.

### SW-7266: SW-7257's bind reassociation raises two machine peak heaps by 13-15% (found, not fixed)

- **Status:** investigated 18 Dec 2026; no source change.
- **Found by** `stitchwort-bench --no-time run-machine-aoc-2024-09
  run-machine-aoc-2021-15-part1` on release builds of 19485ac10d (green),
  b923d09fe5 (SW-7257's merge) and the head (counts are deterministic):

  | build | 2024-09 peak | 2024-09 allocs | 2021-15 peak | 2021-15 allocs |
  |---|---:|---:|---:|---:|
  | 19485ac10d | 18.3 MB | 1,955,792 | 8.3 MB | 1,072,458 |
  | b923d09fe5 (SW-7257) | 20.7 MB | 1,839,847 | 9.5 MB | 1,039,573 |
  | head (after SW-7254, SW-7245) | 20.7 MB | 1,839,847 | 9.5 MB | 1,039,573 |

  So SW-7257 alone; SW-7254 and SW-7245 change nothing here. Machine
  instructions went down (-0.5%, -0.1%), allocations down (-5.9%, -3.1%).
- **Which rule** (switches in `Simp::bind`, scratch builds): with
  reassociation off the counts equal 19485ac10d's exactly (peak 18.3 and
  8.3 MB); with only the bind-into-branches rule off the peak stays up.
  Within reassociation it is the case where the outer continuation is a
  closure literal (`outer = Some`); the `None` case (outer captured as a
  value) changes nothing. Size limits on either lambda (<= 10 nodes) or on
  the outer frame (<= 2 slots) don't remove it for 2021-15.
- **Which reassociation.** Allowing only the first N reassociations in
  program order (a counter, N scanned): on 2021-15 N = 7 gives a peak of
  7.1 MB (-14% against the green 8.3), N = 8 jumps to 9.5 MB; on 2024-09
  the jump is at N = 9 (8.3 → 9.5 and 18.3 → 20.7 are +/-1.2 and 2.4 MB,
  which is 120 bytes per input character: 10,000 and 20,000 characters).
  In 2021-15 the reassociation is `main`'s own: `bind (bind (IO.readAll ())
  λ) k` becomes `bind (IO.readAll ()) (x => bind (λ's body) k')`. The
  earlier ones (parser helpers: `Parse.end`, `many1`) lower the peak.
- **Not code size.** The lowered IR of `parseCave` grows ten-fold (555 →
  5,449 lines) with all reassociations on (digit's continuation inlined at
  each `Done` leaf), but with reassociation limited to small lambdas the
  IR is back to the green size (9.1k against 8.6k lines) and the peak is
  still 9.5 MB.
- **Mechanism:** not established. The change at the jump is one bind
  nested one level deeper in `main`'s body; what is held 120 bytes per
  character longer needs a heap census (per-type live counts at the
  peak), which this lane didn't build.
- **Not done.** No fix: the lane's small fixes (build `k` only in the
  leaves that use it, SW-7260; size limits) don't move the two rows. The
  trade is -0.5% instructions, -6% allocations and bridge -6% (SW-7257)
  against +13-15% peak on two parsers' rows; a new baseline with that
  reason, or a census-led fix, is the choice.

### SW-7254: a call waiting for an argument followed only by quick or erased ones holds no environment

- **Status:** merged 18 Dec 2026, after a Fable review (docs/reviews/SW-7254-kernel-review.md) (kernel evaluator, `crates/core/src/value.rs`,
  `def_call_args`, `rest_ready`, `Frame::DefCallLast`).
- **Problem** (SW-7236 review, N2). While a program runs, a non-quick
  argument whose later arguments are all erased (`get xs (f i) proof`,
  proofs last) was evaluated under `Frame::DefCallArg`, which holds the
  call's environment; applied one at a time (`AppErased`, then `AppFun`) it
  held none. `DefCallLast` covered only the literally last argument.
- **Change.** When every argument after the one to evaluate is quick, or
  for an erased parameter while erasing, the frame is `DefCallLast`: the
  spine gets a placeholder for that argument and the later ones' values
  (quick, so no steps, and the same values the environment gives later),
  and the argument's value replaces the placeholder. Trailing quick
  arguments now release the environment too (the nested applications'
  `AppArg` held it), unless one of them is a lambda, whose closure keeps
  it alive through the spine.
- **Measured.** A probe (`step big n = pick (total big 0) (total (build n
  []) 0) (List Nat)`, `big` 300,000 elements, `pick`'s last parameter a
  type; `stitchwort run --reference`, cached, peak memory footprint from
  `/usr/bin/time -l`, three runs each): 157-181 MB before, 135-141 MB
  after; the same program with `big` of one element is 89 MB on both, so
  the probe's own peak fell from about 76 to 48 MB. The five benchmarks
  (`stitchwort-bench --no-time`): steps, allocations and peak heap
  identical (text-split-join 832,312 / 586,593 / 5.4 MB; text-literal-walk
  700,124 / 633,594 / 5 kB; text-nat-to-text 6,706,392 / 5,775,387 / 8 kB;
  run-prints 5,180,423 / 4,913,704 / 13 kB; run-proof-fields 62,961 /
  52,385 / 387 kB), run-prints' peak a few bytes higher (-1.6% to -1.2%
  against the baseline, within the same kB).
### SW-7245: `{Partial}` recursion as ordinary recursion (stage 1); Collatz 25 times faster natively

- **Status:** in review (`crates/rt/src/direct.rs`, `%tick()` on the
  machine and in native code; stage 1 of
  [../proposals/partial-as-recursion.md](../proposals/partial-as-recursion.md),
  D4109, D4112).
- **Problem.** Each recursive call of a `{Partial}` function was a request
  routed through the runner, about 7,000 instructions natively against
  about 190 for the same call written on fuel (the note's §1).
- **Change.** After the optimiser, every definition whose only ability is
  `Partial` and that translates gets a direct twin: an ordinary function in
  which each recursive call is `%tick()` (refuse at the tick limit, count,
  new stretch of steps: what the runner did) then a plain call, to the
  member's description or to the group body's arm for that request (its
  fields as arguments, so no request cell). Code that builds `pfix(G.body,
  r)` builds `bindD(now(r), G.body[run])` instead, entering the twin
  when the runner steps it. A definition that doesn't translate (another
  ability, a partial call through a function value, nested past 200
  levels) keeps today's path. Tick counts are unchanged at every limit.
- **Measured** (Speedwell, load 15 to 25, `nice -n 15`; release binaries of
  `88cf753157` and of the lane, interleaved, three rounds after a
  discarded warm-up run each, median; start-up, the same file at N = 1 or
  three lines of input, taken off):

  | probe | before | after | prediction | change |
  |---|---:|---:|---:|---:|
  | Collatz, N = 300,000, native | 250.8 G, 19.3 s | 10.0 G, 0.87 s | ≤ 13.5 G | 25× |
  | expressions-partial, input × 90, native | 27.1 G, 2.4 s | 8.4 G, 0.78 s | ≤ 9.5 G | 3.2× |
  | Collatz, N = 20,000, machine (start-up not taken off) | 18.7 G, 1.33 s | 4.87 G, 0.31 s | ≥ 2.5× | 3.9× |

  The fuel ceilings (the note's stage 0) are 6.76 G and 6.8 G: Collatz
  ends 1.5 times its fuel twin, expressions 1.2 times.
- **What moved for users.** A runaway non-tail partial recursion now stops
  at the ordinary depth limit with the ordinary note naming the function
  (`Runaway.sw` natively: 3.8 s instead of 10 s and 4.6 GB); a long single
  stretch of total code reaches the 10-billion step budget a little later.
- **Not done.** Partial code with other abilities (stage 3), partial calls
  through function values (stage 2); the twins are kept out of `sums` and
  `trmc`, which drop a `let` of a call a branch doesn't read, so a partial
  non-tail recursion holds a frame per level (the depth limit, D4112).

### SW-7233: a type value's arguments are shared, so long `∨` and `∧` goals check in time that follows their steps

- **Status:** in review (`crates/core/src/value.rs`: `DataArgs`, `identical`'s
  and `conv_step`'s `Data` arms; stage 1 of
  [../proposals/shared-term-walks.md](../proposals/shared-term-walks.md)).
- **Problem.** `auto` on `n = 1 ∨ … ∨ n = k` took time growing as `k³` over
  `k²` steps, and a hand-written `Inr (Inr (… h))` against the written-out
  goal the same. The note's profile: 96-99% of the time cloning, freeing
  and allocating values, because `Value::Data`'s arguments were an owned
  `Vec`, so copying the value of `p ∨ (q ∨ …)` copied the whole chain, and
  conversion and read-back copy at every level.
- **Change.** `DataArgs` holds an `Rc<[Value]>` (as `Values`, constructor
  fields, does), freed by `Values`' bounded drop; no arguments is one
  shared empty sequence, with no allocation. `identical` skips two `Data`
  values' arguments when they are the same allocation, and conversion
  answers "equal" for them (reflexivity; off under `set_shortcuts_disabled`,
  like the other shortcuts). The few places that changed arguments in
  place (projection field types in the kernel and the elaborator) take a
  `Vec` copy first. No kernel rule changes; no term or hash changes.
- **Measured** (release, `check --no-cache --timings=all`, one run each,
  `nice -n 15`, the declaration's elab + kernel ms; base is `4fd4244bf4`,
  after SW-7230 and SW-7236, which had already brought 400 atoms from the
  note's 6.3 s to 3.7 s):

  | probe | steps | before ms | after ms |
  |---|---|---|---|
  | `auto`, 100 atoms | 514,704 | 91.9 | 30.2 |
  | `auto`, 200 atoms | 1,799,754 | 534.4 | 104.9 |
  | `auto`, 400 atoms | 6,679,854 | 3,733.7 | 388.3 |
  | `Inr` chain, 400 | 826,232 | 3,982.9 | 130.6 |
  | `Inr` chain, 600 | 1,839,232 | 13,731.4 | 290.1 |

  Steps, term nodes and read-back sizes identical before and after. Time now
  goes up about 3.7× per doubling, as the steps do (`k²`). Prediction was
  about 0.75 s at 400 atoms; measured 0.39 s.
- **Counts** (`stitchwort-bench --no-time`, deterministic): on SW-7236's five
  (text-split-join, text-literal-walk, text-nat-to-text, run-prints,
  run-proof-fields) steps and peak heap identical, allocations identical or
  a few dozen fewer (586,616 → 586,593; 633,612 → 633,594; 5,775,387 =;
  4,913,711 → 4,913,704; 52,426 → 52,385). On five checking benchmarks
  (check-number-dependent, -columns, -list-sym-rfl, -nested-apps,
  -closed-indexed) steps identical, allocations identical but for
  check-closed-indexed (2,529,331 → 2,462,816, -2.6%) and
  check-list-sym-rfl (-62); peak heap identical but for check-list-sym-rfl
  (137.7 → 138.0 MB, +0.2%). Building a `Data` value from a `Vec` now
  allocates the shared sequence and frees the `Vec`, as building a
  constructor does; the copies it saves outweigh that on every program
  measured. The benchmark's times and a std check are left to Overmind.
- **Not done.** The proof term is still `k²` nodes (stage 2: `auto`'s long
  `∨`/`∧` through `List.Any`/`List.All`); `auto`'s `size` and `lift`'s four
  read-backs (the note's §9 findings) are cheaper now but unchanged.
### SW-7257: the monad laws for `bind` in the simplifier; an effectful loop's redundant bind gone (−22% on the probe, −6% on bridge)

- **Status:** in review (`crates/rt/src/opt.rs`, `Simp::bind`,
  `Simp::reassociated`; `Types::comp` from `lower.rs`).
- **Problem.** `opt.rs` treated `%EffectBind` as an opaque native, so a
  helper ending in `Done` inlined into a loop left
  `%EffectBind(%EffectBind(Call(op), λ => Done), λ => loop(…))`: two
  `Bind` nodes and two pending continuations a round where one would do
  (SW-7256's prework, candidate lane B: about 845 instructions per
  redundant bind, measured). Day 18's IR had 41 such left-nested binds,
  Day 3's 56.
- **Change.** Four rules, applied where a bind is simplified: `bind (Done
  v) k` is `k v` (a beta reduction for a closure literal; `Done` seen
  through a `let` of a trivial value and through a constant such as a
  lowered arm's `Done ()`); `bind c (y => Done y)` is `c`; `bind (bind c
  (x => e)) k` is `bind c (x => bind e k)`, a new lambda whose captures
  are the inner continuation's then the outer one's (so nothing is
  captured by `x`), made once per pair of lambdas and paid for from the
  copy budget; and a bind of a branching computation with a `Done` leaf
  goes into the branches (at most eight), the continuation bound to a
  variable first. The effect runtime's `bind` calls `k x` on `Done x` and
  otherwise pushes the continuations in order, so results, output and
  the order of operations are unchanged; only node, continuation and
  instruction counts move (D3447). Left-nested binds after: Day 18 0 of
  459, Day 3 3 of 618.
- **Not done.** Taking a `let`-bound computation read once in place of its
  variable (SW-7256 §4(a)'s `%EffectBind(v6, v7)`): written and measured,
  it never fired on the probe, Day 18, Day 3 or Day 7 (the IR was the
  same with it off). In `List.find` the `let` is read in all three arms
  of the match on the row, which stays a run-time parameter, and the value
  there is an operation (`Call(op, done-k)`), which no rule here reduces.
  That case is stage 1's (T after the row is substituted). Dropped.
- **Measured** (`stitchwort run --native`, release binaries before and
  after copied to scratch, inputs as in `bench/compare/programs.toml`,
  three interleaved rounds under `nice -n 15` at load 6 to 20, medians;
  instructions retired from `/usr/bin/time -l`; every run printed the
  same answers as before). Start-up is the same program on three lines
  (the first 200 characters for scan), taken off for the net column; the
  probe's start-up is SW-7256's 0.76 G.

  | program | before | after | change | net change |
  |---|---:|---:|---:|---:|
  | probe (`spec_known.sw`, 2 M rounds) | 8.85 G | 7.06 G | −20.3% | −22% (8.09 → 6.30 G) |
  | expressions (Day 18 ×180) | 152.45 G | 149.69 G | −1.8% | −2.0% |
  | scan (Day 3 ×200) | 164.51 G | 165.20 G | +0.4% | +0.4% |
  | bridge (Day 7 ×150) | 54.48 G | 51.21 G | −6.0% | −6.3% |

  Within one session the three rounds spread by under 0.2%; between
  sessions (the dropped rule on and off, the same IR) by up to 1%, so
  scan's +0.4% and expressions' −2% are at the edge of noise. The
  prediction was 8.36 → 6.67 G on the probe (−20%, met) and −5 to 15% on
  expressions (low confidence; not met: Day 18's left-nested binds are
  mostly off its hot path). The stop rule (all three under 2.5%) didn't
  trigger: bridge gains 6%.
- **Baselines.** The stage 1 baseline (78.2 G, SW-7256) moves with this;
  re-measure it, and SW-7250's, after the merge.

### SW-7236: SW-6505's one-call evaluation without its allocations and peak heap

- **Status:** merged 18 Dec 2026 (kernel evaluator, `crates/core/src/value.rs`,
  `def_call`, `Frame::DefCallArg`, `Frame::DefCallLast`); SW-7254 extends
  `DefCallLast` to arguments followed only by quick or erased ones.
- **Problem.** After SW-6505 the benchmark baseline failed on allocations
  (run-prints +14.0%, run-proof-fields +15.2%, text-literal-walk +31.6%,
  text-nat-to-text +14.0%, text-split-join +10.9%) and text-split-join's
  peak heap (+66%, 5.4 → 9.0 MB), while steps fell 40-57%.
- **Cause, measured** (`stitchwort-bench --no-time` on the five, before
  and after each step). A call with an argument that isn't quick boxed a
  record and copied the remaining arguments into a `Vec`: two allocations
  a call, and the whole allocation excess. Keeping the record in the frame
  and finding each argument in the term again (at most eight
  applications deep) brought allocations back to the baseline, but
  text-split-join's peak heap was still +42% (7.7 MB). The rest was
  liveness, not size: the waiting frame held the call's environment while
  the last argument was evaluated, where the nested applications' frame
  for it (`AppFun`) held only the partial call, so whatever that
  environment kept stayed alive through a deep last argument.
- **Change.** `Frame::DefCallArg` holds the pending call inline (term,
  environment, spine so far, argument count; no allocation), and the last
  argument is waited for by `Frame::DefCallLast`, which holds only the
  definition and spine.
- **Measured** (counts are deterministic; steps unchanged by construction,
  the machine takes the same transitions):

  | benchmark | allocations: baseline / SW-6505 / now | peak heap: baseline / SW-6505 / now | steps: baseline / now |
  |---|---|---|---|
  | text-split-join | 586,605 / 650,630 / 586,616 | 5.4 / 9.0 / 5.4 MB | 1,392,370 / 832,312 |
  | text-literal-walk | 633,612 / 833,618 / 633,612 | 5 / 5 / 5 kB | 1,400,141 / 700,124 |
  | text-nat-to-text | 5,775,381 / 6,586,459 / 5,775,387 | 8.5 / 9 / 8 kB | 14,979,306 / 6,706,392 |
  | run-prints | 4,953,713 / 5,644,835 / 4,913,711 | 13 / 13 / 13 kB | 12,171,649 / 5,180,423 |
  | run-proof-fields | 52,834 / 60,874 / 52,426 | 388 / 380 / 387 kB | 112,533 / 62,961 |

  All of SW-6505's step saving is kept (the steps column is the same with
  and without this change). The baseline's steps are now stale
  (improvements); re-recording them is SW-7231's.

### SW-7234: `auto`'s `size` counts without copying; `lift` reads a draft's body and goal back once per batch

- **Status:** merged (`crates/elab/src/auto.rs` `size`; `crates/elab/src/lift.rs`
  `unrefine_before`, `ReadBacks`).
- **Problem.** SW-7232's note found two quadratic costs in elaborating a long
  `auto` goal: `size` forced a clone of the value at every node it counted
  (a `Data` value copies its argument vector all the way down), and `lift`
  read `auto`'s solution back four times per declaration (`captures`,
  `parts`, `parts`, `proof_in_spine`).
- **Change.** `size` walks by reference (`force_ref`). A draft's body or goal
  read-back (`unrefine_before`) is kept for the rest of one `resolve_batch`,
  keyed by draft, which of the two, depth, `lets` and `before`, and by the
  length of the metavariable trail (a solution made since discards it). It is
  stored only when the read-back never called `keep`, so it holds no unsolved
  metavariable and doesn't depend on which ones the caller keeps. The four
  uses differ in `keep` (`in_batch`, none) and in depth (`proof_in_spine`
  reads at the spine's depth), so they can't share one term; the memo shares
  what is the same (`captures` and `parts`' body and goal at the draft's
  full depth). Terms, hashes and messages are unchanged.
- **Measured** (release, `check --no-cache --timings`, `STITCHWORT_JOBS=2`,
  `Probe.main` elaboration ms; steps in brackets; one run each):

  | k | before | `size` only | and read-back memo |
  |---|---|---|---|
  | 200 | 633 (2,003,860) | 475 | 391 (1,799,754) |
  | 400 | 4,852 (7,487,760) | 3,437 | 2,665 (6,679,854) |

  Kernel ms are unchanged within noise (159 and 1,142 before). A `sample` at
  400 afterwards: the top of the stack is `Value` clone and drop under
  `unify::solve::rename_in` (about 31,000 of the elaborator's frames), the
  `auto` search's solving of `Decidable.or`'s `{p} {q}`, not read-back. That
  is the next cost.
- **No speed guard:** step counts don't see clones, and a time-based test
  would be flaky.
### SW-7230: the row eliminators at the pure row go straight to their reducts; a `List.map` pass costs 1.7 times hand recursion, not 2.7

- **Status:** branch `lane/SW-7230`, Fable-reviewed (docs/reviews/SW-7230-kernel-review.md: merge after fixes, done; kernel evaluator: `crates/core/src/row_shortcut.rs`, `value::row_shortcut`, four new pins). The review's F1: `value::unfold_once` had taken the shortcut too, so one step of `bindDv Total Empty c k` skipped the `bindIn` call and the unifier's argument filling lost it (`E-UNSOLVED` on a std probe); it now runs the case tree, and the figures below are unchanged by that.
- **Problem.** After SW-6505, the 400-element map probe (`check_work::a_pass_of_list_map_costs_about_what_hand_recursion_does`) still cost 47.4k steps against hand recursion's 17.7k, and the Float import program 22.16M against 21.06M. A pure `List.map` step unfolds `bindDv Total Empty c k`, whose case tree gives `bindIn Empty c k`, whose case tree gives `k c`, twice, and `doneD Total Empty v` → `doneIn Empty v` → `v` once: four case trees per element besides `map`'s own.
- **Options measured** (steps, own release builds of the branch's base and the branch):
  - std only, `bindDv` and `doneD` matching on the row directly (one unfolding instead of two): probe 47.4k → 40.2k, a quarter of the gap; moves Effect.sw's hashes and std core's `Float.toInt` native pin. Dropped.
  - Not gluing the eliminators at the pure row: the probe and `byComputing` proofs check with gluing off, so most of the cost is the case trees themselves, not kept calls; it would move read-backs and hashes for little. Not tried.
  - Taken: where the case tree would run, a call of `bindIn`/`bindDv`/`doneIn`/`doneD` whose row argument is already `Empty` (and divergence `Total`) is taken straight to `k c` or `v`, the value the case tree computes. Each definition is pinned by content hash and arity-checked when bound, like a native. No std change; read-backs and hashes unchanged (`hash_stability`: none moved).
- **Measured:**

  | | before | after | hand recursion |
  |---|---|---|---|
  | map probe, 400 elements | 47.4k | 30.6k | 17.7k |
  | Float program (`check --no-cache --timings=all`, summed) | 22.16M | 21.55M | 21.06M |
  | `Omega/Omega.sw` (`check --std --no-cache`) | 5.62M | 5.61M | 4.61M |
  | `import_cost` (List, Nat, Int, Text, Map, Float) | | -0.4, -1.2, -1.1, -1.1, -2.9, -2.9% | |

  The Float gap over hand recursion fell from 1.10M to 0.49M. `Omega.sw`'s gap isn't computing at all: on the 827 declarations both versions check, map and hand cost the same (4.614M each); the map version also checks `List/Toolkit.sw` (224 more declarations, about 1.0M steps), where `List.map` lives. SW-6505's "+21.8%" for `Omega.sw` was that load. Guard tightened from 4× to 2×.
- **Allocations** (`stitchwort-bench --no-time`, the five programs SW-7236 names): identical on the branch and its base, steps, allocations and peak heap (none of them reaches a pure-row eliminator while checking). SW-7236's rise is SW-6505's `def_call`: in a scratch copy of the base with `def_call` declining any call that has an argument needing a frame (so no `Box<DefCall>` and no argument `Vec`), allocations went from +10.9/+31.6/+14.0/+14.0/+15.2% over the baseline (text-split-join, text-literal-walk, text-nat-to-text, run-prints, run-proof-fields) to +3.4/0.0/+5.0/+5.8/+4.2%, and text-split-join's peak heap from 9.0 MB back to 5.4 MB, keeping most of the step savings (-30/0/-36/-33/-15% against -40/-50/-55/-57/-44%).
- **Not done.** The rest of the probe's gap is `map`'s own unfolding and the callback's closure per element; closing it would need the callback inlined.

### SW-6505: a definition applied to several arguments is one call to the evaluator; `xs.map f` in a proof costs about what hand recursion does

- **Status:** merged (kernel evaluator, `crates/core/src/value.rs`, `def_call`).
- **Problem.** SW-6444 wrote `Omega.toInts`, `scaleC` and `divC` as `xs.map …`
  and importing `Std (Float)` went from 21.3M to 24.9M steps (SW-6504):
  every Omega proof computing through them paid more as a `List.map`.
- **Profiled** (budget steps, release binary, a probe of `List.length`
  over a 400-element `scale` pass, checked afresh; counts of the machine's
  transitions by kind, from a throwaway counter in `run_on`). A hand
  recursion's pass cost 33k steps, `xs.map (a => k * a)` 178k, and a hand
  recursion taking the function as a parameter 35k: the closure costs
  nothing. `List.map`'s term is effect-polymorphic: each element goes
  through two `Effect.bindDv div e … (x => …)` (six arguments, four the
  row's), each a `bindIn` (five), and a `doneD`/`doneIn`. Applying a
  definition one argument at a time cost about four steps an argument (the
  application, the argument's frame, its evaluation, an `Unfold` of the
  still-partial call), and the per-argument plumbing was 120k of the 145k
  difference; a user-written copy of the chain with plain `Bool`s cost the
  same, so nothing was specific to effects.
- **Change.** `eval_step` evaluates a definition applied to 2 to 8
  arguments, no more than its arity, as one call: quick arguments are
  taken at once, others evaluated in order with one frame, then one
  `Unfold` with the whole spine. An application short of the arity only
  lengthened a neutral call (no case tree, native or float operation runs
  on fewer arguments than the arity; an opaque, frozen or proof-erased
  definition gives the same at any length), so values, read-backs and
  hashes are unchanged; while erasing, an argument for an erased parameter
  is erased as before. `docs/core.md`, "A call is one application".
- **Measured** (steps, `check --std --no-cache --timings=all FILE`, total
  over the file and what it loads; "hand" is std with 408ea1147's
  conversions put back as hand recursion, in a scratch copy):

  | file | before: L-FOLD / hand | after: L-FOLD / hand |
  |---|---|---|
  | Float program (`import_cost`'s) | 31.93M / 28.10M (+13.6%) | 22.16M / 21.05M (+5.2%) |
  | `Omega/Omega.sw` | 6.93M / 5.70M (+21.6%) | 5.62M / 4.61M (+21.8%) |
  | `Map/Spec.sw` (`countOnto`, `lastOr`) | 45.87M / 39.55M (+16.0%) | 31.09M / 29.26M (+6.3%) |
  | `Doc/Ends.sw` (`spacedComments`) | 54.59M / 51.32M (+6.4%) | 41.15M / 39.89M (+3.2%) |
  | `Doc/Lays.sw` (`laidOf`, `printedOf`) | 52.67M / 49.57M (+6.3%) | 39.57M / 38.41M (+3.0%) |
  | `Doc/Print.sw` (`lowerMarks`) | 21.37M / 20.44M (+4.6%) | 16.21M / 15.94M (+1.7%) |
  | `NonEmptyList/NonEmptyList.sw` (`lastFrom`) | 28.82M / 27.57M (+4.5%) | 21.59M / 21.23M (+1.7%) |
  | `Text/Basics.sw` (`wordsFrom`) | 10.52M / 10.22M (+2.9%) | 8.14M / 8.05M (+1.1%) |

  Every check also got cheaper with the hand versions: 25-35% fewer steps
  on these files, and `import_cost`'s six programs 19-31% (all re-recorded).
  On the probe, the `map` pass went from 178k to 49k steps and the hand
  pass from 33k to 18k; frames per element from two to one. Time, much
  noisier: `check --std --no-cache Map/Spec.sw`, user time 3.66-3.87 s
  before and 3.39-3.65 s after (3 runs each, load about 10; an interim
  build that allocated a frame record for every call). Guard:
  `check_work::a_pass_of_list_map_costs_about_what_hand_recursion_does`
  (map under 4 times hand; 2.7 now, 5.4 before on the same probe from the
  CLI). `timings::the_largest_read_back_and_deepest_frames_are_reported`'s
  deepest frames went from 5 to 3.
- **Not done.** What is left of the gap (about 1.1M on Float, and
  `Omega.sw`'s own proofs still +22% relative) is the row eliminators'
  own calls: five definitions unfolded per element (`map`, two `bindDv`,
  two `bindIn`, `doneD`, `doneIn`), against one. Unfolding `bindDv Total
  Empty c k` straight to `k c` would close most of it, but while gluing
  those calls are kept folded and read back as calls, so it would change
  read-backs and hashes; not tried.

### SW-6572: `auto` proves a membership in a written list with `List.decMem`, one call; work linear in the list's length (400 items from 11.9 M to 256 k)

`n ∈ [1, …, k]` by `auto` cost about 74·k² on the budget clock (test
`auto_membership_speed`): 9 items 30 k, 50 → 300 k, 100 → 938 k, 200 → 3.23 M,
400 → 11.9 M. Profiled first: by phase at 400, the kernel's check of the
definition was 4.2 M, the decision search 1.9 M (of which unifying each
`Decidable.or`'s result with the goal 1.3 M), and eval-and-unify of the proof
1.2 M; `sample` of a 1,500-item run put the time in `unify::solve::rename_in`
and `Value` clones. Cause: the goal computes to `y1 = x ∨ y2 = x ∨ …`, so
the search nests `Decidable.or` once per item, and each level's implicit
arguments `{p} {q}` hold `q`, the whole rest of the disjunction, written out
as a term: a proof term of size k²/2, which solving, evaluating and the
kernel each walk. Not inherent: the library's `List.decMem` decides the
membership as written (`xs.contains x`).

Change (`auto.rs`, `decide_listed_membership`, called from `prove`): a goal
that is a call of `List.Mem` is first decided by `List.decMem` matched as
written; if its test computes to `True`, the proof is that, else the search
goes on as before (a false membership still reports "not in the list" from
the disjunction). Steps for 9 / 50 / 100 / 200 / 400 items: 7.9 k / 34 k /
66 k / 129 k / 256 k, about 640·k. `auto_membership_speed`'s bar goes from
60× to 16× (9 against 100 items: ratio 8; quadratic gave 31). Proof terms of
memberships proved by `auto` change (hash snapshots of four examples:
`auto-membership-long-list`, `literal-match-facts`, `ranges-omega`,
`stepped-range-omega`); no library or project hash moved.

### SW-2007: `Set.fromList` through `Map.fromList`'s sorted path, and a split-based `Map.range`: measured, not made

Dropped before any change, so nobody retries it unknowingly. Release binary,
`stitchwort run FILE`, wall time, two runs each, after `load:wait 8`; a
program that only starts and prints takes about 0.22 s.

| Program | Now | `Set.fromList` as `Map.fromList (xs.map (k => (k, ())))` |
|---|---|---|
| 20,000 sorted Nats | 0.23 s | 0.22 s |
| 20,000 shuffled (LCG) | 0.22 s | 0.22 s |
| 400,000 sorted | 0.58 s | 0.28 s |
| 400,000 shuffled | 0.55 s | 0.55 s |

`Map.range` over a 20,000-entry map, 100 windows of 10 keys: 0.32 s, about
0.1 s over start-up (400,000 entries, 100 windows: 2.3 s, mostly building the
map). At the sizes the brief named, neither change is measurable. The sorted
path halves a 400,000-key build; shuffled input gains nothing (the ascending
check is O(n) and the fallback is the same fold of inserts).

Why not made: `Set/Time.sw` proves `Set.fromList.time` is O(n log n) from the
definition's fold of `insert` (`Set.foldInsertTimeAtMost`,
`Set.fromListTimeAtMost`, `Set.fromListTimeBound`), and `Set/Spec.sw`'s
`Set.containsFromList` and `Set.sizeFromList` go through
`Set.containsFoldInsert`. `Map.Raw.fromListFast` has no time theorem, so the
change needs a new cost proof for `isAscending`, `fromSorted` and the
fallback, far over the brief's 20 lines. `Map.range` has no tree split in
`Map/Raw.sw` (only `glue`); O(log n + k) needs a split, with its balance and
ordering proofs and a new `Map.getRange`.

---

## 17 Dec 2026

### SW-7171: a search session started in the editor's modes keeps them, so the library bundle serves it

Measured natively (release test profile, `lsp` test
`the_first_search_of_a_file_on_its_own_replays_the_library_from_the_bundle`,
a lone file, library bundle, no cache folder, machine load about 9): the
first search took 35.2-39.4 s, of which the library was checked from
source (0 hits, 178 misses). Not a regression of put-off equation
generation (SW-4976/4980's 2.4 s is still the equations: 1014 made, the
rest of the 6 s): `load_libraries_for_probes` called `enable_navigation`,
which replaces the recorder and so dropped the expression-type recording
the editor session had switched on. The session then asked the bundle for
`+nav` entries, which hold only `+nav+ty`; all 178 library files missed.
It now starts navigation only when it isn't on: 6.2 s first search, 178
hits, 0 misses. A native server with a cache folder reads the editor's
`+nav+ty` entries the same way instead of a separate `+nav` set. Left: the
1014 equations the first search makes (about 2-3 s unloaded); the bundle
holds none (SW-4976).

### SW-1807: a proof search in a folder with a check cache uses the kept session; members, context and expansion don't

Measured through the language server (a release build, a lone file importing
`Nat` and again 14 modules, machine load about 100, median of the runs
shown; warm shared cache):

| Request | Fresh session (before) | Kept session (tried) |
|---|---|---|
| completion after a dot, first / next | 0.17 / 0.18 s | 1.08 / 1.0 s, and no items |
| `stitchwort/contextAt`, first / next | 0.17 / 0.16 s | 0.95 / 0.98 s, and no context |
| search in a folder with no cache, first / next | 2.8 / 0.96 s | 3.0 / 0.91 s (SW-1241) |
| search in a folder with a cache, first / next | 35.8 / 1.1 s | 39.4 / 0.8 s |

A fresh session loads only the library files the file uses (0.17 s, the
imports made no difference), so members, context and expansion did not load
the library per request. Routing them through the kept session (all of the
library loaded) cost 1 s a request, and its answers were empty
(`members_at_text` and `context_at_text` on a session whose library is
loaded and rewound; not investigated): rejected, left as they were. What did
load twice was a search in a folder with a check cache: the fresh library
session and the fresh checking session each loaded through the cache. It now
uses the kept session as the folder with no cache does: 1.1 s to 0.8 s a
search (0.3 s less), the first search about the same (a cold cache fills in
both).

### SW-7163: proof search finds a candidate's `auto` dictionaries once matching fixes their types

A lemma such as `Field.invMul ∀ [auto field: Field k] (x: k) …: Field.inv x
* x = Mul.one` was opened with its dictionary a plain unknown, so its
conclusion (`Field.inv ?field ?x`, stuck on `?field`) could not meet a goal
whose operations are Rat's own (`Rat.inv x * x = Rat.one`); the same for
`Option.someBeqSome`'s `DecEq` on `Char`. Change (`search.rs`,
`unify_finding_instances`, used by stage 1's `search_one` and stage 2's
`plans_for`): where a candidate's comparison fails, each of its `auto`
unknowns whose interface's type that comparison fixed is found by instance
search, as an application's would be, and the two are compared again.
Measured with the work budget, so exact: `stage_two_closes_std_goals_with_their_lemma`
19 of 27 (70.4%) before, 21 of 27 (77.8%) after (`Option.someBeqSomeExample`,
`Rat.invMul`; bar 70% raised to 77%); closed by something 77.8% to 81.5%;
46 s against 43 s. `search_at_on_real_2021_goals` 22 of 26 both; work over
the 26 goals 1,408.7 M before, 1,398.6 M after (most goals +0.1 to 1 M,
`stepRepresents` 39.5 M to 22.5 M); median 4.2 s to 4.1 s, max 63.6 s to
59.9 s, the run 141 s to 135 s (load about 15-20, so times are rough).
Three of those goals now offer a general lemma first where a type's own was
first before: `Std.Add.addZero` for `Int.addZero` (`dyAfter`, and
`widthCons`'s first closer), `DecEq.falseOfNe ne` for
`Decidable.toBoolOfNot _ ne` (`differ`).

Rejected: searching for every such unknown whose type is known. The first
version did, and a failed search (`CommutativeRing Bool`, `Add Bool` in a
goal about `Bool`s: hundreds per goal) costs thousands of steps, mostly
wording its message: +0.3 to 6 M a goal on the real goals (5.8 M to 11.6 M
on `addToFirstZero`), 2.8 M of 2.9 M added on a one-goal test. The kept
version first looks the interface and the type's head up in the instance
table and skips the search when there is no instance (2.8 M to 2 k there).

### SW-7157: proof search also compares the goal as the call it was, before it unfolded

Of the 10 pinned std theorems whose one lemma `search --at` didn't offer
(SW-7156), the stage-1 unification failed for all of them but one. A goal
that is a call of a definition which computes on its arguments (`List.Distinct
(List.append [1] [2])`, a closed list) was opened already unfolded (`1 ∉ [2]
∧ 2 ∉ [] ∧ Unit`), which a lemma stating `(xs ++ ys).Distinct` can't be
unified with, while the two calls would be compared by their arguments.
Change: `Goal` keeps the target before it was forced, when that is a call
(`folded`), `closing_plans` searches both patterns, and plans are made from
the folded value where the unfolded one gives none. Measured with the work
budget, so exact: `stage_two_closes_std_goals_with_their_lemma` 17 of 27
(63.0%) before, 18 of 27 (66.7%) after (`List.distinctAppendExample`; bar 65%);
closed by something 74.1% both; 49 s against 51 s. `search_at_on_real_2021_goals`
22 of 26 both.

The other nine are not this: a `[auto]` dictionary the search leaves
unsolved so `DecEq.decide ?eq` can't meet a concrete `Option.decEq`
(`someBeqSomeExample`, `Rat.invMul`); arithmetic or an argument to compute
(`0 + length bits`, `?a + ?b + 2` against `8`, `joinReads ?steps` against a
literal; `toBitsFromBits`, `compareNatsTimeAtMost`, `runsExactlyExample`,
`countAdd`); `Runs` against its `RunsOn` form or `noteWords` against `note`
(`runsOnSatisfy`, `runsNoteWords`); and `getIndexByOfMemExample`, found as a
hit with plans but not closing.

### SW-7164: a proof checked as text no longer fails to parse when the goal is an `∃`

`getIndexByOfMemExample` was a hit with plans, but no check closed it, nor did
any closer (`byComputing` and the rest): every check of the goal failed
before the kernel saw it. `search --at` on a goal without an elaborator
snapshot (the bench, or a file whose goal can't be kept) checks `((x => p):
(x: A) → T)` as text, and T here was `∃ (y: Text) => … ∧ …`. The parser's
"a lambda doesn't take a result type" lookahead (`(x: A): B => body`) took the
`=>` of the `∃` for a lambda's, so `E-PARSE` on every proof of the goal. Any
goal whose statement has an `∃` or `∀` with a hypothesis in scope hit it.
Change: the lookahead stops at a quantifier (its `=>` and body are its own).
Measured with the work budget, so exact: `stage_two_closes_std_goals_with_their_lemma`
18 of 27 (66.7%) before, 19 of 27 (70.4%) after (`Map.getIndexByOfMemExample`;
bar 65% raised to 70%); closed by something 77.8% (74.1% before).
`search_at_on_real_2021_goals` 22 of 26 both. The two plans were
`Map.getIndexByOfMem words Text.length word m` and the same with `_`s; the
first closes the goal once it parses.

### SW-7155: proof search reserves a tenth of its work budget for the induction-hypothesis stage

`search --at`'s stages share one work cap, and the induction hypothesis's
stage (`arithmetic [IH]`, rewrites by it) comes last and breaks out as soon
as the checker is out of budget. Goals where the earlier stages run to the
cap (clock 119M of 140M before that stage in several of the 26 real 2021
goals; 22M in others) never got to try it: after SW-6862, 2021 day 12's
`visitsMember` `Inr later` arm was such a goal (SW-7153).

Change: the earlier stages' cap is the total's minus `INDUCTION_RESERVE` (a
tenth of what is left when they start); the induction stage lifts it to the
full cap. The total is unchanged. Measured with the work budget, so exact:
`search_at_on_real_2021_goals` 20 of 26 (76.9%) before, 22 of 26 (84.6%)
with a fifth reserved and also with a tenth (chosen: it takes least from the
other stages); `visitsMember`'s `Inr later` goal is offered a step again
(127M). `stage_two_closes_std_goals_with_their_lemma` unchanged: 17 of 27
(63.0%) lemma found, 74.1% closed. The bar is back at 84%.

### SW-1241: a proof search for a file on its own, in a folder with no check cache, reuses the search thread's library session

Reported 4 Nov: a code action in a folder with no `.stitchwort/cache`
elaborates the whole library each time (about 9 s). Reproduced 17 Dec with
`stitchwort lsp` over stdio (release, load about 10): the code action
itself and hover answer in 0.00 s (the action list is built from the
published goal; the search is the "Search for a proof" command it carries).
That command, for a file with no `stitchwort.yaml`, took 32 s and again
34 s: `closing_actions` made a fresh session for each search, which loaded
every library file, and a second for checking. A project's file already
searched in the kept session (`with_project_session`): 39 s the first time
with no cache, 0.08 s after. With a `.stitchwort/cache` beside the file, 37 s
once then 0.8 s.

Change: a file on its own with no cache folder searches in that kept
session too (`actions_at_text_in`, `search_at_text_in`); the checking
session stays fresh, loading only what the file imports. Second search of
the same file: 34 s to 0.19 s, the same proof offered. Not changed: the
first search of a cache-less folder (32 to 39 s, the library's cold load);
a file with a cache folder keeps its own path.

### SW-7151: the first proof search of a file on its own reads the library from a user-level cache

Measured 17 Dec (release, load about 25; a one-theorem file, goal `?`, no
`.stitchwort`): server start to first diagnostics 1.4 s; first search 34.9 s;
second 0.20 s. `stitchwort search --at FILE:3` from the same cold folder took
34.7 s (it writes the folder's `.stitchwort/cache`, 25 MB) and 1.7 s after: so
the 35 s is the library checked from source (the search loads all of it, which
a plain `check` of the file, 0.55 s, doesn't), and a cache replays it. The
editor made no cache for such a folder (it only reads one that is there) and
a dev binary has no installed bundle, so every folder's first search paid it.

Change: a file on its own with no cache of its own now has its kept session
load the library through `Source::lone_cache`: for the disk, `stitchwort/lone`
under `$XDG_CACHE_HOME` (or `~/.cache`), shared by every such folder (entries
are keyed by file text and needs), so nothing is written into the user's
folder and an installed binary's bundle seeds it. Measured with a fresh cache
home: first folder 41.4 s (it fills the cache), a second folder 1.87 s, then
0.21 s. Server start is unchanged (the cache is read on the first search). The
shared cache keeps the library's entries only (`use_library_check_cache`), so
it doesn't collect the user's own files' entries: with that, folder A 38.4 s,
folder B 1.75 s.
Not done: loading the library at server start, which would add the 35 s
cold fill to a machine's load while the user edits; with the shared cache it
is only the very first search ever (per build).

### SW-7147: the bench regression at e08122c1f was the shadow memo mode, not a commit; the bench now refuses to run with it set

Overmind's bench at e08122c1f reported, against `bench/baseline.toml`:
`check-nested-apps` visits 26,042 → 2,027,043 and allocations 90,785 →
2,093,820; `check-list-byComputing` visits 360,038 → 460,039;
`check-list-sym-rfl` 560,063 → 660,065; `text-split-join` 56 → 70;
`text-append` 31 → 37; `text-literal-walk` 30 → 35; `eval-lengths` and
`text-nat-to-text` 18 → 20. Suspects were SW-6517 (`fn_depth` in the saved
context's identity) and SW-6840 (`..<` in `List/Split.sw`).

Measured (`stitchwort-bench --no-time`, release, counts): main at
e09a3b046 and the elaborator and driver sources of e08122c1f both give
every one of those rows exactly at the baseline (`check-nested-apps` 26,042
visits, 92,820 allocations; `check-list-byComputing` 360,038;
`check-list-sym-rfl` 560,063; `text-split-join` 56; `text-append` 31;
`text-literal-walk` 30; `eval-lengths` and `text-nat-to-text` 18). The same
build with `STITCHWORT_SHADOW_MEMO=1` gives Overmind's numbers digit for
digit: the shadow mode works out every effects-memo answer again without
the memo, so the 2,000-deep `f (f (… 0))` walks its rest at every level
(about 2,000²/2 visits), and every other check pays the second walk too.
No commit in 162c51726..e08122c1f moved the counts. The other rows of the
full run at e09a3b046 (`std` visits +5.8%, `check-closed-*` +1.2%) are
under the threshold and weren't in Overmind's report.

Change: `stitchwort-bench` and the `baseline` test refuse to run with
`STITCHWORT_SHADOW_MEMO=1` set, naming it. Baseline unchanged.

### SW-7126: the effects pre-pass reuses its answer for the rest of a block across inert `let`s; 3,000 `let`s from 2.1 s to 0.20 s to elaborate, pre-pass steps linear

After SW-2021 the pre-pass still walked the rest of a block at every
`let`: the rest is asked about again a `let` later, in a context with one
more name, so the memo's key (expression, context identity) never matched,
and the walk was N²/2 steps (about 84% of l3000's time). The design is
docs/proposals/effects-memo-across-lets.md. A binding is *inert* for a walk
when every read of its name from the expression on was a call head's that
found nothing, and its type, forced, is a data type (not `Comp`), a sort,
an equality or stuck on a rigid variable: then as a head it decides
nothing differently. Walks log the names they read in a way that could
matter (found, or not as a head, or a whole-scope read), by position; each
context made by one named binding (`Ctx::extends`) keeps, from the one
before, up to two base contexts whose answers it can use (the walk in the
context before, if there was one, and the oldest chain: a `let`'s value
with a block of its own has a walk of its own there) with the last
position any binding since was read at; an answer is reused if its walk
read none of them from the answer's own start on. A walk with a memo hit
inside doesn't log the hit's reads, so it counts as a read of everything
from there. Entries past a `let` are kept only for the walks a later
context can still use, so a block whose bindings are never inert holds
one walk's worth (`g1000` below: peak memory unchanged).

Probes as SW-2021's but on `Text` (`let xi := x(i-1) ++ "a"`, `l`; `let xi
:= a ++ "a"` read only by the last line, `u`; `g`: every other `let` binds
a function, so nothing is reused; `n`: `l` with each value a block, `(let
t := x(i-1); t ++ "a")`). Release `check --no-cache --timings=all`,
`STITCHWORT_JOBS=2`, `Probe.f`'s elab ms (measured; user CPU for the whole
run in brackets); steps, nodes and kernel time unchanged:

| probe | before | after |
|---|---|---|
| l1000 | 213 ms (0.69 s) | 21 ms (0.49 s) |
| l2000 | 887 ms (1.37 s) | 81 ms (0.55 s) |
| l3000 | 2,087 ms (2.59 s) | 196 ms (0.68 s) |
| u1000 | 355 ms (0.83 s) | 27 ms (0.48 s) |
| u2000 | 1,522 ms (2.00 s) | 115 ms (0.59 s) |
| u3000 | 3,548 ms (4.04 s) | 309 ms (0.80 s) |
| n1000 | 361 ms (0.84 s) | 41 ms (0.50 s) |
| n2000 | 1,498 ms (1.99 s) | 164 ms (0.63 s) |
| g1000 | 773 ms (1.28 s), 432 MB | 573 ms (1.08 s), 436 MB |

Pre-pass loop steps (`work_counts::walked`, the test
`nesting::a_long_block_walks_its_lines_once`): the chained block from
2.0 M at 1,000 lines and 8.0 M at 2,000 (measured with the reuse turned
off, the counter being new) to 11 k and 22 k; the block read by its last
line 16 k and 32 k.

What's left is still quadratic but smaller: `sample` of l8000 after the
change shows no pre-pass; the largest elaborating-thread entries are
`check::whole_test` (171 of about 400 samples) and rebuilding
`Ctx::scope_position`'s name index at each new identity (79).

Accepted regression (17 Dec, found by Overmind's bench step on 162c51726): `text-literal-walk`'s peak heap rose 14% (4,134 to about 4,726 bytes, over the 10% threshold), from the memo's own tables; its steps and visits are unchanged and allocations rose by 9 (633,603 to 633,612). The baseline row was updated by hand to these counts, without a timed run (machine busy).


### SW-7113: the kernel decides a run of nested `let`s' `skip`s bottom-up; a 2,000-`let` block's kernel time from 136-153 ms to 17-21 ms, steps unchanged; the `if`-chain cost is elsewhere

The kernel marks each checked `let` `skip` when it is erased or its body
doesn't mention its variable, and asked `body.mentions(0)` at every `let`:
on `n` directly nested `let`s, each walk covered the rest of the run, so
about `n²/2` lets' worth. Now each `let` of a run (directly nested, through
`Loc`s) that the `let` around it asks leaves its free variables, by level,
in the checker's context, built from the inner one's; a weak reference to
its body says which `let` they belong to. The run's last body and each
`let`'s type and value are walked once. Same answers as `mentions`, so the
same terms, hashes and steps. A `let` not in a run, or the outermost one,
asks `mentions` as before (it stops at the first use).

Release `check --no-cache --timings=all`, `STITCHWORT_JOBS=2`, the
`Probe.f` row's kernel ms, measured under load (5-min load 15-30); "before
" is two runs of the base binary:

| probe | before kernel ms | after kernel ms | steps |
|---|---|---|---|
| 500 `let`s, each read only by the last line (`let xk := n + k`, result `x1`) | 9.0, 9.2 | 1.6 | 18,999 |
| 1,000 such | 41.1, 35.2 | 4.9 | 37,499 |
| 2,000 such | 153.4, 135.5 | 16.8, 21.3 | 74,499 |
| 2,000 `let`s each reading the one before | 17.7, 16.6 | 17.0 | 73,359 |
| `if` chain depth 400, `(equations)` | 23,859, 24,787 | 24,565 | 129,419,266 |

The block whose `let`s each read the one before was never quadratic in the
kernel (`mentions` finds the use in the next `let`'s value). These blocks
cost seconds in the elaborator (2,000 `let`s: 2.6-4.5 s elaboration), which
this doesn't touch (SW-2021's elaborator part). The depth-400 `if` chain
doesn't move: `sample` of the base binary (about 9,300 main-thread samples)
puts 6 in `mentions` under `infer_let`; the ~5% that SW-7101 saw is the
elaborator's `branch_run` in `equations.rs` (789 samples, ~8%), which asks
`mentions(0)` of each `if` branch along each branch equation's path, each
branch holding the rest of the chain. Left as a finding.
### SW-7121: a branch path's `if` branches ask one walk, not one each; depth-400 `if` chain from 33.2 s to 26.8 s CPU, same equations

`Elaborator::branch_run` asked `mentions(0)` of every `if` branch along an
equation's path (and `unmark` first, for `f.induct`), each branch holding the
rest of the chain: cubic in the depth over all equations. `sample` of depth
400 (20 s window, main thread, 10,047 samples; the first 8 s showed only 1.7%,
the equations phase comes later): 1,083 (10.8%) in `Term::mentions` called
from `branch_run`. Release `check --no-cache --timings=all`,
`STITCHWORT_JOBS=2`, same 129.4M steps and 401 equations before and after:
depth 200 user 5.93 s to 4.86 s (equations elab 1,020 ms to 446 ms), depth
400 33.19 s to 26.83 s (elab 6,391 ms to 1,909 ms; measured).

First try, rejected: a memo of the answers by branch body's address (with a
`Weak`, as `free_variables` keeps its record). All 20,300 lookups at depth
200 missed: each equation's right side is rebuilt, so no body is shared
between equations. Kept: for a path of 8 or more splits, one walk of the
right side (`lambda_uses`) records, for every `λ`, whether its body mentions
its binder, by the body's address; the path's questions read that (a body
rebuilt along the way, by the `else` rewrite, asks directly). `f.induct`'s
unmarked questions still ask directly. Equations, proofs and hashes
unchanged.
### SW-2021: a long block's names are looked up without scanning the context; 3,000 `let`s from 17.9 s to 2.3 s to elaborate, 2,000 from 1.0 GB to 0.2 GB

One definition whose body is a block of `let`s took time worse than
quadratic in the block's length to elaborate. Probes: N `let`s each reading
the one before (`l`), or N `let`s read only by the last line (`u`); release
`check --no-cache --timings=all`, `STITCHWORT_JOBS=2`, `Probe.f`'s elab ms
(measured; user CPU for the whole run in brackets):

| probe | before | after |
|---|---|---|
| l500 | 153 ms (0.66 s) | 61 ms (0.58 s) |
| l1000 | 1,072 ms (1.53 s) | 268 ms (0.77 s) |
| l2000 | 4,316 ms (4.61 s) | 1,016 ms (1.50 s) |
| l3000 | 17,858 ms (15.5 s) | 2,262 ms (2.75 s) |
| u1000 | 533 ms (1.02 s) | 174 ms (0.68 s) |
| u2000 | 2,701 ms (3.17 s) | 527 ms (1.15 s) |
| u3000 | 8,635 ms (8.50 s) | 1,298 ms (1.97 s) |

Steps, nodes and kernel time are unchanged (l2000: 73,359 steps, 14,008
nodes). Peak memory for l2000 fell from 1,016 MB to 202 MB.

`sample` of l3000 (4,394 samples on the elaborating thread): 4,123 under
`check_special` → `performing_special` → `effects::walk`, the effects
pre-pass. At each `let` it walks the rest of the block (asked again a `let`
later in a context with one more name, so the memo can't answer), and for
every name in it `head_type` and `defaults::of_name` called `Ctx::lookup`,
which scanned the whole context's names (662 samples in `of_name`, 607 in
`head_type`, 527 in `memcmp`): a linear scan inside a quadratic walk. The
memo also recorded the values of every later `let` in each walk, though
none is asked about again in that context: a square of entries (436
samples inserting and rehashing; the 1 GB).

Two changes, no change to any answer: (1) a context with 64 or more names
indexes them by hash once per identity (`Ctx::scope_position`; equal
identities mean equal scopes, and the index also checks the length), so a
lookup is constant time; a hash collision falls back to the scan, and debug
builds compare every indexed answer with the scan. (2) Past a `let`, the
pre-pass's walk records nothing for the later parts either (it already
didn't for the later `let`s themselves). Measured separately, (2) alone
took l3000 from 17.9 s to 11.7 s.

What's left is quadratic: the pre-pass still walks the rest of the block at
every `let` (l3000 after: 1,717 of 2,047 samples in `effects::walk`, mostly
global name resolution of the later `let`s' names, which aren't in scope
yet). Making that linear needs the memo to reuse an answer across a `let`
that binds a name the expression doesn't mention: a change to what the memo
may assume, left for a ticket. `nesting::a_long_block_does_no_scans_of_its_names`
(driver, `elaboration`) pins both changes with deterministic counts
(`stitchwort_elab::work_counts`, test builds only).

### SW-7101: the kernel keeps large bodies' free variables and shares the checker's environment; depth-400 `if` chain from 44.9 s to 29.7 s CPU, same steps

After SW-7098 a long `if … else if …` chain's check was quadratic in kernel
steps, but time per step still grew with the depth. Release `check --no-cache
--timings=all`, `STITCHWORT_JOBS=2`, user CPU over the whole run divided by
`Probe.f (equations)` steps (measured): depth 100 1.54 s, 8.15M steps,
0.189 µs/step; 200 6.64 s, 32.4M, 0.205; 400 44.9 s, 129.4M, 0.347.
`sample` of depth 400 (busy samples on top of the stack, of about 6,800):
1,674 in `Term::for_each_child` and 503 more collecting under
`free_variables`, called from `identical_within`, `conv_step` and
`conv_with` (closure comparison and `shape_hash` walk the whole body for its
free variables, again for every pair); about 1,150 in the checker's `eval`
copying its `Vec` environment into a fresh shared one (`eval` itself, `Value`
clones and drops), mostly from `result_type`, `infer_eq_typed` and
`infer_pi`; about 1,000 in the evaluator's `extend` copying a closure's
environment to add its argument (`enter`, from `Closure::apply` in
`body_type`, `result_type`, `codomains`, and `apply_step`); 168 in
`Term::mentions` from `result_type`.

Three changes, none to what the kernel accepts or to any term: (1)
`free_variables` walks a body of up to 64 nodes as before; a larger one's set
is kept in a thread-local record keyed by the body's address, holding a
`Weak` to it so the address can't be reused while the entry lives (cleared
at 16K entries). (2) The checker's context keeps its values in `Slots`, a
`Vec` plus a shared copy made on the first evaluation after a change and
dropped by every change (all changes go through its methods; no `DerefMut`),
so evaluations between two binds share one copy. (3) `result_type` asks the
kept set whether the codomain uses its argument instead of walking it with
`mentions`. Steps are unchanged at every depth (the same comparisons run;
only their cost moved).

After, same measure: depth 100 1.30 s (0.160 µs/step), 200 5.06 s (0.156),
400 29.65 s (0.229). Separately, after (1) alone: 400 37.5 s; after (1)+(2):
200 5.27 s, 400 30.0 s. Not flat yet: at depth 400 the evaluator's `extend`
(`Rc<[Value]>` built from the closure's environment plus one, with the
clones and drops it brings) is now about 37% of the busy samples, and
rebuilding the checker's shared copy after each bind about 6%. Both are the
flat-array environment itself: walking a telescope of k binders copies
O(k²) values. Left as a finding (a persistent environment is an evaluator
redesign), as is `Term::mentions` on each checked `let` body (about 5%: the
SW-7098 proofs nest a `let` per branch, and each walks its whole body).

### SW-7098: branch equations of an `if … else if …` chain share its tail; depth 100 from 13.2 s to 1.5 s CPU, depth 200 from over 120 s to 6.8 s

A definition that is one chain of `if n == 1 then 1 else if n == 2 then 2
else … 0` was cubic to check (release `check --no-cache`, user CPU,
`STITCHWORT_JOBS=2`, measured): depth 50 1.82 s, 14.0M steps; depth 100
13.2 s, 105M steps; depth 200 over 120 s. Profiled, it looked like the
kernel's conversion, but with equation generation switched off (a temporary
hack) the definition itself took 26K steps at depth 50 and 89K at 100: 99.8%
was its D+1 branch equations (`f.eq.ifFalse….ifTrue`), which `--timings`
books under the definition. Equation k is proved by k nested `J` steps
(`ite_step`), and each step's motive wrote the rest of the chain out twice,
so equation k was about k·D nodes and the set D³ (14.5M nodes at depth 100);
the kernel only reads it, linearly.

Now `BranchLib::steps_proof` binds each taken branch along a run of two or
more `if`/`if h:` steps once, as a `let` (`%tail := _ => next call`, the next
call's own branch the next `let`'s variable), and each step's call names its
branch by the variable. A `let` is transparent, so each step proves the same
statement, and the branches the two sides of a comparison share are one value.
Statements are unchanged; proofs of equations with a single `if` step are
unchanged (no `let`). After, same measure: depth 50 0.66 s, 2.1M steps; 100
1.51 s, 8.2M; 200 6.75 s, 32.8M; 400 41.8 s, 131M. An `if h: n = i` chain
(`Decidable.elim`, shared the same way) at depth 100: 12.0 s and 37.0M
steps to 1.70 s and 6.1M. Steps are now quadratic
(the statements' hypotheses alone are D²/2). Time per step still grows with
the depth (0.076 µs at 50, 0.27 µs at 400): uncharged kernel work that grows
with the context, as the environment is copied into each closure made (`Env`
from the checker's `Vec`) and free-variable walks in `identical`'s closure
comparison; left as a finding. Tried and dropped: finding a closure pair's
free variables only once its bodies matched (`Same::Envs`): no change in
kernel time, 8M more steps at depth 200 (the record of pairs seen starts at
another point), so reverted.
### SW-7104: the per-leaf impossible-arm scan stops cloning and formatting; nested Text matches at depth 300 about 10% faster

After SW-7086 the depth 300 nested Text match (`gen.py text 300`) took 4.2 s
elaboration, 9.26 M steps. `sample` over the whole check, shares of the
case-tree checking (`check_num_case_tree`): `Ctx::refined` 28% (`refine_in`
on the variables that mention the split `t`: each of the D hypotheses
`t = "a_i"` is rebuilt at each split, plus a clone of every skipped
variable), `enter_leaf` 19% (nearly all `note_written_arm`'s
`impossible_reason`, which looks at every variable in scope at every leaf),
`restore_values` 9%, `quote_folded` 9% (`matching::as_written::search` quotes
the types of the `base` variables for each `match`; the D hypotheses on `t`
mention the scrutinee, so none is `untouched`). Those are all the square of
the depth by construction, with a small constant: each of D matches meets
the D hypotheses on `t`. `refine_in` is in crates/core, so left alone.

Changed the elaborator's scan: `impossible_reason` built a `format!` name
for every variable (20% of the scan) and cloned each type to force it;
`ctor_equation_with` and `ctor_side` cloned both sides of every equation
and the constructor's fields before the data type's filter. Now the name is
built only when a reason is found, types and sides are forced by reference
(`force_ref`), and the right side is looked at only when the left is a
constructor. Same results; steps unchanged. Release `check --no-cache
--timings=all`, `STITCHWORT_JOBS=2`, the definition's row (elaboration ms,
steps), user CPU of the whole check, two runs each at 300:

| depth | before | after |
|---|---|---|
| 100 | 322 ms, 1.14 M; 0.91 s | 297 ms, 1.14 M; 0.90 s |
| 200 | 1678 ms, 4.40 M; 2.46 s | 1534 ms, 4.40 M; 2.31 s |
| 300 | 4210/4230 ms, 9.26 M; 5.15 s | 3714/3727 ms, 9.26 M; 4.66 s |

(The equations' row, 5.3 M steps at 300, is unchanged.) Not tried: sharing
the context's vectors between a split and its parent (needs persistent
vectors in `Ctx` and `refine_in`'s output), and skipping the scan for
variables whose type is unchanged since the parent.
### SW-7086: a case split skips the variables that can't mention the one split; nested Text matches at depth 200 from 47.5 M to 4.4 M steps

After SW-7082, text matches nested 200 deep still took 4.7 s CPU. Not the
kernel and not the branch equations: release `check --no-cache
--timings=all`, `STITCHWORT_JOBS=2`, the definition's row (elaboration ms,
kernel ms, steps), with `STITCHWORT_NO_EQUATIONS=1` the same within noise:

| depth | before | after |
|---|---|---|
| 50 | 185 ms, 7 ms, 2.2 M | 89 ms, 7 ms, 0.40 M |
| 100 | 768 ms, 16 ms, 8.9 M | 331 ms, 15 ms, 1.14 M |
| 150 | 2177 ms, 30 ms, 24.4 M | 910 ms, 30 ms, 2.58 M |
| 200 | 4331 ms, 43 ms, 47.5 M | 1792 ms, 43 ms, 4.40 M |

(The equations' row: 0.7/1.4/3.1/4.1 M steps, 0.06 to 0.4 s, unchanged.
Times under load 13 to 26, so read the steps.) `sample` of depth 200: the
elaborator's case-tree checking (`enter_branch`, `check_num_case_tree`)
calling `kernel::substitute_folded` (`check::substitute_in`'s `Rebuild`) on
the whole context, three times a split (values, types, goal). Counters: about
25 splits a level, each level binding about 12 variables, so a split at depth
200 refines some 2,400; 22.5 M values visited in all, two visits each; the
reread values (closures and the like) were only 8,469. The kernel's own case
refinement is cheap, since each `match` is lifted into a helper with a small
context.

Now the elaborator's context keeps, per variable, its *reach*
(`check::substitution_reach`): the level from which `substitute_in` gives its
value and type back as they are (every variable in them below it, with the
context's facts, and nothing `Unchanged` turns down; a glued call only while
gluing). A split of `x` (`Ctx::refined`, `check::refine_in`) copies the
variables whose reach is at most `x` without looking at them; the result is
the same value for value, since those are exactly the values `Rebuild` would
have returned as they were. Reach is worked out once per context and carried
into the branch for every variable that came back as it was. `Rebuild` also
reuses its work list between values. A first attempt, one `Rebuild` for
values, types and goal together, saved nothing measurable.

Left: the split still copies the context's vectors (quadratic, but a copy per
variable), and the rest of depth 300's 5 s is spread over other per-leaf work
in the elaborator: `quote_folded` (16%), `note_written_arm` and its
`different_ctors` (10%), `refined` (7%).

### SW-7082: nested Text matches rank their scope in one pass; depth 200 from 8.6 s to 4.7 s CPU, the rest is the kernel's case refinement

Deeply nested matches on a text (`match t with | "a0" => (match t with | "a1"
=> …`) were superlinear: release `check`, user CPU, `STITCHWORT_JOBS=2`,
depth 50/100/200: 0.3/1.3/8.6 s (measured; array matches 0.09/0.24/0.91 s,
Nat matches 0.03/0.06/0.15 s, so text is the outlier). `sample` of depth 200:
998 of the busy samples on top of the stack in `stable::sort_by_key` called
from `written_order` (crates/elab/src/lib.rs), which ranks the `start`
variables in scope for each leaf with `lift::rank`, a linear `position`
search per variable: quadratic per leaf, and `start` grows with the depth.
Now one pass builds a level-to-place table and the sort reads it (same
keys, so the same order; the duplicate check there is a table too). After:
depth 50/100/200 0.75/0.92/4.7 s (depth 150: 4.0 s to 2.5 s). Not done: the
next hotspot is `substitute_in`'s `Rebuild` in `crates/core/src/check.rs`
(case refinement substitutes the scrutinee through the whole context at each
refinement), a kernel change; the remaining superlinearity is its.

### SW-7068: `arithmetic` on a long left-nested stuck sum is linear; 12,000 terms over 60 s to 3.9 s, 30,000 over 60 s to an `E-RESOURCE` in 8.6 s

`arithmetic []` on `0 + h a + h a + … = h a + h a + …` (`h` free) ran past a
minute at 30,000 terms. Release `check` times before: 1,000 terms 2.9 s, 3,000
6.8 s, 6,000 28 s, 12,000 over 60 s (stopped; evaluation steps reached 250
million): quadratic. Profile (samply, 4,000 terms, `--no-cache`): 89% in
`Quoter::mul_left`, 66% of it in `quote_folded` of its first operand `t`.
In a left-nested sum `t` is the rest of the sum, and `mul_left` runs at each
of the n levels and read `t` back whole each time. Now `t` is read back only
as far as the part it is compared with (a larger term can't be equal), and
the first part, which is `t` itself, isn't compared. After: 3,000 terms 2.5
s, 6,000 1.4 s, 12,000 3.9 s, 30,000 8.6 s ending in the `E-RESOURCE` ("nested
too deeply") that SW-1936 saw. Test
`elaboration::nesting::arithmetic_on_a_long_stuck_sum_is_not_quadratic`.

### SW-1876: the parser's bracket depth is a per-declaration table; a 20,000-line comma-first list parses in 28 ms, not 7.9 s

`continues_bracket` and `bracket_depth` (`crates/syntax/src/parser.rs`) counted
brackets from the declaration's start on every call, and a line starting with
`,` or a closer at the block's column calls them on each peek. Profile (macOS
`sample`, `stitchwort check` of a generated 20,000-line comma-first list in a
`let` block, main's release binary): all 2018 main-thread samples in
`continues_bracket`; `check` took 8.04 s. Now `depth_before[i]` is built once
beside `matching`, and both are a subtraction. Timing test
`layout::a_long_comma_first_list_in_a_block_parses_in_linear_time` (nextest,
parse only): 7.93 s before, 0.028 s after. Trees and errors unchanged (the
parser unit tests and layout tests pass). One more `Vec<i32>` per declaration.

## 13 Dec 2026

### SW-6854: four `Text` helpers back to hand recursion; folds and maps cost 2 to 3 times in the checker's evaluator (accepted, explained, general fix proposed)

- **Status:** kept (Opus). `crates/elab/src/std/Text/Basics.sw`
  (`Text.foldChars`, `splitChars`, `textsOf`, `charListsOf`, each with
  `@[allow "fold"]` and its measured cost), `crates/rt/src/natives.rs` (the
  four text pins back to their old hashes). Proposal:
  [../proposals/pure-row-evaluation.md](../proposals/pure-row-evaluation.md).
- **Problem.** SW-6837 (`f7ba765d0`) wrote the four as `foldRight` and
  `map`; `text-split-join` went from 1,392,370 to 3,150,608 steps (+126%),
  586,605 to 1,488,697 allocations (+154%), 5.4 to 19.8 MB peak heap.
- **Measured** (`stitchwort-bench --no-time`, one helper restored at a
  time): `splitChars` +1,010,088 steps and all 14.4 MB of the extra heap;
  `textsOf` and `charListsOf` +374,075 steps each (about 190 a list
  element). `Text.foldChars` on its own (a scratch benchmark, `Text.fold big
  0 (c n => Succ n)`, 10,000 characters): 360,226 to 1,110,306 steps, 1.8 to
  11.4 MB.
- **Why.** `map` and `foldRight` are effect-polymorphic, and the checker's
  evaluator runs them through the row eliminators (`bindDv Total Empty` to
  `bindIn Empty` to `k c`) that the runtimes specialise away. Emulated in
  std (the proposal's §2): eliminators 59% of the extra steps and nearly all
  the extra heap, bind continuations 9%, calling `f` through a closure 22%,
  the rest 10%. Not a native that stopped firing, nor an intermediate list.
- **After.** `text-split-join` 1,392,370 steps, 586,608 allocations,
  5.4 MB: the baseline. Only this row was run; the change restores the definitions every row had before SW-6837.
- **Rejected here:** keeping the folds and re-recording the baseline.
  The general fix (proposal option A, a kernel shortcut for the eliminators
  at the pure row) is estimated to take `text-split-join` to about 2.0 to
  2.1 M steps written as folds, still over the 10% bar, and needs Matt's
  decision, so it is not built here.

### SW-6770: `Unpack` empties its token cell without a drop call per field; 0.2% fewer instructions (not worth much)

- **Status:** kept (Sonnet), though it barely pays. `crates/rt/src/value.rs`
  (`Value::erase`), `crates/rt/src/machine.rs` (`Instr::Unpack`).
- **Problem.** SW-6766's profile (docs/reviews/SW-6653-stage0-baseline.md
  section 8) had `machine:run/Unpack` at 7% of self time on `expressions`
  and `scan`.
- **Profile** (samply 4 kHz, `trace` profile, the machine, `run --machine`,
  day 18 x18 and day 3 x20 as in section 8.3, dSYM copied beside the binary,
  `dev/samply_by_source.py` with the raw inlined frame lines added in a
  scratch copy; `expressions` 12,086 samples, Unpack 969 with its callees,
  863 self). By line of machine.rs, inside Unpack: 27% (`expressions`) and 34%
  (`scan`) of its samples are the out-of-line `drop_in_place::<Value>` called
  from `*v = Value::Erased` in the loop that empties a unique cell kept as a
  reuse token (line 1562), one call per field, most of them fields
  already moved out; the weak/strong count check in `Rc::get_mut` is 8 to 10%,
  the clone in the shared path 8 to 9%, the `mem::take` of `src` 6 to 7%. The
  freeing of cells is `Fields::drop` and is not Unpack's own.
- **Change.** `Value::erase` overwrites a value that owns nothing (erased,
  `Nat`, `Int`, `Float`, `Tag`) with `Erased` without calling the drop
  glue. The token path uses it.
- **After** (measured). Machine, `run --machine`, three interleaved runs each
  at load 5 to 7, `/usr/bin/time -l`: `expressions` 39.53 to 39.47 G
  instructions (-0.17%), cycles 9.22 to 9.19 G (-0.3%), time 2.95 to 2.93 s;
  `scan` 38.81 to 38.74 G (-0.19%), cycles 8.84 to 8.82 G, time 2.82 to
  2.81 s. `task bench:instructions` (the native programs, which do not run
  `Unpack` in the machine): `expressions` 153.21 to 153.17 G (-0.02%),
  `scan` 166.06 to 166.01 G (-0.03%).
- **Why so little** (reading of the profile, not separately measured). The
  sample share at that line is skid onto the call: the glue for an `Erased`
  field returns after one tag test. The rest of the 7% is the dispatch of a
  very frequent instruction, not a slow path taken too often: the count
  check, bounds checks and field moves are about as small as this
  representation allows.
- **A cheaper form would be codegen.** Fewer `Unpack`s, or ones that move
  fewer fields, would save more: `borrow.rs` already turns lent unpacks into
  `Peek`s, so the remaining lever is the compiler emitting `CtorReuse`
  that reads straight from the unique cell. Not estimated or done; it is a
  design question.
- **Not done.** `sw_unpack` and `sw_drop_reuse` (native helpers) have the
  same loops; unmeasured, so left.

### SW-6746: `cases` reads a context's hypothesis parts once; `cases-hypotheses-first` 855 to 781 ms (-9%)

- **Status:** kept (Sonnet). `crates/elab/src/auto.rs`.
- **Problem.** SW-6708's stage 2 made `cases` open the parts inside the
  hypotheses (`open_parts`), which reads them (`auto::hypothesis_parts`: the
  sides of `∧`s, records of proofs, what each test fact reads as) on top of
  the closer `by_hypothesis_part` that read the same parts of the same
  context a step earlier. `cases-bool` went 160 to 252 ms and
  `cases-hypotheses-first` 644 to 850 ms.
- **Re-measured first** (main at `9396ee701`, `check --no-project-cache`, std
  from the cache, 6 runs, load 6 to 7): `cases-bool` 250 ms,
  `cases-hypotheses-first` 850 ms, so stages 3 to 9 had not closed the gap.
- **Profile** (samply 4 kHz, `trace` profile, `dev/samply_by_source.py`,
  `cases-hypotheses-first`, 3651 samples): `cases:open_parts` 28% inclusive;
  `auto::hypothesis_parts*` 21% in all, of which `open_parts`' own read 9.8%
  and `by_hypothesis_part`'s 11%; `take_apart` 21%. The two reads are of one
  context: a count of `hypothesis_parts_cut` calls showed 462 misses and 461
  hits once memoised, so every node read the same parts twice.
- **Change.** `hypothesis_parts_cut` keeps its last four answers, keyed by
  the context's `identity` (equal identities mean equal contexts), the
  store's `meta_epoch` and trail length (what the metavariables are solved
  to) and the levels read. A thread-local, not a field of `Run`, because
  `by_hypothesis_part`, `Parts::of`, `open_parts` and `stuck_sides` all reach
  it from `cx` alone.
- **After** (measured, same method, 5 runs each after a warming run,
  median, old and new binaries alternating, load 7 to 8):
  `cases-hypotheses-first` 855 to 781 ms (-9%), `cases-bool` 251 to 246 ms
  (-2%, within noise). Second profile: `take_apart` 21% to 12.7%,
  `open_parts` 28% to 20.4%. Answers, proofs and hashes unchanged
  (`hash_stability` prelude, examples and projects for `cases`; `test:example
  NAME=cases`). Recovers 74 of the 211 ms the stage added to
  `cases-hypotheses-first`; `cases-bool` was not parts-bound.
- **What is left.** The rest of the stage 2 gap is not parts reading: 9% of
  `cases-hypotheses-first` is `check::rewrite_scrutinee` and 9% `local::
  local_type`, both inside the `match` each split elaborates
  (`matching::generalised`), and each node still reads its parts once.

### SW-6724: freeing a chain of one-deep-field values allocates no work list; matcher −3.6%, expressions −1.7%, seven programs −1.35% geomean

- **Why** (speed-stage2.md §2.1, SW-6723's counts in
  `docs/reviews/SW-6653-stage0-baseline.md` §7.2): every free that walked
  allocated a `Vec` work list, though 48 to 96% of walks only ever hold one
  value (matcher 92%). So: a path with no `Vec` for a cell or closure with
  exactly one deep field, and chains of them (`free_chain` in
  `crates/rt/src/value.rs`); anything else hands over to the work list.
  The free order is the work list's, value for value (a new unit test
  checks it through the allocation trace).
- **After** (measured on Speedwell, `task bench:instructions --runs 2`,
  against `--runs 3` on main at `7ec1b5c28`; spreads under 0.2%): matcher
  −3.63%, disk −1.09%, expressions −1.73%, scan −0.80%, dijkstra −0.68%,
  octopus −0.67%, bridge −0.86%; geomean −1.35%. Time (macOS `time -l`,
  base and branch interleaved, 3 rounds, 5-minute load 4 to 5, means):
  matcher 1.72 → 1.63 s, disk 3.34 → 3.29 s, expressions 11.54 → 11.35 s,
  scan 12.01 → 12.05 s (noise).
- **Dropped on the way** (instruction counts against the same base, so the
  next attempt doesn't repeat them). A `Vec` work list with its bottom value
  inline (as SW-2443's "one-slot" try, which also lost): matcher −2.0%, scan
  +0.9%, disk +0.7%. The same with the inline slot used only until a second
  value appears, threaded through every `take_children` as a generic sink:
  scan +0.9 to +1.1%. Then the current shape, but with `free_chain`'s
  hand-over calling `take_children` itself: matcher −3.4%, scan +0.8%,
  expressions +0.5%. The profile showed why: a second caller took
  `take_children` out of line from `free`'s loop (313 ms self on scan);
  handing the value to `free` instead fixed it. The lesson for this code:
  the saving per walk is one mimalloc allocation and free (about 0.8% of
  scan's time in all), so any extra work on every free, or a lost inline,
  eats it; profile each variant.
- **Not done**: step 1 (the work list kept for the run, or recursion to a
  fixed depth; predicted under 2% on disk and expressions), freed cells to
  the cell cache, and one-allocation closures.

## 12 Dec 2026

### SW-2135: specialisation stage 1a; core ten native instructions −16.5% geomean, octopus −52%, matcher −54%

- **Status:** merged (`d12aa48643`). Lane on Speedwell.
- **Change** (`crates/rt/src/opt.rs`): stage 1a of the native speed push (D4058), specialise as Lean's `specialize`: copies of recursive functions for capturing closures, partial applications of variables and dictionaries built from variables, nested up to three deep; copies of non-recursive loop entries (`Map.get`) for what they pass on; closures applied where they are made lifted to a function; copies called with constants specialised again; and a size budget (the program's size, at least 32,768) and 64 copies per function replace the cap of 64 copies a program.
- **Measured** (instructions retired, native): core ten geomean −16.5%; octopus −52%, matcher −54%, bridge −12%, memory-game −9%, dijkstra −5%, the rest within 0.3%.
- **Files:** `docs/reviews/SW-2135-stage1a.md` and `docs/reviews/SW-2135-review.md`.

### SW-6662: specialisation stage 1b; core ten −3.6% geomean, dijkstra −21.8%

- **Profile before** (`apply-sites` build, `run --machine`): the applies stage 1a
  left on disk, dijkstra and octopus were not what its notes guessed (recursion
  through `%match` helpers: those copies already meet in the copy cache and
  become directly recursive). They were: (1) a function that doesn't recurse
  given constant dictionaries (`Map.insertIn Nat.instOrd Nat.instOrd`) wasn't
  copied, since Lean's rule took a dictionary global as something only to
  apply; (2) `Pair.instOrd` inlined in a loop was a `let` block around a
  record of closures, so its `compare` wasn't known and every insert applied
  a partial application of `Pair.compareWith`; (3) derived equality built
  `List.instDecEq (List.instDecEq d)` under a `let` that `apply` didn't see
  through, and `Bool.instDecEq` is a constant naming `Bool.decEq`.
- **Change** (`crates/rt/src/opt.rs`): copies of non-recursive functions for
  known functions and dictionaries they apply, take apart or pass on; a
  constant naming a global function is read as it; `(let a = e; f) x` is
  `let a = e; f x`; a record of functions is let-floated and its closures
  named, so it is known; nested function values (`Known::Nested`) are shapes,
  and applied where read only if that builds nothing again.
- **After** (measured, `task bench:instructions --set core --runs 1`, against
  this branch's base 3ccd1fee4): dijkstra −21.8%, disk −5.4%, octopus −4.8%,
  bridge −1.6%, memory-game −0.4%, the rest within ±0.03%; geomean −3.6%.
  Applies at program sites: disk 17.9M → 3.6M, dijkstra 15.4M → 7.5M,
  octopus 3.27M → 2.2K. Outputs unchanged.
- **Steps** (SW-6699): the `nat_shaped` example's least step limit went 264
  → 258 (frames unchanged at 11), outputs and traces the same; the copies
  remove calls. A non-recursive helper such as `slow` in
  `examples/accept/memoise-once.sw` is now inlined into its caller, so its
  lambda has no profile row; that test counts `Std.List.map` (362) instead.

### SW-6648: day 9's board reads tiles through a table, not list walks; part 1 on the machine 7.4 s to 4.9 s user, 29.7M `Std.List.get` calls gone

- **Profile before** (`stitchwort run --machine --profile Aoc.Year2026.Day09.Bench.part1`): `Std.List.get` 32% self, 29,753,867 calls; next `Map.Tree.balance` 13%.
- **Cause:** not the Array natives, which bind and are used (a test now says an `Array` read has no `List.get` frame). The calls were `Board.isUnobstructed` and `getCandidateShapes` using `Grid.at`, which walks the rows as lists, O(row + column) per read (its doc says to use `Grid.lookup` for many lookups).
- **Change:** `Board` carries `tileAt := grid.lookup`, built once at parse; the two readers use it. No change to the runtime.
- **After:** no `List.get` row; same answer (7991196083). User CPU 7.41 s to 4.89 s, one run each under load 50-100, so the time is rough; the call count is exact. Native code reads the same lists but each step is cheap there, so the saving is smaller.

### SW-6621: AoC's constraint solver switches to the array store; day 9 runs 9x faster, same answers

- **Problem.** The old solver kept candidates in maps and copied stores in search: 2026 day 9
  took 23 s natively, nearly all of it in the solver (docs/proposals/array-solver.md).
- **Change.** Stage S7 of the array solver (D4051): days 6, 7 and 9 and the tests move to it, the
  old solver and its proofs are deleted, and day 9's board problem passes `grid.index`. New
  `task bench:solver` (bench/solver/bench.sh): day 9's three targets natively, best of 3 user
  CPU, peak memory.
- **Result (measured, day 9's input, native, user CPU, Speedwell at load 6-9).** Answers
  identical before and after (P1 7991196083, part 2 and RO 8684207471; days 6 and 7 too).

  | Benchmark | Old solver | New, `bench:solver` | Target |
  |---|---|---|---|
  | `main` (P1 and PK together) | 23.13 s | 2.51 s | |
  | P1, `deduce` | 3.75 s, 112 MB (S1) | 1.00 s, 89 MB | ≤ 1.1 s |
  | PK, pockets | 19.65 s, 136 MB (S1) | 1.80 s, 111 MB | ≤ 3.5 s |
  | RO, reading-order search | 16.61 s, 145 MB (S1) | 6.83 s, 135 MB | ≤ 6 s, ≤ 145 MB |

  The old per-target times are S1's (SW-6615, same machine); today's old `main` run agrees with
  their sum. RO still misses its time target, by 0.8 s: its profile is `noEarlyLoop`'s chain walks
  and sets (`Map.Tree.balance`/`insertWith`), not the store.
- **Array copies** (`run --machine --profile`): none on eight queens (S2 counted 931 in
  `Store.step` before 59f0ac39e) and none on day 9's three targets.

## 18 Dec 2026

### SW-6569: a pattern `let`'s zonk evaluates only the `let`s its value reads; 1,000 pattern lets 28 s to 2.8 s, the square in memory remains (SW-6568)

- **Problem.** `let (v, w) := (1, i)` repeated n times: time grew about 4x
  a doubling at 500 lines and 6x at 1,000. Release binary, `check
  --no-cache`, `/usr/bin/time -l`, user seconds / peak RSS, measured on a
  loaded machine. Pattern lets, before: 125 lines 0.70 s / 202 MB, 250 1.20
  s / 275 MB, 500 4.9 s / 561 MB, 1,000 27.5 s / 1,793 MB. Plain
  `let v := i` for comparison: 125 0.60 s, 250 0.61 s, 500 0.60 s / 226 MB.
- **Cause.** Profile (macOS `sample`, 500 lines): nearly all time in
  `zonk_let` under the final zonk, top frames `eval`, `Value::clone` and
  its drop. A pattern `let` is a `let` of the tuple and a `let` per
  variable whose value is a projection of the tuple, so every variable's
  value mentions an enclosing `let`. `zonk_let` then reads its value back
  "as elaborated" (SW-5953) by evaluating the normal form of every
  enclosing `let` into a context, one `eval` per enclosing `let` per `let`:
  n^2 evaluations (187,500 for 250 lines, 750,000 for 500). Plain lets
  don't mention an enclosing `let`, so skip the step.
- **Change.** Only the enclosing `let`s the value reads, directly or
  through another one's value (a closure over the `lets`), are evaluated;
  the other slots stay variables, which they would be read as anyway.
  Same values read, same results.
- **Result (measured).** Pattern lets: 250 lines 0.62 s, 500 1.0 s / 591
  MB, 1,000 2.8 s / 1,789 MB (28 s before). Evaluations: 500 for 250 lines,
  1,000 for 500 (two a line). What remains is SW-6568's square in memory
  (a full `Ctx` copy per queued check): 1,000 lines still peak at 1.79 GB.
  Guard: `nesting::a_long_pattern_block_does_work_linear_in_its_length`
  (counts the evaluations; fails before: 187,500 then 750,000).

## 11 Dec 2026

### SW-6557: the effects memo stops recording a block's whole tail at every `let`; a quarter less memory, a third less time on 2,000 lines, the square remains

- **Problem.** `nesting::long_blocks` (a `def` of `let v{i} := {i}` lines
  just past the nesting limit) held 5.8 GB in the all-tier run. Release
  binary, `check --no-cache` of the same shape at n lines (`/usr/bin/time
  -l`, measured, on a loaded machine): 500 lines 250 MB, 1,000 457 MB,
  2,000 1,226 MB (2.5 s); 12,500 reached 4.9 GB after 4 minutes, stopped.
  Above a base of about 200 MB the growth is the square of n.
- **Cause.** Two squares. (1) The effects pre-pass's memo
  (`performs_memo`) walks the rest of the block at every `let`, in a context
  with one more name each time, so each walk records a fresh key for every
  later line, and all stay while the nested scopes are open. (2) Each
  queued check (a number literal waiting for its default) keeps a copy of
  the whole context (`Ctx::save_sharing`: `env`, `types`, `names`, `scope`
  with its strings, `lets`, ... each as long as the nesting), and sharing
  only joins checks queued in the same context, so each `let` keeps its
  own. `let v := ()` still costs 548 MB at 2,000 (the `let` with the
  annotation 596 MB), against 1,000 MB for number literals.
- **Change.** The effects walk stops recording once it has gone into a
  `let`'s body: only the `let` itself is recorded, as the body is asked
  about again under a different key a line later (so none of the entries was
  looked up). The answers are unchanged: the memo is only a cache.
- **Result (measured, same machine state).** 2,000 lines: 1,226 MB to
  1,001 MB, 2.5 s to 1.5 s real (1.95 to 1.41 s user); 1,000 lines 457 to
  391 MB; 500 lines 250 to 242 MB. The square in (2) remains: it needs the
  context's vectors to share their common prefix (a persistent vector), a
  change to every `Ctx` field.

### SW-6542: a project's `lint --fix` blames a refused fix through what the failing declaration uses; no gain on the measured case, where every fix is upstream

- **Problem.** `lint --fix` on tools/fmt's `Fmt` took about 35 min (SW-6525):
  a batch the trial refuses is retried in halves, and each trial re-checks
  the dependent namespaces, `ElementsProofs.anyHug` among them.
- **Measured** (release, `STITCHWORT_JOBS=2`, load 20 to 60, a copy of
  tools/fmt with its cache, `Fmt/Rules.sw` put back to its text before
  SW-6525's sweep, `lint --fix --dry-run src/Fmt/Rules.sw`): 6 rounds, about
  12 min. Same-term round 6 s; then the convertible fixes (three, all of
  `match`-to-`matches`/`match some` kind): 3 fixes refused 245 s, 1 kept
  75 s, 2 refused 203 s, 1 refused 219 s, 1 kept 11 s. The refusal is 32
  problems in 27 declarations of dependent namespaces (`bodyAfter`,
  `OutputStatements.*`, `TouchProofs.brokenSteps`, ...); the refused trials
  are 3 times a kept one's cost because `anyHug` fails with
  E-CASES-BUDGET and is then re-checked with unfolding, to over 500 million
  steps ("still checking `Fmt.ElementsProofs.anyHug`" notes). So the
  retries are the cost (three refusals, 667 of 760 s), not one slow check.
  A trial elaborates every namespace that uses an edited one in full
  (`trial`'s `affected`), not only the declarations that use what was
  edited.
- **Change.** SW-6506's blame through uses (a library error at a declaration
  is blamed on the one fix among those it reaches) was only for the
  library: the project's host knew no uses. Now `LiveProject` gives
  `declaration_uses` (what each definition mentions, no hashing, kept until
  the next step), the host qualifies names with their namespace, and a
  refused project trial's diagnostics (any code) start the walk. A batch
  where exactly one fix is upstream of the failing declarations is blamed
  at once, without halving; the run also says how many of the fixes are.
- **Result (measured).** The same run: 3 of 3 fixes are upstream of the
  failing declarations (distances 1, 1 and 5 from them; used directly by 2,
  5 and 0 of the 27), so nothing is blamed and the halving is unchanged
  (round 2: 234 s and 274 s refused in the two runs). A test where one of two
  fixes is upstream of a failing theorem takes 2 rounds, not 3
  (`a_fix_found_through_what_a_failing_theorem_uses_is_refused_without_halving`).
- **Not done.** Narrowing by distance (blaming the nearest fix) would not
  have told these apart, and can refuse an innocent fix. What would cut the
  cost is cheaper refusals: a refused trial need not re-check a declaration
  that already failed with unfolding (about 60% of its time here), or
  reuse the failing declarations of an earlier refused round to try the
  fix that is not upstream of them first.

### SW-6530: the check cache keeps the two newest other builds, not a day of them; tools/fmt's folder 2.0 GB to 0.6 GB

**Problem.** Main's `tools/fmt/.stitchwort/cache/check` held 118,867 files,
1.96 GB: nine builds in 24 hours, seven of them with about 17,100 entries
(180 to 254 MB) each, because a build's entries were kept for a day
(`GRACE`) however many builds there were. SW-6524 stopped writes listing the
folder, but the disk use, the first write's sweep over all of it and
`read_others` (carry-over) were still proportional to it: `read_others`
relisted the folder, and cloned the 120,000 names, whenever the folder's
modification time had moved since its last listing, which this build's own
writes do.

**Change.** The sweep keeps, besides this build's entries, those of the
two other builds that last wrote or replayed an entry (`OTHER_BUILDS_KEPT`),
and deletes the rest once an hour old (`CHECK_GRACE`, was 24 h), except each
unit's newest entry of any build, as before, which carry-over may read. The
newest other build is always kept, and a worktree sharing the folder is the
second. `read_others` lists the folder once, into a map by unit and key, and
never again; an entry written or deleted since is missed or found gone, which
is a miss. Entries are still found only by key, so no wrong hit is possible.

**Result (measured).** On a copy of main's cache (`cp -a`, so modification
times kept), `check Fmt` after editing one file, once on main's binary and
once on this one:

| | files | size | `check Fmt` wall time |
|---|---|---|---|
| before (24 h grace) | 123,464 | 2.04 GB | 98 s |
| after (2 builds, 1 h) | 36,952 | 0.62 GB | 100 s |

The wall time is the check's own; the sweep is a few seconds of it either
way. A folder now stays at about three builds' entries (3 x 250 MB for
tools/fmt) however often main is rebuilt.

### SW-6524: a check cache write no longer lists the whole folder; tools/fmt's `Syntax` checks cold in 78 s, not over an hour

- **Problem.** `stitchwort lint Syntax` in `tools/fmt` ran past 11 min
  without finishing (SW-5970), and a cold `check` of the project took about
  28 min (SW-6511), while an AoC day lints in about 40 s.
- **Measured.** `lint` is `check` with lints printed: same route, same
  cache (a warm `check Syntax` then `lint Syntax`: 1.1 s). The worktree's
  cache, cloned from main's, held 119,677 entries in `check/` (seven
  builds' worth, about 17,000 each). A cold `check Syntax` (a new build, so
  every entry a miss), `STITCHWORT_JOBS=2`, release: unfinished at 5 min
  45 s, having written about 650 of the run's 11,900 entries (1.9 a
  second). `sample` of the worker thread: 2,749 of 2,761 samples under
  `CheckCache::write`, in `evict`'s `read_dir` of the whole folder (a
  `getdirentries` pass over 120,000 names, then their paths) after every
  entry written. At that rate the run would take about 100 min; elaboration
  itself was under 1% of the samples.
- **Change.** Only a run's first write lists the folder (its sweep of
  other builds' old entries and stale temporary files needs the whole
  listing). It notes this build's entries in a sorted set, which the run's
  own writes and deletions keep up to date, and later writes find their
  unit's older entries there by prefix. An entry another process writes
  during the run is missed until a later run's sweep: a few more files for
  a while, never a wrong hit, since entries are read by key. Names, hashes,
  what is kept and check results are unchanged.
- **After** (same cache, now 132,000 entries, new build): cold `check
  Syntax` 77.7 s, 1.5 GB peak; cold `check Fmt` (Syntax replayed) 23.1 s,
  2.0 GB; warm `lint Syntax` 1.1 s, warm `lint Fmt` 1.3 s. For comparison,
  a cold `lint Syntax` in an empty cache folder: 69.6 s, 1.5 GB, so the big
  folder now costs about 8 s, not most of the run.

### SW-6508: profile `lint --fix` on a project; a trial's fill ahead counts the namespaces its edits re-elaborate

- **Problem.** `lint --fix` over all of `aoc/` ran past 60 min on 30 Nov
  (SW-5175). The project route was never profiled. Measured here with
  temporary timers (dropped again) around the phases of a run: `STITCHWORT_JOBS=2` or 4,
  Speedwell under load 8-15, release build.
- **Profile.** (1) Warm check cache, one-day targets: whole run 1-2 s
  (`--fix=membership-list Aoc.Year2020.Day10` 2.0 s, `--fix=bounded-forall
  Aoc.Year2020.Day01` 1.6 s, `--fix=matches Aoc.Year2021.Day12` 1.4 s).
  Listing the candidates after each round (`lint_candidates`) is 1.5-3.7 ms,
  the before-trial hashes and diagnostics of the affected namespaces
  0.01-0.6 s, comparing hashes after the trial 5-200 ms, `restore`
  (checking the old texts again) is a cache hit. (2) Cold cache,
  `--fix=method-section src/Aoc/Common/Proofs/Propagation.sw` (30 namespaces
  use it): 52-71 s in all; 38 s of it is the first check (`Aoc.Common`
  elaborated 9.6 s, then a fill ahead of the other 30 namespaces 28 s), the
  trial 11 s, and that is the edited namespace `Aoc.Common.Proofs` being
  elaborated again (10 s); the 30 namespaces that use it replay in 1-70 ms
  each (the interface digest cuts them off). (3) The trial's re-check is
  elaboration of the namespaces the edit changes, nothing the fixer adds.
  Without the project cache (no fill ahead) the same trial is serial: 50 s.
  (4) `FixHost::uses` isn't needed on the project host: `blame_by_uses`
  answers only for a library that no longer loads (`E-STD`), which a
  project's trial never reports; a project trial's diagnostics and changed
  declarations name their declaration, which `blame` follows.
- **Change.** A trial that edits many files at once checked them one after
  another: the fill ahead (the parallel pre-check `check --jobs` does) fired
  only when six or more namespaces use the one just checked, and a round's
  edited namespaces (an AoC day's `Spec`, `Proofs`, `Tests`) mostly have no
  users. `LiveProject::trial` now tells the live project which namespaces
  its edits re-elaborate (`expect_fresh`, the edited ones and what uses
  them, the set it already computes for the comparison), and the fill
  counts them too. What a trial accepts or refuses is unchanged: the fill
  only fills cache entries.
- **Result.** `--fix=unused-import --dry-run` on `Aoc.Year2024.Day06`,
  `Day15`, `Day16`, `Day24` (63 fixes in 28 files, cold cache each time,
  4 jobs): the round's trial 4.6, 4.7, 4.9 s before; 3.2, 3.3, 3.9, 3.9 s
  after (about 20-30%; the whole run's 23-38 s is dominated by the cold first
  check and varied with load). A whole-project run's first round (hundreds of edited
  namespaces) should gain more, but wasn't measured (whole `aoc/` runs are
  Overmind's).
- **Not changed / left.** The cold first check dominates a run's time
  (`Aoc.Common` elaborates 9.6 s on its own, serially, before anything fills
  ahead); a namespace edited in one declaration is elaborated whole
  (declaration cache, [../proposals/declaration-cache.md](../proposals/declaration-cache.md));
  a failing trial is retried in halves only when no declaration is blamed.

### SW-6506: `lint --std --fix` loads the library once per trial and blames a failing declaration's fix without halving

- **Problem.** `lint --std --fix=method-section --dry-run Std` (21 sites)
  was stopped after 9.8 min in 11 rounds (measured, Speedwell, `STITCHWORT_JOBS=2`,
  under other load). A trial is dominated by loading the edited library in a
  child process (7-60 s on `Std`, by how much of it the edit invalidates);
  a kept trial whose hashes moved loaded it three times (`found_in`, then
  `--terms-of` on the kept copy, then `--old-terms` on the edited one):
  94, 118 and 124 s for three single-fix rounds, 30 s when no hash moved.
  And when the edited library stopped loading at a declaration none of the
  fixes is in (`Float.decEq`, which mentions the fixed `Float.decEqFrom`),
  nothing was blamed and the batch was halved, 21, 10, 5, 2, 1, a trial
  each; the fixes left were then tried one per round, since the group size
  never grew again.
- **Change.** (1) The child that reads a round's edited copy also judges
  the last kept round's terms against it (`--old-terms`) and dumps the
  terms of the declarations that hold a convertible finding
  (`--terms-of`, now also taking what is under each name, `X.%match1`),
  each with its hash; the host keeps that dump as the next round's old
  terms, so a kept trial loads once. Only entries whose hash moved are
  judged. A name not in the dump, or a child whose listing can't be read
  back, falls back to the two-children route. (2) A failing declaration is
  followed through what the kept library's declarations mention
  (`DeclHash.uses`); if exactly one fix is in the declarations it reaches,
  it is blamed at once (no fix outside a declaration, such as an import, in
  the batch). (3) A group that gets through after halving doubles the next
  group instead of staying at its size.
- **Result (measured).** The same run now finishes in 111 s
  (10:30:54 to 10:32:45), 20 fixes and the one refusal, in 2 rounds
  (refused 14 s, then all 20 kept in 95 s through the fallback, since the
  first kept round has no dump yet), against more than 9.8 min unfinished. An
  earlier stage (1) alone: kept trials 30-33 s each, down from 94-124 s.
  Test: `lint_fix::lint_std_fix_blames_the_fix_a_failing_declaration_mentions`
  (two files, a planted fix: 2 rounds, was 5 on the previous binary).
- **Not done.** The first kept round still loads three times (nothing dumped
  yet); an initial dump would trade one more load for those two. A load that
  fails in a file no fix is in blames nothing, as before.

### SW-6504: Float's import cost came from SW-6444, not SW-6502

- **Status:** measured; the std change was not kept (Sonnet lane). Float's `import_cost` count went 21.3M ->
  25.1M and was blamed on SW-6502 (333 `arithmetic [..]` items dropped,
  facts read from scope).
- **Measured, not scope facts.** `check --no-cache` of the Float program
  with `STITCHWORT_TIMINGS=decls` over std with SW-6502's 60 files put back:
  26.19M steps both ways, and the `import_cost` test gives 25118969 against
  25118324 now. A per-declaration comparison of `Float/Theory.sw` before and
  after moved no declaration by more than 190k (ofNatFinite -188k, the rest
  under 20k). So reading scope costs the same as reading a listed fact.
- **Bisect** (the test at each commit, 8-10 Dec): 21.29M at 5498cb67a and
  5a374e9fc, 21.25M at 0dda0bd95, 21.25M at 7cc06564d, 24.90M at 408ea1147
  (SW-6444, L-FOLD in std). Of that commit only `Omega.toInts`,
  `Omega.scaleC` and `Omega.divC` (hand recursion -> `xs.map`) mattered:
  putting those three back gives 21471510, -3.65M, because every proof
  in `Omega.sw` computing through them paid more as a `List.map`.
- **Not kept:** the lane put the three back as hand recursion, but
  `xs.map` reads better, and the rule is readability over check speed:
  make the checker compute through `List.map` as cheaply instead (SW-6505).
  The Float bound stays at 25.1M with its comment naming SW-6444.
- **Lesson:** an L-FOLD rewrite of a definition that proofs compute through
  can cost steps in every importer; `import_cost` caught it, but its
  failure was recorded as a bound raise on 10 Dec rather than traced.

---

## 9 Dec 2026

### SW-6381: rewrite's discarded search errors are only tested; the kernel slowdown didn't reproduce

- **Status:** kept (Opus lane). `rewrite/as_written.rs` `attempt` runs
  its `search` under `check::only_tested`: every error it makes is thrown
  away (the attempt restores its snapshot and records `Failed`) except a
  resource error, which carries no notes, so the notes and their scans
  were pure cost.
- **Why it was left out.** SW-6380 measured flagging it as about 330 ms
  more kernel time on `Aoc.Common` (15-40% on about 99 declarations, same
  steps, nodes and terms) and guessed the note path warmed something the
  kernel used. The kernel shares no memo with the elaborator's notes that
  could do that: a kept unfolding made by the elaborator never serves the
  kernel (`value::Kept::fits`, epoch 0), and the conversion memos are
  emptied per comparison.
- **Measured, not reproduced** (`STITCHWORT_JOBS=1 check --no-cache
  --timings=all Aoc.Common`, alternating pairs, release builds, load 2-4):
  - At current `main` (4 pairs), unflagged → flagged medians: kernel
    (all units) 2151.9 → 2136.2 ms, elab 12815.9 → 12710.4 ms, wall
    15571.9 → 15447.4 ms (-0.8%); the three `Aoc.Common` units' kernel
    862.6 → 856.4 ms. Nodes equal (2269635).
  - At SW-6380's own commit `a37953203` (4 pairs): kernel 2139.5 →
    2151.8 ms (+0.6%), wall 15494 → 15581 ms; `Aoc.Common`
    declarations' kernel 847.3 → 848.0 ms. Per declaration, no
    `Aoc.Common` declaration moved by more than 1 ms in either set.
  - So no 330 ms effect at either commit: the original figure was most
    likely load or ordering noise in that lane's runs.
- **Not done:** no profile, since there was no difference to explain.
  Instructions not counted (no `bench:` program exercises this path).

### SW-6359: an entry's questions no longer depend on what the session loaded

- **Status:** kept (Opus lane). Code in `crates/elab/src/scope.rs`
  (`extended` keeps each extension's namespace, `extensions_by`,
  `visible_extension`), `cache/mod.rs` (`own_extensions`,
  `finish_recording`; `same_but_questions` removed) and `cache/shadow.rs`
  (`shadow_coarse_answer`).
- **The loop.** Writing a namespace entry asked `Owner(k)` of every
  extension the session held, to pick out its own
  (`finish_recording` → `own_extensions`, `cache/mod.rs`), and `x.f` asked
  it of every extension of `f`'s target (`visible_extension`). One session
  checking all of day 7 holds `Aoc.Common.Proofs`' and `Day07.Proofs`'
  extension theorems, so `Day07.Tests` kept 110 questions where a `--jobs`
  worker kept 3. An extension now keeps the namespace that declared it,
  and `x.f` asks `Extensions(target, ns)` (a read-list question, format 4)
  for its own namespace and each it imports. Day 7's entries, one session
  and two jobs alike: `Common` 39, `Common.Proofs` 34 (was 138 in one
  session), `Day07` 6 (110), `Day07.Proofs` 13 (120), `Tests` 3 (110).
  `--verify-cache` compares bytes again: SW-6358's tolerance is gone, and
  day 7 verifies clean after a plain check at `--jobs 1` and `--jobs 2`.
- **The coarse `Scan` answer** hashes the library files the namespace
  reaches (`library_reach`, set from its needs and its closure's), not the
  ones the session has loaded. `--verify-cache` at `--jobs 1` after a
  `--jobs 2` check: would miss 121 → 7 (114 `Scan` → 0); the 7 left are
  `Def`/`Data` answers about `Day07.Description` and `Std.Float.LessEq`
  that `Common.Proofs` reads when they happen to be loaded (filed
  separately). `differ=0` throughout.

### SW-6358: read lists the same in every session, and three scans narrowed

- **Status:** kept (Opus lane). Code in `crates/elab/src/cache/shadow.rs`
  (module doc: each narrowed site and why its question covers the reads),
  `cache/dump.rs` (`by_path`) and `cache/mod.rs` (`same_but_questions`).
- **Stage 3's lists weren't stable across sessions.** Main's verifier ran
  day 7's `check --verify-cache` after a plain check: `differ=2`
  (`Day07.LocationName`, `Day07.Place`) and 487 to 513 misses on unchanged
  source. Two causes, both measured with the answers' parts dumped from a
  cold session and a verify session: rows were written by load-order number
  (`records [Some(9529), …]` against `[Some(10253), …]`: a `--jobs` worker
  holds fewer declarations than one session checking everything), and a
  theorem's `stated` and `unproved` marks, which say whether the session
  proved it or took it from an interface entry, were in its answer. Rows are
  now written by path with no positions under `dump::by_path`, and the two
  marks are left out. After: `differ=0`, misses 121, all but 7 of them the
  coarse `Scan` answer, whose library-files part legitimately differs
  between a worker and the whole session.
- **`E-CACHE-STALE` for `Day07.Tests`** in the same run: the namespace
  entry's namespace-list questions depend on what else the checking session
  held (3 questions in a `--jobs 8` worker, 110 in one session; the extra
  107 name theorems of `Aoc.Common.Proofs` and `Day07.Proofs`, which
  `Tests` doesn't import, so some loop over every loaded name asks about
  each: not identified), and verify
  compared the bytes. Reproduced with main's binary: cold `--jobs 8` writes
  the 3-question entry, `--jobs 1` the 110 one. Verify now re-encodes the
  fresh check with the kept entry's questions (which `entry_holds` has
  asked) before calling it stale. From stage 1's questions (SW-6330) and
  stage 2's byte compare, exposed by scheduling, not by stage 3 or SW-6337.
- **Scans narrowed.** The abilities table is one question, `Abilities`,
  answered with every row by path as it was when the component started; a
  definition's skipped equations are `Skips(path)` through one accessor
  (`Elaborator::equation_skips_of`); `L-UNUSED-ABILITY`'s method test reads
  the definition (`interfaces_declaring`). Day 7, release, one run each,
  `--jobs 1`, `Correct.sw` restored after; before, after: cold 36.0 s,
  23.6 s (the before run shared the machine with a build; `ms=1862`,
  `1272`), 896 lists, 233 and 166 scanning; a theorem appended 1.19 s,
  0.65 s, 32 would hit both times; the binder rename in `failureOf` 2.56 s,
  2.40 s, would hit 21 → 29, would miss 10 → 2 (8 on `Scan` → none; the 2
  left read `failureOf` and `failureOf.eq2`, whose binder names changed);
  `failureOf`'s body edited 2.54 s, 2.44 s, would miss 10 → 3 (all
  `Def`). Each edit undone misses as the edit did, before and after: a
  component still keeps one list (the ticket's third item, not done).
  `differ=0`, `holes=0` throughout. `SHADOW_FORMAT` 3.

### SW-6332: read lists in shadow (check-cache stage 3): what they cost, and what they would hit

- **Status:** kept (Opus lane), pending a Fable review: it adds a read
  mark to the kernel's declaration accessors. Design: stage 3 of
  [../proposals/cache-end-state.md](../proposals/cache-end-state.md) (§4.3);
  code in `crates/elab/src/reads.rs` and `crates/elab/src/cache/shadow.rs`.
- **Change.** While a component of a project namespace is checked with a
  cache, every question it asks of the session is recorded with its answer
  (names, declarations by interface hash, table rows, instances, included
  files, the namespace list; anything else is a scan, answered coarsely),
  and the list is written beside the blunt key. The next check asks the
  list again and counts whether it would have hit, and, for a would-hit
  component elaborated anyway, whether the result agrees. Nothing is
  decided by the lists. The counts: `check cache shadow: …` under
  `STITCHWORT_CACHE_DEBUG` or `--verify-cache`.
- **The kernel's read mark** (`Env::def`, `Env::data`, a per-declaration
  epoch stamp), measured alone before the rest was built (release, day 7's
  `check Aoc.Year2026.Day07.Proofs --jobs 1`, three runs each, the first
  dropped): recording off (`--no-cache`) 20.12 s before, 20.42 s after
  (+1.5%; +1.1% in a later round with the whole recorder built); recording on
  (`--no-project-cache`) 14.67 s, 14.78 s (+0.7%). Under the 2% gate.
- **The whole recorder** (same check, `--no-project-cache`, three runs):
  14.64 s before, 15.24 s after (+4.1%); 0.37 s of it in asking and making
  the lists (`ms=` in the line), the rest the notes made during
  elaboration (the scope's lookups, about 0.1 s of it the kernel mark). A
  profile (`sample`) found nothing larger than the scope's notes and the
  `Ask` map; the map is now hashed rather than sorted, the cache's debug
  flag read once, and the coarse answer worked out only for a list that
  scanned.
- **Day 7 with the cache on** (`--cache-dir`, one run each, `Correct.sw`
  restored after): cold 22.0 s before, 23.4 s after (1.1 s of it the
  lists, about 0.7 s of that writing 906 list files); warm 0.16 s, 0.16 s;
  a trivial theorem appended 0.58 s, 0.64 s (32 lists would hit: 26 of
  them replayed from proof records, 6 elaborated and agreeing; the new
  theorem had none); a binder renamed in `failureOf`, which three
  places in the proofs use, 2.48 s, 2.60 s (21 would hit, 11 of them replayed and 10 agreeing;
  10 would miss). No list ever differed from a fresh check, and the net
  found no hole. A list the same as the one found is no longer written
  again.
- **Not done:** the lists decide nothing (stage 4); 233 of day 7's 906
  lists scan (`readings`, `auto`'s decision order, `equation_skips`,
  `abilities`, `Scope::keys`), and a scan is answered by the blunt key's
  coarse parts.
- **After the SW-6353 review's fixes** (list format 2: the fingerprint
  covers everything a component made, by range; a declaration's answer adds
  its binder names, the paths it mentions and its marks; loops over every
  declaration are scans; the net walks data types; `Made` for equations
  made on demand). Day 7 with the cache on, one run each, against `main`
  after SW-6337: cold 22.19 s, 23.05 s (+3.9%; `ms=1218`, was 1101); a
  theorem appended 0.60 s, 0.64 s (`ms=58`, was 53); a binder renamed in
  `failureOf` 2.38 s, 2.41 s (`ms=97`); `failureOf`'s body edited (`| Ok _
  => "" ++ ""`) 2.38 s, 2.42 s (`ms=97`). Counts as before: cold 896 lists, 233 scanning;
  appended 32 would hit (26 replayed, 6 agreeing); renamed and body edit
  each 21 would hit (11 replayed, 10 agreeing), 10 would miss (6 of them on
  `Scan`, from scans at `effects.rs:425`, `effects.rs:2144` and
  `equations.rs:2527`). `differ=0` and `holes=0` throughout. A first
  version hashed whole types and bodies by content (`TermWriter`) for the
  new answers: `ms=3573` cold; walking binder names as a tree and caching a
  final declaration's answer (`Caches::unhashed`) brought it to 1218.
  Restoring the source after an edit misses as the edit did: each
  component keeps one list, under its own text, and the edit's check
  replaced the lists below it.

### SW-6337: the variables a large type in scope mentions are read once per declaration: day 7's `equationHolds` 46.6M -> 36.0M steps

- **Status:** kept (Opus lane). Elaborator only (`check.rs`,
  `ignorable_arguments`); nothing the kernel checks changed, and the
  ignorable flags it sets are the same.
- **Profile** (`check --timings`, `STITCHWORT_STEP_PHASES`,
  `STITCHWORT_BIG_READBACK`, temporary step counts around each part of
  `unifies_with_instances` and per type in `ignorable_arguments`; release,
  measured). `equationHolds` was 46.6M steps: unify 21.0M, read-back
  13.9M, other 11.3M. `unifies_with_instances` came to about 24M: four
  capped first tries that ran out (2M each), first tries that succeeded
  (about 4M), `instances_first` 9.4M (its two `refresh`es 5.3M). The
  largest single cost was elsewhere: `ignorable_arguments`, run for every
  `auto` argument, reads back every type in scope, and the unannotated
  `same` and the `summed` equation (78K nodes folded) were read back 142
  times, 10.8M steps (99 read-backs over 20K nodes from this one site).
- **Change.** `context_type_mentions` keeps, for the declaration, the
  levels a type of over 1,000 nodes mentions, and gives them again for a
  type `value::same_value` finds exactly like it whose unknowns (and those
  of their solutions, found by `unknowns_in`, a walk that computes
  nothing) are solved alike or not at all, as they were: the read-back is
  then the same. Least recently used of 64 dropped. A first version keyed
  on the store's `meta_epoch` never hit (every failed comparison takes
  solutions back); one keeping only types with no unknowns at all, solved
  or not, never hit either (every elaborated type has some).
- **Results** (release, `check --carry-over --only`, measured):

  | | before | after |
  |---|---|---|
  | `Instruction.equationHolds` | 46.6M steps, 2.89 s (elab 2.65 s) | 36.0M, 2.10 s (elab 1.85 s) |
  | its read-back phase | 13.9M | 3.3M |
  | `examples/accept/large-type-in-scope-dictionaries.sw` (CLI) | 28.2M, 1.26 s elab | 17.6M, 0.46 s |

  Guarded by `library` `type_in_scope_cost`.
- **Not done:** `equationHolds` is 2.1 s, not about 1 s. Left: the four
  capped first tries (8M; skipping them when a side is stuck on a ready
  dictionary would let search choose a dictionary unification would have
  solved, perhaps to another term, so hashes could change), and the
  `refresh` of a side with no unknowns in `instances_first` (2.8M; the
  value read back as written and computed again is not the same
  representation, so solutions taken from it could be different terms).
  Both change more than counts and were left for a decision.

### SW-6343: `removeNewlyCounted` back to its plain proof; SW-6311's split definitions removed

- **Status:** measured; the std change was not kept (Sonnet lane). Proof-side only: statements and
  `removeNewly` unchanged.
- **Change.** With SW-6342's std read-back fix and SW-6314's `match` fix, the
  split is no longer needed. `removeNewlyCounted` is the pre-SW-6311 proof
  again (`removeNewlyShape` and `removeNewlyAdmits` were restored in
  SW-6314). Removed: `removeNewlyPick`, `removeNewlyPicks`,
  `removeNewlyCases`, `removeNewlyShrunkCounted`, `countKept`, `countShrunk`,
  `countShrinks`, `lastValueLeft`, `sizeOfSome`, `unboundedOfSome`.
- **Results** (release, `STITCHWORT_TIMINGS=decls`, `check --no-cache
  Aoc.Common`, `STITCHWORT_JOBS=2`): the split cost 94 ms in all
  (`removeNewlyShrunkCounted` 72.8, `removeNewlyCounted` 12.3,
  `removeNewlyPick` 4.7, `removeNewlyCases` 3.4, `removeNewlyPicks` 1.1;
  about 1.4M steps); plain `removeNewlyCounted` costs 153.8 ms (2.8M steps),
  about 1.6x the split in time and 2x in steps. `Aoc.Common.Proofs`
  elaboration 7509 -> 7667 ms (noise level). `removeNewlyShape` (9.5 -> 9.7
  ms) and `removeNewlyAdmits` (37.3 -> 36.5 ms) unchanged.

## 8 Dec 2026

### SW-6331: proof records: an appended or edited proof re-checks only itself (check-cache stage 2)

- **Status:** kept (Opus lane), pending a Fable review: a new caller of the
  trusted admission. Design: [../proposals/declaration-cache.md](../proposals/declaration-cache.md)
  §5 (D4020 to D4022), stage 2 of [../proposals/cache-end-state.md](../proposals/cache-end-state.md);
  as built in [../proposals/check-cache.md](../proposals/check-cache.md#as-built-proof-records-sw-6331).
- **Change.** A namespace that misses its entry still checks its
  definitions and statements, but takes each plain theorem's proof from a
  record keyed by the statement and a digest of everything checked before
  it but other proofs, validated (V1, V2) and admitted trusted. Records are
  written past errors elsewhere in the file. `check --verify-cache` checks
  every entry and record against a fresh check.
- **Measured** (release, `STITCHWORT_JOBS=2`, wall time, one run each, a
  warm cache in the worktree's `aoc/`; `Correct.sw` restored after):
  `check Aoc.Year2026.Day07` with a trivial theorem appended to
  `Day07/Proofs/Correct.sw`: 6.49 s before, 0.75 s after (27 proofs
  replayed, 1 elaborated; 250 ms of the 0.75 s is outside the units). A
  theorem with an error added: 6.31 s before, 0.66 s after, the error
  reported the same; fixed: 6.39 s, 0.73 s. A warm check is unchanged
  (0.17 s and 0.16 s); a cold fill 30.8 s before, 31.9 s after (one run
  each; writing 28 records).
- **Not done:** recursive and `decreasing` theorems, and definitions, are
  always elaborated (stages 4 and 5).

### SW-6330: a new or removed namespace re-checks only what asked about it (check-cache stage 1)

- **Status:** kept (Opus lane). Cache only; nothing the kernel checks
  changed. Design: [../proposals/cache-namespace-list.md](../proposals/cache-namespace-list.md)
  (D4019), stage 1 of [../proposals/cache-end-state.md](../proposals/cache-end-state.md).
- **Change.** The sorted list of the project's namespaces left every
  namespace's key; each entry records the questions its elaboration asked
  of the list (`crates/elab/src/state/project_names.rs`) with their
  answers, and replay and plans ask them again first. `FORMAT` 54 -> 55.
- **Measured** (release, `STITCHWORT_JOBS=2`, wall time, one run each, a
  warm cache in the worktree's `aoc/`): `check Aoc.Year2026.Day07` after
  adding an unrelated namespace (`Aoc.Scratch.Probe`): 21.6 s, 5 namespaces
  re-elaborated, before; 0.3 s, none, after. After removing it again:
  21.0 s before, 0.3 s after. Its closure's five entries ask 39 to 140
  questions each, none of them the whole list. A cold fill took 31.0 s
  before and 28.0 s after (one run each, under other load: noise;
  recording is a set insert per read, not measured on its own).
- **Probe project** (4 namespaces): adding a namespace re-elaborated 5
  before and 1 (itself) after; removing it re-elaborated 4 before, 0
  after; adding an empty `P.Own.Parse.Deep` still re-checks `P.Own` and
  reports its `E-UNKNOWN-NAME`, with and without `--jobs 2`.

### SW-6315: a comparison past 2M steps finds the dictionaries ready to find first: day 7's `equationHolds` 282M -> 50M steps

- **Status:** kept (Opus lane). Elaborator only (`check.rs`,
  `unifies_with_instances`); nothing the kernel checks changed; the proof
  is unchanged.
- **Profile** (`check --timings`, `STITCHWORT_STEP_PHASES`,
  `STITCHWORT_TRACE_UNIFY`, a temporary count of steps per outermost
  `unify` by call site, `?` holes to split the theorem; release,
  measured). 235M of the 282M steps were unification, and 241M of those
  were five comparisons at one site, `unifies_with_instances`' first
  `unify`, which all failed (195M, 24M, 12M, 10M, 1M); the retry after
  `solve_ready_instances` then succeeded in about 1M each. The Between
  case is most of it (248M alone; its three `Eq.cong` calc steps). Each
  `Eq.cong (t => Add.zero + VectorSpace.scale 2 t + …) p` checks its
  function before its type is known, so the dictionaries of `Add.zero`
  and `VectorSpace.scale` are still to be found (obligations) when `f x =
  f y` is compared with the expected equation. That computes to `Place`
  and `Rat` records (`Add.transport`, `VectorSpace.transport`, `Rat.add`
  normalising by `gcd`), so the comparison walks both sides field by
  field, sets aside each pair stuck on a dictionary (`VectorSpace.%scale
  ?v 2 x` against a record), and fails at the end; then the dictionaries
  are found and the same comparison takes 1M. Not lazy delta or the
  `same_calls` cap: committing auto arguments regardless of unfold cost
  (SW-6198's gate removed, measured) saved only 60.6M -> 56.5M on the
  probe.
- **Change.** `unifies_with_instances` runs its first comparison under
  `READ_STEPS` (2M, `Budget::limited`, undone if it runs out). Past the
  cap it finds the dictionaries ready to find and compares again, in a
  transaction (`instances_first`); only if that fails does it compare in
  full as before, then go on to its old routes. A comparison within the
  cap, or failing within it, is unchanged. One past the cap that
  succeeds with the dictionaries found takes search's dictionaries
  rather than unification's (the same where the instance is the one
  search finds); otherwise its answer is what it was.
- **Results** (release, `check --no-project-cache --only`, measured):

  | | before | after |
  |---|---|---|
  | `Instruction.equationHolds` | 282.0M steps, 13.8 s | 49.8M, 3.2 s |
  | its Between case alone (others `?`) | 248.1M, 10.5 s | 37.9M, 2.6 s |
  | `examples/accept/cong-dictionary-found-late.sw` (library guard) | 62.3M | 5.3M |

  Guarded by `library` `dictionary_found_late_cost`.
- **Not done:** `equationHolds` is 3.2 s, not about 1 s. Of the Between
  case's 37.9M: unification 16M (three capped first tries, 2M each,
  that run out; the retries, 3.2M the largest), read-back 11.7M
  (`interfaces::refresh` reading both sides back as written, about 100K
  nodes each, 6 times: the expected side has no unknowns to refresh),
  other 9.8M.

### SW-6314: a `match` on a test inside a large hypothesis refines it opened one step; `arithmetic` finds a stuck call's atom without computing it again

- **Status:** kept (Opus lane). Elaborator only (`matching/as_written.rs`,
  `omega.rs`); nothing the kernel checks changed. `removeNewlyShape` and
  `removeNewlyAdmits` are back to the plain proofs (SW-6311's
  `removeNewlyPickAdmits` removed); `removeNewlyCounted` keeps SW-6311's
  split (below).
- **Profile** (`--timings`, `STITCHWORT_STEP_PHASES`,
  `STITCHWORT_BIG_READBACK`, `STITCHWORT_MATCH_METRICS`, release, measured).
  The hypothesis `removing: removeNewly store variable newly removed all =
  Some next` reads back unfolded to 534K nodes: maps and sets are
  quotients, and `Map.insert` unfolds into the proofs that it respects
  them. A `match e: newly.isEmpty` first tries the search as written
  (goal-as-written.md); with `removeNewly` opened one step it finds the
  test, but check 2 (compare with the usual test's unfolded result) reads
  the copy back unfolded again, about 1.3M steps a reading (2.6M for the
  second `match`), over the search's fixed 1M-step budget. So it fell
  back to the usual generalisation, whose copies and motive are the
  unfolded 300K-node terms, read back again by `captures`, `parts`,
  `compile_top`, `substitute_in`, … (64 read-backs over 50K nodes in
  `removeNewlyShape`) and checked by the kernel (3.7 s). In
  `removeNewlyCounted`, `arithmetic` also read each stuck call in the
  facts (`sizeOf shrunk variable`, 222K nodes unfolded) three times per
  occurrence: twice in `recomputed`, once in `atom`, 42 times per call.
- **Change.** (1) `as_written::first` gives each reading
  `max(1M, 8 × nodes)` steps, the nodes being those of the usual test's
  goal and copied types (`first_budget`; a test's own `rewrite_budget`
  still wins). The result is checked as before (checks 2-4 and the
  kernel). (2) `omega`'s `Quoter` looks a stuck call up by its folded
  read-back first (`Quoter::known`): one with no unknown that reads back
  folded as an atom's value did is that atom, since it has the same normal
  form; `recomputed` hands its unfolded read-back to `atom_read` rather
  than reading it again.
- **Results** (release, `check --no-project-cache --only`, measured):

  | Theorem | before | after |
  |---|---|---|
  | `removeNewlyShape`, plain proof | 159M steps, 12.2 s | 16.0M, 1.1 s |
  | `removeNewlyAdmits`, plain proof | 77M, 5.7 s | 10.4M, 0.7 s |
  | `removeNewlyCounted`, plain proof | 682M, 44 s | 94M, 7.0 s |
  | `removeNewlyCounted` + `removeNewlyShrunkCounted` (SW-6311 split, kept) | 0.5 s + 1.2 s | 0.5 s + 1.2 s |

  `examples/accept/match-split-large-hypothesis.sw`: `dropShape` 111M ->
  15.4M steps, `dropSizes` (arithmetic) 5.4M -> 0.8M; guarded by
  `library` `match_split_cost`.
- **Not done:** the plain `removeNewlyCounted` still takes 7 s, so its
  SW-6311 split stays. What is left there (`STITCHWORT_BIG_READBACK`,
  16M nodes of read-backs over 50K): `arithmetic`'s first read of each
  stuck call, per call (4 calls x 4 atoms x 2 read-backs, 7.1M nodes);
  later `match`es in scope reading the 300K-node hypotheses for the
  occurrence test (6M); `rewrite nowLeft` (2.9M). A fix for the first
  would share atoms across `arithmetic` calls; for the second, keep
  hypotheses' read-backs between `match`es.

### SW-6311: the solver's `removeNewly` proofs split on its two tests as Bools: `Aoc.Common.Proofs` 69 s -> 17.5 s

- **Status:** kept (main session, AoC). Proof-side only: statements
  unchanged, `removeNewly` itself unchanged.
- **Profile** (`STITCHWORT_TIMINGS=all`, `STITCHWORT_BIG_READBACK`):
  `removeNewlyCounted` 682M steps / 47 s, `removeNewlyShape` 159M / 12.3 s,
  `removeNewlyAdmits` 77M / 6.9 s. Each `match` on `newly.isEmpty` and on
  `removed.size + newly.size == all.size` computed those set operations into
  terms of about 300K nodes, read back once per hypothesis in scope; the
  `arithmetic` calls in the shrink case did the same.
- **Change.** A proof-side copy, `removeNewlyPick`, takes the two tests as
  Bool arguments (`removeNewlyPicks` equates it to `removeNewly` by
  `byComputing`); `removeNewlyCases` splits on those variables once, and the
  three theorems use it. The shrink case of `removeNewlyCounted` moved to
  `removeNewlyShrunkCounted`, which takes the facts as arguments and does its
  arithmetic on plain-Nat lemmas (`lastValueLeft`).
- **Results** (release, `--timings`): `removeNewlyCounted` 0.5 s plus
  `removeNewlyShrunkCounted` 1.2 s (26M steps together), `removeNewlyShape`
  0.6 s (8.7M), `removeNewlyAdmits` 0.3 s plus `removeNewlyPickAdmits` 0.3 s
  (9M). `Aoc.Common.Proofs` elaboration 69 s -> 17.5 s.
- **Dropped:** day 7's `Instruction.equationHolds` (282M steps, 12.7 s) is
  unchanged. Tried: lemmas keeping the term-total map abstract
  (`termsTotalOne/Two/Three`), one lemma per instruction kind (located the
  cost: the three-term `Between` case, 95M steps, 14 s; mostly unification,
  79M), halving lemmas outside the `Rat` arithmetic, and component lemmas for
  sums of places. None cut the `Between` case below 95M; the unification
  target was not found.

### SW-6263: importing `Map` stops loading four std files it never used: 63.3M -> 59.2M steps (-6.6%)

- **Status:** measured; the std change was not kept (Sonnet lane). Statements and hashes unchanged
  (`hash_stability::prelude` passes); declarations only moved between files.
- **Profile** (`check --no-cache --timings` of the import-cost Map program,
  library files listed): `NonEmptyList/Lemmas.sw` (176 decls, ~130 ms)
  loaded for three lemmas Map's proofs use (`orEmptyNonEmpty`,
  `nonEmptyOrEmpty`, `appendToList`), and that file loaded `List/Grid.sw`
  (24 decls) for one lemma (`NonEmptyList.memWithIndex`); `Text/Text.sw`
  loaded `List/Stride.sw` and `Nat/Divides.sw` (139 decls, ~100 ms) for
  `Text.everyNth` alone. The rest of Map's load (Omega, `Nat/Bits`,
  `Cost/Cost`, `List/Membership`, `Filter`, `SortLemmas`, `Zip`) is used by
  its proofs or was added deliberately (SW-6245).
- **Change.** The two `orEmpty`/`nonEmpty` lemmas moved to
  `NonEmptyList/Basics.sw` (next to the definitions), `appendToList` to
  `NonEmptyList/NonEmptyList.sw` (next to `append`); `Text.everyNth` and its
  two tests to a new `Text/Stride.sw`.
- **Results** (`IMPORT_COST_PRINT=1`, release, steps before -> after):
  Map 63,349,111 -> 59,190,694; Float 36,731,616 -> 35,777,742 (it reaches
  the same files); Int 10,226,793 -> 10,228,870; List 1,503,136, Nat
  10,239,289 and Text 8,317,803 unchanged. Library declarations loaded for
  Map 4,667 -> 4,329. Float's bound was already exceeded on main (36.7M
  against a recorded 21.2M, the test failing); re-recorded with this
  change, cause not traced.

### SW-6300: importing `Float` stops loading `Text/Text.sw`'s List proofs: 36.7M -> 21.3M steps (-42%)

- **Status:** measured; the std change was not kept (Sonnet lane). Statements and hashes unchanged
  (`hash_stability::prelude`); one definition and its two theorems moved.
- **When and why it rose.** Float was recorded at 21.2M on 8 Dec
  (SW-6235, a decimal literal loads `Std.Rat`). `Rat.toText` then began
  to call `Text.padLeft` (SW-6236, 5 Dec, decimal output). `Text.padLeft`
  lived in `Text/Text.sw`, a 900-line file of list lemmas, so Float's load
  gained `Text/Text.sw`, `List/Membership`, `Take`, `Zip`, `Filter`,
  `SortLemmas` and `Result` (found by comparing `check --no-cache
  --timings=1` library lists with the std at 74d28d725 and now; Omega,
  Int/Lemmas and Nat/Divides were already loaded at the 21.2M recording,
  through Rat, and are needed).
- **Change.** `Text.padLeft`, `padLeftExample` and `padLeftLongEnough`
  moved to `Text/Basics.sw`, which needs only `List.padLeft` from the
  already-loaded `List/Toolkit.sw`.
- **Results** (`IMPORT_COST_PRINT=1`, release): Float 35,777,742 ->
  21,290,065 (the 36.7M before SW-6263's moves); List 1,503,136, Text
  8,319,383 and Map 59,190,694 unchanged, Nat and Int within 0.2%.
- **Test.** `import_cost` now asserts its bounds when `IMPORT_COST_PRINT=1`
  is set too (it used to print and return, so the Float overrun never
  failed).

---

## 7 Dec 2026

### SW-6200: four accept-or-reject kernel checks run glued: a variable's type that mentions a slow call 201-302M -> under 2,200 steps; `rewrite`'s left-side read left uncapped

- **Status:** kept (Opus lane). Terms and hashes unchanged: only yes/no
  answers changed how they are computed.
- **Profile** (`check --timings` per declaration and `/usr/bin/sample`
  of the run; a probe where `w: Wrap (slow x)` and `slow x` holds a value
  that takes about 115M steps to compute, used as `size x w` in the
  statement). `rewrite h` 302.4M steps, all in `rewrite::check_motive`; an
  `if` proving `p (size x w)` 201.6M, in `check::proof_expected`;
  `byFacts` on the same goal 201.6M, in `cases::is_proposition`. Each runs
  the kernel with gluing off (`kernel::without_glue`, a leftover of glued
  values stage 1), so checking `size x w` evaluates `w`'s type with its
  calls computed; each keeps only whether the check passed.
- **Change** (`rewrite.rs` `check_motive`, `check.rs` `transport_along`'s
  motive check and `proof_expected`, `cases.rs` `is_proposition`, both
  reads): the kernel runs glued, the elaborator's default, as SW-6127 did
  for `matching::motive_holds`. `transport_along` (match refinement) had
  no probe that showed a cost (two tries were cheap before too); it is
  switched as plainly accept-or-reject.
- **Results** (measured, `check --timings`): `rewrite` 302.4M -> 2,100,
  `if` 201.6M -> 1,552, `byFacts` 201.6M -> 1,116. New probes
  `a_rewrite_motive_is_checked_without_computing_a_variables_type`,
  `an_if_proving_a_proposition_does_not_compute_a_variables_type`,
  `by_facts_tells_a_proposition_without_computing_a_variables_type`
  (about 2.17M each, the program's own definitions).
- **Tried and dropped: capping `rewrite`'s read of the hypothesis's left
  side** (`theorem onTheGoal … (big: depthAt k (slow x) = b): depthAt k
  (slow x) + 0 = b := rewrite big`, 116.9M). The read is not the goal's
  but the left side's, in `hypothesis_as_written`; capped there (falling
  back to the side as written), the cost moved to the completeness check
  (`as_written::hidden_copy`), which needs the side computed to look for
  copies hidden in calls. Tried there: the side as written against the
  motive's unmentioned variables (`left_needs_any`, sound for any form of
  the side), but its conversion computes `heavy + k` against `heavy + k'`
  on both sides: 235.8M, worse. Telling a slow left side's copies apart
  without computing it needs either a lazier conversion or accepting the
  as-written result unconfirmed (`W-REWRITE-UNCONFIRMED`, as for a side
  too large), a user-visible change; reverted, left for a decision.

### SW-6201: `Set.any` and `Set.all` stop at the first answer, and `Map.Raw.fromSorted` counts its entries once: a probe with 600 early-answer walks over 200,000 keys 54.6G -> 5.5G instructions, 800,000 entries built by `Map.fromList` 3,893M -> 3,850M

- **Status:** kept, merged in `3cb78ccad6` (Sonnet lane). Results and statements unchanged; the
  hashes of the changed definitions and what refers to them moved.
- **Profile** (from the AoC 2018 session's day 6 profile of the constraint
  solver, a Fable review): `Map.Spec.countOnto` had 12.4M calls, about
  0.9 s of a 20 s run, because `fromSorted` wrote `countEntries xs` twice
  per use (fuel and size) and the run-time program evaluated both;
  `Set.any` and `Set.all` were `Set.foldLeft` with `∨` and `∧`, which
  walk the whole tree after the answer is known.
- **Change 1** (`Map/Spec.sw`): `Map.Raw.fromSorted` binds `n :=
  countEntries xs` and `built := buildFuel n n xs` once; the proof fields
  use `n` and `built`, which the checker sees through.
- **Change 2** (`Map/Raw.sw`, `Map/Spec.sw`, `Map/Map.sw`, `Set/Set.sw`):
  `Map.Tree.any` and `Map.Tree.all` walk the tree in key order with `if`
  and stop at the first hit or miss; `Map.Raw.any`/`all`, and
  `Map.any`/`all` (through `Quot.lift`, respects proved from
  `Map.Raw.anyToList`/`allToList`, which come from
  `Map.Tree.anyOnto`/`allOnto`). `Set.any` and `Set.all` are `Map.any` and
  `Map.all` on the items. `Map.any` and `Map.all` had been `toList` then
  `List.any`/`all`, so they gain the same stop.
- **Results** (measured, `stitchwort run` of a probe, instructions retired
  by `/usr/bin/time -l`, warm std cache, old std taken from `git archive
  HEAD`): (a) 200,000-key set, 300 `any` calls each hitting within the
  first 300 keys and 300 `all` calls failing there: 54.6G -> 5.5G
  (4.2 s -> 0.44 s); of that, 2.2G is the program's start-up and check.
  (b) 20,000 `Map.fromList` calls of 40 ascending entries
  (`fromSorted`): 3,893M -> 3,850M, about 43M, or 2.6% of the work above
  start-up; one count of 40 saved per map, as predicted (the run time of
  the day 6 program is the owner's to recheck).
- **Tests:** `check --std` of the five touched files; `test --std` of
  `Set/Set.sw` (30), `Map/Map.sw` (76), `Map/Raw.sw` (16);
  `hash_stability::prelude` re-recorded.

### SW-6198: one step cap inside `quote_or_written` for every caller, and a solved unknown met by the same call compared by arguments: a slow call in a type 804M -> 8.2M steps, a chain of equations over a closed graph over 2,000M -> 2.0M

- **Status:** kept (Opus lane). Terms and hashes unchanged
  (`hash_stability` prelude, examples, projects).
- **Profile 1** (`check --timings` per declaration, a probe project whose
  types mention `slow x`, a small value that takes 114.9M steps to compute;
  shapes from `examples/accept/large-hypothesis-*.sw`): a `calc` 459.6M
  steps, an equation's type under `byComputing` 229.8M, a `|>` 229.8M, a
  `match` on a parameter 114.9M, a named-argument partial application
  114.9M, a `rewrite` on the goal 116.9M. Each is a read-back of a type
  where the elaborator needs only a convertible term
  (`check::quote_or_written`, about 90 callers), capped only by nodes.
  SW-6122 and SW-6127 had capped three of its callers at their sites.
- **Change 1** (`crates/elab/src/check.rs`). `quote_or_written` reads
  under `check::within_read_steps` (`Budget::limited`, `READ_STEPS` =
  2,000,000) and falls back to the as-written read, as past the node cap.
  `interfaces::scanned`, `interfaces::has_unsolved`
  (`normal_form_meets`) and `matching::normals` use the same helper;
  matching's `read_or_written` and interfaces' `SCAN_STEPS` are gone.
- **Results 1** (measured, `check --timings`): `calc` 459.6M -> 4.0M,
  equation 229.8M -> 2.0M, `|>` 229.8M -> 2.0M, `match` 114.9M -> 2.0M,
  named 114.9M -> 2.0M; the kernel's share of the first three (about 4 s
  each) went too, since the term now carries the call as written. The
  `rewrite` (116.9M) is another read (not `quote_or_written`): not
  changed, filed. New probe
  `reading_a_type_that_mentions_a_slow_call_does_not_compute_it`: over
  `PROBE_CAP` (804M by `check --timings`) -> 8.2M.
- **Profile 2** (the ignored `graph` probe, split into declarations, then
  a `sample` of the slow one and a temporary counter in `forced_rules`).
  Its `byComputing` on two closed sides runs the search by design (the
  elaborator's `same_unglued` and the kernel's closed check, SW-3930):
  over 2,000M steps; left, the probe stays ignored with that reason. The
  rest of the chain, `Std.Eq.trans h (Std.Eq.trans (Set.sumByToList …)
  (List.sumIsSumBy …).flipped)`, in two forms. With the set named
  (`reached`), 1,308M: checking the inner `Eq.trans`'s second argument,
  the unifier met `?y`, solved as `List.sumBy reached.toList (k => k)`,
  against that call made again; `solved_calls` only looks through a
  solved unknown while solving from arguments, so `forced_rules` forced
  both sides, 328.7M steps each, twice. With the set written out
  (`chain.reachable [0]`, as the probe has it), 2,191.8M: two calls of
  `Set.sumBy` (then `List.sum`) whose arguments unify only by solving the
  set's order dictionary, still to be found (`?ord := Nat`'s), so
  `same_calls` keeps the arguments' solution as a `Task::Fill` fallback
  and compares the unfoldings first: 110.7M + 324.3M steps for the first
  pair, 110.7M + 327.2M for the second.
- **Change 2** (`crates/elab/src/unify.rs`). (a) `solved_same_call`:
  outside solving from arguments, a solved unknown whose solution is a
  call, against a call of the same definition, is equal when their
  arguments unify solving nothing (`same_arguments_solving_nothing` =
  `Same`); only that answer is taken, so no solution can differ. (b) In
  `same_calls`, where the arguments unify only by solving unknowns that
  are all `auto` arguments still to find (a dictionary or a proof), each
  call is first forced under `READ_STEPS`; if either takes more, the
  arguments' solution is committed (counted lossy) instead of comparing
  the unfoldings. A force within the cap is kept with its call, so the
  usual path costs nothing more. Any other unknown keeps the old path,
  the unfoldings and then the `Task::Fill` fallback, since a later
  comparison may still solve it otherwise (review F1,
  [../reviews/SW-6198-unifier-caps.md](../reviews/SW-6198-unifier-caps.md);
  `examples/accept/unknown-not-solved-from-slow-call-arguments.sw`
  failed with E-REFL before that gate). Hashes unchanged.
- **Results 2** (measured, `check --timings`): named 1,308.1M -> 2.0M
  (one capped type read), the two-step `Eq.trans` alone 659.4M -> 2.0M;
  written out 2,191.8M -> 8.0M. New probe
  `a_chain_of_equations_over_a_closed_graph_does_not_search` (both
  forms).
- **Tried first.** (b) alone, before measuring which pair was slow: it
  left the named form at 1,308M (that pair is a solved unknown against a
  call, not two calls); a counter in `forced_rules` then showed both
  pairs, and each fix is kept for the form it measured.

### SW-6127: a generalised `match`'s occurrence reads are capped by steps, and its motive is checked glued: day 5's original `part2Members` shape 2,428M -> 12.4M steps

- **Status:** kept (Opus lane). Terms and hashes unchanged (see below).
- **Profile.** A probe project with day 5's original `part2Members` forward
  half over a variable neighbour function (the shape of
  `check_work::matching_on_a_proof_of_reachability_does_not_build_the_graph`):
  `check --timings` 2,428.1M steps, 78 s, read-back 682,133 nodes. A
  `sample` of the whole run (about 3,460 samples): 55% under
  `generalised → blocker → read_type → quote_or_written` (the hypothesis
  `member: value ∈ reached.toList` read unfolded), 27% under
  `generalised_now → normals → quote_at_most` (the scrutinee, a proof,
  read in normal form; the ticket's site), 14% under `check_match_once →
  quote_or_written` (the scrutinee's type `graph.Reachable [0] value`).
  Each builds the 10,000-vertex graph; the node caps stop them only
  after that. With those three capped, a second profile and counters put
  96.7M of the remaining 109.1M steps in `motive_holds`: the kernel's
  check of the helper's type, run with calls unglued, evaluates
  `Graph.Reachable (Graph.fromNeighbours next (0 ..< limit)) [0] value`
  and so builds the graph again.
- **Change** (`crates/elab/src/matching.rs`). The occurrence test's
  reads (a variable's type, a scrutinee's type, a scrutinee's normal
  form) run under `Budget::limited` with 2,000,000 steps (`READ_STEPS`);
  past that they read the value as written, the fallback the first two
  already had past the node cap. `motive_holds` checks with calls glued
  (it only accepts or rejects; no term comes from it).
- **Why results stay the same.** A read stops on steps only where it
  would have taken over 2M steps; the as-written term is the same value,
  so the occurrence test can only miss an occurrence hidden in a
  computed form, as it already could past the node cap (a missed one
  shows as `W-MATCH-UNCONFIRMED` or a motive error, never a wrong term).
  Glued and unglued checking accept the same terms. Checked:
  `hash_stability::prelude` and the `match` examples' hashes unchanged,
  the `match` examples' accepted, rejected, goal and soundness sweeps
  pass.
- **Results** (measured). Probe project, `check --timings`: 2,428.1M
  steps / 78 s -> 109.1M / 2.8 s (reads capped) -> 12.4M (motive glued);
  8M of the 12.4M are the four capped reads stopping at the cap. The new
  probe: over `PROBE_CAP` (400M) -> 12.4M. SW-6113's probe
  `matching_on_a_proof_about_the_counted_set_reads_a_hypothesis_once`:
  25.2M -> 7.2M. Day 5 with the original `part2Members` restored in a
  scratch copy: over 2,000M steps and 143 s (SW-6124) -> 136.3M, 4.46 s.
  Day 5 as committed (restated over a variable limit, `membersBelow`):
  0.77M steps before and after, so it stays as written.

### SW-6122: the dictionary scan's read of a type is capped by steps: day 5's `part2Sum` 221.6M -> 2.1M steps, day 5 uncached 14.8 s -> 7.7 s

- **Status:** kept (Opus lane). Terms and hashes unchanged.
- **Profile.** `check --no-project-cache --timings Aoc.Year2026.Day05`:
  `part2Sum` 7.17 s and 221.6M steps of elaboration, read-back 100,001
  nodes. A `sample` of it put all 2,348 samples under
  `finish_application → found_dictionaries →
  interfaces::find_ready_dictionaries → quote_at_most`, 2,185 of them in
  `force_now`. The calc step's lemma (`List.sumIsSumBy reached.toList`,
  flipped) leaves its `Add` dictionary to find, so the scan for
  dictionaries ready to find reads the lemma's type back in normal form
  (`interfaces::scanned`). That read is capped at 100,000 nodes, but not
  by steps: it built the restricted button graph over the 10,000 screen
  values before the node cap stopped it and the type was read folded.
- **Change** (`crates/elab/src/interfaces.rs`). `scanned` runs the
  normal-form read under `Budget::limited` with 2,000,000 steps
  (`SCAN_STEPS`); past that it falls back to the folded read, as it
  already did past the node cap.
- **Why results stay the same.** The fallback is the existing one, and a
  read that stops on steps here is one that went on to the node cap and
  the same fallback before (day 5, the probe). Terms change only for a
  scan whose normal form takes over 2M steps yet stays under 100,000
  nodes; none was found: `hash_stability::prelude` and the examples for
  `interfaces`, `calc`, `large-hypothesis` and `dictionary` pass
  unchanged, and day 5 checks.
- **Results** (measured, `check --timings`, release, load about 2-3):
  day 5 `part2Sum` with the `Std.Eq.flipped (…)` workaround 221.6M ->
  2.1M steps, 7.17 s -> 67 ms; in the dot form
  `(List.sumIsSumBy reached.toList).flipped`, which it is now written in
  again, 443.0M -> 4.1M steps, 14.1 s -> 129 ms. Day 5 `check --no-cache`
  (`STITCHWORT_JOBS=2`, the old form, back to back): 14.8 s -> 7.7 s. The
  probe `check_work::finding_a_dictionary_does_not_build_the_graph_its_type_mentions`
  (a graph over 10,000 vertices with variable neighbours): 442.9M (over
  the probe cap) -> 4.0M steps, budget 5M.
- **Left.** The 2M steps per scan are spent and thrown away; a lower cap
  would trim them but makes a changed term likelier. The sibling site,
  `match` generalisation's scrutinee read-back (SW-6127), has the same
  size-only cap and is not changed here.

### SW-6113: a `match` reads a too-large hypothesis type once, not twice: day 5's first `match` form 45.2M -> 25.2M steps

- **Status:** kept (Opus lane). Terms and hashes unchanged; this replaces
  lazy natives stage 3 as the note specified it, which had nothing left to
  win (below).
- **Re-evaluation first.** After stages 1 and 2, the stage 0 probes are all
  far under budget: a1 4,386, a3 7,574, a4 7,017, a8 3,309, a9 3,418 steps
  (setup alone 2,852). AoC 2026 day 5 (`check --no-cache
  Aoc.Year2026.Day05`, `STITCHWORT_JOBS=2`, load about 3): 16.0 s
  uncached, 0.09 s cached; of its 7.6 s of elaboration, 7.1 s and 221.6M
  steps are `part2Sum`, which is SW-6122's dictionary-scan site, not match
  generalisation. So the goal-side capped route (§4 of
  `docs/proposals/lazy-natives.md`) has no measured cost left.
- **Problem.** a4 is cheap because its scrutinee is a bare variable that no
  hypothesis mentions. Day 5's first form (SW-6074's second symptom)
  matched on `Set.memOfNotEmpty known ne`, which mentions `known`, as the
  hypothesis `h: ∀ v m => unseen (…known…) < unseen known` does. That probe
  (a4b) took 45.2M steps and 1.74 s for one `match`. A `sample` of it put
  634 samples in `check_match`: 146 in `blocker → quote` and 488 in
  `generalised_now → read_type → quote_or_written → quote`. Both read `h`'s
  type unfolded to the 2,000,000-node size limit and then as written;
  `blocker` handed over only types it read unfolded, so the generalisation
  read the too-large one again from scratch.
- **Change** (`crates/elab/src/matching.rs`). `blocker` reads each
  variable's type with `read_type`, as the generalisation does, and hands
  it over with its as-written flag either way (`Read::types` holds the
  pair).
- **Why results stay the same.** Both reads were the same `quote` of the
  same value at the same level, so the second gave the same term and flag.
  Reading with `quote_or_written` in `blocker` also leaves the budget's
  too-large note as the later `read_type` used to (the old fallback cleared
  it, and `read_type` then set it again). `hash_stability::examples` for
  `large-hypothesis` passes unchanged.
- **Results** (measured, steps from `check --timings` and the probe test):
  a4b 45.2M -> 25.2M steps, 1.74 s -> 0.96 s; the `let Witness v m := …`
  form the same. a4 is unchanged at 7,017.
- **Not done.** The remaining 25.2M is the one unfolded read of `h`'s type
  up to the size limit. Removing it means giving variable types the capped
  route the note gives the goal's calls: a call that could hide the
  scrutinee gets a capped read, and past the cap it is kept as written and
  reported through `W-MATCH-UNCONFIRMED`. That changes which hypotheses a
  `match` refines below the 2,000,000-node limit, so it is a design change
  beyond the note, filed rather than built. Tests:
  `check_work::matching_on_a_proof_about_the_counted_set_reads_a_hypothesis_once`
  (budget 35M; 45.2M before). Review:
  [../reviews/SW-6113-stage3-reevaluation.md](../reviews/SW-6113-stage3-reevaluation.md).

## 4 Dec 2026

### SW-5979: `arithmetic` compares a sum's parts folded only: std's `Set.foldInsertTimeAtMost` 221.6M -> 7.8M steps, `Bag.foldAddTimeAtMost` 219.3M -> 7.5M

- **Status:** kept (Opus lane). What `arithmetic` proves is unchanged.
- **Problem.** The two theorems were about 441M of std's ~850M check
  steps (Overmind's per-declaration report). SW-5634's entry put
  `Bag.foldAddTimeAtMost`'s cost in unification; it is in `arithmetic`.
  `STITCHWORT_STEP_PHASES` put 221.3M of `Set.foldInsertTimeAtMost`'s
  221.8M in read-back, and `STITCHWORT_BIG_READBACK=20000` found 483
  read-backs of about 55,000-57,000 nodes, 464 of them under
  `Quoter::mul_left`, from the four local lemmas' `arithmetic` calls
  (`succLe`, `levelsLe`, `fits`, `total`; 115-120 each). Their own goals
  are tiny, but `arithmetic` reads every fact in scope, among them `here`
  and `ih`, whose bounds hold `(3 * Nat.log2 (size + 1) + 3) * (bound +
  35)` with `size` a fold's. `quote` asks `mul_left` of every sum `a + (b +
  …)` whether it is copies of `a`; when `a` and `b` differed folded,
  `mul_left` read both back unfolded to compare them again, and the
  unfolded `Nat.log2` of a fold's `Set.size` is some 450,000 steps.
- **How measured.** `stitchwort check --std --std-dir . Bag/Time.sw
  Set/Time.sw --timings=all` from `crates/elab/src/std` (steps per
  declaration, deterministic), release, before (3c5223fe6) and after; a
  comment appended to a file forced its recheck past the cache for the
  before figures. All measured.
- **Change** (`crates/elab/src/omega.rs`, `mul_left`). Copies of `k * t`
  are the same value and read back the same folded, so a part that
  differs folded is not a copy, and there is no unfolded comparison; it is
  kept only for a part too large to read back folded. Two parts equal only
  unfolded are still one atom when the sum is quoted (`atom`'s conversion
  check), so a fact reads the same.
- **Results** (steps, before / after): `Set.foldInsertTimeAtMost` 221.6M /
  7.8M, `Bag.foldAddTimeAtMost` 219.3M / 7.5M, `Set.fromListTimeBound`
  12.6M / 11.0M, `Bag.fromListTimeBound` 6.0M / 5.9M,
  `Set.fromListTimeAtMostLength` 4.6M / 3.0M. A probe with 1 and 8 facts
  `t ≤ (3 * Nat.log2 (fold's size + 1) + 3) * (b + 35 + i)` in scope:
  1.12M / 0.46M and 9.13M / 3.83M.
- **Not done.** What is left of the two theorems is still read-back (7.4M
  of 7.8M): each fact's `Nat.log2` atom is read back unfolded (about
  29,000 nodes, twice a fact a call), as atoms are (SW-5986). Reading
  atoms folded, or once per `arithmetic` call, would be the next step.
- **Links.** SW-5979, SW-5634. Test:
  `check_work::arithmetic_compares_the_parts_of_a_sum_folded`.

### SW-6022: `Decidable.notNotOf` moves into the core, so a guard loads no library file: check-closed-indexed 1,536,703 -> 1,476,007 steps (-3.9%)

- **Problem.** SW-5937's sweep (ab28ef09f) turned `if y == x` arms into
  repeated names in std, and every check-closed-* benchmark grew by the same
  amount: about +61k steps and +76k allocations each. Profiled by swapping
  std directories under one build (`STITCHWORT_STD_DIR`; std is read at run
  time): the whole increase came from `List/Toolkit.sw` alone, and either of
  its two changed definitions (`stripPrefix`, `lookup`) gave all of it. So
  it wasn't the repeat's evaluation or its decision term but a fixed cost: a
  repeated name lowers to a guard, every guarded arm counts the guard lemmas
  as needs (`GUARD_LEMMAS`, `module.rs`), and one of them,
  `Decidable.notNotOf`, was the only one outside the core, in
  `std/Decidable/Decidable.sw`. The Toolkit, loaded by `import Std (List)`,
  so newly needed that file, and every program importing the list toolkit
  elaborated its 64 lines of `DecEq` and `Nat` lemmas.
- **Change.** `Decidable.notNotOf` (three lines, using only the core) moves
  to `std/core/Decidable.sw`. Its name is unchanged. A comment at `GuardLemmas` and
  at the theorem says why each guard lemma must stay in the core. Dropping it
  from the guard lemmas was tried first and rejected: `match induct` uses it
  for a `¬Q` condition (`equations/induct.rs`), so a guard that needed it
  and found it missing would give a weaker induction principle.
- **Measured** (`stitchwort-bench --no-time`, one program at a time, same
  build, main's std against this change):

  | Program | Steps | Allocations |
  |---|---|---|
  | check-closed-indexed | 1,536,703 -> 1,476,007 (-3.9%) | 2,027,187 -> 1,951,551 (-3.7%) |
  | check-closed-dot | 1,498,442 -> 1,437,662 (-4.1%) | 1,973,585 -> 1,897,889 (-3.8%) |

  Before the sweep (027d1bab3^'s std, same build): indexed 1,475,997 steps
  and 1,951,289 allocations, so the regression is gone to within 10 steps
  (the theorem now checked in the core). The rest of the rise against the
  baseline (+3.8% steps on dot) is older, before 6e62e4fe8, and not this
  entry's.

### SW-5866 and SW-5867: `Nat.reverseBits` in one pass, `Mod.ofNat` without its run-time range test: day 4's transforms 31.0 s -> 13.4 s on the machine, 3.1 s -> 1.3 s native

- **Problem.** `stitchwort run --profile Aoc.Year2026.Day04.Periodicity.main`
  (18 transforms of 65,536 points; load 60 when profiled) spent 54.1 s in the
  program: `Std.Mod.ofNat` 37.9% self (52.8M calls), `Std.Nat.pow` 18.7%
  (125.5M calls) and `Std.Nat.reverseBits` 16.9% (16.5M calls, 35.5% total).
  `reverseBits` recomputed `Nat.pow 2 width` at every level, so it was quadratic
  in `width`. `Mod.ofNat` computed `x % Mod.size n` twice and ran
  `Nat.leq (Succ r) size` at run time, only to build a range proof whose
  `else` branch is unreachable; every `Mod.add`/`mul`/`neg`/`sub` goes through
  it, and `sub` went through `neg` and `add`, so through it twice.
- **Change.** (1) `Nat.reverseBits width n := Nat.reverseBitsOnto width n 0`,
  with an accumulator (`acc * 2 + n % 2`), linear in `width`. `reverseBitsZero`
  and `reverseBitsSucc` keep their statements; `reverseBitsSucc` is proved from
  a new `reverseBitsOntoAcc` (the accumulator shifts the result by `2 ^ width`).
  (2) `Mod.ofNat` binds `Mod.size n` once and gives the range proof as
  `Nat.modLt`, a term with no run-time work, instead of deciding the comparison.
  `valueOfNat` is now `byComputing`. (3) `Mod.sub i j := Mod.ofNat (i.value +
  (Mod.size n - j.value))`: one wrap, not two. `Mod.subEq` (sub is add of neg)
  replaces the definitional equality that `addNeg`, `subSelf` and `addSub` used;
  `valueSub` is unchanged in statement.
- **Why results stay the same.** `reverseBits` agrees with the old definition on
  its in-file tests and `reverseBitsSucc` is proved; `ofNat`'s value is
  `x % size` as before (`valueOfNat`), and `Mod.sub`'s value is the one
  `valueSub` always stated. All Mod lemmas check; Mod's 40 in-file tests and
  the 5 in `Nat/Bits.sw` pass; day 4's 25 tests pass; 2025 day 1 (uses Mod)
  checks with `--no-cache`. Closed `byComputing` proofs about `Mod 1000000`
  check as fast as before (2.5 s against 2.9 s for a three-theorem probe).
  Hashes of the `Mod` and `Nat.reverseBits` definitions and their users moved
  (63 prelude entries, the `mod-arith` and `unboxed-records` example snapshots):
  expected migration.
- **Measured** (this machine, load 12-17 for the after runs, `STITCHWORT_JOBS=2
  nice -n 19`, one run each; the profile run under load 60, so profile seconds
  are inflated):

  | Day 4 `main` | before | after |
  |---|---|---|
  | `--machine` | 31.0 s | 13.4 s |
  | native | 3.1 s | 1.3 s |
  | profile, program time | 54.1 s | 10.3 s |
  | profile, `Std.Nat.pow` calls | 125.5M | 0 |
  | profile, `Std.Mod.ofNat` self | 20.5 s (37.9%) | not on the profile |

  After the changes the profile is led by `List.foldLeft` (50.6%),
  `Nat.reverseBitsOnto` (17.9%) and `List.rangeFrom` (15.0%); `Mod` operations
  no longer appear (they cost under 1% each).
- **Rejected.** A native for `Mod.ofNat` keyed by hash: not needed once the
  proof stopped costing; `Mod.ofNat` is no longer dominant. A `Mod.add` that
  avoids `%` (`if s < size then s else s - size`): needs its own range proof
  and the remainder is no longer the cost. An intermediate step that only
  bound the remainder once (18.2 s on the profile run at load 49) left `ofNat`
  at 50% self, so the run-time `Nat.leq` was the cost.
- Not run: `bench:aoc` (whole-suite).
- Tickets: SW-5866, SW-5867.

## 3 Dec 2026

### SW-5749: the language server publishes a project's diagnostics before it indexes the library: first diagnostics on a playground revisit 5.6 s -> 2.5 s

- **Status:** kept (Fable lane). Every answer is as before; the library
  files' answers are stored later.
- **Problem.** A project's first answers included the navigation index of
  the whole library (`LiveProject::answers_of` with `library`,
  `nav::index_data_within`): about 3 s in the playground's worker on every
  visit, before the day's diagnostics were published
  ([../reviews/SW-5688-playground-load-measurements.md](../reviews/SW-5688-playground-load-measurements.md)).
  Only two kinds of request read the library files' answers: one about a
  library document, and find references (the library's own uses of a
  declaration). Hover, go to definition, completion, tokens and workspace
  symbols in the project's files don't: a definition in the library is
  found from the reference to it.
- **Change.** The server's projects leave the library out of their answers
  (`skip_library_answers`), and `LiveProject::library_answers` builds them
  alone. With a checker thread (VS Code) they are stored straight after the
  first answers are published and announced; a request that reads them
  meanwhile waits for the checker (`Edit::Library`). Without threads (the
  playground) they are stored when a request first reads them, so nothing
  at load pays for them and the first find references, or the first
  question about a library document, takes the 3 s once.
- **How measured.** `task web:load-timing -- --url … --profile … --visits
  3`, unthrottled, `#aoc/2026/day01`, local builds, machine load 7 to 28.
  Before is the main checkout's build of 2 Dec (its day cache was stale, so
  only the first piece of work compares); after is this branch.
- **Result (measured).** The server's first piece of work 5.23 to 5.25 s ->
  2.18 to 2.22 s; first diagnostics 5.58 to 5.68 s -> 2.48 to 2.57 s; the
  status up at 2.76 to 2.85 s. 2024 day 6 after: first diagnostics 3.0 to
  3.1 s, status 3.3 to 3.4 s. `answers: index` 3,006 to 3,022 ms -> 216 ms.
- **The time no timer named.** New timers `load project` (910 to 990 ms)
  and `load library` inside it (700 to 760 ms): the project's session
  replaying the library's 134 check-cache entries
  (`load_libraries_except`), with about 200 ms of making the session and
  its store. What is left of day 1's first piece: load project 0.92,
  replay 0.48, plan 0.35, answers 0.26, about 0.19 unnamed.
- **Not measured.** A throttled first visit of the deployed site (the
  review's estimate stands: 18.5 -> about 15.5 s at 10 Mbit/s); VS Code.

### SW-5634: `arithmetic` on `k * t` reads `t` once: day 1's whole-day bound written directly 477M -> 7.0M steps (57 s -> 0.5 s)

- **Status:** kept (Fable lane). What `arithmetic` proves is unchanged or
  wider; the proof term for `k * (a + b)` is smaller (`MulLeft k t`, not
  `k` nested sums), so such theorems' hashes change: 14 in std (proofs
  only, among them `Nat.mulLog2SuccLe` and `Map.Tree.rotateLBalanced`).
- **Problem.** A cost bound such as `686 * ((m + 1) * (Nat.log2 (m + 1) +
  1))` among `arithmetic`'s facts took hundreds of millions of steps, with
  the note "over 250,000,000 evaluation steps so far, unfolding
  `Nat.divFuel`" (SW-5611 worked round it by quantifying over the log
  values). The log was not the cause, only the multiplier: `k * t` for a
  `t` that isn't a variable computes to `k` copies of `t` added up, and
  `Quoter::mul_left` recognised them by reading each copy back unfolded.
  With `Nat.log2 (m + 1)` in `t` an unfolded read-back is some hundreds
  of thousands of steps (`bitLength (m + 1)` steps once, to `Succ
  (bitLength ((m + 1) / 2))`, and the division's fuelled helper is
  written out). And when `t` is itself a sum (`(m + 1) * (l + 1)` computes
  to `Succ (m + (m + 1) * l)`), the last copy is one more `+`, so the
  copies were not recognised at all: `quote` walked the 686 sums one by
  one, trying `mul_left` again at each (quadratic), and each copy's
  product atom was read back unfolded again.
- **How measured.** `stitchwort check --no-cache --timings` (steps per
  declaration, deterministic), release, before (d732b33c4) and after; a
  stack sample (`/usr/bin/sample`) of the slow check showed 686 nested
  `Quoter::quote` frames under `quote_fact`, the time in read-back. All
  measured.
- **Change** (`crates/elab/src/omega.rs`, `mul_left`). Copies are compared
  by their read-back with calls folded (the same value reads back the
  same; cheap), the unfolded comparison only for one that differs, and
  `t`'s unfolded read-back is made when first needed. A last copy that is
  a sum is compared whole with `t`, up to 1000 copies: more stay sums,
  as before, since `k * t` past 1000 is refused and `1001 * (x + y)` is
  accepted today.
- **Results** (steps, before / after): `t ≤ 686 * ((m + 1) * (Nat.log2 (m
  + 1) + 1))` as fact and goal 362M / 2.4M (27 s / 0.1 s); the same with
  an atom `f` for the log 6.4M / 0.25M; with `Nat.log2 m` 10.7M / 0.27M;
  day 1's `solveAtMost` with the log written directly 477M /
  7.0M; its `dayBound` 21.7M / 0.5M. The folded comparison alone (without
  the sum case) left the first at 141M.
- **Not done.** `Nat.log2` and `Nat.bitLength` are not opaque to
  `arithmetic`: `Nat.log2 (m + 1)` is still read as it computes
  (`bitLength (m + 1) - 1`, the call unfolded a step), which is what lets
  facts about it written either way meet. `Std.Bag.foldAddTimeAtMost`
  still takes 219M steps (11 s), in unification and zonking, not in
  `arithmetic`: filed separately.
- **Links.** SW-5634, SW-5611. Test:
  `check_work::arithmetic_reads_the_copies_of_a_literal_multiple_once`.

## 2 Dec 2026

### SW-5474: the unifier's nested-call level 3,632 -> 2,848 bytes of stack; the playground-guard nesting test passes again

- **Status:** kept (Opus lane). Robustness on deep input, not speed: the
  same steps, results and hashes, and the same trace.
- **Problem.** The all tier at 54e14d3d1 failed
  `nesting::nested_calls_of_one_definition_unify_under_the_playground_guard`
  (88 levels under the 320 KiB guard) with E-RESOURCE. 1 Dec's merges had
  grown the unifier's recursion, one level per nested call compared by its
  arguments, by 384 bytes (12%).
- **How measured.** `task stack:peak -- check nest.sw` (the test's program),
  release, arm64 prologues; the level's frames
  (`unify_shapes`, `run_tasks`, `same_heads`, `unify_step`,
  `unify_step_rest`, `run`, `nested`) summed. 16f08bd58 (before the day's
  unifier changes) against e8fe77281 and the fix. All measured.
- **Frames** (bytes; 16f08bd58 / e8fe77281 / fix): `unify_shapes` 992 /
  1,104 / 1,056 (the first with `nested` out of line, 128, the others
  with it inlined); `run_tasks` 752 / 976 / 752 (the fix's has
  `unify_step` inlined); `same_heads` 448 / 512 / 480; `unify_step` 432 /
  480 / inlined; `unify_step_rest` 368 / 432 / 432; `run` 128 throughout.
  A level: 3,248 / 3,632 / 2,848.
- **Causes and changes.** The unifier trace (SW-5462) kept its state in
  `run_tasks`'s frame (a depth list, a copy of the pair, counters), and
  its `Nested` guard sat in every inlined `nested`: the state is now a
  boxed `RunTrace` made only when the trace is on, with its work out of
  line, and `nested` takes the guard only in a cold copy of its own. The
  fallback for arguments' unknowns (SW-5454) added two calls to
  `unify_step`: the rules for calls are now one out-of-line
  `calls_step`.
- **Not done.** No nesting threshold remeasured beyond the one test.
- **Links.** SW-5474, SW-5462, SW-5454, SW-3180.

## 30 Nov 2026

### SW-5423: the six `check-closed-*` benchmarks re-recorded; std grew, the elaborator didn't (1 Dec 2026)

The closed-program benchmarks (print, dot, eqeq, list-eqeq, if-less,
byComputing) each check a small file against std's prelude, so their counts
follow std's size. Over November std gained lemmas and lint sweeps, and the
six moved together by nearly identical amounts: steps +74,235 (+5.7%),
visits +12,770 (+4.8%), allocations +105,045 (+6.3%), peak_bytes exactly
+492,743 (+11.2%). Overmind bisected peak_bytes to std commits, with no
compiler change (SW-5423); SW-5429 profiles what sets the peak. Counts
re-recorded at 5e7e93e8d (jobs 8, 5 runs, Overmind). time_ms is left as
recorded on 26 Nov (acf3237b1): Overmind's 311-319 ms come from a different
machine, and the baseline's times are only comparable on one machine.

### SW-5302: `rename` and the trial commands check in parallel: `Aoc.Common.adjacent` 27.6 s -> 12.6 s (62 s -> 20 s when both checks elaborate), one day unchanged

- **Problem.** `rename` and the commands built on the trial checked
  namespaces one at a time, before the edit and after it. Renaming
  `Aoc.Common.adjacent` (32 places in 9 files) elaborates all 119 users
  of `Aoc.Common` again in the trial, one after another, as SW-5289
  found; `check` has shared that kind of work between workers since
  D3742.
- **Profile (measured, release, copies of `aoc/` warmed with `check`, a
  temporary per-phase print in the command).** One job: the trial's
  re-check is 119 namespaces, about 26 s; the slowest are
  `Aoc.Year2024.Day13.Proofs` (5.0 to 7.2 s), `Year2024.Day06.Proofs`
  (5.0 to 5.5 s) and `Year2021.Day11.Proofs` (3.5 to 3.9 s), each after
  its day. A dry run's trial replaces the on-disk text's `+nav` entries
  (SW-5289), so a dry run after another, or after `check` alone, also
  elaborates the same 119 before the edit: 57 to 62 s.
- **Change.** `LiveProject::fill_ahead_with` takes a fill, made by the
  host from `check`'s (`parallel::fill_ahead`, the same workers,
  scheduler and interface jobs). Once a step elaborates a namespace and
  writes its entry, and six or more of the namespaces left to check use
  it, the live project fills the check cache for the rest of its plan
  from its texts in memory, once per plan; its own steps then replay
  what the workers wrote. The workers' sessions are made as the
  project's is (`new_live_session`: navigation for the project's files,
  `include` from its folder), so their entries are the ones the steps
  look for and would write. What is reported, compared and answered
  still comes from the steps, one at a time, as with `check --jobs`.
  `rename` and `trial_cmd::load` (`trial-edits`, `lint --fix`, the
  sweeps, `breaks`, `oracle`, `hash`) use it with `check`'s worker count
  (`STITCHWORT_JOBS`, else `auto`); not with `--no-cache` or
  `--no-project-cache`, nor in the language server.
- **Result (measured; 8 workers; load average 7 to 19).** `adjacent`,
  the trial alone elaborating (renamed back after a real rename):
  27.6 s -> 12.6 s, 272G -> 295G instructions, peak RSS 1.10 -> 2.61 GB.
  Both checks elaborating (dry runs after `check`): 62.5 s and 57.1 s
  -> 20.1 s and 19.1 s, 523G -> 569G, 1.10-1.15 -> 3.18-3.33 GB. A real
  rename: 55.2 s -> 16.8 s, 1.15 -> 3.71 GB. Each fill of 118 namespaces
  took 8.5 to 9.4 s, against the 5 to 7 s of `Day13.Proofs` alone; the
  rest is the workers' sessions loading the library files their
  namespaces use. With `STITCHWORT_JOBS=1`: 64.5 s, 525G, as before.
  AoC 2018 day 4's `reconstructNaps` -> `napsOf` (now 9 places in 3
  files; a dry run takes 1.6 s here with either build, not SW-5289's
  0.6 s, the day being elaborated before and after the edit): 14.7G instructions
  before and after (16.0G on the first run after `check`), 245 to 275 MB,
  1.6 to 2.0 s wall at load 19 either way: no fill starts, since at most
  three namespaces of a day use another. A first version that filled
  whenever two namespaces were left made it 21G and 670 MB: a fill costs
  about 0.4 s beyond its slowest namespace.
- **Left, and why.** The floor is now the slowest user's chain
  (`Day13.Proofs`). The language server's rename still checks one
  namespace at a time: its live project is long-lived and cancellable,
  and its own fill (SW-4760) runs beside it. Six is a guess from those
  two costs (0.4 s a fill, about 0.2 s an AoC namespace), not measured
  between 4 and 118. The dry run's eviction (SW-5289) still makes a dry
  run followed by the real rename elaborate the users twice.

### SW-5289: `stitchwort rename`, second stage: one AoC day 10.0G -> 4.8G instructions (1.06 s -> about 0.6 s), a missing name 62 s -> 0.4 s, after a rebuild 4.9 s -> 0.9 to 1.3 s

- **Problem.** After SW-5276, Matt's bar (sub-second, ideally a few
  hundred ms) was met only warm and only just: AoC 2018 day 4's
  `reconstructNaps` <-> `napsOf` took 1.0 to 1.1 s; the first run after a
  rebuild 5 to 6 s; a target that no longer exists 62 s; and
  `Aoc.Common.adjacent` (32 places, 119 namespaces) 30 s.
- **Profile (measured, release, a copy of `aoc/` warmed with `check`,
  load average 15 to 30, a temporary per-phase timer in the command).**
  Day 4 warm, 1.06 s: making the session 343 ms (the library's name
  index built and the core loaded from source: `rename` never read
  their caches, as `check` does); planning 190 ms, of it 170 ms parsing
  all 600 project files to find the namespaces and their imports; the
  day's two namespaces replayed 320 ms, mostly the library files they
  load; answers 50 ms; the trial 306 ms, nearly all elaborating the
  edited day (which no change can avoid). After a rebuild (no `+nav`
  library entries for the new build, as after a kernel change): 4.9 s,
  4 s of it the day's library files elaborated from source, because the
  rename session records navigation, so its library entries are `+nav`
  ones `check` never writes. A missing name: 62 s, the not-found
  fallback checking all 305 namespaces with the rename session's keys.
  `adjacent`: the trial elaborates all 119 users of `Aoc.Common` again
  (26 to 28 s), since each one's key covers `Aoc.Common`'s interface
  digest and declared names, which the rename changes.
- **Change.** (1) A name not found in the namespaces that could declare
  it is refused at once (a declaration's full name starts with its
  namespace's, and a position is answered by its file's namespace),
  as the library's when the library's index has the name. (2) The
  elaborator can leave navigation off while a library file loads
  (`navigate_project_only`); `rename` and the trial-based commands
  (`trial-edits`, `lint --fix`, sweeps, `breaks`, `oracle`, `hash`) use
  it, so they read and write the library entries `check` does. A
  program's reference to a library declaration still finds it: where a
  declaration is comes from the name table. (3) Those commands read the
  name index and the core from the cache. (4) `LiveProject::use_scan`
  reads a file whose text matches `check`'s scan from its sketch alone,
  and parses it only if something reads more of its syntax.
- **Result (measured; instructions retired from `/usr/bin/time -l`, as
  the load average reached 97 during the runs).** Day 4, warm: 9.9 to
  10.1G instructions -> 4.7 to 5.0G; wall at load 15 to 30, 1.06 s ->
  0.58 to 0.72 s (0.46 to 0.50 s user). A position on a use: 10.2G ->
  5.0G. After a rebuild, `check` run first: 4.9 s -> 0.9 s (1.3 s with
  the scan's change too, measured at load 28). A missing name: 62 s -> 0.37 to
  0.61 s (2.7G). A library name: 0.11 s. A clash (`parseRecords`),
  still refused: 9.5G -> 4.3G. `adjacent`: 30.9 s -> 28.1 s, unchanged
  in substance.
- **Left, and why.** `adjacent`'s 26 s trial: avoiding it needs either
  a cache key that survives the rename or replaying a user that doesn't
  write the old or new name without its key matching; the second rests
  on elaboration being invariant under renaming a name the user never
  writes, which no check enforces (an ordering by name in a search could
  change a proof), so it weakens the guarantee: not done, a question for
  Matt. A dry run's trial still evicts the on-disk text's `+nav` entries
  (one entry per unit, D283), so a dry run followed by the real rename
  elaborates the users twice; keeping two entries per unit would make
  the second run replay. The day's library files are still replayed
  twice across the trial's rewind (about 0.1 s; loading every library
  file before the base mark instead costs 0.55 s). The session (the
  core) is now about 20 ms. SW-5276's six namespaces that never replayed
  (`Aoc.Year2021.Day12.Proofs`, `Aoc.Year2024.Day17.Tests`) replay in a
  scoped rename's second run; not reproduced.

### SW-5276: `stitchwort rename` checks only what the rename can change; one AoC day 7.4 s -> 1.1 s warm, 32 s -> 6 s after a rebuild

- **Problem.** `stitchwort rename Aoc.Year2018.Day04.napsOf reconstructNaps`
  (3 places in 2 files) took 31.6 s and 1.7 GB, reported by the AoC 2018
  session.
- **Profile (measured, release, `aoc/`, load average 12 to 60, so times
  are rough; a rename of `Aoc.Year2018.Day02.parseBoxIds`, 4 places in 3
  files, as Day04 isn't on `main`).** Warm cache, 7.4 s wall: making the
  session (the core) 0.35 s; loading every library file 0.45 s; checking
  all 303 namespaces 1.9 to 2.2 s (297 replayed, 6 elaborated every time);
  answers 1.6 to 1.7 s (indexing the whole session, library included);
  the trial 1.65 s (296 steps: the rewind to the day's namespace takes
  every later namespace in the order with it, and they are replayed
  again); dropping the checked project at the end about 1 s. After a
  rebuild of the binary (a new build fingerprint, the cache otherwise warm
  from `check`): 32.3 s user, the reporter's number. 24.5 s of it was the
  library elaborated from source in the navigation session's mode (`+nav`
  entries, which neither `check`'s nor the installed bundle's are), all
  116 files, where the day needs about 45.
- **Change.** (1) `LiveProject` takes a scope (`set_scope`): named
  namespaces and files, every namespace using them, and what those use.
  `rename_plan_scoped` scopes the check to the namespaces that may declare
  the target (each prefix of its full name, or the file's for a position),
  widens it to the declaring namespace for a position on a use, and to any
  file outside it with a doc link that may name the target (a doc link
  needs no import, so no edge leads to it); a name not found in the scope
  is looked for in the whole project, so refusals are unchanged. Why the
  rest can't change: a namespace outside the scope uses nothing in it
  (writing a name that resolves into a namespace is an edge, as imports
  are), so its diagnostics and declarations are what they were, and the
  trial already compared hashes only for the edited namespaces and their
  users. (2) Library files load when a namespace first needs them
  (`LiveProject::new_loading_on_demand`), as in `check`. (3) The rename's
  answers leave the library out (`skip_library_answers`); it only reads
  the project's files. (4) The command doesn't drop the checked project
  before exiting.
- **Result (measured, wall, same machine).** Day02 rename, warm: 7.4 to
  8.5 s and 1.45 GB -> 1.1 s and 350 MB (real renames back and forth, four
  runs 1.10 to 1.11 s). After a rebuild, cache warm from `check`: 32.3 s
  user -> 5.9 s user (6.3 s wall), 357 MB. A position on a use in another
  namespace (`Tests/Input.sw:7:24`): 1.12 s, the same 4 places. A clash
  (`parseBoxIds` to `solvePart1`) is still refused, 1.13 s. Worst case,
  `Aoc.Common.adjacent` (32 places in 9 files, 119 namespaces in scope),
  each binary's cache warm for the text before: 32.0 s and 1.46 GB ->
  34.2 s and 1.22 GB, both 30.5 s user: the trial elaborates every
  namespace using `Aoc.Common` again, as their entries miss once
  `Aoc.Common`'s text changes.
- **Left.** Of the 1.1 s: the session (the core) 0.35 s, which every
  command pays; parsing every project file for the plan 0.2 s; the
  library files the day loads, replayed once in the check and once more
  in the trial, which rewinds past where they loaded; and elaborating the
  renamed day.

### SW-5255: Float and `Nat.digitCount` stop loading List's proof files; Int 22.5M -> 9.6M, Float 24.8M -> 11.8M steps

- **Problem.** Loading the Int and Float import-cost programs elaborated
  `List/SortLemmas`, `Zip`, `Filter` and `Membership` (about 1.4 s of 5.5 s
  elaboration, `STITCHWORT_TIMINGS=decls`), against nothing for Nat.
- **Profile (no change made; edges from `ns_graph --std`, shortest path).**
  Int itself was not the cause: `Int.neg`, `Int.abs`, `Nat.toInt` load only
  `Int/Basics.sw` (about 0.8 ms). The Int program's `Nat.digitCount` is in
  `Nat/Digits.sw`, which used `NonEmptyList` (`Nat.digits`) and so loaded
  `NonEmptyList/NonEmptyList.sw`, whose `sort` and `join` need
  `List/SortLemmas` and `Text/Text.sw`. Float's path was `Float.pointed` using
  `Text.contains`, defined in `Text/Text.sw` beside 700 lines of Text lemmas,
  which load `SortLemmas`, `Membership`, `Result`, `Zip`.
- **Change (statements and names unchanged).** `NonEmptyList/Basics.sw` (new)
  holds the type, `singleton`, `cons`, `toList`, `toNonEmpty`, `nonEmpty`,
  `orEmpty`, `List.toNonEmptyToList` (from `Lemmas.sw`) and the Show, DecEq and
  Ord instances (orphan rule: they must sit with the type). `Text/Basics.sw`
  gets `sameChar`, `startsWithChars`, `containsChars` and `contains`.
  `List.consInjective`/`consInjectiveHead` move from `Membership.sw` to
  `Toolkit.sw`. `Nat/Digits.sw` writes `List.length acc` for `acc.length`:
  the loader links a dot call to every file defining a function of that
  name, whether or not the receiver's type is known, so `acc.length` linked
  `NonEmptyList.length`.
- **Result (measured, `IMPORT_COST_PRINT=1`, release).** Steps before ->
  after: Nat 9,416,939 -> 9,422,364 (std growth only), Text 7,778,858 ->
  7,784,283, Int 22,520,801 -> 9,577,824 (-57%), Float 24,845,344 ->
  11,784,036 (-53%); List and Map unchanged within 0.5%. Elaboration (`STITCHWORT_TIMINGS=decls`, `--no-cache`): the Int
  program 5,516 ms before (one run, while another job ran), its
  `Nat.digitCount` core 656 ms after; the Float program 772 ms after.
  `SortLemmas`, `Membership`, `Zip`, `Filter` and `Text` are gone from both unit lists. BOUNDS re-recorded for Int and Float only. What is left in
  both is `Omega/Omega.sw` and `Ring/Ring.sw` (about 0.2 s and 0.06 s), loaded
  by the Int lemmas' tactics.

---

### SW-5252: import-cost bounds re-recorded; the drift is std's, not the elaborator's

- **Problem.** `import_cost::importing_std_namespaces_stays_within_recorded_step_counts`
  failed on main (Int 22,520,801 vs 20,460,978 recorded; Float 24,845,344 vs
  22,566,104; Nat and Text 35% under). The suspects were the 29-30 Nov
  elaborator merges (SW-5220 variables first, SW-5213 helper reuse).
- **Measured** (release test, `IMPORT_COST_PRINT=1`, one build per commit).
  Those merges move nothing: `13b14c026` Int 22,470,498 (it passed by 0.1%
  points); SW-5220 (`e06d9d48f`) -691, SW-5213 (`a1193f6f3`) +24,474,
  SW-5242 (std lemmas) +26,520. Nat was 14.6M until SW-4234 (`1dfe7096c`,
  19 Nov: `List/Lemmas.sw` split by topic) cut Nat and Text by 5.4M, because
  they no longer load the whole file. Int and Float climbed by std growth:
  +0.5M with SW-4218 (`b78caf004`, 92 lemmas lifted), +1.0M by 24 Nov, then
  +2.0M over 28-30 Nov (steps at `9baf37ca2`, `f1168b801`, `99979de26`,
  `1fe4cc249`: List/Map/Zip lemmas from AoC 2018 days). Int pulls in
  `List/Zip`, `Filter`, `SortLemmas` and `Membership` through Omega and Ring.
- **Decision.** Re-recorded all six bounds at `66e1f6bf7`. The Int and Float
  growth is lemma content that std wanted, not waste; a lower cost would mean
  Int not loading List's proof files (a std-structure ticket, as SW-5196 did
  for `Pair`).
- **Not measured.** Per-declaration steps before and after: the rise is
  spread over many List lemmas, so no single declaration moved.

---

### SW-5121: the check-time lints stop allocating per expression node

- **Problem.** `stitchwort-bench::baseline counts_have_not_regressed` failed
  on `check-nested-apps` (`f (f (… 0))`, 2,000 deep): allocations 78,604
  recorded, 86,625 (+10.2%) and then 90,650 (+15.3%) measured; steps,
  visits and peak heap unchanged. Overmind first saw it after `f7fa390b4`.
- **Cause (measured, `git bisect --first-parent` on the one case, counts
  only).** Two merges, each about 4 allocations per nesting level:
  `23eb69ca8` (SW-5069: L-NAMED-ARGUMENTS) +8,002: `named_arguments` ran on
  every application and built `call_parts`' vector, the parameter list
  (a `String` per parameter) and the positional vector before finding that
  fewer than two arguments were literals. `55d023b25` (SW-5134/5135/5136:
  L-SHADOW) +4,025: `shadow_walk` made a fresh `children` vector for each
  node, and `shadow_expr_children` a fresh `subs` vector.
- **Change.** `named_arguments` counts, by walking the application chain,
  the arguments that could be literals (`Num`, `Neg`, `Var`), and returns at
  once with fewer than two: no result changes, since two literals are
  needed to report. `shadow_walk` keeps one `children` and one `subs`
  buffer for the whole walk and drains them.
- **Result (measured, `--no-time`).** `check-nested-apps` allocations
  90,650 -> 78,649 (baseline 78,604, +0.1%); steps 26,084, visits 26,042
  and peak heap unchanged. The baseline is not re-recorded. Diagnostics
  and hashes are unchanged.

---
### SW-5203: the convertible trial doesn't run what uses the edited declaration

- **Problem.** `lint --fix=method-section` on AoC 2020 day 17 (one hint,
  `Cube.instOrd`'s `Ord.byKey (cube => cube.coordinates)`) ran past 14 min
  at 4.25 GB (Overmind); here, 300 s and 1.9 GB before `timeout` stopped
  it (measured). `sample` put all of the main thread's time under
  `LiveProject::trial` → `convertible_definition` →
  `term_diff::convertible` → `value::eval` (`run_on`, `resume`): the
  Convertible promise compares every declaration whose hash moved, and
  every declaration that uses the instance moves with it, so the trial
  evaluated whole bodies of unchanged dependents, unglued and with no
  operation running, so with no step limit: a closed constant is run to
  its value.
- **Change** (`crates/driver/src/live/term_diff.rs`, `convertible`): a
  body that is the old one outside proofs (the walk the proofless hash
  makes) is convertible without evaluating anything (rule I); a body that
  differs is evaluated glued, as the kernel checks one, so calls are
  compared by their arguments before they are unfolded, and inside an
  operation with the check's limits, so a comparison that would run a
  long computation runs out and the fix is refused instead.
- **Result** (measured, Speedwell, under load): the day 17 run finishes
  in 88 s cold and 5.2 s warm at 1.0 GB, refusing the fix for a separate
  reason (`Pocket`, a data type over `Set Cube`, moves with the instance
  and a data type is never convertible). The test
  `lint_fix::a_convertible_fix_never_runs_what_uses_its_declaration`
  (a dependent that would make a billion comparisons) passes in 0.9 s and
  was still running at 224 s before, when a 240 s cap stopped it.

## 29 Nov 2026

### SW-5164: an instance built by `Ord.byKey` is a known constructor

- **Problem.** AoC 2018 day 3 (Map version, from Matt's session) spends
  most of its time comparing `Point`s, whose `Ord` is `Ord.byKey (point =>
  (point.x, point.y)) …`. Profile on the machine (`run --profile`, before):
  `Std.Map.Tree.balance` 25.1% self, `Point.instOrd.λ` (the key) 15.2%,
  `Std.Nat.compare` 14.4%, `insertWith` 13.1%, `Std.Pair.compareWith` 13.0%,
  `Ord.byKey.λ` (the `compare` closure) 10.2%: every comparison was a
  closure call that called the key closure twice, built two pairs and
  called `compareWith`, which called `Nat.compare` twice through function
  values. The printed IR showed why: `Ord.byKey` inlines into the constant
  `Point.instOrd` as `let v0 = <Pair.instOrd's dictionary>; let v1 = <the
  key closure>; %mk(…, λ[c0 = v0, c1 = v1] …)`, and a constant is a known
  constructor only when its body is a closed constructor, so the
  specialised `insertWith` read `compare` out of the dictionary at run
  time. Neither inlining size (SW-2408) nor the dictionary passing
  (SW-2521) was the cause.
- **Change** (`crates/rt/src/opt.rs`, `Cx::lift`): a constant whose
  simplified body is `let`s of closed values around a closed value is
  taken apart. Each `let`'s constructor becomes a constant of its own
  (a known constructor), each closure that captures nothing a function
  global, and anything else (a partial application of constants) is
  substituted where it's read; then the body is simplified again, so the
  method closures' captures are constants that `Simp::closure`
  substitutes. The rest is existing rules: the `compare` field is now a
  closure literal, which beta, inlining of `compareWith` (known `MkPair`
  arguments) and `Nat.compare` reduce to two `Nat` tests on the points'
  fields. No pair is built. About 110 lines with docs.
- **Measured** (release, Speedwell, native, `/usr/bin/time -p`, separate
  `--cache-dir` per binary, a warm-up each, then 5 alternating rounds,
  median user+sys; base = `main` at b27a673d0):

  | Day 3, Map version | Base | SW-5164 | Change |
  |---|---|---|---|
  | CPU, median of 5 (rounds) | 2.99 s (2.82-3.37) | 1.33 s (1.32-1.70) | -56% |
  | Work, less 0.30 s of start-up | 2.69 s | 1.03 s | 2.6× faster |

  Load 5.2 at the start, 17.7 at the end (22:02-22:03). A first set at
  load 36-40 gave 3.22 s against 1.53 s. The start-up figure is from
  Matt's baseline (bab553cc2: 2.93 s CPU, 0.30 s start-up), not measured
  again; that baseline's 2.93 s agrees with this base's 2.99 s.

  Output identical. On the machine (`--profile`, one run each, load about
  40): 25.5 s to 17.2 s in the program; `Ord.byKey.λ`, `Point.instOrd.λ`,
  `Pair.compareWith` and `Nat.compare` (35.5 M and 17.8 M calls) are gone
  from the profile, which is now `balance` 47.5% and `insertWith` 36.4%.
- **Helps** every instance without parameters built by a function, such
  as `SafeNat.instOrd`, `SafeInt.instOrd` and AoC's `Point.instOrd`, and
  every `Map` or `Set` keyed on such a type. Instances with parameters
  (`Fin n`, `Mod n`, `Array a`, `Vec a n`) are functions, not constants,
  and aren't affected. Hashes: none move (the change is
  in the runtime's IR only).
- **Left**: `compareWith` computes the second component's comparison
  before testing the first (`let v18 = …; match v17 { Equal => v18 }`);
  moving a `let` read in one arm into that arm would skip it when the
  first parts differ. Not measured.

## 28 Nov 2026

### SW-4997, SW-5000, SW-5003: streams, head/tail reading and one-walk folds

`Std.Stream` keeps a reader's place behind a quotient (option E, docs/proposals/streams-head-tail.md), so a loop
recursing on `s.tail` is linear.

- **Head/tail sum, 20,000 values** (`Stream.Tests.sumFirst`): 0.13 s, against 33.24 s on the earlier three-field
  design (quadratic). 2,000,000 values: 2.19 s at 80 MB.
- **`fold`, `find`, `findIndex`, `foldUntil` and `findRepeat` read `base.walk n` once** (SW-5003). A head/tail loop pays
  option E's re-walk (the walk restarts from the origin for twice the distance read, about 2n calls of the step to read
  n values); the cells of a walk call the step once per value, lazily, so `find` still stops early. On the reference
  evaluator (`stitchwort test --std`, the check's 3 s included), `iterate` of a step of 100 additions, 20,000 values:
  `fold` 5.0 s, the head/tail loop 11.4 s (about 2.0 s against 8.4 s without the check); with a step of 1,000 additions
  `fold` took 45 s and the loop was cut off at 120 s.
- **`findRepeat` on a cycle of 100,000 states** (`iterate (n => (n + 1) % 100000) 0`, limit 200,000, one walk with a
  `Map` of what was seen): 4.1 s on the fast runtime (`stitchwort test` in a probe project, including start-up), 52 s
  on the reference evaluator. Not quadratic: each value is one map lookup and one insert.
- Unchanged by this: `take` already read the walk; `at` still takes `n` steps.

### SW-4986: refold compares up to proofs, and a proof `let` gets one form

- **Problem.** SW-4905's skip of a proof-valued `let`'s folded and
  unfolded read-backs was dropped because `refold` compared forms by
  shape: derived `Ord`'s `%b0 := T.%C%0%at %s %e` folded only when `%e`'s
  unfolded form was in the table. Design: docs/proposals/refold-proofs-by-type.md
  (SW-4983), stage 1.
- **Change**, three steps, each measured: (1) `refold`'s hook compares with
  `matching::same_shifted_but_proofs`, so arguments at proof positions are
  taken as equal (rule I); (2) `ctor_type_fixed` doesn't count a proof
  field towards fixing a constructor's parameter, since the comparison
  skips it; (3) `value_forms` of a `let` whose type is a proposition
  (`value::mark_of_type`) is its as-written form only.
- **Measured** (release; `derive_cost::` steps; `%equal`'s kernel term in
  nodes, `Loc` not counted, by a local dump probe; blank: not measured):

  | Case | Before | (1) | (1)+(2) | (1)+(2)+(3) | (3) without (1) |
  |---|---|---|---|---|---|
  | 16 constructors of 3 fields | 2,581,024 | | 2,581,024 | 2,549,810 | |
  | 47 / 94 constructors of 3 | 8,690,013 / 19,938,899 | | same | 8,580,087 / 19,721,437 | |
  | 47 / 94 constructors of 1 | 923,261 / 1,809,869 | | same | 917,523 / 1,799,102 | |
  | records of 8 / 16 fields | 349,068 / 1,347,803 | | same | 349,238 / 1,348,389 | |
  | decide chain 16 / 32 terms | 64,727 / 244,631 | | same | same | |
  | `derive-ord-data` `Main.Shape.%equal` | 1,395 nodes | same | same | same | 4,065 |
  | `eqeq-proof-fields` `Main.Small.%equal` | 717 | same | same | same | 2,349 |
  | `eqeq-proof-fields` `Main.Dial.%equal` | 93 | same | same | same | 93 |
  | `update-identity` `Main.Shape.%equal` | 1,111 | same | same | same | 6,829 |

  "Same" for a term means byte-identical. Steps (1) and (2) change no
  measured term and no step count; with them, (3) saves about 1.2% for
  wide sums and costs 0.05% for records (the `mark_of_type` call). The
  last column reproduces SW-4905's failure: the skip alone triples
  `%equal`.
- **Kept**: all three. The skip's saving is small; it is kept because
  stage 1 makes it safe and it avoids read-backs that can hit
  `cheap_limits`. Stage 2 (folding whole proofs by type) isn't needed for
  these examples: no term grew. `task snap:hashes` (prelude, examples,
  projects) moved no hash.

### SW-4905: zonking doesn't read back a function-valued `let`

- **Problem.** SW-4900 found that after rule F (SW-4674) the
  `derive_cost` test of 16 constructors of 3 fields went from 2.28 M to
  3.11 M steps, in `unify::value_forms`: zonking a `let` reads its value
  back as written, folded and unfolded, so a solution's occurrences can be
  folded back to the variable. For `%sameIff`'s `%k` (a lambda), the
  unfolding now writes out the arguments of the proof calls rule F keeps,
  runs into `cheap_limits`' size cap after about 26 K steps and is thrown
  away.
- **Tried first: skip the unfolded form of a proof-valued `let`** (the
  ticket's idea; proof-ness from the `let`'s type, `value::mark_of_type`).
  Measured 2.60 M, but it changed terms: derived `Ord`'s `%equal` grew
  (28 K to 42 K characters of term in `derive-ord-data.sw`), and three
  examples' hashes moved. `%e : T.%tag %s = c` is a proof `let`, and a later
  data `let`, `%b0 := T.%C%0%at %s %e`, reads back with `%e`'s value in its
  unfolded form; without that form `%b0` no longer folded, so its value was
  spelled out wherever a solution held it. Dropped.
- **Change.** Every read-back of a function is a lambda, which
  `worth_folding` never keeps (`type_fixed` is false for a lambda; an
  annotated one is looked for separately by both callers), so
  `value_forms` of a `Value::Lam` returns no forms without reading anything
  back. Terms unchanged by construction; `task snap:hashes` moved no hash.
- **Measured** (steps, `derive_cost::`): 16 constructors of 3 fields
  3,109,360 → 2,581,024 (bound back to 3 M); 47 and 94 constructors of
  three fields 10,313,221 → 8,690,013 and 23,169,460 → 19,938,899; of one
  field 953,334 → 923,261 and 1,868,377 → 1,809,869; records of 8 and 16
  fields unchanged (349,068 and 1,347,803).

### SW-4978: the warm search session keeps std's put-off equations

Every search in the native server replayed std's 895 equation segments from
the check cache (0.5 s), because the warm session is rewound after each
search and the rewind forgot them. The first search that needs them (a proof
search, a type search; not a context or members request) now makes or
replays them before the session's rewind mark is moved past them, so the
rewind keeps them. They are std's only (`generate_deferred_equations` walks
the core and the library files; a project's equations are made on demand,
after the mark), and std can't change in a running server.

Measured (release, loaded machine, `features::a_second_search_with_a_cache_folder_replays_no_equations`,
one session): second search 0.546 s with 895 more hits before, 0.058 s with
none after; first search unchanged (1.1-1.3 s, 895 hits). Without a cache
folder the second search was 0.054 s already (SW-4976's layer). `actions_at_text`
(a file on its own) still makes a fresh session per search and regenerates
them: it loads the file before the library into two sessions (the second a
checker), which a rewound warm session can't reproduce; not changed.

### SW-4956: `search` keeps each candidate's folded type index in the check cache

- **Problem.** Stage 3 of [../proposals/search-cache.md](../proposals/search-cache.md)
  (§3): `type_index` evaluates and reads back folded the type of each of std's 14,000-odd
  candidates on every search. Profiled first on 28 Nov (timing the calls in place, warm
  `search --in Std '() → {Parse Char} Int'`, 0.81 s): 0.19 s, 24% of the run (SW-4935's
  profile had 11% of a run twice as long; the equations entry since removed other work).
- **Change.** A type index entry per library file (`cache/type_index_entry.rs`, unit `tix.`
  and the file's unit, under its library key): for each declaration, the names its folded
  type adds to those it names as written. Names only: nothing is trusted or admitted into
  the kernel, the search uses it to filter and rank. Stores that keep no entries encode
  nothing.
- **Results unchanged** (measured): `search --json --limit 100000 --in Std` for
  `() → {Parse Char} Int`, `Nat → Nat → Nat`, `_ + _ = _ + _`, `List.length (_ ++ _)`,
  `"reverse"`, `List.map`, `MkPair`, byte-identical before and after.
- **Time** (measured, warm, best of 3): repo root `() → {Parse Char} Int` 0.82 s → 0.62 s
  (−0.20 s); in `aoc/` with `--in Std` 0.85 s → 0.70 s. The first search with a new build
  writes the entries.
- **Tests.** `check_cache::type_indexes_replay_from_the_cache_unchanged` (every
  candidate's index equals one worked out without the cache; the second run hits for
  every item, writes nothing) and `a_changed_definitions_type_index_entry_is_not_used`.

## 27 Nov 2026

### SW-4954: std's deferred equations are kept in the check cache

- **Problem.** Stage 2 of [../proposals/search-cache.md](../proposals/search-cache.md)
  (§2): every `search`, `search --at` and `doc` made the core's and the library's
  deferred equations again (`generate_deferred_equations`), 34% of a warm std search in
  SW-4935's profile.
- **Change.** An equations entry per library file (and the core), under the file's own
  key, with a segment per definition, replayed through `admit_replayed` on the trusted
  path (D3768); made fresh and written when missing (`cache/equations_entry.rs`; the
  replay checks are in check-cache-trust.md, "Added for SW-4954").
- **Results unchanged** (measured, repo root, release): `search --json --limit 100000
  --in Std` for SW-4935's six queries, and `doc List.length`, `doc Nat.gcd`, `doc --json
  List.zip`, byte-identical before and after (stdout, stderr, exit codes); `Nat → Nat →
  Nat` with `--no-cache` the same too.
- **Time** (measured, warm, best of 3, interleaved): `search --in Std '() → {Parse Char}
  Int'` 1.27 s → 0.79 s (−0.48 s; the note estimated −0.43 s); `doc Nat.gcd` 1.56 s →
  1.10 s. The first search after a std change or a new build writes the entries: 1.65 s
  once (79 entries, 3.2 MB in all; 1.69 s before segments stopped computing an interface
  digest no key reads). A store that keeps no equations entry (the playground's and the
  language server's `LayeredStore`, a bundle) encodes none: over the core and a small
  file, 123 definitions' equations made, 0 segments encoded, 0 entries written (123
  encoded and 2 entries dropped before the fix, Fable review SW-4955).
- **Tests.** `check_cache::deferred_equations_replay_from_the_cache_unchanged`,
  `recheck_sends_replayed_equations_through_the_kernel`,
  `deferred_equations_are_never_carried_over`,
  `an_equations_segment_whose_definition_changed_is_made_fresh` (fails with the
  dependency-hash comparison in `decode` turned off),
  `an_equations_segment_filed_under_another_definition_is_made_fresh` (fails without the
  check that a segment marks its own key done),
  `a_store_that_keeps_no_equations_entry_makes_them_without_encoding`,
  `a_warm_run_makes_no_deferred_equation_again`, and in `stitchwort-elab`
  `cache::tests::an_equations_segment_holding_more_than_equations_is_refused` (fails without
  the data-type check).

### SW-4953: `search`, `audit` and `run` read the project through the scan cache

- **Problem.** Stage 1 of [../proposals/search-cache.md](../proposals/search-cache.md)
  (§4.4): `check` reads the cached scan (SW-4813), but `search`, `audit` and `load_main`
  (`run`) called `analyse`, which parses every project file.
- **Change.** `Session::analyse_cached` (the choice `load_project_sources_for` already made:
  the scan when the check cache is on, else `analyse`); the three callers use it. The
  scan is also what stage 4's project skip needs.
- **Results unchanged** (measured, aoc/, release): `search --json --limit 100000` for the
  six SW-4935 queries is byte-identical before and after, stdout, stderr and exit codes;
  `audit Aoc.Year2025.Day01` output is identical.
- **Time: no gain** (measured, warm, `search --json --limit 100000 List.map` in aoc/):
  best of 3 3.03 s before, 3.05 s after; `audit Aoc.Year2025.Day01` 5.65 s and 5.57 s
  (best of 3, interleaved; machine noisy, about +/-0.3 s). The estimated 175 to 207 ms did
  not appear: these commands load every namespace (`Target::Everything`), and a namespace
  the scan only sketched is parsed when it is loaded, so the parse moves rather than
  goes. The saving needs stage 4, which leaves the project out of a search.
- **Test.** `a_project_search_writes_the_scan_entry` (a search leaves a scan entry in its
  cache folder; fails before).
### SW-1204: `std/Float/Float.sw` is kept in the check cache

- **Problem.** SW-4935's profile put re-elaborating `std/Float/Float.sw` at 14% of a warm
  std search, and every `check` that loads it paid the same: it was the one library file
  the check cache refused.
- **Cause.** The encoder refused any definition without a body outside the core, and
  `Float.toText`, the float primitive, has none (`STITCHWORT_CACHE_DEBUG`: "`Std.Float.toText`
  isn't admitted with a body"). The ticket's first cause, `Float.mul` without a body, had
  gone since `Float.mul` became an ordinary definition with a native.
- **Change.** A library file's entry may hold float primitives, flagged as the core's
  primitives are; replay admits one as elaborating does (its signature declared, checked on
  a recheck, then `float::define_primitive`, which checks its type, and `bind_def` with its
  shape checked). The core's primitives stay in the core's entry only, float ones in
  library files only. A refused replay's undo already took back float bindings (SW-1925).
- **Measured (release, warm, best of 3, wall; Speedwell was loaded by other lanes, load
  12 to 24, so the two rounds are given).**

  | Case | Before | After |
  |---|---|---|
  | `search --in Std '() → {Parse Char} Int'`, repo root | 1.45 s, 1.56 s | 1.33 s, 1.34 s |
  | `check` of a one-file namespace importing `Std (Float)`, its own file edited each run | 0.34 s, 0.35 s | 0.13 s, 0.11 s |

  The search's output is byte-identical before and after.

### SW-4961: `search --in Std` loads the project only when the query could name it

- **Problem.** In `aoc/`, `--in Std` searches still checked all 700-odd project
  namespaces (about 0.9 s of 2.25 s), though the project's declarations aren't candidates.
- **Change.** The project is loaded only if `--in` names something outside `Std`, or a
  word of the pattern or a mention (each segment of a qualified name) is a segment of
  a name the scan cache lists for the project (`Scan::declares_any`); a lowercase name
  the project declares must load it, since it would otherwise be a named hole. A
  project that isn't loaded is still analysed from the scan (clashes are still
  reported), and the log's namespace list is unchanged. The out-of-budget warning's
  names and the internal-error list are sorted by name, so they don't follow load
  order.
- **Measured (warm, best of 3, wall), `aoc/`, `--in Std '() → {Parse Char} Int'`.**
  2.23 s before, 1.41 s after.
- **Differential.** `--json --limit 100000 --in Std` in `aoc/`, before against after,
  for the six queries above and `Aoc.Common.Point → Nat`,
  `Aoc.Year2025.Day08.Point → Nat`, `Point → Nat` (ambiguous), `List Point → Nat`,
  `count _ _`, `step`, `digits` (ambiguous in aoc), `List.length (digits _)`: stdout,
  stderr and exit codes identical, except the out-of-budget warning's three named
  declarations, which the sort changes (stated).

### SW-4935: `search` reads the library's name index and the core from the cache

- **Problem.** Matt: `stitchwort search --in Std '() → {Parse Char} Int'` in his AoC
  checkout took 2.7 s. Reproduced on Speedwell with a release build: 1.66 s std-only,
  2.56 s in `aoc/` with `--in Std`, 2.69 s in `aoc/` without it (warm, best of 3).
- **Profile** (samply 0.13.1, 2 kHz, the std-only search, warm; shares of the main
  thread): the deferred equations of the core and every library file, made again on each
  search (`generate_deferred_equations`, 3,009 definitions from 897 keys) 34%; loading the
  library 33%, of which re-elaborating `std/Float/Float.sw`, which the check cache can't
  hold (SW-1204), 14% and replaying the other 10,479 definitions 19%; starting the session
  20%, of which parsing all of std to build the name index 13% and checking the core from
  source 6%; each candidate's type index (`type_index`, a fold of every type) 11%;
  comparing, ranking and printing under 1%. In `aoc/` the project's namespaces add about
  0.9 s (loaded even with `--in Std`).
- **Cause of the 6.4%+12.6%.** `check`, `run`, `test` and the language server read the
  name index (SW-4812, SW-4821) and the core (SW-4814) from the cache directory; `search`
  never asked for them, so each search parsed all of std and checked the core.
- **Change.** `search` finds its project first and calls `use_index_cache` on its cache
  directory before the session starts, as `test` does. The parse of a library file the
  search still needs (for its equations) now happens lazily, so the saving is less than
  the start's 20%.
- **Measured (warm, best of 3, wall).**

  | Case | Before | After |
  |---|---|---|
  | std-only, `--in Std '() → {Parse Char} Int'` | 1.66 s | 1.49 s |
  | `aoc/`, `--in Std` (Matt's) | 2.55 s | 2.25 s |
  | `aoc/`, no `--in` | 2.67 s | 2.38 s |

  `--json --limit 100000` output byte-identical before and after for six queries
  (`() → {Parse Char} Int`, `Nat → Nat → Nat`, `_ + _ = _ + _`, `List.length (_ ++ _)`,
  `"reverse"`, `List.map`), std-only and in `aoc/`.
- **Cold runs.** The 23 to 61 s first searches are the check cache missing: after a build
  whose compiler sources differ, or in a new folder, a search loads every library file, so
  it re-checks all of std (23 s), where a `check` re-checks only what its file imports.
  Not changed here (SW-2163, a shipped std cache).
- **Left (design changes, reported to the orchestrator).** Keeping the deferred equations
  in the check cache (an entry of their own, keyed by the library's keys: about -0.45 s,
  estimated from the replay rate); SW-1204 (-0.2 s, and for every check that loads
  `Float.sw`); not loading a project's namespaces when `--in` leaves them out (-0.8 s in
  `aoc/`, but a pattern could then no longer name the project's types).

### SW-4929: typing in a project no longer rebuilds the file tabs and the Other files list

- **Problem.** Matt's Firefox 160 profile of the lag (SW-4930): keys dispatched 300 to
  1,100 ms late, most samples under `renderTabs` and in accessibility code, with tens of
  thousands of `DocAccessible::ContentRemovedNode` markers. His Firefox had its
  accessibility engine on, which headless runs here didn't.
- **Reproduced.** Headless Firefox 159.0.1 with `accessibility.force_disabled` set to -1,
  which force-enables the accessibility service (`accessible/base/Platform.h`,
  `ePlatformIsForceEnabled = -1`; `ReadPlatformDisabledState` in
  `nsAccessibilityService.cpp`). Typing 20 keys 400 ms apart in Day18.sw: 706 ms median
  from key to frame, every frame gap over 50 ms, keys queuing up to 6.9 s behind. In the
  Gecko profile, 14,524 of 14,834 main-thread samples are under `renderTabs`, almost all in
  `Element.replaceChildren`; markers: 25,663 `ContentRemovedNode`, 12,681 each of a11y
  show and hide. Each key replaced about 635 nodes: the tabs and the 621-entry list.
- **Change.** `renderTabs` rebuilds the tabs only when their paths or the day change, and
  the list only when its files change. A tab's selection and marks are updated in place.
- **Measured (one run each, 20 keys 400 ms apart, key to frame median / max).**

  | Case | Accessibility | Before | After |
  |---|---|---|---|
  | Day18.sw | on | 706 / 720 ms | 8 / 13 ms |
  | Explode.sw | on | 727 / 754 ms | 7 / 12 ms |
  | 2024 day 1 | on | 739 / 772 ms | 7 / 16 ms |
  | Day18.sw | off | 13 / 17 ms | 8 / 11 ms |
  | Explode.sw | off | 14 / 20 ms (SW-4930) | 7 / 12 ms |
  | 2024 day 1 | off | 12 / 21 ms (SW-4930) | 7 / 15 ms |

  After the fix, 0 nodes a key change in the tabs and the list (one mark on the first key).
  Pinned by the browser test "in a project, typing keeps the file tabs and the Other files
  list" (6,340 nodes added and removed for 10 keys before).
- **Not done.** `stateKey`/`keyOf` (JSON of every file's text on each key, the ticket's
  second part): left alone, since keys now take 7 to 8 ms with accessibility on.

### SW-4930: the Firefox typing lag doesn't reproduce in headless Firefox

- **Problem.** Matt (D3760): the up-to-a-second-per-key lag in 2021 day 18 was in Firefox.
- **Measured (headless Firefox 159.0.1 over WebDriver BiDi, this Mac, background load 6 to
  14 from other lanes; 20 real key events per case; one run each).** Keydown to the frame
  after it (a `requestAnimationFrame` probe), and the driver's round trip per key, which also
  covers a key waiting for a busy main thread:

  | Case | Extra load | Gap | Key to frame, median / max | Round trip, max |
  |---|---|---|---|---|
  | lone file | none | 120 ms | 5 / 23 ms | 7 ms |
  | 2024 day 1 | none | 120 ms | 14 / 24 ms | 18 ms |
  | Day18.sw | none | 120 ms | 22 / 30 ms | 62 ms |
  | Day18.sw | 4 `nice -n 19` burners | 120 ms | 14 / 25 ms | 77 ms |
  | Day18.sw | 10 burners (every core) | 120 ms | 20 / 29 ms | 155 ms |
  | Explode.sw | 10 burners | 120 ms | 18 / 28 ms | 64 ms |
  | Day18.sw | none | 400 ms | 13 / 21 ms | 19 ms |
  | Day18.sw | 4 burners | 700 ms | 15 / 24 ms | 22 ms |
  | Day18.sw, after 27 days visited | 4 burners | 400 ms | 14 / 21 ms | 20 ms |
  | Day18.sw, before SW-4925 | 4 burners | 400 ms | 15 / 34 ms | 48 ms |

  No frame gap over 50 ms in any case. Chrome 158 under the same 4 burners (SW-4925's
  probe, 400 ms): 16 / 24 ms, no long tasks. SW-4925's waste shows in Firefox as well (19
  workers for 20 keys before it, none after; Firefox's CPU over the 10 s varied from 22 to
  31 s either way, so no gain is claimed). Each key in a day still adds and removes about 635 DOM nodes (the 621-entry
  Other files list, `renderTabs`; 7 in a lone file), with no measurable cost here.
- **Not reproduced, so no change.** What differs on Matt's machine: Firefox 160.0.1, a real
  window, his profile's extensions, and his foreground priority against the lanes.

### SW-4975: a key's answers and plan no longer copy the library's locals or re-read every file

- **Problem.** After SW-4928 each key in 2021 day 18 still cost about 300 ms of the worker
  (20 keys 400 ms apart: 5.9 s busy of 8.1 s), 160 ms of it in the answers and 60 ms in the plan.
- **Cause (measured, native, `sw4928_typing`, per key).** The answers: `navigation_index` copied
  the library's 125,000 local variables and 50,000 binders (and, in a copy of the type of each,
  268,000 expressions) into the index, for `index_data_of` and `answers_from` to walk and throw
  away: about 70 ms in the elaborator and 45 in the driver. `declared_names` made the syntactic
  outline of all 726 files again (17 ms). The plan: `analyse_parsed` cloned every file's syntax and
  read its sketch again (33 ms of 62).
- **Change.** `navigation_index_for` takes the files whose locals, binders and expression types
  are wanted (the program's, after the first answer); each file's sketch and outline are kept
  with its syntax until its text changes, and `analyse_kept` reads the analysis from the kept
  sketches without copying syntax (parsed again, lazily, only for a namespace that is checked).
  The plan is now a `plan` phase of the stats.
- **Measured (native, one run each, 20 keys 400 ms apart, `SW4928_QUIET` default).** Answers
  161 to 23 ms a key (3219 to 461 ms in all), plan about 62 to 28 ms, busy 5.9 s to 2.3 s of
  8.1 s. The answers to a document-symbol request and 60 hovers are the same before and after
  (hash printed by the test). What remains per key: the Day18 check (80 ms warm), and in the
  plan the edges of all 726 namespaces and the copies of the texts.
- Test: `a_key_reads_only_the_changed_file_for_the_project_analysis` (memory.rs): 4 sketches for 4
  keys, 28 before.

### SW-4928: typing no longer re-checks the rest of the project on every key

- **Problem.** SW-4925 found the language server's worker running 11.7 of 11.8 s while 20
  keys were typed 400 ms apart in 2021 day 18, a core held busy while you type.
- **Cause (measured, native `Inline`, `sw4928_typing` in `crates/lsp/tests/it/profile.rs`).**
  Each key rewinds the session to the edited namespace; the check of Day18 answers at once
  (about 115 ms for the check, 180 ms for the answers), and then the checker goes on to
  check again, from the cache, the other 90 or so namespaces the rewind threw away (a few
  ms each, 0.4 s in all). The next key arrives before that ends and throws it away again.
  20 keys: 91 namespace checks and 8.4 s busy of 8.4 s.
- **Change.** The rest of a project waits until typing has paused for 300 ms
  (`Options::sweep_quiet`, counted from the edit's answer; `initializationOptions.sweepQuietMs`;
  the playground sets 300, the native server's default stays zero). The edited file's own
  diagnostics are not held back; those of other files that the edit changes appear 300 ms
  after the last key's answer. The worker's loop sleeps for the wait the tick reports
  (`wait`) and an edit's message cuts it short.
- **Measured (native, one run each, 20 keys 400 ms apart).** Before: 91 checks, 8.4 s busy of
  8.4 s. After: 20 checks, 6.3 s busy of 8.2 s. The rest per key is the Day18 check (115 ms),
  `index_data_of` in the answers (about 134 ms) and the plan (analysis of all 726 files); the
  index is the next hotspot.
- Test: `a_burst_of_edits_checks_fewer_namespaces_than_edits_would_sweep` (memory.rs).

### SW-4925: typing in a playground project no longer restarts the compiler's worker on every key

- **Problem.** Matt: typing in an AoC day (2021 day 18) on the public playground lagged up to
  a second a key. Not reproduced: in headless Chrome here (Chrome 158, this Mac, load 8 to 10)
  a keystroke's input-to-paint stays 16 to 24 ms (Event Timing), with no long tasks, in a lone
  file, 2024 day 1, each of 2021 day 18's files, after a tour of 17 days, typing at once after
  opening, through the service worker, without isolation, on the deployed site, and with the
  accessibility tree on. Only at 4x and 8x CPU throttling does the main thread show it (48 and
  168 ms medians; `renderTabs` and `stateKey`/`keyOf` the top script items). What the page did
  burn was CPU off the main thread: 20 keys typed 400 ms apart in Day18.sw cost Chrome 36 to
  40 s of CPU in 10 s (about 4 of the 10 cores; a lone file costs 1.3 s), which may be what
  slowed typing on a machine already busy with lanes (estimated, not shown).
- **Cause (measured).** After each pause the page asks the compiler's worker for the
  project's outline (`render`), which parses all 726 files of the AoC project: about 400 ms
  warm. A newer request cancelled the one in flight by ending the worker, and the next worker
  loaded the library and its check cache again before answering. Typed 400 ms apart, each
  outline was still running when the next came: 19 new workers for 20 keys, 19 of 21 outlines
  never answered (so the tabs didn't follow either).
- **Change.** `Compiler.finish` keeps the worker when the request cancelled is an outline; the
  next request waits behind it.
- **Measured (one run each, same probe, 20 keys 400 ms apart in Day18.sw).** Before: 19
  workers started, 2 of 21 outlines answered, 36.1 s of Chrome CPU. After: no workers
  started, every outline answered (397 to 424 ms, 857 for the first), 33.3 s of CPU. The
  rest is the language server re-checking the day on each key (one core, the whole time) and
  the outlines (about 9.5 s of the worker's 11.7 s). Pinned by the browser test "in a
  project, typing with pauses keeps the compiler's worker" (7 workers for 8 keys before).
- **Not done.** Making the outline itself cheaper (it parses the whole project on each
  pause, for the tabs only) is a driver change, filed apart.

### SW-4927: the playground's outline reads only the files that changed

- **Problem.** After each pause in typing in a project, the page asks the compiler's worker
  for the project's outline (the day's tabs), and `outline_project` made a session and
  parsed all 726 AoC files each time (SW-4925: about 400 ms in the browser).
- **Cause (measured, native release, `crates/web` test, the AoC project's 726 files).** A
  request took 138 ms warm (477 ms the first time in the process): about 112 ms making the
  session, which checks the core and loads the library names though the outline asks for
  neither, and about 25 ms reading the files.
- **Change.** The outline's session is bare (`Session::reading_for_stack`: the elaborator's
  tables, no core), and it reads files through an in-memory scan cache
  (`ScanMemory`, the scan the CLI's check cache keeps): a file whose text is unchanged since
  an earlier request is not parsed again, its sketch is decoded instead. The answer is the
  same; the test compares it with the fresh read of every file.
- **Measured (native release, one run each).** Unchanged project: 138 ms -> 18 ms. One file
  typed in: 138 ms -> 23 ms (one file parsed). First request: 477 ms -> 145 ms (no session
  cost). The browser's figure is not re-measured here; the worker runs the same code
  slower than native by the factor SW-4925 saw (about 3x), so roughly 60 ms a pause is
  expected (estimated).
- **Pinned by** `outline_reparses_only_changed_files` (`crates/web`): a counter of files
  parsed (726, then 0 for an unchanged project, then 1 for one changed file).

## 26 Nov 2026

### SW-4892: the effects pre-pass remembers its answers for the declaration

- **Problem.** Checking `f (f (… 0))` took time that grew as the square of the depth: every
  check of an argument asked the effects pre-pass (`effects::may_perform_at`) again about the
  whole argument (SW-4885; docs/proposals/effects-prepass-cost.md).
- **Change.** Option B of that note: `performs_memo.rs` keeps the pre-pass's answer for each
  expression it walks, keyed by the expression's address, the context's identity (SW-4891),
  the abilities declared, the recursion flag and `bare_rows_pure`; a literal asked against an
  expected type isn't kept. An answer is used while the store's `meta_epoch` is unchanged and
  no metavariable older than the answer's walk has been solved since (a stack of the trail's
  suffix minima, binary-searched). To keep a freed temporary's address from finding another
  expression's answer, answers are recorded only for expressions still borrowed: those `check`,
  `infer` and computation mode were given (each opens a scope around its expression), and the
  parts walks reach from them; a scope's records go when it closes. `STITCHWORT_SHADOW_MEMO=1`
  works every remembered answer out again and panics on a difference. Results, messages and
  hashes are unchanged.
- **Measured (visits, `Budget::total_visits`, depths 200 / 400).** `f`: 22,499 / 84,999 before,
  2,599 / 5,199 after. `same : a -> a`: 23,299 / 86,599 before, 3,399 / 6,799 after. An
  effectful chain `g (g (… ask()))`: 102,000 / 364,000 before, 21,800 / 43,600 after. Pinned by
  `resources` `nested_calls_check_in_visits_linear_in_their_depth`.
- **Measured (release CLI, `check --no-cache --timings`, elaboration ms, one run each, load 6 to
  10).** `f` at 1,000 / 2,000 / 4,000 levels: 136 / 550 / 2,212 before, 5.8 / 21.7 / 97 after.
  What remains still grows faster than linearly, though the visits don't: not the pre-pass.

## 24 Nov 2026

### SW-4719: `check --jobs N`, a parallel fill of the check cache (stage 1 of parallel checking)

- **Problem.** A cold check uses one core; `tools/fmt` and AoC have namespaces that don't
  import each other and could be checked side by side (docs/proposals/parallel-checking.md §8,
  bound 2.5x for `tools/fmt` with the library filled, measured 24 Nov).
- **Change.** `check --jobs N` (§9): N worker threads, each with its own session, fill the
  check cache namespace by namespace as what each uses gets an entry; then today's sequential
  check runs over the same store and reports. Library files are claimed so two workers don't
  elaborate the same one. With `--no-cache` the store is in memory for the run (D3731).
  Default 1 job; results, messages, terms and hashes unchanged.
- **Measured (release, one run each, Speedwell at load about 12, so noisy).**
  `examples/projects/accept/trip-journal` (4 namespaces, mostly a chain; most of the time is
  the library, `Std.Float.Theory`): cold cache 13.1 s with 1 job, 9.0 s with 4 (library files
  checked side by side inside the workers); `--no-cache` 7.3 s with 1 job, 8.0 s with 4, peak
  memory 382 MB to 464 MB (nothing to run side by side, and three more sessions plus entries
  encoded into memory). Output byte for byte the same in each pair.
- **Not measured here.** `tools/fmt` and AoC: the design's measure,
  `docs/proposals/parallel-checking/measure_jobs.sh target/release/stitchwort tools/fmt OUT`,
  is the orchestrator's or Overmind's (about 12 minutes for `tools/fmt`). Predictions in §9.5:
  `tools/fmt` with the library filled, 4 jobs about 2.2x and 8 about 2.4x.

## 22 Nov 2026

### SW-4645: how often a theorem's proof is unfolded while checking (counters only, `STITCHWORT_THEOREM_UNFOLDS=1`)

- **Problem.** Matt is weighing sealed (opaque) theorems, so that changing B's proof can never
  affect a proof A that uses B. Today a theorem is transparent: a `case` on a proof, `J` and a
  comparison unfold a folded call of it (docs/core.md "Theorems stay folded too"; SW-4642 added
  over-applied calls). Before a design note, how often, and where, does that happen?
- **Change.** A counter (`crates/core/src/unfold_counts.rs`), off unless the variable is set (one
  relaxed load per unfolding), counting each unfolding of a theorem's body from a call of it, by
  site, mode (`machine.kernel`: kernel or elaborator), theorem and the declaration being checked,
  and printing tables at the end of `--timings`. Counters only: terms, steps and hashes unchanged.
- **Measured (release, `--no-cache`, `--timings=all`, nice 19, one run each; deterministic: two
  runs of tools/fmt gave the same totals).** A day's check also loads the library (Std,
  uncached), so "Aoc" is the part the declarations of the day and `Aoc.Common` did.

  | run | unfoldings | elaborator | kernel | case | J | call returned by a body | conversion (incl. over-applied) | unify (incl. over-applied) |
  |---|---|---|---|---|---|---|---|---|
  | tools/fmt (all) | 63,049 | 55,847 | 7,202 | 6,702 | 50,468 | 5,312 | 80 | 487 |
  | std (`check --std --warnings`, every folder but `core`) | 12,394 | 11,973 | 421 | 2,521 | 6,936 | 2,655 | 182 | 100 |
  | Aoc.Year2025.Day02 (+ Proofs, Spec, Tests) | 5,061 | 4,852 | 209 | 1,019 | 3,035 | 990 | 7 | 10 |
  | Aoc.Year2024.Day12 (same) | 5,132 | 4,938 | 194 | 1,044 | 3,163 | 917 | 4 | 4 |
  | Aoc.Year2020.Day20 (same) | 5,516 | 5,316 | 200 | 1,282 | 3,476 | 579 | 156 | 23 |

  By the declaration that unfolded: tools/fmt: Syntax 32,971, Fmt 25,694, Std 4,384. Days:
  Day02 Aoc 823 and Std 4,238; Day12 Aoc 1,096 and Std 4,036; Day20 Aoc 2,381 and Std 3,135.
  So most unfolding is `Std.Eq.flipped` (37% of tools/fmt's unfoldings, 23% of std's, all under `J`), `Std.And.left`
  and `Std.And.right`, `Std.Eq.trans`, `Std.Eq.cong`, and a few list lemmas: lemmas in std
  that are themselves one `J` or `case`. The kernel does about 13% of the elaborator's count; conversion's
  own unfoldings (kernel and elaborator, over-applied ones included, which SW-4642 added) are
  0.1% of tools/fmt's total and the unifier's 0.8%.
- **Why the top cases unfold** (sites by theorem, from the same run): `Eq.flipped`, `Eq.cong`,
  `Eq.trans` are `J p` proofs, and every `rewrite h`, `rewrite <- h` and `calc` step is a `J`
  on a proof built from them: the J's scrutinee `Eq.flipped h` has to be unfolded to see its
  `Refl`/the `J` inside (the case "a cast along an equality proof"). `And.left`/`And.right` and
  `Decidable.andSound`, `Bool.andReads` are a `case` on a conjunction or a decision's proof (a
  field of a folded call). The `call returned by a body` count is a proof whose body ends in a
  call of another theorem (`Eq.trans`, `Eq.cong`, list lemmas chaining `reverseOntoAppend`).
### SW-1803: dot-call tables keyed by syntax ids, not addresses; step counts repeat on every run

- **Problem.** Steps varied between cold runs of the same binary: on `tools/fmt`, two full checks
  differed in 8 of 13,124 declarations (totals 1,890,472,432 and 1,890,469,724), and the bench's
  `examples` step needed a 1-in-100,000 tolerance (SW-1792). SW-4648 traced it to `dot_heads`,
  keyed by the receiver's address, its spans and `source_epoch`: a freed copy's address reused by a
  later copy with the same spans found the first one's entry, depending on the heap (SW-1800).
- **Change.** `Expr::Field` carries a `NodeId` from a global counter, new on every node and every
  copy (D2577); the queue's `DotCall` takes a fresh one. `dot_heads` and `dot_failed` key by it.
  `dot_owners`/`keep_dot_owner` and `source_epoch` are gone (D2579). The tables are still emptied
  per declaration and on rewind.
- **Why results stay the same.** A table entry is only ever an answer the node would get again; the
  change only turns hits that came from address reuse into misses, and a miss computes the answer
  (SW-1801). Hash snapshots (`task test:hashes ALL=1`) and the three examples' snapshots unchanged.
- **Measured (release, cold `check --no-cache --timings=all` from `tools/fmt`, nice 19, load 4-7).**
  Two runs: identical steps in all 13,124 declarations, total 1,885,266,376 both times (main has
  moved since SW-4648's runs, so that total isn't comparable with theirs). User time 122.8 s and
  127.1 s, against about 127 s before: no cost seen. `Expr` stays 112 bytes (a field access's
  payload is 56). `long_dot_chains_are_cheap` 3.1 s.
- **Not done.** The bench examples step wasn't run twice here (beyond a lane's budget); the
  tolerance is removed in its own commit, to drop if the verifier's run differs.
### SW-4647: the kernel's conversion remembers pairs of calls found equal; `Syntax.ReadBackHungTop` 19.0 s to 0.8 s

- **Problem.** In `tools/fmt`, `readsBackHungListExample` took 11.3 s (147M steps, 11.1 s of it kernel) and
  `readsBackHungSignExample` 7.4 s (95M steps): half the parallel critical path of a cold check of `tools/fmt`
  (`docs/proposals/parallel-checking.md`, 22 Nov addendum). Elaboration was 0.2 s each.
- **Profile (measured, release, `sample` and throwaway counters, not kept).** Nearly all the kernel time is one
  `byComputing`: `readsBackHung`'s hypothesis `isItems`, `items (lexedLeaves listSource) = [listAt 0, …]`, in one
  `conv` (11.1 s for the list, 6.8 s for the sign). Unfoldings were not the cost (a few thousand case-tree runs,
  as in the type example's 0.15 s comparison): `conv_with`, `same_spines` and value clones were. In the sign's
  comparison the kernel compared 4.3M pairs of glued calls by their arguments (`signSource`, `State.start`,
  `State.at`, `Text.toList`, `Mark.rest`, `List.span`, `State.advance`, `Pair.fst`/`snd`, `List.length`), all of them
  equal, over 87M work items. Each lexed item holds parser states built from the one before, so the values are
  shared DAGs; `CallMemo` remembered only pairs found different, so every equal pair met again was walked again,
  as a tree.
- **Change (`crates/core/src/value.rs`, `CallMemo`).** A pair of glued calls of one definition found equal by its
  arguments is recorded, and met again in the same outermost `conv`, mode and level it is answered "equal" at
  once. It is recorded only after its arguments' comparisons have all finished. Turned off with the other
  shortcuts (`set_shortcuts_disabled`), so `conv_shortcut`'s equivalence test covers it.
- **Why results stay the same.** A remembered answer is the one comparing the pair again would give: kernel
  convertibility depends only on the two values, the level and the mode, and the record holds both values, so
  an address can't be reused. Like the case-tree memo's equal pairs (SW-395), it only saves work. Kernel terms
  and hashes are unchanged (the change is in comparison only); what the kernel accepts is unchanged, except
  that a comparison that ran out of steps may now finish. `docs/core.md` (glued calls) says the memo keeps
  equal pairs too.
- **Result (measured, release, `check Syntax.ReadBackHungTop --no-project-cache --timings=all` from `tools/fmt`,
  nice 15, the lane's base `4b06a7e38` against the change).**

  | | before | after |
  |---|---|---|
  | `readsBackHungListExample` steps | 147,395,970 | 7,319,880 |
  | elab / kernel ms | 211 / 11,078 | 215 / 86 |
  | `readsBackHungSignExample` steps | 94,987,398 | 6,463,720 |
  | elab / kernel ms | 201 / 7,196 | 190 / 80 |
  | `readsBackHungTypeExample` steps | 3,799,318 | 2,115,689 |
  | elab / kernel ms | 54 / 168 | 63 / 36 |
  | `Syntax.ReadBackHungTop` unit, elab / kernel ms | 582 / 18,453 | 582 / 213 |

  Of the 2,550 declarations checked in both runs, 347 took fewer steps (230.3M fewer, all but 0.1M in the three
  examples) and 3 took more, by 86-264 steps (`declarationOther`, `paramNameOn`, `stepSign`). Not measured: the
  benchmarks (no runtime code changed).
- **Tried for a small reproducer, dropped.** Towers of glued calls (`join part part`, `node part part`, a
  `chain` of `next seed seed`) didn't reproduce the kernel's walk: either a `byComputing` alone is checked
  unglued, or the elaborator's read-back (2M nodes at 20 levels, the same before and after) dominates and the
  kernel's comparison is already cheap. The `tools/fmt` check is the coverage.
- **Ticket:** SW-4647.

### SW-4642: a proof stuck past its own case tree is kept as the lemma's call; `atomHung` 7.73M to 4.12M steps

- **Problem.** SW-4638 measured SW-4629's projection `let`s costing `atomHung` 3.9M of its 7.7M steps,
  though `atomHung` itself has no projection `let` (a debug trace of `patlet::check_let`: none in it).
- **Profile (measured, release, a throwaway per-span read-back log and `TMP`-gated switches, not kept).**
  Projections against all `match`es: the same 16,453 read-backs at the same source spans, in the same order,
  but larger, each by a multiple of 2,768 nodes (1.69M nodes against 0.57M). The large ones are the `let`
  values `Lift::around` reads (`value_forms`, as written) at each `match`'s motive: `s1Bound`, `rounds`,
  `hungAfterOne` and so on. Switching projections off one lemma file at a time put all of it on
  `ReadBackHungFrameLemmas.sw`; there `hangOpenStep` (and its siblings) open with
  `let (notComma, …) := openerParts leaf.token.kind opener` and then `match state with | { … }`.
- **Mechanism.** `rewrite isS1` in `atomHung` makes a `J` on `isS1 := hangOpenStep …`, and a `J` unfolds a
  folded theorem call to see whether it is `Refl` (`Frame::Unfolding`). As a `match`, `hangOpenStep`'s body was
  stuck in its own case tree on `openerParts …`, so the `J` got the call back. With projections the body
  computes on: the record `match` on `state` goes by projections and the `rewrite … at stepped` is a `J`
  chain, stuck only on the projections `And.left {A} {B} (openerParts …)`, each with its two propositions
  written out. That stuck unfolding, not the call, went into the value of every `let` built on `isS1`, and
  was read back at every later `match` and `rewrite`.
- **Change (`crates/core/src/value.rs`, `Frame::Unfolding`).** A theorem's unfolding that is stuck (a
  neutral, not on an unknown) is handed on as the call, as one stuck in its own case tree already was. The
  frame is stuck either way, and conversion unfolds the call again (`unfold_folded`). Elaborator only
  (`names_folded_fields`), as for the fields of calls; the kernel's evaluation is unchanged.
- **Result (measured, steps, release, `check NS --no-project-cache --only NAME --timings=all` from
  `tools/fmt`, nice 19, load 6-7; before is the lane's base `b35e4de15`).**

  | | before | after |
  |---|---|---|
  | `atomHung` | 7,729,579 | 4,121,558 |
  | `unaryHung` | 3,554,912 | 3,554,153 |
  | `signArgHung` | 1,528,392 | 1,527,317 |
  | `let-proof-projections.sw` `bigSplit` | 3,351 | 3,351 |

  `atomHung`'s largest read-back 9,108 to 4,097 nodes. New `examples/accept/proof-unfolding-kept-folded.sw`:
  `threeSteps` 23,341 to 18,019 steps, largest read-back 87 to 26 nodes (before measured with `main`'s binary).
- **Kernel terms change.** Proof terms read back from such values now hold the lemma's call where they held
  its stuck unfolding (`Int.divFloorNonneg`: an `Eq` lemma's call for its `J`). That moves the hashes of what
  depends on them, among them the native pins of `Float.neg`, `Float.abs` and `Float.sub`
  (`crates/core/src/pins.rs`, updated; the definitions themselves are unchanged).
- **Follow-up from review (`docs/reviews/SW-4642-review.md`).** The kept call, once a `J` or an application
  was put after it, was something conversion couldn't unfold, so a transport by `flipped n p` no longer
  equalled one by its unfolding written out (`examples/accept/proof-call-against-unfolding.sw`, which `main`
  accepts and the first version of this change refused). Conversion's unfold stage and the unifier now
  unfold a folded call applied to all its arguments and followed by a `J` or an application, then apply
  the rest (`unfold_folded_head`). Steps unchanged: `atomHung` 4,121,558, `bigSplit` 3,351, `threeSteps`
  18,019.
- **Correction (Fable review, `docs/reviews/SW-4642-fable-review.md`).** "The kernel's evaluation is unchanged"
  holds for the kept-call rule, but the conversion rule above is every mode's, and the kernel builds its shape
  too: a theorem whose case tree returns a lambda has a smaller arity than its parameters, so applied to all of
  them it is the call with arguments after it. The kernel now accepts `J m b (viaCase 0 h) ≡ J m b h`, which
  `main` refused (`proof-call-against-unfolding.sw`, `overApplied`; the wrapping test's "J by an over-applied
  theorem"). It's delta then the ordinary eliminations, as `docs/core.md`'s equality rule asks; the spec now
  says so, with evaluation's half left as known gap G12.
- **Ticket:** SW-4642.

### SW-4638: why `atomHung` doubled (25.5M to 53.9M) between SW-4619 and SW-4635: SW-4629's projection `let`s in proofs; a measurement, no code changed

- **Problem.** `atomHung` took 25.5M steps after SW-4619's merge (`027f6e569`) and 53.9M on `main` before SW-4635.
- **Bisected (measured, steps, release build, `check Syntax.ReadBackHungAtoms --no-project-cache --only ... --timings=all`).**
  `tools/fmt` is unchanged between `027f6e569` and the SW-4629 merge `9e6630849`; `atomHung` goes 25,490,276 to
  53,852,235 across exactly that elaborator change. No other commit in the range was measured.
- **Cause.** SW-4629 binds a pattern `let` over a proof (`patlet.rs`, `check_let`) as opaque projections. In
  `atomHung`'s 71 in-proof pattern `let`s none fell back to the `match` (a debug count), so the cost is the
  projection path itself: the hidden `%p` and component variables stay in the context, and every later `match` and
  `rewrite` in the proof generalises over and reads back through them. SW-4635 and SW-4637 removed most of that read-back.
- **Experiment (not kept).** `applies` returning false for every in-proof `let` (all `match`es), on `main` at
  `70811d384`:

  | | projections (main) | all `match` |
  |---|---|---|
  | `atomHung` | 7,729,579 | 3,804,110 |
  | `unaryHung` | 3,554,912 | 3,608,362 |
  | `signArgHung` | 1,528,392 | 1,528,129 |
  | `let-proof-projections.sw` `bigSplit` | 3,351 | 324,044 |

  (on `main` before SW-4635, `atomHung` with all `match`es was 15.9M against 19.8M with projections.)
- **Reading.** The projection `let` still costs `atomHung` about half its steps (3.9M of 7.7M) and nothing in
  `unaryHung` or `signArgHung`; it is what makes `bigSplit` 97 times cheaper. So the rule is right for goals about a
  large term and wrong for `atomHung`, whose goal is large in a way the `match` handles well.
- **Proposal (not built).** Take projections in a proof only when the goal is large, say a quoted size above a
  threshold, as `bigSplit` is, else the `match`; or find why the hidden variables cost the later `match`es
  (`STITCHWORT_STEP_PHASES=1` on one `let` of `atomHung`).
### SW-4641: cheaper values, step 1: bounded free for environments and spines, plain `mi_malloc`; 12.1% fewer instructions on a cold tools/fmt check

- **Problem.** SW-4613's profile (docs/proposals/cheaper-values.md) put allocation at 35-41% of
  checking self time, much of it freeing: `Values` (closure environments, constructor fields)
  and `Spine` moved every value onto the iterative free's work list however shallow, and
  `mimalloc::MiMalloc` sent every allocation through `mi_malloc_aligned`, which in mimalloc v3
  over-allocates in a larger size class when the page has no free block ready and the size is
  not a power of two.
- **Change.** (1) `Drop for Values` and `Drop for Spine` use `drop_nested`, as `Shared` and
  `DataArgs` did: the default drop while fewer than 128 drops are nested, then the iterative
  free. (2) A new crate, `stitchwort-alloc` (standalone's existing allocator, moved): plain
  `mi_malloc`/`mi_zalloc`/`mi_realloc` when the alignment is 16 or less and at most the size,
  the aligned calls otherwise; the CLI, test binaries, standalone executables and the counting
  allocators use it. (3) `STITCHWORT_ENV_METRICS=1` (step 0), below.
- **Measured (cold `check --no-cache --timings=all` of all of tools/fmt, `/usr/bin/time -l`,
  nice 19, one run each, 5-minute load 5.9-7.4 at start).** Base (two runs):
  1,430.1G / 1,430.8G instructions, 143.3 / 136.7 s user, 1.449 / 1.453 GB max RSS. Bounded
  free alone: 1,318.2G instructions (-7.85%), 131.4 s user, 1.450 GB. Plus the allocator:
  1,263.1G (-11.7%; -4.2% against the free alone), 129.6 s user, 1.429 GB (-1.4%), peak
  footprint 1.394 GB (-2.7%). Plus the counters, off: 1,256.9G (-12.1%), 128.6 s user (-8.2%
  against the base runs' mean), 1.428 GB. Counters on: 1,257.4G instructions, so their cost is
  in the noise.
- **Steps.** Total 1,890,479,178 and 1,890,481,815 in the two base runs: the base already varies
  run to run, in 15-20 declarations (most in `Syntax.Follows*` and the `Syntax` definitions they
  prove things of, a few hundred steps each, at most 4,400). Every run of the changed binaries
  differs from the base only in declarations of that kind and size (final: 1,890,472,819, 20
  declarations). Not identical declaration by declaration, then, but no difference beyond what
  the unchanged binary shows against itself; the source of the variation is a separate ticket.
- **mimalloc v2 (measurement only, not adopted).** With the plain calls: 1,287.7G instructions
  (+2.45% against v3), 130.8 s user, 1.396 GB max RSS, but peak memory footprint 916 MB against
  v3's 1.394 GB (-34%).
- **Environment metrics (`STITCHWORT_ENV_METRICS=1`, same check).** 43.2M extensions; 44.7% of
  an environment nothing else held. Lengths: 0 10.5%, 1 11.3%, 2 9.7%, 3 7.8%, 4 8.0%, up to 8
  71.4%, up to 16 84.8%, up to 31 94.0%, 32-63 5.2%, 64-255 0.8%; mean about 9.4, so about 407M
  values copied, 48% of them out of unshared environments. The unshared share is 30-68% at every
  length but 0. `size_of::<Value>()` 56 bytes, `Elim` 64.
- **Next.** Step 2 (leaf environment built once) and step 3 (extend in place, which these
  figures say could cover about half of the copying) need Opus with a Fable review.

### SW-4637: a generalised `match` reads its goal with calls kept folded where the scrutinee can't be hidden; `unaryHung` 21.2M to 3.6M steps

- **Problem.** After SW-4635 the largest read-back left was the goal itself, read back unfolded
  at every generalised `match` for the occurrence test: `unaryHung` 4 × 573K nodes, `atomHung`
  6 × 273K. These goals mention the scrutinee's variables, so SW-4635's rule can't skip them.
- **Profile (measured, `STITCHWORT_BIG_READBACK=20000`, `STITCHWORT_MATCH_METRICS=1`).** The
  four 573K read-backs in `unaryHung` were `generalised_now`'s goal read-back, at the `match`es
  and tuple `let`s on lines 550-589; the search as written found nothing at each, and the usual
  test found no occurrence in the goal, so the motive was the goal as written and the 573K-node
  term served only the test (and check 2 of the search as written, where it found a hit in a
  hypothesis).
- **Change (elaborator, `crates/elab/src/matching.rs` `mixed_goal`; a read-back hook in
  `crates/core/src/value.rs`, `quote_unfolded_keeping`).** A goal of 4096 nodes or more is read
  back unfolded except that a call is kept as written where, for every scrutinee, its value can't
  mention one of the free variables of the scrutinee's normal form (`untouched`'s walk) and its
  unfolding has more nodes than that normal form. An occurrence in the unfolded goal can then
  neither lie inside a kept call's unfolding nor hold one as a part, so it is in this read-back
  too. If no scrutinee occurs in it, the test's answer is the unfolded goal's, and what keeps the
  goal's term reads it unfolded only when needed: the motive when it isn't the goal as written,
  a copied variable a kept call may hide, a `W-MATCH-NOT-FOUND` that prints the unfolded goal or
  checks it for unknowns, and check 2 of the search as written, whose goal pair is compared by
  conversion where the goal has no hit as written. If a scrutinee does occur, the goal is read
  back unfolded as before. Kernel terms unchanged (hash snapshots of the match examples checked).
- **Result (measured, steps, release, `check NS --no-project-cache --only NAME --timings=all`
  from `tools/fmt`, nice 19, load 2-4; before is main at `ee170941d`).**

  | proof | before | after |
  |---|---|---|
  | `unaryHung` | 21,229,518 | 3,554,912 |
  | `atomHung` | 19,765,718 | 7,729,579 |
  | `signArgHung` | 6,555,301 | 1,528,392 |

  `check Syntax.ReadBackHungApp --no-project-cache --timings=all` (its 17,402 declarations,
  imports included): 206,746,897 to 172,000,828 steps (-16.8%); no declaration more than 352
  steps slower. Elaboration (one run each, rough): `ReadBackHungApp` 2,170 to 534 ms,
  `ReadBackHungAtoms` 1,971 to 1,138 ms. `examples/accept/match-goal-kept-folded.sw`:
  `goalBeside` 197,900 to 1,322 steps.
- **Not kept (measured).** Without the 4096-node floor, every `match` computed its scrutinees'
  normal forms first: `commentAt` 22K to 122K steps and `boundsLeaves` 20K to 99K (each ran the
  normal-form budget out), 281 declarations slower in all. Kept calls read back folded rather
  than as written computed `grow 16 (Leaf t)` in full (a call that steps at once).
- **Left.** The largest read-backs now: `unaryHung` and `signArgHung` 61.6K nodes, `atomHung`
  9.1K. A goal the scrutinee does occur in is still read back whole (twice where a call was
  kept).
- **Ticket:** SW-4637.

### SW-4635: a `match` leaves unread the hypotheses its scrutinee can't occur in, and `rewrite` takes meta-free context values as they are; `atomHung` 53.9M to 19.8M steps

- **Problem.** SW-4631 left `atomHung`, `unaryHung`, `signArgHung` and the chain proofs reading
  back large terms at every `match` (each generalisation read every hypothesis type unfolded,
  `inner: FullHungBelow depth` at 61.6K nodes) and at every `rewrite` (`kernel_context` read back
  and re-evaluated every hypothesis type and `let` value, folded, to replace unknowns).
- **Profile (measured, `STITCHWORT_BIG_READBACK=5000`, after the match change).** Of `atomHung`'s
  read-backs over 5K nodes, `kernel_context` was 5.2M nodes over 788 calls (from `rewrite`'s
  motive check, its carried replacement and its as-written search) and the goal at each
  generalised `match` 1.64M (6 × 273K).
- **Change 1 (elaborator, `crates/elab/src/matching/untouched.rs`).** Before reading types back,
  the generalisation finds variables each scrutinee's normal form certainly mentions (the head of
  a stuck application, or one in a non-inert argument of a definition that doesn't unfold,
  forcing at most 20K steps) and walks each hypothesis type's value as it is (calls not unfolded,
  closures through the variables their bodies use, at most 4096 nodes) for the variables it can
  mention. A type that can't mention one of a scrutinee's certain variables, nor any variable
  whose type is read, is never read (`refl` placeholder, as `cases`' skipped levels already
  were): not by `blocker`, the usual test, the search as written, or a guard's refinement. Such
  a variable would not have been copied, so motives and terms are unchanged.
- **Change 2 (`rewrite::kernel_context`).** A type or value with no unknown in it (no meta head,
  no meta in a closure body it uses; at most 64K nodes walked) is passed to the kernel's context
  as it is instead of read back folded and evaluated again.
- **Result (measured, steps, release, `check NS --no-project-cache --timings=all` from
  `tools/fmt`, nice 19, load 3-10; before is main at `cad2a2900`).**

  | proof | before | after |
  |---|---|---|
  | `atomHung` | 53,852,235 | 19,765,718 |
  | `unaryHung` | 24,937,381 | 21,229,518 |
  | `signArgHung` | 8,979,786 | 6,555,301 |
  | `cmpHung` | 9,075,700 | 7,555,069 |
  | `appendHung` | 8,027,786 | 6,508,938 |
  | `addAccHung` | 7,155,381 | 6,488,031 |
  | `mulAccHung` | 6,794,340 | 6,285,721 |

  `atomHung` alone: change 1 took it to 49,978,162, change 2 the rest; elaboration 4,526 to
  about 1,900 ms. `examples/accept/match-unrelated-hypothesis.sw`: `existsUnrelated` 591,488 to
  1,430 steps, `dependentRefined` 394,746 to 1,305 (largest read-back 196,608 to 9 nodes).
  Namespaces (elab ms, first build of this change, load 3-10, so rough): `ReadBackHungAtoms`
  4,640 to 1,972, `ReadBackHungApp` 3,005 to 2,205, `ReadBackHungChains` 1,694 to 1,563; the
  whole `check Syntax.ReadBackHungChains --no-project-cache` (its 17,506 declarations, library
  and imports included) 22,196 to 17,688 ms elaboration.
- **Left.** The goal is always read back unfolded at a generalised `match` (`unaryHung`: 4 ×
  573K nodes; `atomHung` 6 × 273K), and these goals mention the scrutinee's variables, so the
  rule above can't skip them. Reading the goal only as far as the occurrence test needs, or
  testing on the folded goal, is the next candidate.
- **Ticket:** SW-4635.

### SW-4631: the binary chains' link steps moved into lemmas; `mulAccHung`, `addAccHung`, `appendHung`, `cmpHung` 36-60% fewer steps

- **Problem.** After SW-4619 the slowest formatter proofs still included the four chain proofs in
  `Syntax.ReadBackHungChains` (12.6M to 19.9M steps each, 0.8-1.4 s).
- **Profile (measured, `STITCHWORT_BIG_READBACK`, `STITCHWORT_STEP_PHASES=1`).** 75-90% of the steps were read-back.
  `FullHungBelow depth` (`inner`) reads back as 61.6K nodes, and each `match` or destructuring `let` while it is in
  scope costs about 5M steps; each `rewrite` also quotes the context (about 10K nodes per hypothesis).
- **Change.** The existential `let (after1, parts) := hungParts ...` and the rewrites that only reshape list
  facts became lemmas over small values: `infixStep` and `chainStep` (the infix's parts, the line rule and the
  facts for the left operand), `chainWhole`, `chainValue`, `chainReads`, `cmpNoIf`; the proofs take the ∃ with
  `withWitness` (a continuation, no `match`). No statement changed.
- **Result (measured, steps).** `mulAccHung` 17.0M to 6.8M, `addAccHung` 15.6M to 7.2M, `appendHung` 12.6M to 8.0M,
  `cmpHung` 19.9M to 9.1M. What is left is one 61.6K-node read-back (about 5M steps) at the top `match` in each.
- **Not kept (measured).** `atomHung`'s three `match depth, deep with` replaced by a `depthCases` lemma taking a
  motive over `inner`: 25.5M to 32.6M steps (worse, and harder to read); reverted. `atomHung` and `unaryHung`
  are left as they were: their cost is `match depth, deep` and the outer `match expr, spelt` with `inner` in scope
  (61.6K and 273K nodes per match). A checker fix (not reading back hypotheses that the scrutinee doesn't
  occur in, and `inner`'s type folded) is the candidate.
- **Ticket:** SW-4631.

### SW-4618: large read-backs kept for reuse within a declaration; `printedSplitParts` 46.6M to 23.9M steps, `printedFinish1` 120.8M to 98.1M

- **Problem.** SW-4608 found reading values back is 37% of a cold
  tools/fmt check's profile; SW-4611 saw the same large terms read back
  many times in one proof.
- **Measured first (throwaway probe, every read-back over 100K nodes:
  value identity, level, mode, metavariable epoch, and a hash of the
  result).** Exact repeats (same value, level, mode and solutions) are a
  minority: `printedSplitParts` 2 of 4 (one 1.03M-node value read back
  three times running), `printedFinish1` 2 of 11, `standsDecl` 0 of 13.
  Most of the rest are the same value read back again **at a deeper
  level** (`standsDecl`: 4 values read back 12 times at levels 10, 14,
  16, 20, 24), which an exact memo can't serve: the term differs in its
  free variables' indices. Each 1.0-1.1M-node read-back took 0.35-0.53 s,
  whether first or repeated (the calls' unfoldings are already kept; the
  cost is visiting the nodes and applying closures).
- **Change.** `value::ReadbackMemo` in `EvalCaches`: a read-back of 10K
  to 4M nodes (not for display, no depth limit) is kept, filed by the
  value's shared parts (held, so addresses aren't reused), level and mode,
  and reused only while the metavariable solutions
  (`Metas::version`: store id, epoch, trail length), the environment
  (`Env::version`, changed by every `&mut` method) and the machine's
  modes (as for a kept unfolding) are unchanged. At most 4M nodes kept,
  oldest let go first; emptied at `clear_metas`. `STITCHWORT_READBACK_MEMO=off`
  turns it off, `=check` re-reads every hit and panics if the terms
  differ. Terms and hashes unchanged.
- **Result (measured, `check NS --no-project-cache --only D --timings`,
  release, load 5-6, memo off then on).** `printedSplitParts` 2,536 →
  1,262 ms, 46,614,335 → 23,869,555 steps; `printedFinish1` 6,574 →
  5,442 ms, 120,833,027 → 98,093,991 steps; `standsDecl` 6,009 → 5,802 ms,
  92,977,622 steps both (no exact repeats). `=check` on
  `printedSplitParts`: no difference.
- **Next.** Reusing a read-back at a deeper level (shift the kept term's
  free indices) would reach `standsDecl`'s 8 repeats (about 2.9 s); not
  done, see the ticket.
- **On main after SW-4619 (measured, merged branch, cold `check
  --no-cache` of all of tools/fmt, nice 19, load 5-22 from other lanes).**
  SW-4619 reshaped the proofs above, so the large repeats are gone.
  `--timings`: off 175.6 s wall, 167.8 s user; on 270.7 s wall, 175.5 s
  user. `--timings=all` (load under 15 at start): off 182.1 s wall,
  171.2 s user, 2,092,873,378 steps over 13,114 declarations; on 195.4 s
  wall, 174.7 s user, 2,080,783,903 steps (-0.58%). 22 declarations took
  fewer steps (12.1M together; most `Fmt.ToldWordProofs.parenTell` 7.11M
  → 5.65M, `Fmt.ElementsKeys.anyCellsKeys` 3.99M → 2.91M), 8 took a few
  more (2,819 together, at most 968; not explained). The top 10 by steps
  are unchanged but for `followsExprKeyword` 28,477,575 → 28,417,277.
  User CPU did not go down (the wall times are dominated by load).
  `STITCHWORT_READBACK_MEMO=check` over the same check: exit 0, no panic.
### SW-4629: a pattern `let` on a proof, in a proof, binds projections instead of a `match`

- **Status:** done (lane SW-4629), measured.
- **Problem.** SW-4619 found that `let (a, b) := lemma …` over a `∧` in a
  proof is a one-arm `match`, which generalises the goal and every
  hypothesis over the scrutinee, reading each back (24M steps for one
  six-part `declJoins`), and rewrote such `let`s by hand as `.left`/`.right`.
- **Change (elaborator, `crates/elab/src/patlet.rs`).** In a proof, a tuple,
  record or proof-constructor pattern on a *proof* (`∧`, a record or
  one-constructor proposition of proofs) binds projections, as it already
  did outside proofs; a pattern on data still makes the `match`, which
  refines the goal (`swapTwice`). The projections are bound opaquely while
  the body is checked (the body sees variables, as a `match` arm would; the
  term is still `let a := And.left e`), since transparent projections made
  later `match`es and `rewrite`s carry them along: with them, `orFlat` went
  from 14.5M to 27.8M steps. A call whose declared result is data or opens
  an `∃` goes straight to the `match`, so the call isn't elaborated twice.
  If anything fails with projections (most often a goal that computes on
  the proof, needing the refinement), the `let` is checked again as the
  `match`, with the `let`s inside kept as `match`es, so nothing that checked
  stops checking and errors are the `match`'s.
- **Result (measured, steps, release build, `check NS --no-project-cache
  --timings=all`).** On `tools/fmt` with `Syntax.ReadBackHungAtoms` and
  `ReadBackHungApp` as before SW-4619's hand rewrite (`058a52019^`):

  | proof | before | after | SW-4619 by hand |
  |---|---|---|---|
  | `atomHung` | 56.0M | 41.3M | 25.5M |
  | `unaryHung` | 30.1M | 24.8M | 25.5M |
  | `signArgHung` | 10.1M | 8.9M | 9.0M |
  | `orFlat` | 14.5M | 13.6M | |
  | `conjFlat` | 11.9M | 11.1M | |
  | `flatStep` | 1.67M | 1.68M | |

  Namespaces (elab ms, load ~10-20 so rough): `ReadBackHungAtoms` 4892 to
  3707, `ReadBackHungApp` 4178 to 3135, `ReadBackLine` 3090 to 2761,
  `ReadBackHungFrameLemmas` 589 to 577. `examples/accept/let-proof-projections.sw`
  `bigSplit` (a 2000-element list in the goal and a hypothesis): 324K to
  3.4K steps, largest read-back 4012 to 17 nodes.
- **Not done.** `atomHung` is still above SW-4619's hand version: the rest
  is its `∃` `let`s, which have no projections, and `match`es written out.
  The hand-written projections already in `tools/fmt` stay; they are now
  equivalent to the `let` form.

### SW-4615: std's slow Parse lemmas: lifting their leaves into step lemmas does not pay; no code changed

- **Status:** dropped; measured, nothing merged.
- **Problem.** SW-4608 (win 7) found std's Parse lemmas dominate a cold
  check: `Reads.sw` 2.5 s elaboration (4.4 s in SW-4608's run), the slowest
  `runFromLabelWholeFromOkTree` 14.4M steps, then `runFromOptionalLabelWholeNone`
  10.0M and `runFromLabelWholeFromBack` 9.5M.
- **Profile (measured).** `STITCHWORT_BIG_READBACK=1500 STITCHWORT_STEP_PHASES=1
  check --std Parse/Reads.sw --no-cache --timings`: 10.2 of
  `runFromLabelWholeFromOkTree`'s 14.4M steps are read-back (unify 0.9M,
  apply 0.8M); 165 of the file's 194 read-backs over 1,500 nodes are in it, from
  `substitute_in` (case-branch refinement), `reread_in`, and `rewrite`'s
  `kernel_context`. Cause: after `match reify q`, `h`'s type is `labelWholeFrom`
  unfolded against the concrete step (the whole `handle` expanded, 2.7K nodes), and
  each of the 14 leaves refines it, then `rewrite Effect.translateNoOp _ at h`
  reads it back again. Unlike SW-4611 the terms are small (not 1M nodes); the
  cost is about 1M steps per leaf.
- **Tried (reverted).** Per-effect step lemmas over small values
  (`labelWholeMarkStep`, `…SpanStep`, `…NextEndStep`, `…NextHitStep`,
  `…NextMissStep`, `…LiteralHitStep`, `…LiteralMissStep`), each doing the
  `translateNoOp` rewrite (and the `match c` on `Parse.further`'s comparison,
  and the `s.at.rest` / `stripPrefixBy` equation) in its own small context, with
  the tree lemma passing `if … then … else furthest` to its recursive call.
  They check. Steps: `runFromLabelWholeFromOkTree` 14.4M → 12.8M with only the
  mark and span leaves lifted (about 1.3M saved), but each step lemma costs
  0.36M (mark) to 2.6M (next miss) itself, 10.5M together, so lifting every leaf
  would land near 13.6M, 5% below the 14.4M. The step lemma's own cost is the
  same read-back of the unfolded handler: `rewrite … at h` normalises `h` to find
  `translate`. Doing the rewrites once before the `match c` (instead of inside
  each branch) saved 6% of one lemma. `byComputing h` or plain `h` can't
  replace the rewrite: `translate` over a stuck computation doesn't reduce.
- **Not done: the real fix.** Keep `q` abstract: carry `q () = op ≫ r` as an
  equation instead of refining `q` with `match reify q`, and prove per-effect
  unfolding equations of `labelWholeFrom` once (statements over `q`, `what`,
  `start`, `furthest` only); the tree lemmas then rewrite with small equations
  and `h` never unfolds. It touches every `reify`-based lemma in
  `Reads.sw`/`Runs.sw` (about 13 families), so it wants its own design; or an
  elaborator change so `rewrite … at h` doesn't read back the whole of `h`
  per rewrite (SW-4611's memo of read-backs would reach this too).
- **Ticket:** SW-4615; follows SW-4608 and SW-4611.

### SW-4593: who pays for checking the standard library on import: measured, nothing changed in code

- **Status:** measured; a note, [std-import-cost.md](../proposals/std-import-cost.md).
  No code changed.
- **Method.** `check --no-cache --timings=all` on Parse examples and on every 100th
  example (20 files), declaration steps split into the file's own and the
  library's, and the library's into std `theorem`s and the rest; the examples
  harness run twice by `EXAMPLES=` after a build; `check --cache-dir` warm.
- **Found.** The examples sweeps and `hash_stability` already replay std from the
  test std cache in every tier but all (SW-1761, SW-1765): three Parse examples
  took 14.6 s on the first run after a build and 0.94 s on the second. SW-4587's
  3.58 G is the `examples` benchmark, which checks std per example on purpose;
  in the sample 99.6% of declaration steps were core and library, about 78% of
  the benchmark's 16.5 G (estimated). Theorem bodies are checked on import
  (the file is the unit) and are 31-90% of the library's steps in six files.
  Every session elaborates the core (956,007 steps, about 0.1 s), cache or not.
  A warm `check` of `reads-named-parser` takes 0.48 s against 6.0 s cold.
- **Proposed.** Split the benchmark (std counted once, examples replayed over
  it: about 16.5 G to 3.5 G, estimated); measure the CLI tests that pass
  `--no-cache` before changing them; the core in the cache wants its own note.
  Checking statements only on import is rejected (trust; `--no-cache` is the full
  check).
- **Ticket:** SW-4593; follows SW-4587 and SW-4608.
### SW-4619: SW-4611's reshape on the rest of the slow formatter family; five proofs from 312M steps to 1.9M, and `atomHung` and `unaryHung` 15-55% fewer

- **Problem.** After SW-4611, SW-4608's list still had `printedFinish1`
  (7.3 s), `standsDecl` (6.1 s), `standsRest` (1.8 s), `printedStart1`
  (1.5 s) and `printedSplitParts` (2.3 s), each reading back one 1.0-1.13M-node
  term over and over, and `atomHung` (4.4 s) and `unaryHung` (2.2 s) reading
  back 0.27M and 0.57M.
- **Profile (measured).** `STITCHWORT_BIG_READBACK=200000
  STITCHWORT_STEP_PHASES=1 check NS --no-project-cache --only NS.NAME
  --timings=all`, release build. The big term is always a fact about the
  declaration with its printed leaves or pieces computed (`decl.leaves`,
  `decl.pieces`, `Decl.stands`), which exists as soon as a hypothesis, a `let`
  or a rewrite rule names a concrete `Definition [] header …`. Three shapes
  of step read it back: (a) a `match` (named, or a destructuring `let (a, b)
  := …`) while such a hypothesis or `let` is in scope, which generalises over
  it; (b) a `rewrite` whose rule or goal names the declaration's leaves; (c)
  a `match` on the declaration or its leaves that refines the hypotheses
  `stood`, `starts`, ….
- **Change (proof reshapes, no statement changed).**
  - `printedFinish1` (`Fmt.FileLexProofs`): the document-level part is a
    lemma over an abstract `Doc` (`docFinishes`, with `pairsFollow` and the
    `Marked`/`Finishes` facts as hypotheses), and the facts about the
    declaration are taken by projection (`joins.right.right…`,
    `spelled.right.left`) instead of by destructuring `let`s. Destructuring
    a six-part `declJoins` in a `let` was itself 24M steps: a `let (…) := e`
    is a `match` and generalises like one; a projection doesn't.
  - `printedStart1`: `docStarts` over an abstract document plus
    `plainDefStarts` over the parts; no `match printedLeads … with` in a
    goal that unfolds the declaration's pieces.
  - `standsDecl` (`Fmt.SettleOutputProofs`): `standsDeclOver` takes the
    leaves and the words after the `def` as variables (and `standsText`
    its one text fact); `standsDecl` applies it.
  - `standsRest`: `declStandsParts` (the `def`'s word and `stood`, proved
    with only `within` in scope) and `standsLater` (one declaration), so the
    recursion matches on a variable `decl`, not `Definition [] header …`.
  - `printedSplitParts` (`Fmt.GroupSlots`): `textsOfLeaves` takes the leaves
    as a variable, so the `rewrite` chain doesn't name `decl.leaves`.
  - `atomHung`, `unaryHung`, `signArgHung`: the ∧-valued destructuring
    `let`s (`lineSplit`, `speltHung`, `leadHung`, `startNotClose`) became
    projections. The ∃-valued ones (`hungStep`, `speltStarts`) can't be.
- **Result (measured, steps; load 9-12 so times are rough).**

  | proof | before | after |
  |---|---|---|
  | `printedFinish1` | 6.7 s, 120.8M | 32 ms, 0.54M (+ `docFinishes` 0.12M) |
  | `standsDecl` | 5.8 s, 93.0M | 3 ms, 0.04M (+ `standsDeclOver` 0.19M, `standsText` 0.025M) |
  | `standsRest` | 1.7 s, 28.3M | 3 ms, 0.025M (+ `standsLater` 0.04M, `declStandsParts` 0.013M) |
  | `printedStart1` | 1.3 s, 23.2M | 1 ms, 0.011M (+ `docStarts` 0.05M, `plainDefStarts` 0.1M) |
  | `printedSplitParts` | 2.55 s, 46.6M | 62 ms, 0.75M (+ `textsOfLeaves` 8K) |
  | `atomHung` | 4.4 s, 56.0M | 2.07 s, 25.5M |
  | `unaryHung` | 2.2 s, 30.1M | 1.9 s, 25.5M |
  | `signArgHung` | 0.78 s, 10.1M | 0.68 s, 9.0M |

  The first five go from 312M steps in all to 1.9M (lemmas included). The namespace
  check of each file touched passes (`--no-project-cache`).
- **Not done.** `atomHung` still has 6 read-backs of 0.27M nodes, `unaryHung`
  5 of 0.57M: each is the elimination of an ∃ (`hungStep`'s next state, the
  items `speltStarts` returns) in a `let`, which generalises over the goal.
  No projection form exists for an ∃; a fix would be a continuation-style
  lemma or smaller goals (`AtomReads` unfolds to a large tuple per case).
  `Syntax.ReadBackHungTop.readsBackHungListExample` (10.8 s) is kernel time,
  not read-back, and was left alone.
- **Rule of thumb for the proving guide (not added).** In a proof about a
  concrete declaration, take facts out of tuples with projections, not
  `let (a, b) := …`, and put anything that rewrites about its printed
  leaves in a lemma over the leaves as a variable.

### SW-4611: `standsEachFile`'s three nested matches moved into lemmas; 35.9 s to 16 ms, 474.5M to 0.17M steps (14% of a cold tools/fmt check)

- **Problem.** SW-4608 (win 3) measured six tools/fmt proofs each reading
  back a 1.03-1.13M-node term, 54.5 s together; `standsEachFile` alone was
  32-36 s, 395M of its 475M steps read-back.
- **Profile (measured).** `STITCHWORT_BIG_READBACK=500000
  STITCHWORT_STEP_PHASES=1 check Fmt.SettleOutputProofs --no-project-cache
  --only Fmt.SettleOutputProofs.standsEachFile --timings`: 68 read-backs of
  1.08-1.13M nodes in `standsEachFile`, from five callers (case-branch
  refinement `substitute_in` 22, `matching::blocker` 18, `rewrite`'s
  `kernel_context` 16, `lifted_type` under `check_motive` 12). All came from
  the three `match above: keyword.above` (and the `byComputing` and
  `rewrite` under them) proving `aboveTop`, `blankTop` and `afterTop`
  inside the second declaration-level match: by then the file's hypotheses
  (`stood`, `within`, …) are refined to the first declaration
  `Definition [] header …`, and their types compute to about 1.1M nodes,
  which every nested match, rewrite and refinement reads back again.
- **Change (a proof reshape, option (c)).** The three facts are only about
  `header.keyword`, so they became lemmas over a `Comments`
  (`toppedAboveRead`, `toppedBlankRead`, `toppedAfter`), checked in a small
  context; `standsEachFile` applies them. Its statement is unchanged; its
  proof term (and hash) changes, as does the namespace's.
- **Result (measured, same command, release build).** `standsEachFile`
  35,921 ms, 474,548,405 steps, largest read-back 1,130,507 nodes →
  16 ms, 168,362 steps, 82 nodes; the three lemmas 20 ms and 30K steps
  together. Load 9-12 during both runs, so the times are rough; steps are
  exact. The rest of the family is untouched: `printedFinish1` 7.3 s (11
  big read-backs), `standsDecl` 6.1 s (13), `standsRest` 1.8 s (4),
  `printedStart1` 1.5 s (2); in `standsDecl` they come from the match on
  `(Definition [] header …).leaves` itself (`blocker`, `compile`,
  `generalised_now`), which the proof needs, so no like reshape applies.
- **Not done: the general fix.** Every read-back here is of the same
  hypothesis types, mostly unchanged between calls (not measured); a memo of
  read-backs (by value identity, depth and read-back mode, cleared when a
  metavariable is solved) would share them across all five callers with
  terms unchanged. Not built: it reaches every read-back path, which needs
  its own design and an Opus lane.
### SW-4609: `explain_lifted` skips diagnostics that can't name a `match` helper; about 10% less CPU on a cold tools/fmt check

- **Problem.** SW-4608's profile (docs/reviews/SW-4608-proof-checking-speed.md,
  win 1) put `explain_lifted` at 14% of a cold tools/fmt check: for every
  diagnostic, shown or not, it built and sorted the list of every `match`
  helper lifted so far in the run (`tables.lifted`, which only grows) and
  substring-searched the message, labels and notes for each name.
- **Change.** Every name in `tables.lifted` is `owner.%matchN`, so a
  diagnostic whose text has no `%match` and for which the printer showed no
  helper's call (`printed_matches` empty) is returned straight away, before
  the list is built. Other diagnostics take the old path, so messages are
  unchanged.
- **Result (measured, Speedwell under load 9-11, `check --no-cache`, user CPU
  seconds, one run each).** `Fmt.ElementsProofs` (102 namespaces with its
  dependencies): 158.7 s before, 141.1 s after (-11%); `Fmt.DeclHangProofs`:
  30.2 s before, 27.6 s after (-9%). Wall times were 162 s and 168 s, and 32 s
  and 34 s: too noisy under load to read, hence the CPU figures. Not
  profiled again.
- **Not done.** Diagnostics that do name a helper still walk every helper;
  indexing by name would remove that if it shows up.

### SW-4606: `rewrite`'s completeness check skips the unfolded motive when the motive has lost a variable the left side depends on; Std.Float.Theory 410 MB to 383 MB, 90.0M to 88.5M steps

- **Problem.** SW-4600 left three things: (a) a suspected miss in SW-4469's
  shortcut (a copy of a variable hidden behind a `let`), (b) `ofNatExact`'s
  1.14M-node read-back, named the file's peak, and (c) the completeness
  check's read-back of the unfolded motive in `roundGrid` (806k nodes).
- **Profile (measured).** A backtrace at every read-back over 300k nodes
  (temporary, removed) on `check --std --no-cache Float/Theory.sw`: six,
  `ofIntMonotone` 448k and `add/mul/divRelError` 884k each (the usual
  `match` occurrence test and `blocker`, SW-4600's "left"),
  `ofNatExact` 1.14M (`rewrite_once`'s read-back of the goal), `roundGrid`
  806k (`hidden_copy` under `hypothesis_as_written`). Peak RSS of the file
  cut at a line (`--std-dir`): 258 MB before `ofNatExact`, 345 MB after
  it, 350 MB at line 4000, 405 MB at line 5500 (after `roundGrid`), 410 MB
  whole. So `ofNatExact` is the largest read-back but not the peak.
- **(a) No miss, nothing to fix.** A `let` slot computes to its value,
  never to a variable of its own (docs/proposals/let.md §6.1), a lambda
  closes over the value, and a local definition is lifted with the
  variable as an argument, so the goal read back always shows the copy and
  the search as written replaces it. `examples/accept/rewrite-variable-behind-let.sw`
  closes each case by computing, which a missed copy would fail.
- **(b) Nothing kept.** `ofNatExact`'s `rewrite Float.Theory.ofBitsBits …`
  finds nothing as written, even with calls opened on the path
  (`unfold_path`): the left side `(Float.ofBits (ofIntBits n.toInt)).bits`
  is a projection whose subject is the goal's `Float.ofNat n` opened twice,
  and the walk opens calls under the projection but never tests the
  projection again. The usual search then needs the unfolded goal (37
  occurrences), so no cheap test or reuse of the rule's elaboration can
  skip the read-back with the result unchanged. Making the walk find it
  would change `ofNatExact`'s next goal (to the folded form): a change of
  result, not tried.
- **(c) The change** (crates/elab/src/rewrite/as_written.rs,
  `hidden_copy_in`). Before reading the motive back unfolded, the check
  lists the context variables the left side (read back unfolded) mentions
  and the motive doesn't. If there are any and the motive's unfolding is
  larger than the left side, it compares the left side with itself with
  one such variable renamed to a fresh one (`conv`, at most four tries,
  skipping one the left side's type mentions); if they differ, no copy can
  be hidden and the check answers "none" without the read-back. `roundGrid`'s
  `rewrite n0` (`q * Nat.pow 2 e = 0`) leaves a motive about
  `roundRatio (Int.signed s x')`, which mentions neither `q` nor `e`.
- **Why results stay the same.** A copy is a part of the unfolded motive
  convertible with the left side; computing introduces no variable, so a
  copy can't mention one the motive doesn't. Mentioning isn't depending
  (a proof, an inert argument, a field of an eta record, an argument a stuck
  call's case tree never reads), hence the test by conversion: a copy `c`
  without `v` is unchanged by renaming `v`, so it would be equal to the left
  side and to its renaming, and conversion is an equivalence (docs/core.md,
  G6) preserved by renaming, so the two would be equal. Not tried with an
  unknown or an unlifted `match` in the left side, where the search
  compares by more than conversion. As with SW-4469, a check that would have
  run out reading the motive now answers instead; no case in std or the
  examples run. Hashes unchanged (`task test:hashes ALL=1`), kernel nodes of
  Std.Float.Theory unchanged (257,651).
- **Measured** (release, `check --std --no-cache Float/Theory.sw --std-dir
  crates/elab/src/std`; peak RSS from `/usr/bin/time -l`, two runs each,
  stable to 0.1 MB):

  | | before | after |
  |---|---|---|
  | Std.Float.Theory peak RSS | 410.4 MB | 383.1 MB |
  | the same with `--timings=all` | 408.4 MB | 373.5 MB |
  | Std.Float.Theory steps (sum of the table) | 89,974,592 | 88,489,469 |
  | instructions retired (whole run, `--timings=all`) | 81.0 G | 78.4 G |
  | `roundGrid` steps (largest read-back) | 1,915,842 (805,911) | 748,105 (30,566) |
  | `roundRatioScale` steps | 909,428 | 592,042 |

  No other declaration of the file moved.
- **Rejected (measured).** Running the renaming test whenever the motive's
  unfolding was over 1,000 nodes, without first checking that some variable
  is unmentioned: 7 declarations got slower by 79k steps in all, the capped
  read-back wasted where the motive mentions every variable.
- **Left.** The peak is now `add/mul/divRelError`'s 884k `blocker`
  read-backs and `ofNatExact`'s 1.14M, both needing a design change
  (goal-as-written.md; for `ofNatExact`, a walk that tests a projection
  again after opening its subject).
- **Ticket:** SW-4606; follows SW-4600.

### SW-4600: a generalised `match` and a `rewrite` by a hypothesis stop reading the goal back unfolded where nothing uses it; Std.Float.Theory 565 MB to 409 MB, 110.9M to 90.0M steps

- **Problem.** SW-4594 put float-playlist's 565 MB peak, and 5-9M steps in
  each of about a dozen Std.Float.Theory lemmas, on read-backs of the goal
  or a hypothesis in normal form, where `Float.Model.roundRatio` on a
  variable unfolds to 0.4-1.2M nodes.
- **Profile (measured).** Temporary step counters (`Budget::total_work`)
  between the phases of `generalised_now` and `rewrite_once`, and a
  backtrace printed at every read-back over 400k nodes (both removed), on
  `check --std --no-cache Float/Theory.sw` with the file cut after the
  lemma (`--std-dir`). Twelve such read-backs, in four places:
  - `ofIntMonotone`'s `match lt: Int.less i j`: the usual occurrence test
    reads the goal unfolded (722k steps, 448k nodes) and finds nothing, so
    the arms get the goal as written (`unrefined_goal`). Then the search as
    written unfolds the goal again, though it had no hit in it (725k), and
    `check_motive` reads the motive (the goal as written) back unfolded and
    has the kernel check that 448k-node type (7.65M of the 9.28M steps).
  - `add/mul/divRelError`'s `match Float.Theory.zeroOrPos n`: `blocker`
    reads every hypothesis's type unfolded to look for unknowns, then the
    generalisation reads each again (`sb: (x + c).bits = roundRatio num 1
    (-1074) z`, 884k nodes, twice).
  - `roundGrid`'s `rewrite n0` and `rewrite r`, `zeroMulNonneg`'s `rewrite`:
    the usual path reads the goal unfolded (1.22M nodes, 1.59M steps each)
    before the search as written, which for a rule with no unknowns never
    uses it. SW-4469's fast path skipped it, but only for a hypothesis
    whose replaced side is a variable.
  - `ofNatExact`'s `rewrite Float.Theory.ofBitsBits (…) (…)` (1.14M): the
    same, by a lemma; left (below).
- **Changes** (crates/elab only).
  - `check_motive` reads a motive that is the goal as given (the usual
    test generalised nothing, `Bound::as_given`) back folded, as the
    helper's type holds it (`lift::draft_with`), instead of unfolded.
  - The `match` search as written (`as_written::search`) unfolds the goal
    only if its generalisation had a hit, or check 2 is reached.
  - `blocker` hands what it read back unfolded (`Read`) to the
    generalisation (`generalised_now`, `refined_guard`), which uses it in
    place of reading it again.
  - `rewrite`'s fast path (`hypothesis_as_written`, was
    `variable_as_written`) takes any hypothesis that is an equation; a
    recoverable "too large" error in it (`settles: settle x k 3000 = Some
    y`) now falls back to the usual path, with the run's note of where it
    ran out kept for its message.
- **Why results stay the same.** The folded and unfolded motives are the
  same type by computation, and only the check reads them (the helper's
  type was already the folded one); a goal with no hit has no scrutinee
  variable to survive unfolding, so `found` is the same; the read-backs
  reused are the same reads of the same values with nothing changed in
  between; and a rule with no unknowns makes the search as written ignore
  the unfolded goal, so where it keeps its result the usual path gives
  that result (SW-4469's argument), and otherwise everything is undone and
  the usual path runs. Hashes unchanged (`task test:hashes ALL=1`, 12
  passed); the examples on these paths pass (below).
- **Measured** (release, `check --std --no-cache Float/Theory.sw --std-dir
  crates/elab/src/std --timings=all`, peak RSS from `/usr/bin/time -l`):

  | | before | after |
  |---|---|---|
  | Std.Float.Theory peak RSS | 565.7 MB | 409.4 MB |
  | Std.Float.Theory steps (sum of the table) | 110.9M | 90.0M |
  | Std.Float.Theory elaboration | 7.24 s | 5.65 s |
  | `ofIntMonotone` steps | 9,283,098 | 909,534 |
  | `roundGrid` steps (largest read-back) | 5,129,751 (1.22M) | 1,915,842 (0.81M) |
  | `addRelError` / `mul` / `div` steps | 5.74M / 5.76M / 5.57M | 3.17M / 3.18M / 2.99M |
  | `zeroMulNonneg` steps | 1,365,690 | 81,199 |
  | `ofNatExact` steps | 2,760,537 | 2,760,537 |
  | `examples/accept/float-playlist.sw` peak RSS (`check --no-cache`) | 565.1 MB | 409.0 MB |

  Eight declarations got slower, by 50k steps in all (the fast path's
  as-written attempt where it falls back).
- **Left.** `ofIntMonotone`'s one remaining 448k read-back, and the
  884k in `add/mul/divRelError`, are the usual occurrence test's own read
  of the goal or hypothesis, which checks 1 and 2 of the generalisation as
  written compare against; skipping it is a change to the design
  (docs/proposals/goal-as-written.md), not a cache. `ofNatExact` is now
  the peak (1.14M nodes, a `rewrite` by a lemma).
- **Rejected (measured).** The fast path for any rule with no unknowns once
  elaborated (lemmas too): `ofNatExact`'s search as written doesn't keep
  its result, so the rule was elaborated twice and the search made twice,
  2.76M to 2.85M steps there and `ofNatFinite` 1.42M to 1.49M; only
  `roundGrid` gained (1.92M to 1.79M). Not kept.
- **Ticket:** SW-4600; follows SW-4594.

### SW-4595: SW-4582's put-off redone, except inside a held argument's check after its expected type; AoC 2020 day 16's `runsNotes` 40.3M to 2.4M steps, tools/fmt checks again

- **Problem.** SW-4582 (below) cut `runsNotes` from 40.3M to 2.4M steps
  by not holding a failing nested argument inside an argument checked in
  place that is checked again if it fails (`HolesRetry::Deferred`), and
  SW-4591 exempted a walk's `E-WALK`. Both were reverted: the whole
  tools/fmt check failed at `Syntax.GoodItemProofs.readsAtFraction`
  (E-TYPE-MISMATCH, `byComputing` against `_` at GoodItemProofs.sw:787,
  50 dependents).
- **Cause (measured).** A temporary log of each put-off (removed), and
  keeping one argument's hold at a time by its source range, found the one
  that matters: the `Inr (Both byComputing ...)` given to
  `Parse.readsAtDone after2 True` in the lambda given to the inner
  `readsAtThenMoved`, put off 16 times. The outer `readsAtThenMoved`'s `j`
  can't be found by comparing its type with the theorem's
  (`j (skip 1 ())` against `fractionFrom at` is not a pattern); only the
  outer lambda's in-place trial succeeding fixes it, from the inside out
  (inferred from the error's `_j ()` and the code: the inner call's `j`
  from `readsAtDone`'s `() => True`, the outer's from the inner's
  `() => j u`). In that trial the inner lambda fails in place
  (`readsAtDone`'s spec waits for the inner call's), is held, and is checked
  again after the inner call's expected type; there, `Inr` fails in place
  (its type is `readsAtDone`'s unknown spec applied) and only holding it
  for `readsAtDone`'s expected type lets it pass. SW-4582 put that hold off
  too, since the check was still inside the outer lambda's trial, so the
  trial failed, the outer `j` stayed unknown and the theorem failed.
- **The change** (`check::explicit_arg_failed`, `Decl::holds_put_off`). The
  put-off now follows its own flag, set where an argument's in-place trial
  starts (`holes_retry_as` with `Deferred`) and cleared while a held
  argument is checked after its own application's expected type
  (`check::finish_application`), until a trial inside sets it again.
  Holding is kept in exactly the checks that see more known, which is where
  a hold can make a trial succeed; it is still put off in a first in-place
  check, where in `runsNotes` every hold failed again.
- **Exact?** No, but closer than SW-4582. A trial that succeeded only
  through a nested argument held directly in it (not inside a check after
  an expected type) now fails and is checked after its own expected type
  instead. A small example of the readsAtFraction shape built on std's
  `readsAtThen` checked with and without the change (the expected type
  fixed `j` there), so no example was added; the regression test is
  readsAtFraction in the tools/fmt check.
- **Measured after.** `runsNotes`: 2,413,503 steps (2,414,034 with
  SW-4582; 40,273,232 before); the step_counts ceiling stays 2,900,000,
  1.2x. tools/fmt `check --no-cache`: 149 namespaces, no errors. The four
  example sweeps pass with no snapshot change; `task test:hashes ALL=1`
  passes; AoC 2020 day 16 and its proofs check.
- **Not measured:** `bench:aoc` and the instruction benchmarks (elaboration
  only).
- **Ticket:** SW-4595 (redoes SW-4582 and SW-4591).
### SW-4601: the +4.05 M steps on `rewrite-solution-too-large`'s `Main.big` are SW-4469's variable-hypothesis fast path, a deliberate try that fails here: attributed, nothing changed in code

- **Status:** measured; no code changed.
- **Method.** First-parent bisect of the 155 commits between `99b5d8b6f` and
  `e87365f3f~1`, each built `--release` in a scratch worktree and run with its
  own copy of the example (`check --no-cache --timings=all`, exit 3 each
  time): `b5ffdd704`, `2c04385fc`, `9dc1e60c6`, `1595bbbdb` 12.17 M;
  `5a3c4c4f2`, `ae70f673c` 16.20 M, so the step is `ae70f673c`, the merge of
  SW-4469 (21 Nov, "two-run walks skip four unfolded read-backs"; its parent
  `1595bbbdb` is 12.17 M).
- **Which hunk.** Returning early from its `variable_as_written` (rewrite.rs,
  on `ae70f673c`) gives 12.12 M again, so it is that hunk, not the other
  three. The example's `rewrite same then h` has a variable as the rule's
  side, so the fast path runs `as_written::first` before the usual path; here
  it spends about 4.07 M steps and returns `First::Not` (a debug print showed
  it once, not `Kept`, not `RanOut`), everything is undone, and the usual path
  then fails its unfolded read-back (2 M nodes) and runs the search as
  written again in `unconfirmed`.
- **Verdict: deliberate, the price of the fast path's fall back.** SW-4469's
  message says each skip "falls back to the old path"; a failed try costs
  its steps. It is paid only by a rewrite that the as-written search can't
  keep and that then fails E-RESOURCE, as this example and
  `rewrite-value-too-large` do (message unchanged); the 10 M steps the
  fallback of SW-4237 costs on the same example dwarf it. Not fixed: handing
  the first try's result on to `unconfirmed` would mean carrying a second
  search mode's outcome out of `variable_as_written`, which is not a small
  change for a failing example, and the step count gains nothing a user sees
  (about 0.3 s).
- **Ticket:** SW-4601; closes SW-4594's "Not found".

### SW-4594: the two growths SW-4587 left unexplained (float-playlist's peak, the too-large rewrite examples): both attributed, nothing changed in code

- **Status:** measured; no code changed. Both are costs of work done on
  purpose; one has a cheap local fix, filed as a finding.
- **Method.** `stitchwort check --no-cache FILE` read through a `getrusage`
  probe (user time, peak RSS), and `--timings` for steps and read-back sizes;
  commits bisected by building each in a scratch worktree. For std,
  `check --std --no-cache Float/Theory.sw` with the file cut at declaration
  boundaries (`--std-dir`) found which declaration moves the peak.
- **float-playlist's peak (75 to 428 MB in the bench).** The file's own
  declarations are cheap; the peak is Std.Float.Theory being checked when
  the file uses a lemma from it (a cached library skips that). Bisect on
  peak RSS (`check --no-cache`): 198 MB at `55afa7996`, 438 MB at
  `7872dea99` (SW-638, 17 Nov, "Float.mul, ofInt and ofNat are definitions
  through roundScaled", float laws stage 3), 565 MB now. Cutting the std
  file there put the jump in one declaration, `Float.ofIntMonotone` (+240
  MB, 9.3 M steps, a 448,201-node read-back); the later growth is the
  same kind: `Float.Theory.roundGrid` (1.22 M nodes read back, 5.1 M steps),
  `Float.ofNatExact` (1.14 M), `addRelError`, `mulRelError`, `divRelError`
  (0.88 M each, 5.6 M steps each), `zeroMulNonneg` (0.45 M). Deliberate as
  scope (the Float laws epic puts `Float.ofInt`, `*`, `/`, `round` through
  `Float.Model.roundRatio`, whose unfolding on a variable is a large
  normal form); the size of the unfolded read-back is the cost, and the
  peak is the largest of about a dozen such lemmas, so fixing one lowers
  the steps but not the peak.
  - Measured on `ofIntMonotone` (scratch std, not kept): its
    `match lt: Int.less i j with` abstracts the goal over a scrutinee
    expression and reads the goal back unfolded. Moving the two branches to
    helper lemmas and matching on a Bool variable
    (`ofIntByLess ... (b: Bool) (lt: Int.less i j = b)`, called with
    `byComputing`) takes `ofIntMonotone` from 9.28 M steps to about 20 k in
    all, and the peak of the whole file stays 563 MB. The same lemma stated
    without the `match` (a hypothesis `lt` in the theorem) is cheap, so it
    is the expression-scrutinee guard path, not the statement.
- **rewrite-solution-too-large / rewrite-value-too-large.** `Main.big`:
  2.07 M steps at `fe48f6b51` (20 Nov), 12.15 M at `61f65796e` (SW-4237,
  20 Nov 04:08, "elaborator read-backs of a hypothesis or goal too large
  to write out fall back to the calls as written": the unifier's solution
  of an unknown as a call that steps at once, "rename, second try"), then
  16.20 M from some commit between `99b5d8b6f` (12.17 M, 20 Nov 20:36)
  and `e87365f3f~1` (16.20 M, 21 Nov 19:50), where 261 commits are left
  to bisect; `50848b226` and `e87365f3f` are not it. SW-4091 (19 Nov) is
  not the cause: 0.94 s before it, 0.91 s after. SW-4237 is deliberate:
  an unfolded read-back that overflows 2 M nodes now tries the calls as
  written before giving up, and for this example (whose point is that it
  fails) the second try also overflows, costing 10 M steps (about 0.8 s)
  for an unchanged message. Left alone: it is the price of the fallback,
  paid only by a program that fails E-RESOURCE.
- **The +4.05 M steps between `99b5d8b6f` and `e87365f3f~1`:** found in
  SW-4601 (above): SW-4469's `variable_as_written`, `ae70f673c`.
- **Ticket:** SW-4594; follows SW-4587.

### SW-4592: an indexed family's split no longer compares every variable in the context unless a message shows the arm's goal; `fin-table-deep`'s `Main.code` 55.4M to 5.6M steps

- **Problem.** SW-3325 (`6d960d350`) made `accept/fin-table-deep` go from
  23.1M to 77.8M steps (SW-4587's finding): `enter_family_split` compared
  every variable of the context before and after each split with `same`,
  which quotes both values folded, to record what the split solved.
- **Change.** The split keeps the context's values before and after (cheap
  clones) and the level; the list of solved variables is computed the first
  time `replay` or `unsplit` needs it, that is when an error or hole shows an
  arm's goal, and cached in the split.
- **Why results stay the same.** The same comparison runs on the same
  values, only later; terms and hashes were never touched. A comparison made
  later quotes at the split's own level.
- **Measured** (`check --no-cache --timings=all`, release): `Main.code`
  55,399,703 to 5,626,999 steps, 4.65 s to 0.61 s elaboration.
- **Ticket:** SW-4592; see SW-4587's entry below.

### SW-4582: inside an argument checked again if it fails, a nested argument that fails in place fails it, instead of being held for after its own expected type; AoC 2020 day 16's `runsNotes` 40.3M to 2.4M steps

- **Problem.** SW-4580 left `runsNotes` at 40,273,232 steps, with its
  innermost of nine nested `Parse.runsBind` calls elaborated about 191
  times.
- **Profile (measured).** A temporary counter in `check` and `infer`
  (removed) logged each elaboration of a `runsBind` call with its steps,
  result, error and the chain of argument checks around it (in place, after
  the expected type, recheck, retry). The nine calls of the chain were
  elaborated 1, 2, 3, 6, 12, 24, 48, 96 and 192 times from the outside in:
  each `runsNext` argument is checked in place, fails, is held and checked again after its
  application's expected type, at every level, inside every trial above
  it. Only the path "outermost in place, every other level after its
  expected type" succeeded. Every other trial failed in the same way: at the
  innermost `Parse.runsPure _ ending`, against a goal with an innermost
  `runsBind`'s `j` (its `_`) not yet worked out, which only comparing each
  level's type with its expected type, from the outside in, fixes. The
  innermost call's 192 elaborations cost 31.2M of the 40.3M steps (about
  158k each, mostly its `runsLinesOf` argument). Through the chain the
  steps grow as 2^n in the nesting.
- **Rejected first (measured).** Skipping the in-place check of a nested
  argument inside a trial (holding it at once, as SW-2638 does for lambdas
  in a retried application) broke the standard library:
  `std/Ring/Sound.sw` and `std/Fin/Fin.sw` need an argument checked in
  place inside another's trial. Not kept.
- **The change** (`check::explicit_arg_failed`). Inside an argument checked
  in place that is checked again after its expected type if it fails
  (`HolesRetry::Deferred`, SW-4580's mode for the same arguments), a nested
  argument that fails in place no longer gets held and checked again: the
  trial around it fails, and that argument is checked again with more
  known, as with a `holes_by_arguments` retry. If the argument around
  can't be held after all, it is checked once more with nothing put off
  (`HolesRetry::Always`, SW-4580's fallback), so a call that only succeeds
  through the held check still does when nothing else would check it. The
  in-place trials themselves are kept, so a nested argument that succeeds
  in place inside another's trial (the std cases above) still does.
- **Measured after.** The same calls are elaborated 2, 3, 4, 5, 6, 7, 8, 9
  and 10 times; the outermost now fails in place too and passes after its
  expected type, as every level does. The innermost's ten cost 0.63M steps.
  `runsNotes`: 2,414,034 steps (16.7x fewer); the step_counts ceiling goes
  from 48M to 2.9M. Hashes unchanged (`task
  test:hashes ALL=1`, 12 passed); the standard library, AoC 2020 day 16's
  proofs and tools/fmt's `Fmt.JoinProofs` check.
- **Not exact.** An argument that succeeded in place only because a nested
  argument passed its check after its own expected type, inside the trial,
  is now checked after its expected type instead. That is the same argument
  checked with more known, and none of the hashes or checks above changed,
  but the change is not proved to keep every result. The examples sweep (the
  verifier's) is what would show a changed message or a refusal.
- **Not measured:** `bench:aoc` and the instruction benchmarks (a lane
  doesn't run them; the change is in elaboration only, not in run code).
- **Ticket:** SW-4582. Reverted the same day with SW-4591 (it broke
  tools/fmt's `Syntax.GoodItemProofs.readsAtFraction`); redone as SW-4595
  above.
### SW-4587: where the `examples` bench's growth since 14 Nov comes from (1.96x steps, 4.1x peak): attribution, one accident found

- **Status:** measured, nothing changed in code. The accident below is filed
  as a finding.
- **Method.** `stitchwort-bench examples --no-time --parts FILE` already
  writes per-file steps, visits, allocations and peak bytes. Run on this
  commit (reproduces the baseline: 16,468,521,077 steps, 1,161 MB) and on
  `282325b14` in a scratch worktree (8,412,263,794 steps, 282 MB), then
  joined by file name. The peak is the maximum over files, not a sum.
- **Where the extra 8.06 G steps are.**
  - **New files: 374 files, 5.54 G steps (34%).** 43 of them import
    `Std.Parse` and cost 3.58 G between them (about 83 M each: the walk,
    continuation and `reads-*` families, 75 to 135 M and 135 MB peak each).
    Every file importing Parse checks Parse's lemma library, which has grown
    (`runFromLabelWholeFromOkTree` alone is 14.6 M); the 25 Parse-importing
    files of 14 Nov went from 0.95 G to 1.11 G. The other 331 new files
    cost 1.96 G.
  - **Files already there: 1,619 files, 8.40 G to 10.93 G (1.30x), 2.53 G
    extra.** 659 of them were edited since (sweeps), 996 unchanged ones went
    from 3.67 G to 4.58 G (1.25x, median file 1.07x), so it is not
    content.
    - 489 files carry 2.2 G: 332 files pay +3 to 5 M (median 3.83 M) and 157
      pay +5 to 8 M. A file that uses `rewrite`, `arithmetic`, `algebra`,
      `decreasing` or `cases` loads `Std.Omega`, whose eight types now
      derive `==`, `<` and printing: `Std.Omega.Fact` 1.46 M, `Goal` 0.54 M,
      `ITerm` 0.51 M, `NTerm` 0.38 M, `Cert` 0.38 M, `Step` 0.28 M, `Row`
      0.09 M (about 3.7 M); the ring files add `Std.Ring.ZExpr` 0.47 M and
      `NExpr` 0.30 M and so +8 M. That is D3609 (SW-3369, `2f4c14504`,
      15 Nov: std types derive `==`, `<` and printing), which SW-3710 had
      measured on `import Std`: deliberate. The trivial `reject/rewrite-*`
      files go 2.2 M to 6.0 M (2.77x) for this reason alone. The +5 to 8 M
      group is the same cause plus std growth on `List`/`Nat` imports.
    - 956 files moved less than 1 M either way.
  - **Peak.** The 1,161 MB is one new file, `reject/resource-steps-unfolding.sw`
    (added 14 Nov, SW-2009; a `byComputing` three million calls deep that is
    meant to hit E-RESOURCE): it alone is the maximum, 62 M steps. Without
    it the maximum is `accept/fin-pattern-numbers.sw` (new, 668 MB), then
    `float-playlist` (428 MB; an old file, 282 MB then, now importing the
    larger `Std.Float`). 48 new files peak over 100 MB (13 `large-hypothesis-*`
    and `walk`/`continuation`/`reads` files at 135 to 265 MB), against 9 old
    ones; a file's floor is about 19 MB (the session's stack and library). Total
    allocations 9.37 G to 19.19 G (2.05x), 32% of it from new files.
- **Old files more than 1.5x slower in steps: 214 of 1,619** (1.13 G extra).
  190 are the D3609 cost above (`+3.0 to 4.6 M` or the ring `+8 M`); the
  rest, by extra steps:

  | File | Steps 14 Nov | Steps now | Peak MB | Cause |
  |---|---|---|---|---|
  | `reject/reads-nested-binds-unknown-field` | 102.0 M | 200.7 M (1.97x) | 76 to 99 | Parse's lemma library (`runFromLabelWholeFromOkTree` 14.6 M and others) |
  | `accept/float-playlist` | 34.0 M | 110.9 M (3.26x) | 75 to 428 | `Std.Float` growth (`ofIntMonotone` 9.3 M, `Theory.roundGrid` 5.1 M); the 428 MB is not explained |
  | `accept/fin-table-deep` (file unchanged) | 23.1 M | 77.8 M (3.37x) | 59 to 75 | **accident, below** |
  | `reject/rewrite-solution-too-large`, `reject/rewrite-value-too-large` | 4.3 M, 4.4 M | 22.3 M, 22.2 M (5.1x) | 159 to 253, 236 to 248 | `Main.big` 16.2 M with a 2,000,001-node read-back, plus D3609's 3.8 M; SW-4237's second try (10 M) and SW-4469's failed fast path (4.07 M, SW-4601) |
  | `accept/as-written-unconfirmed` | 16.7 M | 26.9 M (1.61x) | 282 to 296 | the two `at the limit` declarations, 8.4 M and 4.2 M; not bisected |
  | `reject/or-pattern-binds`, `cases-fallback-budget`, `omega-waits`, `cases-budget-int` and the 12 `ring-*` | 0.9 to 3.4 M | 8.5 to 10.2 M | 19 to 40 | D3609 (`Std.Omega`, `Std.Ring`) |

- **The accident: SW-3325 (`6d960d350`, 15 Nov, "Display only: terms and
  hashes are unchanged").** `fin-table-deep` (a 64-row `Fin` table, every
  link a family split) went from 2.4 s to 6.5 s user; bisected by user time
  over 11 builds between `282325b14` and now, first slow commit `6d960d350`.
  Cause: `arm_display::enter_family_split` runs, at every indexed-family
  split, `same(cx, &cx.env[l], &before[l])` for every variable in the
  context, and `same` quotes both values folded; with entries that are
  chains sharing tails, that is most of the file. Measured by emptying
  `solved` in a scratch edit (not kept): `Main.code` 55.4 M steps to 5.6 M (the
  rest of the file is std, about 20 M). The result
  is only needed to print an arm's goal, so it should be computed when an
  error or a hole displays one (keep `before` and the values after the
  split, compare lazily), not on every split of a program that checks.
  Left alone: it moves display code with snapshots under it, which wants
  its own lane and the goal snapshots rerun. Filed as a finding.
- **Conclusion.** The step growth is mostly deliberate: new examples 34%
  (two thirds of those import Parse), D3609's derived instances in std about
  27% of the extra on old files together with std growth, and one accident
  (about 55 M here, more on any large `Fin` or family match). The 4.1x peak
  is one file's size by design plus 48 new files with large state.

### SW-4569: bench baseline re-recorded after eight days of accepted costs

- **Status:** merged (baseline re-recorded on main, 05:12 to 05:25, quiet
  machine, load about 4).
- **Problem.** `baseline::counts_have_not_regressed` failed in the all tier
  (D3712): the baseline was from 14 Nov (`282325b14`) and nothing had re-run
  it since, so every cost from 14 to 22 Nov showed at once.
- **Cause (SW-4569's bisect).** `check-number-table` and `check-number-wide`
  +12.5% steps (10 per number-pattern row) and part of `check-text-literal`'s
  allocations (+15%) are SW-3930 (`526f98b64`, D3680: declared types kept
  glued, a `Refl` body checked unglued), a deliberate design cost its merge
  note reported only as 1.06x on byComputing. `check-closed-*` visits +11.6%
  and peak heap +15.6% grow in steps with the standard library (92 lemmas
  lifted into std by SW-4218, `b78caf004`, among others).
- **Accepted.** Both are the price of changes made on purpose; no accident
  was found, so nothing was changed in code.
- **Measured.** The `examples` sweep is now 1,993 files against 1,625 (1.23x)
  but 16.5 G steps against 8.4 G (1.96x) and 1.16 GB peak against 0.28 GB
  (4.1x): more than the file count explains. Thirteen `large-hypothesis-*`
  examples (19 and 20 Nov) are large by design and are a likely part; not
  yet measured, so filed as SW-4587.
- **Also.** SW-4580 cut AoC 2020 day 16's `runsNotes` from 55.4 M steps
  (358 M uncapped, after SW-4480) to 40.3 M, below its 42 M before SW-4480;
  pinned under 48 M by SW-4581's test.

## 21 Nov 2026

### SW-4536: `byComputing` on a goal with no unknowns compares unglued, as the kernel does; the parser-run examples' elaboration 15-130x fewer steps, a 26-namespace check 19% fewer

Profiling three of the seven slowest declarations of the tools/fmt check
(Overmind, 21 Nov) by probes in a scratch copy of the namespace and an
env-gated step count around `rfl_against_equation`'s unification:

- **Measured:** `readsBackCommentExample` (one `byComputing`: the parser
  run on a lexed line against the tree it gives) cost 95.6M steps, of
  which the elaborator's unification of the two sides was about 90M; the
  kernel checked the same equation in 63-70 ms. Running the lexer and
  parser once costs 0.66M (lexing 0.22M of it). Trying `value::conv`
  before unification changed nothing (91.3M on a copy of the goal): the
  cost is the glued evaluation, which compares calls through their lazily
  kept unfoldings and recomputes the same call many times, not
  unification's own bookkeeping. That experiment, applied to every
  `byComputing`, also ran a dependency check for over 14 minutes before
  it was stopped; not kept.
- **The change:** `same_unglued` (`crates/elab/src/check.rs`) reads both
  sides back folded, fills in solved unknowns, and, if no unknown is left,
  evaluates them unglued and converts them, as the kernel does with
  `Term::Refl`; `true` is `Term::Refl` at once, `false` falls through to
  the unification path as before, so answers, messages and terms are
  unchanged (hashes too: the term is `Term::Refl` either way).
- **Measured after** (`check --no-cache Syntax.ReadBackHungTop
  --timings=all`, 26 namespaces, 5,532 declarations, steps):

  | declaration | before | after |
  |---|---:|---:|
  | `ReadBackLine.readsBackCommentExample` | 95,631,434 | 2,868,867 |
  | `ReadBackHungTop.readsBackHungListExample` | 285,064,200 | 149,944,146 |
  | `ReadBackHungTop.readsBackHungSignExample` | 181,473,032 | 96,885,507 |
  | `ReadBackHungTop.readsBackHungTypeExample` | 5,304,693 | 4,481,259 |
  | `ReadBackLine.commentSpeltExample` | 1,095,691 | 3,964,250 |
  | `ReadBackRuns.runsDefinitionParts` | 165,348,000 | 165,363,193 |
  | all 5,532 | 1,620,932,571 | 1,310,746,986 |

  By namespace: `Syntax.ReadBackHungTop` 473.8M to 253.3M (elab 45.6 s to
  1.0 s; kernel 18 s unchanged), `Syntax.ReadBackLine` 143.6M to 53.7M;
  the others within +0.2%. The wall time of the check fell from 168 s to
  105 s. Accepted regressions: `commentSpeltExample` 1.1M to 4.0M (its
  glued comparison was cheap and the unglued one runs the lexer per
  item) and a few `Std.Doc.Proofs` declarations up to +1%.
- **Left:** the two hung examples' remaining steps are the kernel's (18 s
  for the namespace): every `listAt k` / `signAt k` re-lexes the whole
  source (0.22M steps each), several hundred times over the proof's
  `byComputing` witnesses. `standsEachFile`, `printedFinish1`,
  `atomHung` and `runsDefinitionParts` were not profiled.

### SW-4512: "does this type still hold an unknown?" stops reading back at the first one; walks and hand proofs about parsers 13-20% fewer steps, the walk's 3x gap unchanged

Asked to bring the walks of three slice 1 formatter theorems under 2x
their hand proofs (SW-4495 left them at 1.8-3.3x in steps), this lane
profiled `givesListItemsFrom` (233,170 steps, hand proof 73,311). macOS
`sample` can't pick 18 ms out of a 60 s check, so steps were attributed
instead: an env-gated counter of each part's own steps, over the walk, the
elaborator's application path and the unifier's outermost runs (kept as a
patch, not merged).

- **Measured, by own steps:** unification 98-122k over about 330
  comparisons; `crate::interfaces::unsolved_in` in `lambda_arg` 53k over
  **6** calls; `explicit_arg` 28k; the walk's lemma search 18k;
  `nested_post` 4k; `fix_nested_goal` 3.4k. The nested-bind machinery
  itself is small; the three outer nested binds' then-lemmas cost
  28-48k each as checked against the whole goal.
- **The hotspot:** `unsolved_in` asks whether a type (here a
  continuation's domain, `∀ v => first v → Parse.Gives inv (() => j v)
  holds`) still holds an unknown by reading back its whole normal form
  (up to 100,000 nodes) and then scanning it: as much work as running the
  parser code the relation is about. The answer was yes each time.
- **The change:** `value::normal_form_meets` reads the normal form back
  as before but stops at the first unsolved unknown (or erased
  placeholder) it meets as a value to read back; a value that only
  forces to one is still found in the finished term, and past the cap it
  falls back to the folded read-back as `scanned` does.
  `interfaces::has_unsolved` uses it for the nine callers that only ask
  yes or no (`check.rs`, `rows.rs`, `interfaces.rs`); the three that use
  which unknown it is keep `unsolved_in`, whose first unknown is in the
  finished term's order. The answers are the same: an unknown met is in
  the normal form, and over the cap the folded form, which has every
  unknown the normal form has, says yes too. A run that used to stop
  for size or steps in that read-back can now finish.
- **Tried and dropped:** (1) giving a nested bind's then-lemma the `p`,
  `j` and `first` that `nested_post` already found, as `[name := …]`:
  233k to 215k, a new kind of walk place for 8%, and the terms may
  change; (2) answering from the folded read-back first: no gain, as the
  unknowns sit in `Parse.Gives`'s arguments, which a call may drop, so
  it had to fall back.

Steps (`check --no-cache … --only … --timings=all`, release build, one run
each; ms are under load and only indicative):

| theorem | walk before | walk after | hand before | hand after | walk / hand before | after |
|---|---|---|---|---|---|---|
| `givesListItemsFrom` | 233,170 | 187,303 | 73,311 | 59,576 | 3.18x | 3.14x |
| `givesListItemsFromAny` | 221,603 | 177,507 | 67,734 | 54,499 | 3.27x | 3.26x |
| `givesDataParamStep` | 195,467 | 180,051 | 111,155 | 96,447 | 1.76x | 1.87x |

Term nodes are the same before and after for each theorem and each
namespace (Syntax.ParseWalk 13,508, ParseWalkOutside 1,842,
ParseWalkOthers 25,727), as are the kernel's times. The namespaces'
elaboration, ms (same runs, walks as merged): ParseWalk 245.7 to 220.7,
ParseWalkOutside 46.7 to 46.5, ParseWalkOthers 1,166.9 to 1,035.1.

The target was missed: the hand proofs gain as much as the walks, so the
ratios barely move. What the walk adds on top of a hand proof is mostly
the nested binds' three identity then-lemmas checked against the whole
goal, and the elaboration of the continuation lambdas around them; the
next step is a walk that reassociates a bind whose bound computation
performs an operation (`Effect.bind (Call o k1) k` computes to
`Call o (y => Effect.bind (k1 y) k)`), so it writes the hand proof's
chain, or one that gives the then-lemma's implicits it already knows.

### SW-4498: a chain of `.read`s checked in exponential time; now about cubic in steps, 57 ms for twenty conjuncts

A test fact read by hand to the end of an `&&` chain,
`h.read.right.read.right…` (the term `check --expand-facts` writes for a
`byFacts` there, SW-4488), took 0.76 s for 8 conjuncts, 3.2 s for 10,
13.5 s for 12 and over two minutes for 20. Profiled with macOS `sample`
on 12 and then 40 conjuncts.

- **Cause 1, the exponential.** A dot call checked or inferred goes first
  through its prefix form (SW-129, `dot::prefix_form`), which infers the
  receiver once to find the function, undoes that, and leaves the real
  elaboration to infer it again. A found head is cached by the call
  (`Caches::dot_heads`), so the second inference doesn't search again. A
  missing one (`.read` on a test fact, which no namespace has) was only
  marked failed for the unknowns' state it failed in (`dot_failed`), and
  that state differs each time the outer call visits it, so every `.read`
  inferred its receiver twice: 2^n. A missing member found with no
  unknown in the way is now cached as `None` beside the found heads, as
  stable as they are (the receiver's view met no unknown).
- **Cause 2, most of what was left: errors built to be dropped.** With
  the first fixed, three quarters of the samples were building
  `E-UNKNOWN-FIELD`'s message (`unknown_member`: near misses and other
  namespaces' functions, each a pass over the whole scope) for lookups
  whose error is thrown away: the prefix form's, and the effect check's
  (`effects::may_perform_at` → `dot::target`, which looks up each call of
  the chain up to 8 deep, at every level). Those callers now use
  `find_quietly`, whose missing member's error is bare.

Results are unchanged: the same lookups happen, in the same order, and
only a lookup's failure is remembered longer and described less where no
one reads it. Elaboration steps fell (n = 4: 9,281 to 6,628; n = 10:
1.71M to 89k); terms, kernel time and node counts are the same. The error
a user sees comes from the real lookup, which still builds the full
message (checked with a typo, `.rigth`: "did you mean `right`?").

`Main.longRead` elaboration, ms (`check --timings`, release build;
`h.read.right` repeated n − 1 times):

| n conjuncts | before | after cause 1 | after both |
|---|---|---|---|
| 4 | 30.4 | 23.5 | under 1.5 |
| 6 | 166.9 | | 1.5 |
| 8 | 763.1 | 142.5 | 3.0 |
| 10 | 3,209.5 | 255.3 | 5.9 |
| 12 | 13,529.1 | 409.2 | 11.8 |
| 20 | over 2 min | 1,456.3 | 56.9 |
| 40 | | 7,009.9 | 728.4 |
| 80 | | | 10,681.3 |

`h.right.right…` (a field of a test fact read through its reading, no
`.read` written) wasn't exponential but gains from cause 2: 20 conjuncts,
275.7 to 63.3 ms.

What's left grows about as n^3 in steps (n^2 in nodes: each step's
`Iff.forward` carries the rest of the chain's type, `reading::step_proof`
quoting it each time). The cubic is the prefix form's double visit again:
each level's first visit infers its receiver speculatively and then for
real, and the second, cached, costs the chain below it. Making that linear
means not inferring the receiver twice (keeping the speculative
elaboration, or finding the head without it), a change to SW-129's design
left for a ticket. Regression example:
`examples/accept/facts-long-read-chain.sw` (20 conjuncts, about 60 ms; by the growth above it
would have taken over an hour before, estimated, so the examples sweep's
timeout catches a return).

## 20 Nov 2026

### SW-4469: two-run walks skip four unfolded read-backs

Two-run walks (`Parse.Follows`, `tools/fmt`'s FollowsStatements) checked
2 to 13 times slower than the hand proofs they replace (SW-4421's W4
report). Profiled with temporary step counters (evaluation steps,
`Budget::total_work`, exclusive per phase) around the walk's phases, on
`followsRewriteAfter`: 1.19M steps walked, 61k by hand. Measured:

| Where | Steps |
|---|---|
| Choosing the tail call's lemma: `is_proposition` on each premise (`SelfFollows self selfTwin`, ...), twice | 339k |
| Same place: `has_unknown` on the premises | 102k |
| The walk's `rewrite <- valueFacts`: the goal read back unfolded up front | 213k |
| Same `rewrite`: the hidden-copy check reading the motive back unfolded | 212k |
| Same `rewrite`: `find_ready_dictionaries`' normal-form scan | 215k |
| Unifying lemmas' thunks with the calls | about 28k |

Each is a read-back of a statement about parser code in normal form
(16,388 nodes at the largest), which none of these places needed. Each now
takes a cheap path first and keeps the old code for what that doesn't
settle (crates/elab only, commit 1d182e475):

- **`rewrite` by a hypothesis whose replaced side is a variable**, in a goal
  with no unknowns (`rewrite.rs`, `variable_as_written`): the search as
  written runs without the up-front unfolded read-back of the goal. A rule
  with no unknowns of its own never uses that read-back in the search as
  written (it is only for finding today's instance of an open rule), so
  where that search keeps its result the outcome is the one the usual path
  gives. If it doesn't, everything is undone (snapshot and search budget)
  and the usual path runs from where it started.
- **The hidden-copy check for a variable** (`as_written.rs`,
  `hidden_copy_in`): a definition is closed, so a call's unfolding mentions
  a variable of the goal only through the arguments the call shows, where
  the search already replaced it. A folded motive that doesn't mention the
  variable therefore has no copy unfolded either, and the check answers
  "none" without reading the motive back. If the folded motive still
  mentions it, the full check runs.
- **`find_ready_dictionaries`** (`interfaces.rs`): with no dictionary
  obligation pending, solving finds nothing, and only an equation is ever
  computed again; so for a goal that isn't an equation the result was
  always `None`, and it is now returned without the scan.
- **`cases::is_proposition`**: the sort is inferred from the type read back
  folded first. The kernel has no cumulativity (docs/core.md), so a term
  has one type up to conversion, and by subject reduction its unfolding
  has the same one: the folded and unfolded readings give the same sort.
  Only when the folded term has an unknown (which the kernel can't type),
  or the kernel refuses it, does it read back unfolded as before.
- **The walk's `has_unknown`** (`walk/registry.rs`): unfolding adds no
  unknown, so if the folded, zonked value has none, neither does its normal
  form, and it answers `false` without the scan.

Results, messages and terms unchanged: `hash_stability::*` (12 tests)
passes without re-recording; walk, as-written, rewrite and soundness
examples pass. Measured, `check --no-cache --timings`, one run each
(times noisy, steps exact), elaboration steps and total ms:

| Theorem | Hand | Walked before | Walked after | After ÷ hand, ms |
|---|---|---|---|---|
| followsRewriteAfter | 61k, 5.6 | 1.19M, 71.0 | 109k, 9.6 | 1.6x |
| followsRewriteWith | 143k, 11.4 | 1.05M, 68.3 | 221k, 17.9 | 1.5x |
| followsTargetAfter | 483k, 27.8 | 1.10M, 66.0 | 748k, 45.6 | 1.6x |
| followsRewriteTargetIf | 111k, 9.2 | 721k, 44.6 | 349k, 23.5 | 2.5x |
| followsReverseIf | 113k, 8.1 | 135k, 10.9 | 135k, 10.9 | 1.3x |
| followsHere | 17.5k, 1.4 | 34k, 3.1 | 34k, 3.0 | 2.1x (1.6 ms more) |

Hand proofs' steps unchanged. `followsRewriteAfter`'s `--expand-walk` text,
checked as a hand proof: 710k to 285k steps. Not measured: instructions,
the other 40 FollowsStatements walks, or the whole of `aoc/` (left to the
rolling check).

**What's left.** `followsRewriteTargetIf` (2.5x) and `followsHere` (2.1x,
small in absolute terms) are still over the 1.5x bar, and weren't profiled
after the change. `followsTargetAfter` and `followsRewriteWith` sit near
it.

**Tried and dropped.** A head filter in the walk's lemma fitting (a lemma
whose thunk calls a different function than the call doesn't fit, without
unifying): measured about 0.5k steps saved on `followsRewriteAfter`. Not
kept: it would make fitting accept less than full unification does.

**Not yet done.** The up-front unfolded read-back in `rewrite_once` could be
skipped for any rule with no unknowns, not only a variable hypothesis: the
search as written never uses it for such a rule. That would speed up
hand-written rewrites by lemmas in large goals. It needs care where the
goal is too large to read back, which today goes to the unconfirmed path
first. The hidden-copy shortcut holds only for a variable.

## 17 Nov 2026

### SW-3752: `cases` tries a failing proof a second way (accepted cost)

Not an optimisation: a cost accepted with a feature. A `cases` that fails
now runs a second try (hypotheses first, `arithmetic` before each split,
up to 256 cases) before reporting, so a failing `cases` costs up to that
much more; a proof the first try closes runs exactly as before, keeping
its terms (`hash_stability::prelude` and the `cases` examples' hashes
unchanged). Measured on the rejects: `cases-budget` (512 `Bool` cases)
0.31 s before, 0.36 s with the second try; the second try's new accepts
(`cases-hypotheses-first`, ten character comparisons against a
hypothesis of four) take about 1.2 s. Not measured: instructions, or the
whole of `aoc/` (left to the rolling check).

### SW-3719: derived `==` and `<` laws decide a constructor's fields as nested pairs, once; cubic in fields to about quadratic

- **Status:** kept (Opus), the derivers (`derive.rs`, `derive_ord.rs`) and
  two additions to the core (`Ordering.thenPairEqual`, `Ord.instanceFor`,
  `core/OrdDerived.sw`). Second fix under D3669, from
  [derived-instances-rethink.md](../proposals/derived-instances-rethink.md)
  §3.2. Statements of every derived declaration unchanged; their proof
  terms, and so the hashes of derived declarations and of what uses std's
  derived instances (`Std.Disk`, the `Std.Files` simulators), change
  (D2303). New hidden declarations: `T.%C%unpack`, `T.%C%pack`,
  `T.%sameIff`.
- **Profile** (steps per generated definition, a temporary counter around
  `Elaborator::definition`; 16-field record after the `==` half):
  `%sameIff` 0.20M, `%equal` 0.72M, `%trans` 0.72M, `%flip` 0.11M, the
  record's 256 update lemmas 0.38M. `%equal` read each field's `Equal` out
  of `Ordering.thenEqual`'s conjunction `k` deep and inferred the pairs'
  equality bottom-up; `%trans`'s cost was `Ord.thenTrans` finding the
  field's instance at every level under the hypotheses of the fields
  before (a probe with the instance fixed: 0.16M against 0.72M).
- **Change.** (1) `T.%C%unpack : Pair A0 (Pair A1 …) → T` and `T.%C%pack`
  (kernel terms) for each constructor whose fields are all data; the
  decision of `C a… = C b…` is `Decidable.map` of `Pair.decMk` a field at a
  time, carried back by `Eq.cong` of them (no conjunction, no `J` chain).
  (2) `T.%sameIff : Iff (T.%same r s = True) (r = s)` states each
  constructor's decision once; `%sameSound` and `%sameComplete` are its two
  directions (with two constructors or more, one `J` along `T.%etaAt`
  carries both). (3) `T.%equal` proves the pairs equal by
  `Ordering.thenPairEqual h first (h' => rest)`, `h` first so each level's
  comparisons are known, annotated with the pairs' equation, and carries it
  back with `Eq.cong T.%C%unpack`. (4) `T.%trans`, and `T.%equal` with two
  constructors or more, bind `let %ok := Ord.instanceFor %ak` once per field
  and pass `[ord := %ok]`. Constructors with proof fields keep the old
  shapes. Tried and dropped: the same instance binding for `%flip` (0.11M →
  0.20M on the record) and for `DecEq.decide` in `%sameIff` (no change); a
  `%equal` without the pairs' annotation (2× dearer).
- **Measured** (steps, `STITCHWORT_TIMINGS=decls check --no-cache`, the
  type's row; elaboration ms in brackets, machine load 10 to 38):

  | Probe | Before | After |
  |---|---|---|
  | record of 4 `Nat`s | 252K (16 ms) | 110K (8 ms) |
  | record of 8 | 1.75M (104 ms) | 348K (27 ms) |
  | record of 16 | 16.85M (1,319 ms) | 1.33M (129 ms) |
  | record of 32 | 202.4M (23,339 ms) | 6.79M (773 ms) |
  | 16 constructors × 2 `Nat`s | 2.26M (140 ms) | 1.33M (89 ms) |
  | 16 constructors × 3 `Nat`s | 5.58M (323 ms) | 2.16M (142 ms) |
  | `Std.Omega.Fact` (15 constructors of 2–3 fields) | 4.14M | 1.48M |
  | `Std.Map.Tree` | 1.81M | 0.85M |
  | import programs (`import_cost.rs`): Nat / Int / Text / Map | 19.79M / 26.14M / 17.91M / 43.92M | 14.59M / 20.46M / 12.87M / 35.03M |

  Doubling a record's fields now multiplies the steps by 3.2 to 5.1 (7 to
  12 before). Guarded by `derive_cost::derived_instances_of_wide_constructors_stay_cheap`.
- **Left.** What remains at 16 fields: the record's update lemmas (0.38M,
  `f²` of them; not derived instances), `%trans` 0.29M, `%equal` 0.23M,
  `%sameIff` 0.20M, `%flip` 0.11M. Many constructors of few fields gain
  least (1.7× at 16 × 2): per constructor, the tag and `T.%etaAt` work in
  `%sameIff`, `%equal` and `%trans` (about 25K steps each for `Fact`)
  dominates, not the fields.

### SW-3726: `&&` chains of `Bool`s no longer zonk their tail at every level; a solution's lambdas take their arguments at once

- **Status:** kept (Opus), elaborator (`logic.rs`) and the evaluator's
  forcing of solved unknowns (`value.rs`: `force_solved`, `Frame::Replay`;
  neither runs in the kernel, which has no unknowns). Terms, results and
  messages unchanged: every probe below elaborates to the same node and
  read-back counts. First fix under D3669 (derived instances stay eager;
  their cost is fixed where it arises), from
  [derived-instances-rethink.md](../proposals/derived-instances-rethink.md) §2.3.
- **Profile.** samply (4 kHz) on nine copies of gen4's 32-term
  `(DecEq.decide a b).holds && (…)`: 71% under `as_bool`'s right-operand
  closure in `zonk_changed`, from `Conjunct::outside_binder`. `as_bool`
  takes each level's right operand, the whole rest of the chain, out of
  the branch binder (zonking it) to offer the conjunction to an `if` that
  may use its proof; a chain of `Bool`s re-zonks its tail at every level,
  and `logic::conjunction` throws the result away, since neither side
  is a decided proposition. The zonk's own cost was the second cause: 67%
  in `zonk_solved`'s `eval`, 27% self in `Rc<[Value]>::from_iter_exact`,
  the environment copied to add one variable as each of a solution's
  lambdas is entered; a solution is a function of all the variables in
  scope (65 to 97 here), so each look at an unknown was quadratic in them.
  The projection chain (`And.left (And.right^k q)`) spent 38% in the same
  per-lambda copying, through the unifier's `force_solved`/`force_now`.
- **Change.** (1) The right operand is taken out of its binder only when
  the left or right side is a decided proposition (after the left side's
  kind is known); otherwise the conjunction can't be formed and nothing is
  zonked. (2) Applying a solved unknown's solution (`force_solved`, and the
  machine's `Frame::Replay`) enters a closure's run of nested lambdas with
  all their arguments at once, one environment built (`enter_run`).
- **Measured** (steps; `STITCHWORT_TIMINGS=decls check --no-cache`, the
  sw3725 probes; elaboration ms in brackets, machine load 10 to 26):

  | Probe | Before | After |
  |---|---|---|
  | gen4 `(DecEq.decide a b).holds && …`, 8 / 16 / 32 | 37.4K / 225K / 1.54M (250 ms) | 18.0K / 64.8K / 245K (26 ms) |
  | gen4 `(Nat.decEq a b).holds && …`, 32 | 465K | 42.6K |
  | gen4 `a == b && …`, 32 | 54.1K | 44.0K |
  | `if` of the `DecEq.decide` chain, 32 | 1.66M | 292K |
  | gen2 `congConj` (projection chains), 8 / 16 | 103K / 1.15M | 75.2K / 744K |
  | gen2 `congTrans` (`Eq.trans` of `Eq.cong`s), 8 / 16 | 38.7K / 149K | 32.3K / 121K |
  | one `And.left (And.right^30 q)`, 32 | 896K (136 ms) | 418K (37 ms) |
  | 16-field record with derived instances | 19.27M (1,513 ms) | 16.85M (1,211 ms) |
  | Nat import program, sum over std's declarations | 21.43M (1.88 s wall) | 20.51M (1.81 s) |

- **Left, not this mechanism.** The `DecEq.decide` chain is now as
  quadratic as `a == b` (3.8 times per doubling, from the two variables
  each term adds to the scope) but 5.6 times its steps: `.holds` on a call
  infers the receiver once for dot notation and again as an argument
  (`dot::prefix_form`, 29%), and the instance is found by
  `find_ready_dictionaries` (29%). Projection chains are still about cubic
  (6.5 times per doubling): each level's unification forces the chain of
  unknowns below it (`forced_rules` → `force_now`), so a depth-`k` chain
  re-forces `k` levels `k` times; and naming the tails (`congConjLet`) or
  reshaping the proofs (§3.2 of the note) is still the larger win for the
  derivers. A chain of decided propositions (`a = b && …` as a `Bool`) is
  cubic for another reason: 50% in `solve_ready_instances_keeping` →
  `unsolved_placeholder` under `short_circuit`'s `undo::attempt`
  (448K steps at 32, unchanged). The derived record's main cost is
  elsewhere: `effects::call_performs` 31%, `infer_j` 66% inclusive.

### SW-3709: readsThen chains 3-5x the steps after SW-3561; the first lemma is compared by its arguments first

- **Status:** kept (Opus). Statements, accept/reject results and messages
  unchanged; proof terms of readsThen calls whose first lemma matched in
  place change (hashes: 14 std `Parse` declarations, 2 in the example
  `reads-then-finds-split`), see below.
- **Measured.** `reads_chain_proofs_stay_within_recorded_step_counts`,
  readsTwo's steps: generic 175,035 → 47,741, characters 100,564 → 34,358
  (before SW-3561: 38,452 and 32,406; bounds recorded at the new counts).
  AoC 2020 day 16's four `reads*` proofs: 2.73M → 1.05M steps, 192 → 71 ms
  elaboration (`check --no-cache Aoc.Year2020.Day16.Proofs`).
- **Profile.** Step counts around each phase of `fallback_holding_lambdas`
  in readsTwo: of the outer call's 167K steps (generic), the in-place check
  of the first lemma `Prs.readsSatisfy` against `Prs.Reads ?p ?first` took
  35K and 92K at the two levels (127K, 76%) and failed: the unifier
  compares two calls of one definition with unknowns by unfolding them,
  and the run it unfolds to is stuck on `?p ()`. Then
  `by_arguments_in_place`, the comparison by the calls' arguments, took
  about 200 steps and succeeded. Characters: 66K of 94K.
- **Change.** Under held lambdas (`infer_expecting`'s `hold_lambdas`), an
  argument whose type has unknowns is compared by arguments first
  (`by_arguments_first`), and checked in place only if that doesn't match.
  Where the in-place check fails, the result is the same. Where it
  succeeds (a lemma that is a variable, `readsItem: Parse.ReadsIn inv item
  …`), it also got there by unfolding, and solved `?p` inside the run; by
  arguments it is the lemma's own parser, so those proof terms change.
- **Not the cause.** SW-3715's 6.6 s for `examples/accept/reads-then-finds-split.sw`
  against 0.26 s for a trivial file with its imports: std files load lazily,
  so the trivial file never loads `Parse`; the example's own declarations
  take 45 ms, and the rest is std's `Parse/Reads.sw` (2.7 s, led by
  `runFromLabelWholeFromOkTree`, 1.05 s) and its neighbours, the same
  before and after this change (6.87 s → 6.74 s wall, `check --no-cache`).
- **Left.** readsTwo is still 24% (generic) and 6% (characters) over its
  pre-SW-3561 count: the held call's comparison of its type with the goal
  (6-10K steps a level) unfolds `Reads` too. Not changed: comparing by
  arguments there is the choice SW-3561 exists to avoid (`afterMark`).

### SW-3710: std's derived instances cost every importer +40-60% on a cold load; profiled, fix proposed, nothing changed yet

- **Status:** profiled (Opus); fix waiting for a decision in
  [derived-instances-import-cost.md](../proposals/derived-instances-import-cost.md).
- **Measured.** `check --no-cache` of import_cost's programs, before
  (`8b9c6ace9`) and after (`da665940f`) SW-3369 (D3609): Nat 11.2M → 20.7M
  steps, 1.11 → 1.77 s; Int 17.3M → 27.1M, 1.62 → 2.40 s; Text 10.4M →
  18.9M, 1.06 → 1.66 s; Map 31.7M → 45.0M, 2.76 → 3.90 s (best of three,
  load about 8).
- **Profile.** By instance: derived `Ord` two thirds, `DecEq` one third,
  `Show` and `Finite` negligible. By type: twelve `Std.Omega`/`Std.Ring`
  reflection types are 9.0M of Nat's 9.5M extra (`Omega.Fact` alone 4.2M,
  its `%equal` law 2.3M); `Map.Tree` adds 2.0M for Map. Cost is linear in
  constructors (about 50K steps each for `%sameSound` and `%equal` with two
  `Nat` fields). samply: elaborating the generated source about 80%, the
  kernel 19%; no single hotspot inside elaboration (`infer_j` 37%
  inclusive, instance unification 27%).
- **Tried as a measurement only.** Skipping derivation for `Omega.*` and
  `Ring.*`: Nat 11.6M steps, 1.23 s; Map 35.9M, 3.08 s. Not kept: it
  changes what's derived (an exception to D3609).
- **Proposed.** Derive std types' instances on first use (keeps D3609,
  expected back to the before column).

### SW-3694: check-nested-apps regression (steps +23%, peak heap +38%) from two accidents; both undone

- **Status:** kept (Sonnet). Results, messages and hashes unchanged
  (D3447). Found by Overmind's broad tier at 9ff2833ca; baseline not
  updated.
- **Problem.** `check-nested-apps` (`f (f (… 0))`, 2,000 deep) read 32,081
  steps (baseline 26,081) and 2.6 MB peak heap (1.9 MB); `text-literal-walk`
  heap 4 kB (3 kB). Bisected by building `stitchwort-bench` at a dozen
  commits (steps are deterministic, so one run each).
- **Cause 1, steps: +3 per application.** SW-3561's trigger for holding
  lambdas (fd79bb763, then 0bc8e177f) ran on every application that had no
  `propagation_plan`: `has_implicit_function` forces the callee's type and
  `applies_unknown` quotes the written result type, both counted as
  evaluation steps (+1 a level at fd79bb763: 28,081; +2 more with
  0bc8e177f: 32,081). A call that made no unknown (`f x`, with `f` having
  no implicit parameter) has nothing for either to find.
- **Fix 1.** The trigger first checks that the call made an unknown
  (`metas.len() > metas_from`); only then the two evaluations. Steps are
  26,081 again.
- **Cause 2, peak heap: +0.7 MB.** 72b280851 (SW-3322) added the probe's
  pending context to `undo::Snapshot` as a bare `Option<ProbePending>`
  (several words: a span, a type value, flags, a name list). A deep
  recursion keeps a `Snapshot` live at every level, 2,000 here, so the
  snapshots alone don't explain 0.7 MB on paper (2,000 x a few dozen bytes),
  so the mechanism is not pinned down; the cause is established by the
  measurement below (boxing alone restores 1.9 MB).
- **Fix 2.** `Option<Box<ProbePending>>`: one word in the snapshot, the
  copy made only when a probe has found something.
- **Measured** (`stitchwort-bench check-nested-apps --no-time`, release,
  one run): steps 32,081 -> 26,081; allocations 2,075,500 -> 2,073,500
  (baseline 2,069,502, +0.2%, well inside the threshold); peak heap 2.6 MB -> 1.9 MB. `text-literal-walk`: peak heap
  3 kB again.
- **Not found.** Whether other benchmarks held a similar cost; only the two
  rows Overmind reported were run.

---

## 16 Nov 2026

### SW-3659: today's instance only after a hit as written; `rewrite repeatedly` measured on two std files

- **Status:** kept (Opus), elaborator (`rewrite/as_written.rs`). The std
  conversions are not landed (over 2x, or not shorter):
  dev/patches/SW-3659-std-samples.patch.
- **Change.** For a rule with unknowns, the search as written first found
  today's instance (`todays_instance`, a search of the unfolded goal) and
  then searched as written. Now it searches as written first; only when
  that finds something is today's instance found, with the rule elaborated
  afresh (its unknowns unsolved), and compared as before. Where either
  instance keeps an unknown, or the unfolded goal has one the search as
  written could solve, it is undone and done the old way, so the choice is
  the same. Plain `rewrite` takes the same path. The one difference: a
  search as written that finds nothing no longer spends budget on today's
  instance first, so it can't run out there (`First::RanOut` becomes
  `Not`); both end the same way, since the fallback as written
  (`unconfirmed`) would find nothing either.
- **Measured** (`STITCHWORT_TIMINGS=decls`, sum of elab and kernel, 3 to 4
  interleaved runs, load 4 to 12): toyfmt's Words.sw 556 to 526 ms (-5%);
  todays_instance calls over `Toy.Doc.Proofs` 106 to 48, 118 to 87 ms. The
  nine converted Nat/Bits.sw proofs 89 to 81 ms (-8%). Hashes unchanged
  (`hash_stability::prelude`, `pinned_hashes`, rewrite-repeatedly examples).
- **Ratios against the hand-written proofs, after the change.** Words.sw
  2.42x (0.55 s vs 0.23 s). Nat/Bits.sw, nine proofs (`xorMod`, `xorDiv`,
  `testBitXor` and the `and`, `or` ones; 20 lines shorter, the lemmas'
  arguments dropped): 2.9x on those proofs (87 vs 30 ms), the file 1.4x
  (217 vs 155 ms). Parse/ReadsChars.sw, six proofs whose rules are
  hypotheses (`[split, none, List.appendNil, literal, isTrue]`): 1.1x
  (57 vs 52 ms), but 3 characters longer each. So the cost is in lemmas
  with their arguments left open: `Nat.modAddMul` found by unifying
  `(?a + ?b * ?k) % ?k` with every `%` in the goal, where the explicit
  `Nat.modAddMul x y 2` matched syntactically (orMod 3.2 to 17 ms; a miss
  as written 2 ms with no hit). Hypotheses and closed rules cost little.
- **Dropped.** (1) Not repeating, in the full pass, the try as written that
  just found nothing at the same goal (SW-3654's 22 ms): built, but it
  never fired on Words.sw or Bits.sw, because a rule that reaches the full
  pass was skipped as written by `may_fit` (its key isn't in the goal as
  written) rather than tried. (2) A probe as written before today's
  instance, undone after: instructions over `Toy.Doc.Proofs` +0.1%, since
  the 861 hits paid a second search to spare 58 misses. (3) Skipping
  today's instance for set members (55 ms): changes which instance a set's
  rule rewrites, a design call, not done. (4) `writeLayoutWords`' full
  search (89 ms), found only by the rescue: trying the rescue first would
  change the result wherever the full search finds something.
- **What is left** is the searches themselves: unification of an open
  left side against each candidate (`Search::decide`, unify about 60% of
  it), as SW-3629 found.

### SW-3654: `rewrite repeatedly` rule sets: members only as written, and their checks kept; Words.sw with a set 4.5x to 2.56x, the 1.5x bar still missed

- **Status:** kept (Opus), elaborator (`rewrite/repeatedly.rs`, `cache/rows.rs`).
  The Words.sw conversion is not landed; dev/patches/SW-3602-words-conversion.patch
  is updated to check under the new rule (four calls name their rules).
- **Problem, profiled first.** `STITCHWORT_REWRITE_METRICS` and samply (10 kHz)
  on `check --no-cache Toy.Doc.Proofs`, patch applied. Of 820 ms in rule
  searches, 411 ms was the full search (by computing) of set members that
  didn't fit, `writeLayoutWords` and `writeWords` 290 ms of it: each call
  listing `wordSteps` gets all eleven printer lemmas, and every stall of the
  as-written pass searches each by computing. Besides the searches, each
  call re-ran `check_rule` on every member (unfolding each printer lemma's
  left side): 141 ms over 232 checks.
- **Change.** (1) A set's members are tried only in the as-written pass
  (docs/syntax.md, "Rule sets"): rules listed in the call keep the full
  search, so calls that list rules directly rewrite as before. With the set
  version, 4 calls in `stepWords` then fail (as the brief's stop-early
  experiment found 5); each needed one or two printer lemmas found only by
  computing (`writeLayoutWords`, `newlineWords`), now listed in the call
  instead of the set (the set then rewrote nothing there). A left-open
  error whose set was never found says why. (2) Each set keeps its members'
  checked shapes (per member and direction, filled at first use, not
  cached on disk): a set's members are closed names, checked when the set
  is declared, so the check means the same at every call. Results unchanged.
- **Measured** (`STITCHWORT_TIMINGS=decls`, sum of elab and kernel over
  Words.sw's declarations, 5 runs, load 7 to 12, release build): base
  0.214-0.233 s (median 0.225); set version before 1.07-1.35 s (4.5x); with
  (1) 0.674-0.738 s; with (1) and (2) 0.570-0.585 s (median 0.577, 2.56x),
  the same as SW-3629's per-arm lists. stepWords 437 ms with (1), base 77 ms.
- **What is left** (measured on the converted file, rule searches 340 ms):
  applied as-written rewrites 131 ms (90), failed as-written tries 78 ms
  (60), and the full searches of the rules the four calls name 132 ms
  (`writeLayoutWords` 89 ms). Inside the as-written attempt, today's
  instance (`todays_instance`, an unfolded search for rules with unknowns)
  was 135 ms over the namespace: 40 ms of it for attempts that then found
  nothing as written (computing it after the search would need the search
  run twice when it does find something), and 55 ms for set members. Not
  done, each a few percent: skipping the full pass's repeat of the
  as-written attempt a rule just failed at the same goal (22 ms); skipping
  today's instance for set members (55 ms, which changes which instance a
  set's rule rewrites). Even all three would leave about 2x: the rest is
  the searches themselves, against the base proofs' explicit arguments.

### SW-3629: `rewrite repeatedly` on the toy's Words.sw, profiled; two hotspots cut, the 1.5x bar still missed

- **Status:** kept (Opus), elaborator only (`rewrite.rs`, `rewrite/repeatedly.rs`,
  `check.rs`). The Words.sw conversion (dev/patches/SW-3602-words-conversion.patch)
  is still not landed: 2.46x against a 1.5x bar.
- **Problem, profiled first.** samply at 10 kHz on
  `check --no-cache Toy.Doc.Proofs --only Toy.Doc.Proofs.stepWords`, with the
  patch applied, plus `STITCHWORT_REWRITE_METRICS` and temporary timers. Of
  the time under `rewrite_repeatedly`: comparing candidates with a rule's
  left side (`Search::decide`) 45%, as unify 17%, `has_carrier` (a kernel
  `infer` of each candidate) 12%, `unify_solving_arguments` 11%; in the
  instance-solving second search of `replace_solving_instances`,
  `interfaces::refresh` re-read the whole (large, unfolded) left side for
  every candidate, 60% of that search; and `try_close`'s failing
  `byComputing` built its `E-REFL` message (`refl_error`, read-backs and
  printing) only to throw it away, 8%. In stepWords the as-written pass's
  `todays_instance` (a search of the unfolded goal, for rules with
  unknowns) was 86 ms of 380.
- **Change.** (1) The refreshed left side is kept for the search and used
  for every candidate that solved nothing on the way (the meta store is
  then as it was when the search started); dropped when a candidate
  matches. Same values, so same results; it speeds plain `rewrite` too.
  (2) `try_close` tries `byComputing` with a new `Decl::quiet_refl` set, under
  which a failure is a bare `E-REFL`; the message was never shown.
- **Measured** (`STITCHWORT_TIMINGS=decls`, sum over Words.sw's
  declarations, 3 runs each, load 7 to 36, so read the ratios): before,
  base 0.24 s, converted 0.65-0.68 s (2.8x); after, base 0.223-0.229 s,
  converted 0.555-0.570 s (2.46x). stepWords: base 89 to 74 ms, converted
  400 to 325 ms. `try_close` fell from 616 to 108 samples.
- **Dropped.** A pre-check that skips `todays_instance` when no part of the
  folded goal has the left side's key: same results, but in these proofs
  the goal always holds such a part (`.words` everywhere), so no
  measurable change. L4's key for `may_fit` (the first stuck call after
  computing) wouldn't filter here either: every rule searched in the full
  pass also fits as written. A negative cache of `decide` across searches
  was sized by instrumenting: repeated (rule, candidate) pairs are about
  40 ms of stepWords' 150 ms in `decide`; not built.
- **What is left, and why it isn't a micro-optimisation.** The extra time
  over the base proofs is searches for rules that don't apply: after every
  step each listed rule is tried as written (2 ms each, ~60 per run of
  stepWords), and each written-pass stall runs the full search of every
  printer lemma (25-35 ms each, compared by computing). Two of those
  (`writeWords` in the `FillSep` arm, `writeLayoutWords` in the `Line` arm)
  are found only by `rescue`'s as-printed reading, after both unfolded
  searches fail. Cutting these changes which rewrites run, so it is a
  design call (stage 2's as-written-only question).

## 15 Nov 2026

### SW-3391: `Parse.operators` and `Parse.locatedToEnd`, the toy's hand-written loops moved into std

- **Status:** kept (Sonnet). Std (`Parse/Parse.sw`, `Parse/Tokens.sw`) and
  the toy.
- **Problem.** SW-3383's two speed-ups lived in the toy: precedence
  climbing for operators, and a handler-free loop for lexemes. Every
  grammar written on `Parse` pays what the toy paid before them.
- **Change.** `Parse.operators what levels operand` (levels with an
  associativity; the notes are `chainLeft`'s, tested against a `chainLeft`
  tower on 15 samples, messages included); `Parse.manyToEnd` and
  `Parse.locatedToEnd` for parsers that don't fail part-way. The toy uses
  both.
- **Measured** (native, 933 KB, user seconds, median of 3, load 3 to 5):
  lexing with `Parse.many (() => Parse.located …)` 1.49 s, with
  `Parse.locatedToEnd` 0.97 s (same as the toy's loop). The whole parse
  (lex and parse, print included) 1.84 s with the toy's hand-written
  climbing, 1.97 s with `Parse.operators`: the table scan and a table built
  per expression cost 7%. Format 2.18 s to 2.30 s. Messages unchanged (the
  toy's 82 tests).

### SW-3383: the toy formatter, profiled; its handlers out of the hot paths (3.8 to 2.05 s/MB native)

- **Status:** kept (Opus). Toy code only (`tools/toyfmt`); one runtime
  attempt dropped (below). Scoped to the toy, not the paused speed epics
  (D3465).
- **Problem, profiled first.** `Toy.Timing.main -- format 2600` (933 KB of
  Sprig), native, samply plus the `call-counts` runtime: no hot function;
  the effect runtime and the allocator were three quarters of the time.
  Counted: 5.4 M `Parse` operations, 8.7 M crossings of forwarding
  handlers, about 60 M objects allocated. A probe (1 M operations under
  `Parse.all`) put a `Parse.mark` at about 4,300 instructions and a
  `Parse.optional` round at about 6,300 more [measured]. The toy's grammar
  used nine handlers and about thirty operations per operand (six
  `chainLeft` levels, `many` for negations, `many` of `oneOf` for calls and
  fields), a `many` round and three marks per lexeme, and an `optional` per
  comma.
- **Change.** Precedence climbing and a look at the next token for
  operators, negations, calls, fields, commas and closers, with a handler
  only where something was found (so a dangling operator is still left
  unread); lexemes in a loop of their own, one mark each. Commits on
  `lane/SW-3383`.
- **Why results stay the same.** Every place the old grammar noted an
  expectation, the new one notes the same text at the same offset, in the
  same order; duplicates (six "an operator"s) collapse in the message as
  before. Checked: the toy's 78 tests (goldens, disturbances, exact
  messages), the `toyfmt_formats` end-to-end test, and the old and new
  `toyfmt` on 9,000 mutated sources (three seeds), identical output, exit
  codes and files. No std or compiler change, so no hash moves.
- **Measured** (user seconds, median of 3 at load about 3.5; instructions
  median of 5): lexing 1.15 s / 16.4 G to 0.68 s / 9.3 G; parsing beyond
  lexing 2.08 s / 29.0 G to 0.91 s / 12.2 G; printing unchanged (0.3 s,
  4.4 G); whole format 3.52 s to 1.91 s, 49.8 G to 25.9 G instructions.
  `stitchwort run`: 9.4 s to 5.2 s (one run each, load 25). No benchmark
  run: nothing outside `tools/toyfmt` changed.
- **Dropped:** the runtime's freeing queue (`value::free`'s `pending`) as a
  `SmallVec<[Value; 8]>` instead of a `Vec`, since growing that `Vec` was
  2.8% of the profile: instructions +1%, cycles unchanged. Not kept.
  (Skipping the queue for children that are shared would avoid the
  allocation, but a cell holding the same child twice can then free
  recursively, the overflow SW-2452 fixed.)
- **Left.** Lexing and parsing are still about half `Parse` operations
  (the effect runtime's cost per operation: operations in place, paused,
  D3430) and about a tenth the list of characters (D3597's slices). Details
  in `tools/toyfmt/NOTES.md`, "Speed (SW-3383)".

### SW-3370: derived `==` and `<` linear in the constructor count; 94 constructors from 12.3 s to 0.17 s

- **Status:** kept (Opus). Stage 2 of
  [derived-equality.md](../proposals/derived-equality.md#56-linear-cost-compare-tags-then-rebuild)
  (D3609).
- **Problem, profiled first.** The note's probes (§3), one `check --no-cache`
  each with `STITCHWORT_TIMINGS=1`, timing each derived group: for 47
  constructors `K0 (m: Nat) | K1 | …`, `T.%trans` took 2.4 s of 3.0 s,
  `T.%equal` 0.20 s, `T.%flip` 0.14 s and `DecEq`'s two proofs 0.14 s. Each
  matched both values, with a catch-all for every pair of different
  constructors, so its case tree had n² leaves (n³ for `trans`'s third
  value), each elaborated; `T.%differ` only saved `DecEq` from proving each
  leaf. An enumeration's `T.%equal` and `DecEq` proofs had the same n²
  leaves (0.79 s and 0.53 s of 2.0 s at 94).
- **Change.** With two constructors or more, the derived test and order
  match only the first value, compare the tags first and read the second
  value's fields by projection: `T.%same (C a…) s = Nat.equal c (T.%tag s)
  && …`, `T.%compare r s = if Nat.equal (T.%tag r) (T.%tag s) then
  T.%fields r s else Nat.compare …`. The proofs get the tags' equation from
  new core lemmas (`DecEq.tagsSame`, `Ordering.tagsEqual`, `tagsFlip`,
  `tagsTrans`) and turn the second value into the same constructor by
  `T.%etaAt`, a `J` over `T.%view`, which is built in the kernel from
  projections `T.%C%k%at` that take the tag's equation (their other
  branches refute it). Each law has n equations; `T.%differ` and
  `T.%unfold` are gone, and with them the core's `Ordering.byTagTrans`,
  `andThenTransWhen`, `notBothEqual` and `bothEqual`. One-constructor types
  (records) are unchanged. `if`, not `Ordering.andThen` of the tags'
  comparison, so a run compares fields only when the tags are equal.
- **Why results stay the same.** The order is the same (positions, then
  fields left to right) and so is the test; the instances' laws are the
  same theorems (`Ord.fromCompare` of `compare`, `equal`, `flip`, `trans`;
  `DecEq.sound`, `complete`, the readings), checked by the kernel. The
  derive, ord, deceq, compare, sort, eqeq, nested-data, show and finite
  examples pass, and a new one (`derive-many-constructors.sw`) uses the
  laws on a type with recursive, nested, proof and parameter fields. Every
  derived declaration's hash changed (101 example snapshots); the prelude
  snapshot only gained and lost the lemmas named above.
- **Measured** (release CLI, the type's row of `STITCHWORT_TIMINGS=1`,
  elab + kernel, one run each, load 5-8):

  | Type | before | steps | after | steps |
  |---|---|---|---|---|
  | 24 constructors, `K0 (m: Nat) \| K1 \| …` | 0.78 s | 10.2 M | 0.04 s | 0.48 M |
  | 47 constructors | 3.0 s | 39.4 M | 0.08 s | 0.90 M |
  | 94 constructors | 12.3 s | 158 M | 0.17 s | 1.76 M |
  | 94, an enumeration | 1.78 s | 18.5 M | 0.46 s | 3.0 M |
  | 20, each `(a: Nat) (b: Text) (c: List Node)` | 0.93 s | 13.2 M | 0.43 s | 7.1 M |
  | 94, each as above | 19.7 s | 260 M | 2.65 s | 38.5 M |

  What's left of the enumeration is its derived `Finite` (2.4 M of 3.0 M
  steps), still quadratic; of 94 three-field constructors, the per-
  constructor proofs (about 10 ms each for `equal`) and the `%at`
  projections, n branches each. Small types: `type Dir = | Up | Down |
  Left | Right` 4.9 → 4.1 ms, `| Wall | Open (n: Nat) | Door (key: Char)`
  14.5 → 11.4 ms, a five-constructor token type 32 → 13 ms; but two or
  three constructors that each have three fields, one a nested list, got
  slower, 24 → 41 ms and 37 → 64 ms (the new per-constructor proof costs
  more than the few pairs it saves; break-even near six constructors).
  Running: sorting 60,000 values of a five-constructor type and filtering
  with `==`, 0.79 s before and 0.81 s after (one run each, check included).
- **Guard.** `derived_instances_grow_linearly_with_constructors` (driver
  library tests) checks that 94 constructors take under 2.6 times 47's
  steps, and under 5 M steps for the one-field type.
- **Rejected or not done.** `Ordering.andThen (Nat.compare tags) (fields r
  s)`, as the note wrote it: a run is strict, so it would compare the
  fields of values of different constructors (a value with itself, by the
  default projections, for a recursive field). A `T.%rebuild` with default
  field values, as the note sketched: a field's type needn't be inhabited,
  so the projections that rebuild take the tag's equation instead. The
  enumeration's `Finite` and the small-type regression are left (findings).
  The benchmark and `bench:aoc` were not run in the lane (lane test
  budget); their step counts move with every derived instance.
- **Links.** SW-3370; [derived-equality.md](../proposals/derived-equality.md) §3, §5.6.

### SW-3337: fast text (T1): a text is a piece of a shared buffer; reading by position 20,000 times went from 21 s to nothing measurable

- **Status:** kept (Opus). Stage T1 of
  [file-io-and-text.md](../proposals/file-io-and-text.md#6-staging) (D3587).
- **Problem, from the design's probes and the source.** A text at run time
  was one `Rc<str>`, positions counted in characters, so every read by
  position walked from the start. `Text.get` had no native and ran its
  definition (`text.toList.get i`, building the whole list); `take`, `drop`
  and `uncons` walked and copied the rest; `length` counted. Each loop over
  a text by position was quadratic (the design's table, §1.2).
- **Change.** `Value::Text` holds `crate::text::Text`: an `Rc` of a buffer
  at one fixed width (ASCII bytes, two-byte or four-byte units: PEP 393's
  layout, the design's suggested start) plus a `u32` start and length, in
  characters, so a value is still three words. `get`, `take`, `drop`,
  `slice`, `uncons` and `length` are arithmetic on the two numbers. Every
  buffer is made at its narrowest width; ASCII buffers are borrowed as
  `str` for printing, `contains` and number parsing, and other texts are
  encoded for those (they were O(n) already). New natives: `Text.get`, and
  the new `Text.slice`, `getOr`, `getLt` and `concat`.
- **Why results stay the same.** Positions in the buffer are the positions
  of `Text.toList`, so each native is bounds arithmetic on its definition;
  equality and order compare characters (same-width pieces as slices,
  whose order is scalar order). `Text.repeat` is still charged a step per
  UTF-8 byte. Checked by the three tiers of §4.4: unit tests of every text
  of up to three awkward characters stored three ways (own buffer, piece of
  a two-byte and of a four-byte buffer) at every pair of positions;
  differential cases against the reference evaluator for the same texts
  through every operation, every pair compared and joined across widths,
  and random texts up to 1,600 characters cut by chains of slices (machine
  and native code); and a million characters read four ways on the machine.
  No proof, hash or existing definition changed (the pinned-hash and
  hash-stability tests; the prelude snapshot gained only new names).
- **Measured** (release CLI, one run each, load 4-9; `stitchwort run`
  includes about 0.30 s to check and start; text `"abcdefghij"` repeated,
  or with `→` for "wide"; the probe is the design's, Appendix A):

  | Loop, on a text of n characters | before | after, machine | after, `--native` |
  |---|---|---|---|
  | `text.get i` for every i, n = 20,000 | 21.2 s | 0.30 s | 0.31 s |
  | the same, n = 1,000,000 (ASCII / wide) | (quadratic) | 0.42 / 0.42 s | 0.35 / 0.36 s |
  | `drop i`, `take 5` at every i, n = 100,000 | 4.0 s | 0.31 s | 0.32 s |
  | the same, n = 1,000,000 | | 0.43 s | 0.38 s |
  | `length`, n times, n = 100,000 / 1,000,000 | 0.73 s / | 0.35 s (10^6) | 0.32 s (10^6) |
  | `uncons` until empty, n = 200,000 / 1,000,000 | 1.16 s / | 0.43 s (10^6) | 0.36 s (10^6) |

  Built executables, n = 1,000,000 (no start-up check): `get` 0.06 s
  native, 0.14 s machine; slices 0.06 s and 0.12 s.
- **The copy threshold.** A piece of at most 32 characters of a buffer of
  1,024 or more is copied, at its narrowest width, so a token doesn't keep
  a large source alive and cutting stays O(1) (the copy is bounded).
  Measured cost: 3,000,000 slices of 32 characters (copied) 0.60 s against
  33 (shared) 0.44 s, native: about 50 ns more a slice.
- **Rejected or not done.** UTF-8 with an ASCII flag and a lazily built
  index: less memory but a walk of up to the index's stride per read and
  more trusted code, on exactly the non-ASCII source a formatter reads.
  Four bytes a character always: simplest, four times the memory for ASCII.
  `Text.skipWhile`: not added; a lexer loop on `get` costs about 50-120 ns a
  character on these numbers, so one native call per character is cheap
  enough. In-place `++` is T2; JS natives T3 (`run --js` runs the new
  definitions). The benchmark and `bench:aoc` were not run in the lane
  (lane test budget): the step counts of programs that call `Text.get`
  drop, as `get` is one native step now.
- **Links.** SW-3337; [file-io-and-text.md](../proposals/file-io-and-text.md) §4.

## 14 Nov 2026

### SW-3280: strict marks and the checking builder (parser T1); the lossless tree 7-9% faster, 16 bytes more stack a level

- **Status:** kept (Opus). Stage T1 of
  [parser-end-state.md](../proposals/parser-end-state.md#8-stages)
  (D3600). A correctness change, not speed work: measured because the
  design estimated what it would cost in nesting depth and save in time.
- **Change.** Each parsing function keeps its start as a token index and
  records one mark when it finishes; operators no longer read their left
  operand's start back from the marks, and the `open` stack is gone. The
  tree's builder takes the marks in finishing order and nests them in two
  linear passes, with no sort (lifted from
  [parser-marks-or-nodes.md](../proposals/parser-marks-or-nodes.md#the-builder)),
  refusing marks that don't nest.
- **Why results stay the same.** `dev tree --print` over every tracked
  `.sw` file (2,994) is identical before and after except three files where
  the old tree lost a finished node (two recovered definitions' first arm,
  and attributes with nothing after them); over 11,976 broken copies of
  them, the only other difference is a pipe whose old start was a guess
  for an absent operand. Hashes are computed from the compiler's tree.
- **Measured** (release CLI, `dev tree --time`, `nice -n 15`, load 5-7;
  before is `main` at `8a30cd52c`; std best of 9, twice each, the rest
  best of 5):

  | | before | after |
  |---|---|---|
  | std, the lossless tree alone | 50.8, 50.9 ms | 47.7, 46.4 ms |
  | std, parse and lower | 75.2, 75.8 ms | 72.1, 69.5 ms |
  | std, `aoc/src`, `games`, `examples`: the lossless tree alone | 151.3 ms | 143.0 ms |
  | the same, parse and lower | 222.7 ms | 215.2 ms |

  About 4 ms off std, as SW-3276's prototype predicted (13.6 against about
  39 ns a node for the builder).
- **Stack** (deepest nesting `dev tree` parses, in the parser's 24 MiB, by
  bisection to 8 levels): `(((…)))`, `f (f (…))` and `(1 + (1 + …))`
  19,414 → 19,175 (1,296 → 1,312 bytes a level), lists 16,209 → 16,047,
  lambdas 16,552 → 16,381; an `else if` chain is not limited (past
  40,000) before or after. The design estimated up to 112 bytes a level
  (8%); keeping starts as values cost 16 (1.2%).
- **Not done.** The benchmark (its deep-input rows' allocation counts may
  move: the `open` stack's growth is gone, `logic_chain` still allocates
  two small vectors) is the verifier's to run.
- **Links.** SW-3280; [parser-end-state.md](../proposals/parser-end-state.md),
  [parser-marks-or-nodes.md](../proposals/parser-marks-or-nodes.md).

### SW-3180: stack frames left after SW-3172 (CLI dispatch, inferring applications, renaming)

- **Status:** kept (Opus lane). Robustness on deep input, not speed: the
  same checks, steps and hashes, with less native stack per level.
- **How measured.** Frame sizes from the release binary's arm64 prologues
  (saved registers, `sub sp`, and the probe loop's `sub x9, sp` for
  frames past a page). The deepest point of `check --no-cache
  Aoc.Year2021.Day06.Proofs` from a build with `STITCHWORT_STACK_PROBE`
  and a temporary patch that kept a backtrace at each new deepest
  position; that backtrace times the frame sizes says which frames make
  up the peak. All measured.
- **Changes and frames** (bytes, before → after):
  - The CLI's `run` 21,664 → 592: every command's function had been
    inlined into it. `check`'s own frame is now 10,560. Not a crash risk
    before: `Budget::start` takes the stack floor from where an operation
    starts, with a quarter of the 64 MiB thread in reserve, so frames
    above it never count against the guard.
  - `infer_value` 2,592 → 400 (+ `infer_call` 464), `infer_app_with` 1,168
    → 784, `fallback_inferred` 1,136 → 640: an inferred application's
    level, 4,896 → 2,288. The rarer arms are out of line.
  - `rename_other` 1,328 → 832 (binders through `rename_under`, 224);
    `rename_in` unchanged at 912.
  - `whole_test` returns before allocating its work list unless the
    expression is an `if`, `let`, `match` or brackets.
- **Day 6's peak** (whole thread, CLI frames included): 179,200 →
  171,120 bytes. The elaborator's frames along it: 173.7 → 165.6 KiB.
  The peak is checking with propagation (`check_value`, `Propagation::apply`,
  `apply_args_postponing`, about 0.8 KiB each, 16-19 levels) over eight
  levels of unification; renaming is 6 KiB of it.
- **Nesting thresholds** (`nesting::*`, levels before E-RESOURCE under
  the default guard), release before → after: long_appends 349 → 393,
  nested_functions_and_function_types 367 → 477; unchanged:
  nested_applications 296, nested_parentheses 404, long_sums 844,
  long_blocks 477, long_pattern_blocks 337. Debug: long_appends 23 → 39,
  nested_functions_and_function_types 31 → 67; the others unchanged (40,
  55, 60, 59, 30).
- **Tried and dropped.** `rename_call` out of line: `rename_in` 912 →
  704, but a call's argument then costs 336 more, so the call path, the
  one deep values take, got longer. `unify::run` out of line, to keep
  `run_tasks` out of `unify_shapes`: 1,104 → 1,088, no gain.
- **Not done.** `run_tasks` (848) and `unify_shapes` (1,104) are 22 KiB of
  Day 6's peak over eight levels; their frames hold what the rules by
  shape need, and shrinking them further would mean comparing spines in
  a loop (the ticket's note).
- **Links.** SW-3180, SW-3172, SW-3178, SW-3181.

### SW-3221: List.inRangeReads re-proved; every import of List checks ~840,000 fewer steps

- **Status:** kept (Sonnet investigation, orchestrator's call under D3447).
- **Problem.** stitchwort-bench on 14 Nov showed the seven `check-closed-*`
  rows at 2.09M steps against the 11 Nov baseline's 1.10M (time 99 → 259 ms
  under load). The programs are three lines; changing the list size from
  200,000 to 20 left the steps identical, so the cost was checking std's
  `List` declarations at `import Std (List, Nat)`, not evaluation.
- **Evidence.** Bisect over first-parent commits: 1.23M before the SW-3067
  merge (`c32a7f37c`), 2.07M after. Reverting SW-3067's std files one at a
  time isolated `List.inRangeReads` in `std/List/Toolkit.sw`, proved
  `{ forward = h => omega, backward = b => omega }`: about 860,000 steps.
- **Change.** The proof is `Bool.andReads (from <= x) (x < until)`.
- **Why results stay the same.** Same statement; only the proof term
  changed (the prelude hash snapshot's lines for `inRangeReads`,
  `inRangeReadsFalse` and its `%match1`).
- **Measured.** `check-closed-*`: 2.09M → about 1.25M steps (baseline
  1.10M). The remaining ~14% is std growth between 11 and 13 Nov, not
  chased; the baseline is to be re-recorded after L6 (SW-3213).
- **Follow-up.** SW-3223: a merge-time guard on std's import cost.
- **Links.** SW-3221, SW-3067.
### SW-3213: the parser builds only marks; parsing 1.30x the old parser's time, from 1.57x

- **Status:** done (Opus). Lane L6 of
  [syntax-tree-lowering.md](../proposals/syntax-tree-lowering.md#6-performance):
  step 4, the parser's direct construction of the compiler's tree deleted.
- **Problem.** Since L5 (below) every parse built the compiler's tree twice:
  once by the parser, thrown away, and once by the lowering.
- **Change.** The parser's functions return `Result<()>` (or a small value
  a caller needs, such as a definition's kind), and it records only marks.
  Its decisions that looked at a value just built now look at the marks and
  tokens (an absurd pattern, a block ending in a `let`, a `()` call after a
  name, a membership's operator). Checks on meaning moved to the lowering
  (a parameter named twice, an or-pattern that binds, an absurd arm with a
  condition). Messages that quote a construct's span as the compiler's tree
  has it lower that construct when the message is made
  (`Parser::lowered`). The oracle and `dev tree --lower` are gone.
- **Why results stay the same.** Before deleting anything, the oracle
  compared the two routes over 20,000 fuzz-generated programs (4 seeds):
  215,344 declarations and 48,648 expressions, 0 differences in modules,
  diagnostics or expressions. Then a fingerprint of every result (module,
  diagnostics, lossless tree, and each line parsed as an expression) over
  the repo's 2,983 files and those 20,000 programs, before and after: 15
  differ. 14 differ only in the lossless tree: a declaration whose error is
  now the lowering's is a whole `Def` node, not an `Error` one. One fuzz
  program (an import after a declaration with a meaning error) now also
  reports "imports go at the top of the file", which is true of it. The
  hash and reject snapshots are unchanged.
- **Measured** (release CLI, `dev tree --time 5`, best of 5, `nice -n 15`,
  load average 3-5; two runs agreed within 0.3 ms):

  | | the old parser alone (before L5) | L5, through the lowering | L6, through the lowering | L6, the lossless tree alone |
  |---|---|---|---|---|
  | std, 2.12 MB | 53.2 ms | 83.5 ms (1.57x) | 69.0 ms (1.30x) | 46.4 ms |
  | std, `aoc/src`, `games`, `examples`, 6.88 MB | 161.2 ms | 251.6 ms (1.56x) | 209.9 ms (1.30x) | 142.2 ms |

  The design estimated 1.1-1.3x for the end state. Building the lossless
  tree now costs less than the old parser alone did (46.4 against
  53.2 ms); the lowering is the rest.
- **Bench** (stitchwort-bench on `main` after this merge, against the
  11 Nov baseline). The deep-input rows did not come back down:
  check-nested-parens (12,000 nested brackets) allocations 136 → 220
  (L5: 225), peak heap 2.0 → 5.3 MB (L5: 5.3); check-nested-apps peak heap
  1.2 → 1.9 MB; check-number-huge and check-number-pattern peak heap
  5 → 6 kB, check-text-literal allocations 155 → 178, text-literal-walk
  peak heap +30% of 3 kB. Holding both the lossless tree and the
  compiler's tree is inherent to the design, and on these pathological
  inputs it dominates. Accepted (orchestrator's call: speed work is paused,
  D3465; parse time is within the estimate); the baseline is re-recorded
  (counts only). check-long-sum and check-nested-apps steps fell 23%.
  The check-closed-* rows' +14% steps is std growth (SW-3221's entry).
- **Stack.** Without trees in its frames the parser nests about three
  times as deeply as before in the same stack, deeper than the lowering
  can follow for some shapes (at the parser's deepest, `(.f (.f …))` needed
  1.2 times the stack to lower in release, 1.55 in debug). The parser now
  takes half the stack and the lowering all of it
  (`parser::parser_limit`), so what parses lowers: the release CLI parses
  18,000 nested brackets (12,740 in October), and 2,000 nested `f (`
  check.

### SW-3212: parsing goes through the lowering, 1.57x slower until L6 (accepted regression)

- **Status:** accepted, temporary regression (Opus). Step 3's switch, lane
  L5 of [syntax-tree-lowering.md](../proposals/syntax-tree-lowering.md#6-performance).
- **Problem.** The compiler's tree is now built from the lossless tree by the
  lowering (`crates/syntax/src/lower/`), but until L6 removes the parser's
  direct construction, every public parse function (`parse_module*`,
  `parse_expression*`, `parse_module_and_tree`, `parse_namespace_line`)
  does three jobs: the parser builds the compiler's tree (thrown away) and
  the marks, the tree builder builds the lossless tree (with trivia), and
  the lowering builds the compiler's tree again.
- **Why results stay the same.** The two routes are compared exactly, as
  `Debug` text with spans plus the diagnostics, by `stitchwort dev tree
  --lower` (`lower::oracle`; both removed in L6, SW-3213, below): over all 2,983 `.sw` files in the repo,
  30,713 declarations and 34,376 one-line bodies and types parsed as
  expressions, 0 differences and 0 not lowered. The hash snapshots (`binary(library) &
  test(/hash_stability/)`) are unchanged.
- **Measured** (release CLI, `dev tree --time 5`, best of 5, `nice -n 15`,
  load average 3-4; two runs agreed within 0.1 ms):

  | | the parser alone (before) | with the lossless tree | through the lowering (after) |
  |---|---|---|---|
  | std, 2.12 MB | 54.1 ms | 63.4 ms | 85.0 ms (1.57x) |
  | std, `aoc/src`, `games`, `examples`, 6.88 MB | 163.9 ms | 191.4 ms | 256.3 ms (1.56x) |

  The design estimated 1.3-1.5x; the lowering itself is about 21 ms of
  std's 85. A `check` that loads std parses it once (`library.rs`), so a
  trivial check is about 30 ms slower [estimated from the table].
- **Bench** (on `main` after this merge, against the 11 Nov baseline):
  check-nested-parens allocations 136 → 225 (+65%), peak heap 2.0 →
  5.3 MB; check-nested-apps peak heap 1.2 → 1.9 MB; smaller rises on
  check-number-huge, check-number-pattern, check-text-literal and
  text-literal-walk. (The check-closed-* rows' doubled steps in the same
  run were SW-3067's std proof, not this change: see SW-3221.) For what
  L6 left, see its entry.
- **Not optimised.** Speed work is paused (D3465) and most of the cost goes
  with L6, which deletes the parser's own construction (end state about
  1.1-1.3x, [estimated] in the design). If trivia proves a noticeable part
  then, the compiler's route can build the tree without comments.
- **Stack.** The lowering takes the parser's stack limit and reports its
  `E-RESOURCE` if it runs out. Its frames per level of nesting are 5-43% of
  the parser's in release (measured per shape, `(` to `(.f `), after making
  the application and method-section path out of line and marking
  `function_type` and `effect` `#[inline(never)]`: inlined into
  `node_expr`, they had grown it from 96 to 816 bytes, so nested sections
  ran out before the parser did. The test
  `deep_nesting_lowers_within_the_parsers_stack` lowers each shape's
  deepest parse with a third of the stack to spare.

## 10 Nov 2026

### SW-2609: `ignorable_arguments` profiled in real proofs: not a hotspot (no change)

- **Problem.** SW-2606's profile of a soundness-fuzzer mutant (a bare
  `cases` in place of a proof, 64 contexts with huge hypotheses) found
  `ignorable_arguments` (`crates/elab/src/check.rs`), which reads back the goal
  and every hypothesis type at each `auto` argument, taking most of the CPU.
  The question was whether it costs anything in unmutated proofs.
- **Method** (measured). Release build (non-incremental), `stitchwort check
  --no-cache` of eight AoC proof namespaces picked by how often they use
  `cases` (Day16 `Sound.sw` most), sampled with macOS `sample` at 1 ms;
  inclusive samples of the checking thread, outermost frame only.
- **Result.** `ignorable_arguments` is 0.2% to 1.9% of the checking thread:
  Aoc.Year2021.Day16.Proofs 69 of 7,329 samples (0.9%, 12.2 s wall),
  Aoc.Common.Proofs 67 / 4,161 (1.6%, 5.7 s), Aoc.Year2021.Day05.Proofs
  77 / 4,125 (1.9%, 5.3 s), Aoc.Year2024.Day04.Proofs 7 / 3,372 (0.2%,
  4.3 s), Aoc.Year2024.Day24.Proofs 68 / 5,046 (1.3%), Aoc.Year2024.Day06.Proofs
  67 / 4,708 (1.4%), Aoc.Year2024.Day15.Proofs 84 / 5,441 (1.5%),
  Aoc.Year2021.Day18.Proofs 11 / 1,373 (0.8%). `cases` itself (all of
  `elab::cases`) is under 1% except Day04 (329, 10%). Most of the calls come
  from ordinary implicit `auto` arguments, not from `cases`.
- **Decision.** Not changed: at most about 2% to win, and the mutant case it
  was found in is already stopped by SW-2606's `E-CASES-BUDGET`. If it is
  ever worth doing, the cheap form is to cache the hypotheses' mention marks
  per context, reused while `cx.types` is unchanged (a case split refines
  earlier types, so the key must be the types, not the level), so each
  argument reads back only the goal.
### SW-2607: native compile time of nested `if`s is linear in instructions; no change (dropped)

- **Status:** measured, no code change. Sonnet.
- **Question.** SW-2579 found nested `if`s making the IR's value count grow
  faster than linearly (2.8k values at 1 `if`, 44k at 12, 77k at 20) and
  guessed that every register was carried into every join. Is native
  compile time a cost, and would passing only live registers to joins cut it?
- **Measured** (release CLI, `build --native --verbose`, Mac, the "compiled
  ... in N ms" figure; the programs are SW-2579's `nested_ifs`):

  | nesting | 1 | 4 | 8 | 12 | 16 | 20 | 24 |
  |---|---|---|---|---|---|---|---|
  | native compile, ms | 12.5 | 20.7 | 40.2 | 66.0 | 54.6 | 67.9 | 85.2 |

  Past about 12 levels a body is compiled in parts (SW-2557), so the time
  stops climbing steeply. At depth 20 it is 68 ms, under the 100 ms bar.
- **Real programs.** AoC 2024 day 15: 322 bodies, 477 ms of native
  compile of a 1.18 s `build --native`; day 24: 332 bodies, 465 ms; 2024
  day 21: 246 ms; 2021 day 18: 250 ms. So native compile is a visible share
  of a build, but it is not the nested `if`s. With a temporary timer around
  `define_function`: Cranelift's `define_function` is 89% of it (426 ms of
  477), at about 2 us an instruction in the real days (215,000 instructions)
  and in the depth-12 and depth-20 programs alike. Block parameters are
  27,000 of day 15's 315,000 values (9%); the depth-12 body has 5,766 of
  104,775. The rest of the value count is not live data: Cranelift's SSA
  builder creates a parameter for every variable at every join, then removes
  the redundant ones, leaving the value as an alias in the table. So the
  growth in values is dead entries, not extra work for the compiler:
  time follows instructions and blocks, which grow linearly with nesting.
- **Why no change.** Passing only live registers would remove at most the
  9% of values that are block parameters, and the redundant ones are already
  removed by the builder; no measurable gain on compile time, and it would
  touch every join in the lowering. Dropped. Any compile-time gain in real
  programs lies in the instruction count per body (the largest bodies,
  `lambda #34` of day 15 at 13,000 values and 17 ms, and `Warehouse.move`'s
  match), not in the joins.

### SW-2578: bench baseline re-recorded after 9 Nov's runtime work (four flagged regressions explained, accepted)

- **Problem.** The daily and full tiers flagged `run-machine-calls`
  allocations 247 to 441, `run-machine-loop` allocations 205 to 332 and
  peak heap 4 to 5 kB, `run-machine-aoc-2021-15-part1` peak heap 5.1 to 10.3
  MB, and `check-number-columns` steps 669,003 to 755,301 (+12.9%), while
  gains of up to -77% machine instructions weren't in the baseline. No code
  changed: the baseline was re-recorded (`--update`, release build, 10 Nov;
  `examples` and `extract-js` inputs changed too, 1498 to 1542 files and 56
  to 57).
- **Method** (measured). Bench of the two `run-machine` programs at chosen
  commits, in a scratch worktree, release build, counts only; the same for
  `check-number-columns` and `run-machine-aoc-2021-15`. Counts are
  deterministic, so one run each is exact.
- **`run-machine-calls`/`-loop` allocations: borrow inference (SW-2565 B1,
  `e687be8bf`), a per-run constant.** Calls 276 to 441 (+165), loop 214 to
  332 (+118) at that commit alone; nothing else moved by more than a few
  allocations. The benchmarks' counted region is `run_main_on`, which builds
  the image, and B1's `borrow::apply` (inference over every reachable body,
  a state vector and a pending map per body per pass, then the rewrite and
  check) now runs in it. The cost grows with the number of bodies in the
  image, not with iterations: the programs run 200,000 outer calls and 4
  million tail calls, and a total of 441 or 332 allocations can't scale with
  either.
  The few smaller steps before it are also constants: calls 247 to 255
  (8 Nov, before `3de6c1834`), +19 with SW-2405's sum loops (`96bf4836a`:
  the program's `1 + down n` becomes a loop, so machine instructions fell
  12.6% and peak heap 10 to 6 kB in the same step), +2 with SW-2531's inlining
  (`748dc58a3`). Loop 205 to 212 is also before 9 Nov. Not removed: 100 to
  170 allocations once per run is under 0.001% of a typical run's
  allocations (AoC days: 1 to 10 million) and well under a
  millisecond, and trimming them means restructuring B1's analysis (reusing
  `forward`'s buffers across passes) for no measurable gain. Accepted.
- **`run-machine-loop` peak heap 3.8 to 5.2 kB.** The inference's working
  set (the same constant, at its peak), nothing a run keeps. Accepted.
- **`run-machine-aoc-2021-15-part1` peak heap 5.1 to 10.3 MB: SW-2396
  (`3496aee5f`), intended.** `Graph.distances (index := ...)` keeps the
  costs in arrays: 5.3 to 9.6 MB at that merge, with allocations -44% and
  machine instructions -71% (54.0 M to 22.5 M). The cell cache (SW-2363) was
  the suspect and is not the cause: with `cell_cache::ENABLED` false the
  peak is unchanged at 10.3 MB. Accepted: a dense table is the point of
  the change.
- **`check-number-columns` steps 669,003 to 755,301: SW-2481 (merge
  `11ed0d905`), intended.** Case refinement now rebuilds substituted values
  keeping sharing and charges the steps for the rebuild. The lane's first
  version ran 959,829 steps and 1,575,835 allocations here; its review fixes
  (`e8fbef207`: keep unchanged calls, share spines, charge steps) cut that
  to 755,301 steps and 1,170,115 allocations (allocations +1.0% against the
  old baseline). The rest is the charge, which is the budget doing its job
  (a 256-arm Fin table went 86 s to 12 s, and a 200-arm unknown bound from
  out of memory to 15 s). `check-number-dependent` rose 6.6% in the same
  merge, under the threshold. Accepted.
- **Baseline changes** (new / old): `run-machine-calls` allocations 441 /
  247, peak 7 kB / 10 kB, instructions 26.8 M / 30.2 M; `run-machine-loop`
  allocations 332 / 205, peak 5 kB / 4 kB; `run-machine-set` allocations
  213,575 / 1,719,446 (-87.6%), instructions -12.3%; `aoc-2020-19`
  allocations -47.8%, instructions -20.6%; `aoc-2021-11` allocations
  -67.1%, instructions 173.4 M / 567.2 M (-69.4%); `aoc-2024-09`
  allocations -64.0%, instructions -23.1%; `aoc-2021-15-part1`
  allocations 1.30 M / 4.38 M (-70.3%), instructions 17.8 M / 78.7 M
  (-77.3%), peak 10.3 / 5.1 MB; `check-number-columns` steps as above; the
  new `examples` and `extract-js` fingerprints. Times (`time_ms`) in this
  file were recorded while other lanes were running tests, so they are
  rougher than usual (they are only compared by hand); re-record on a quiet
  machine when timing matters.

### SW-2572: `*` on a long run of `Succ`s around an unknown is linear, not quadratic

- **Cause** (profiled with macOS `sample` on the effect fuzzer's seed
  1794200310, the program shrunk by hand). All the time was in the
  elaborator's obligations loop evaluating `if v % 2 == 0`, inside
  `native::as_nat_with` forcing calls that were already unfolded
  (`force_now`, `Unfolding::get`, `Value::clone`). `(x + k) % 2` is
  `(x + k) - ((x + k) / 2) * 2`; the quotient is `k / 2` `Succ`s around a
  stuck division step, and `*` recurses on its left side one `Succ` at a
  time. At each step `native::run` walked the rest of the chain to see
  whether it was a number before falling back to the case tree: quadratic
  in `k`. The fuzzer's constants are near a million.
- **Change** (`crates/core/src/native.rs`; the evaluators' shared natives, so
  the kernel computes this way too; docs/core.md updated). (1) `Nat.mul`'s
  shortcut for unknowns: `(k + m) * n` for a number `n` is
  `k·n + m * n` in one step, stuck on `m`, which is what `k` steps of the
  definition give. (2) `native::run` forces every number argument's head
  first and stops when one is plainly no number, before walking a `Succ`
  chain in another, so `(k + m) * y` with `y` unknown doesn't walk the chain
  at each of the case tree's steps. Equal values are unchanged; a value
  stuck under `*` keeps its argument unforced, as the case tree does.
- **Measured** (release `stitchwort check --no-cache`, user time, machine
  shared with other lanes). `if (x + 16000) % 2 == 0 …` 10.1 s to 0.46 s;
  `((x + 16000) / 2) * 2` 11.6 s to 0.47 s; `((x + 16000) / 2) * y` 9.2 s
  to 0.56 s; the fuzzer's `let a := if (x + 16000) % 2 == 0 then 4 else 4;
  if a % 2 == 0 …` 16.9 s to 0.70 s. Seed 1794200310's module: over 10 min
  (its slow program alone over 20 s, stopped) to 4.3 s; seeds 1794200346,
  1794201674, 1794200163 and 43: 1.0 to 1.5 s each. The fuzzer's 200
  batches from 1794200000 (three of the slow seeds among them): 51 s, none
  out of resources. What's left grows
  linearly, about 13 µs a unit of `k` (`(x + 500000) % 2` forced fully
  takes 7 s): `Nat.divFuel` builds the quotient one `Succ` a step, as its
  definition does (see "Not done").
- **Not done.** A `Nat.divFuel` shortcut for unknowns (take `d` off `n`
  `q` times at once) would remove the linear part; it would be a new kernel
  shortcut with its own proof obligations, so it's proposed as a follow-up,
  not done here.
### SW-2579: native frame bounds from Cranelift's frame layout (x86-64 frames of 4 KB were put at 2 MB)

- **Status:** on branch `lane/SW-2579`. Opus.
- **Problem.** On Overmind (x86-64), five effect-fuzz batches were refused
  by native code: a lambda of about 20 nested `if`s had a "frame" of
  1.1-2.2 MB, and 2,000,000 frames of that pass the 64 GiB cap. Under
  `run --native` the same bound would not refuse but cut the frame limit
  to 30,000-57,000 frames (`native_frame_limit`).
- **Cause.** Not the frames: the measurement. `frames::frame_bound` read
  the frame from the prologue, and on x86-64 a frame of a page or more
  starts with stack probes, which the reader didn't know, so it took the
  IR fallback (stack slots plus 16 bytes for every SSA value). Nested
  `if`s make many values (each bytecode register is three variables, and
  each join block takes them as parameters: 77,000 values at 20 ifs), so
  the fallback grew with values while the real frame grew by about 160
  bytes an `if`. On aarch64 the reader used the unwind pseudo-instructions
  and was right, so the Mac never saw it.
- **Change.** The bound is Cranelift's own frame layout,
  `MachBufferFinalized::frame_layout().frame_to_fp_offset` plus the saved
  frame pointer and return address, on both architectures; the prologue
  readers are gone. The generated code is unchanged. On aarch64 the bound
  is the same except where a tail call to a wider callee grew the frame:
  the reader counted that growth twice (in `StackAlloc` and in the
  arguments term), so stubs' bounds drop by up to 48 bytes.
- **Measured** (widest body's bound in bytes; x86-64 compiled from the same
  IR by a cross-compiling ISA on the Mac; "before" on aarch64 equals after):

  | program | x86-64 before | x86-64 after | aarch64 |
  |---|---|---|---|
  | 1 nested if | 752 | 752 | 752 |
  | 4 | 944 | 944 | 944 |
  | 8 | 1,136 | 1,136 | 1,152 |
  | 12 | 1,328 | 1,328 | 1,344 |
  | 16 | 2,880 | 2,880 | 2,640 |
  | 20 | 3,520 | 3,520 | 3,136 |
  | 24 (heavier branches, the regression test) | 1,802,480 | 4,672 | 4,112 |
  | 28 (heavier) | 2,376,672 | 5,424 | 5,024 |
  | fuzz seed 1794200320 | 1,331,136 | 4,192 | 3,712 |
  | fuzz seed 1794201291 | 1,731,904 | 4,176 | 3,952 |
  | fuzz seed 1794201473 | 1,187,616 | 4,672 | 4,288 |
  | fuzz seed 1794300165 | 2,198,864 | 4,208 | 3,872 |
  | fuzz seed 1794301295 | 2,092,160 | 6,080 | 4,928 |

  The real frame grows linearly with nesting; past about 40 `if`s a body
  is compiled in parts (SW-2557) and the frame falls to about 1 KB.
  `task native:bench` (macOS, load average 12-18, best of 3, wall):
  set_nat 1.216 s, set_keys 0.310, micro_call 0.242, micro_tail 0.262,
  closures 0.336, effects 0.884; geomean 0.438 s. No earlier entry has
  these numbers to compare with; the code is the same, so no change is
  expected **[estimated]**.
- **Fuzzer.** A native refusal stays a failure, not a skip: generated
  programs' frames are a few KB, far from the 34 KB at which 2,000,000
  frames would pass the cap, so a refusal is a bug in native code, as
  here.

## 9 Nov 2026

### SW-2559: the cell cache's room is exact, so `full` doesn't walk

- **Cause.** `CellCache::full` recounted the held bytes by walking every
  cached block (a pointer chase over up to 64 MB) whenever the room ran
  out, because a take didn't give room back. Overmind (Linux, job 41):
  15% of cycles in binary-trees, 4.4% in rbmap after SW-2511 (LLC load
  misses 0.55 M to 3.8 M).
- **Change.** Native code's cache take adds the block's bytes back to
  `room` (load, add, store on the take's hit path, `n1.rs` `cached_cell`),
  so `room` is exactly `CAP` less the bytes cached. A full cache is then
  just a failed comparison: `full` frees the cell and walks nothing; the
  cut to half the cap is gone.
- **Measured (macOS, instructions, median of 3).** binary-trees +0.34%,
  rbmap +0.25%, rbmap-ck +0.21%, memory-game +0.31%, mapops -0.01%
  (the extra take work; no walk to save on this machine's runs). Wall
  time, best of 10, machine loaded by other lanes (so noisy, +-10%):
  binary-trees 1.37 s to 1.19 s, rbmap 1.54 to 1.35, rbmap-ck 0.86 to 0.82,
  memory-game 1.88 to 1.95, mapops 0.87 to 1.01. The time effect is the
  cache misses, which Overmind's counters should confirm.
- **Rejected.** (b) per-arity counts or a bound: still a walk or more
  state on the free path, for no gain over an exact count. (c) cutting
  lists at a counted point: needs the same walk to find the point, and
  throws away blocks the program will want again. Keeping the recount but
  rarer (cutting deeper) was not tried: the exact count removes the cause.
### SW-2565: borrowed parameters, stage B1 (mapops -6.4%, memory-game -19.3%, AoC geomean -2.3%)

- **Status:** on branch `lane/SW-2565`. Opus. D3441 (build it), D3442 (the machine checks
  borrows), D3443 (step and frame counts unchanged); O6 dropped (orchestrator's call from B0).
- **Problem.** A read-only walk over a structure the program keeps (a `Map` lookup, a list
  summed twice) incremented and decremented every node it passed: the caller's copy of the
  argument, then each field taken from a shared cell.
- **Change.** An inference over each global's bytecode (`crates/rt/src/borrow.rs`) marks the
  parameters a function only reads as borrowed; callers lend them (no count), and a rewrite
  makes each lent value's life explicit (`Peek`, `Lend`, `Forget`, `Own`), checked at compile
  time. Native code copies lent words with no counting; the machine keeps checked, untraced
  clones. Details and rules: docs/proposals/borrow-inference.md §12.
- **Measured** (`task bench:instructions --runs 3` against main at fdde41179, after the review's
  fixes and the rebase onto SW-2559): mapops -6.40%, memory-game -19.31%, expressions -3.10%,
  disk -2.42%, rbmap-ck -2.13%, dijkstra -1.49%, rbmap -0.26%, binary-trees +0.01%; geomean
  -4.59%. `task bench:aoc`: geomean -2.32% over 56 days, 11 days over 3% (2021/17 -11.7%,
  2024/06 -11.3%, 2020/08 -5.0%), none worse (worst 2021/07 -0.05%). Before the rebase, against
  d5bd2f09d: geomean -3.77%, AoC -0.96%, 2021/01 +1.16%. Peak memory unchanged on all eight
  programs (within 0.1 MB, measured before the rebase).
- **Rejected along the way** (measured, one run each; geomean of the eight):
  - The note's rules plus *merge*, without *fresh*: binary-trees +83% (its fresh tree, lent,
    was dropped whole by the runtime instead of freed into the cell cache as walked); +4.49%.
  - Plus *fresh*, with O1-O3 owning as written: expressions +1.30%; -3.52%.
  - O1-O3 owning only when some caller hands over an owned value at its last use: expressions
    +1.27%; -3.58%.
  - Any owned value handed over at its last use owning the parameter: mapops only -1.75% (the
    lookup walk's node, a field of a live tree, counted as handed over); -3.11%.
  - Fields of a fresh value counted as fresh through `Unpack`: rbmap-ck +1.65%, expressions
    +1.42%; -3.18%.
  - Kept: the last but one, except that a copy or a field of a value that stays live doesn't
    count as handed over (*fed*); -3.77% (3 runs, before the rebase).
- **Not done.** B2 (owned copies for O7/O8), B3 (lent reads of owned values), the JS backend.

### SW-2471: native recursion limit 16 million frames (const-fold depth 23 runs)

- **Status:** on branch `lane/SW-2471`. Sonnet. D3450 (Matt, 9 Nov 2026: limits may differ by
  runner).
- **Problem.** The frame limit was a fixed 2,000,000, shared by the machine and native code, so
  `bench/compare/const-fold` stopped with `E-RESOURCE` at depth 21 where Lean's original runs
  depth 23 on a 4 GB stack, and ran at depth 20 in the comparison.
- **Change.** Native code has its own ceiling, `Limits::native_frames` (16,000,000), and a run
  enforces `min(ceiling, (64 GiB cap - rooms) / widest frame - 1)`
  (`native_abi::native_frame_limit`, `Limits::for_native`). The machine keeps 2,000,000. The
  native stack was already mapped lazily, and the limit is a runtime value the frame check
  compares against, so the generated code is unchanged. A program with wide frames is no longer
  refused: it gets the most frames the cap holds. The same program on the same build still fails
  at the same depth.
- **Measured** (release CLI, `run --native`, one run each; time wall, memory peak resident set):

  | const-fold depth | time | peak memory |
  |---|---|---|
  | 21 | 0.86 s | 1.08 GB |
  | 22 | 1.54 s | 2.06 GB |
  | 23 | 2.87 s | 4.00 GB |

  Runaway recursion (`count n = 2 * count (n - 1)` from 20,000,000, 380-byte frames): native
  fails with `E-RESOURCE` at 15,999,999 frames pending after 1.4 s with a 6.1 GB peak; the
  machine fails at 2,000,000 after 0.3 s with 0.58 GB. Instructions are unchanged **[estimated]**
  (the earlier experiment, a patch with the same limit, measured no instruction cost; this
  change did not re-measure instructions).
- **Cost.** A runaway native recursion now uses up to about 8 times the memory before failing
  (6 GB here; a program with wide frames can use more, up to the 64 GiB address space the
  limit allows, and the machine's memory then decides). The roguelike's widest frame is 4,776
  bytes, so its limit is 14.4 million.
- **Rejected.** A byte cap beside the frame limit (the earlier lane's option): not built; the
  frame counter stays exact and deterministic, and SW-2558 adds a flag to lower the ceiling.

### SW-2543: `stitchwort test --native` (tests as native code; 2021 day 15's tests 3.7x faster)

- **Status:** on branch `lane/SW-2543`, behind a flag (`test --native`); the default flips in
  N6 (docs/reviews/SW-2535-native-default-plan.md). Opus.
- **Problem.** `stitchwort test` ran every test on the machine. Native code runs AoC days 2-3x
  faster, but `test` had no native path.
- **Change.** The tests lowered together are compiled once, with each test constant a root
  (`n1::compile_roots`, an entry trampoline per root), and each test's value is computed by
  `NativeExecutor::global` as the machine's `Machine::global` computes it. A test native code
  can't run goes to the machine. Results are cached under native code's own key (not the
  machine's): its recursion limit is deeper (SW-2471), so outcomes at the limit differ.
- **Measured** (release CLI with `dev` features, best of 3 by instructions; `test X
  --verify-cache`, which reruns every test with the check cache warm, less a fully cached `test
  X`; load average 4-10):

  | Tests | Machine: instructions, wall | Native: instructions, wall | Compile (in native) |
  |---|---:|---:|---:|
  | AoC 2021 day 15 (18 tests, real input) | 85.9 G, 5.89 s | 22.3 G, 1.61 s | 259 bodies, 0.43 s |
  | AoC 2024 day 9 (32 tests, real input) | 14.1 G, 1.00 s | 8.4 G, 0.68 s | 321 bodies, 0.48 s |
  | AoC 2020 day 21 (10 tests, real input) | 10.7 G, 0.70 s | 6.6 G, 0.48 s | |
  | `examples/accept/text.sw` (58 small tests) | under 0.01 G, under 0.01 s | 0.44 G, 0.04 s | 69 bodies, 0.035 s |

  So 3.7x on a day whose tests compute a lot, about 1.5x on a typical day, where compiling is
  most of what native code spends, and 30-40 ms more on a file of small tests (the whole
  command: 2.36 G, 0.23 s -> 2.80 G, 0.27 s). Uncached (`--no-cache`, checking included) 2021 day 15 went from
  12.6-13.2 s to 8.0-8.7 s, and 2024 day 9 from 5.6-5.8 s to 5.3-5.5 s.
- **Not done.** No threshold below which small test files stay on the machine (§3.6 of the
  plan): 30-40 ms didn't seem worth a rule. Compile time is now the larger part for a typical
  day (lane J of the plan).
- **Links.** SW-2543, SW-2535.

### SW-2557: native compile time and memory on very large bodies

- **Status:** on `lane/SW-2557`, for review. Opus.
- **Problem.** `run --native` on float_paths' generated program (484 KB, one constant
  `results` that is a 20,161-element list literal) ran over 100 s and reached 17.9 GB before
  it was stopped; the machine runs it in 1.9 s at 260 MB.
- **Profile** (macOS `sample`, measured). At 250 elements: 10 s and 1.9 GB, three quarters of
  it in Cranelift's `seal_all_blocks` (`remove_block_param`), the rest in `define_function`.
  The body's Cranelift IR grew with the square of the list: 60 K, 224 K, 850 K lines at 25, 50,
  100 elements. Cause: `Gen::exit_now_untagged` (`crates/native/src/n1.rs`) writes every
  register that may hold a value to the spill slot at each error exit, and a call has three
  (`count_step`, `push_frame`, `call_result`); a list literal holds every element in its own
  register until the list is built, so each element's call wrote out all the elements before
  it, and each such use of a register variable made the SSA builder thread it through every
  block. The frame grew with the registers too (75 KB at 250 elements, over the 64 GiB stack
  cap at the 2 M frame limit). `maybe_full` would also have needed registers times
  instructions bits (about 0.7 GB at full size).
- **Change.** A body with more than 128 registers or 512 instructions keeps its registers in
  a heap register file laid out as the machine's register vector (`sw_regs_new`); an exit
  hands the whole file to `sw_unwind` and a release drops it whole (`sw_release_down`), the
  registers holding nothing being `Erased`. That alone made the IR linear but Cranelift's
  register allocator still grew faster than the function (5,000 elements: 14.5 s, 2.5 GB),
  so such a body is also compiled in parts of at most 512 instructions, each a function that
  tail-calls the next with the frame's state. Then, within such a body, exits holding nothing
  outside the registers are shared per error (5.2 s to 3.5 s at 5,000 elements) and a write
  skips dropping the old value when no earlier instruction fills the register (`first_fills`;
  IR 230 K to 170 K lines at 500 elements, little time). Part sizes of 128 and 512 measured
  the same (2.74 s, 2.80 s at 5,000 elements); 2,048 took 4.8 s.
- **Measured** (wall time and peak RSS of `run --native --no-cache`, one run each, a shared
  machine; before stopped at 6 GB):

  | program | before | after |
  |---|---|---|
  | float paths, 250 elements | 16.4 s, 1.9 GB, refused (stack over the cap) | 2.4 s, 142 MB (compile 0.40 s) |
  | 2,000 elements | stopped at 6 GB after 7.4 s | 3.4 s, 178 MB (compile 1.2 s) |
  | 20,161 elements (the repro) | stopped at 6 GB after 5.4 s | 13.7 s, 316 MB (compile 11.5 s) |

  Compile time is now linear: about 0.55 ms per element. Of what is left, Cranelift's
  register allocator is about half and its IR verifier about a quarter.
- **Normal programs unchanged.** No body of dijkstra (2021 day 15, 196 bodies) or Rogue (259)
  passes either bound (the largest have 41 registers and 168 instructions), and their machine
  code is byte for byte the same before and after (`STITCHWORT_NATIVE_DUMP`); compile times
  (0.33-0.37 s and 0.45-0.48 s before) were within the machine's noise after.
- **Links.** SW-2557; test `crates/native/tests/it/large.rs` (fails on the old code: 109 s, then
  the frame check).

### SW-2524: skipping the live heap's free at exit (dropped: under 0.3%)

- **Status:** dropped, no code merged. Sonnet.
- **Problem.** About 32-38% of `rbmap-ck`'s cycles are in `value::free` (SW-2523). The suspicion
  was that much of it tears down the heap that is still live when the process ends, which Lean
  doesn't do.
- **Change tried.** A process-wide switch (`leak_live_heap_at_exit`, set by the standalone
  executable's `main` and by `run --native`, never by the tests or the `alloc-trace` and
  `value-census` builds, and overridden by `STITCHWORT_FREE_AT_EXIT`) that `run_on` consults to
  `forget` the runner, and with it the executor's globals, constants, cell cache and tables,
  instead of dropping them. The same binary then runs both ways, so the exit share is the
  difference between the two.
- **Measured** (instructions, 3 runs, native; freeing at exit against skipping it):
  `rbmap-ck` 10.48 G -> 10.45 G (**-0.21%**), `rbmap` -0.08%, `binary-trees` -0.01%, `mapops`
  +0.03% (noise), `const-fold` -0.25%; AoC 2024/05 -0.02%, 2024/10 -0.07%. Wall time and peak
  RSS for `rbmap-ck` (1.82 s, 1.26 GB) and `binary-trees` (1.38 s) were identical to the
  hundredth of a second with the switch on or off. All under the 3% bar.
- **Why it is small** (inferred, not separately measured). What `main` returns is a unit and its locals, including `rbmap-ck`'s
  kept versions, die when `main`'s own native frame ends: those frees run inside the program, so
  they are not teardown and Lean's `main` would do them too. What is left to drop afterwards
  (globals, constants, the cell cache, the closure tables) is small.
- **Therefore** the `value::free` share in `rbmap-ck` is the program's own frees (SW-2523's cold
  child loads), not exit teardown. Skipping it would need a different change: freeing the kept
  versions would have to be dropped from the program's end of `main` itself, which is a trick that
  doesn't generalise (a program's locals dying at `main`'s end is ordinary semantics).
- **Links.** SW-2524, SW-2523; no commits kept beyond this entry.

### SW-2511: a handler's step is one dispatch closure (compiled handler dispatch, stage 1)

- **Status:** on branch `lane/SW-2511`, not yet merged (commits `52da722ff`, the dispatch, on the
  cherry-picked SW-2507 spike `10aa4bf6d`; `200f2d6d9`, the `Unpack` change). Opus.
- **Problem.** Every operation a handler answered went through two partial applications
  (`handlePlus (A.%elim c₁ … cₙ) forward`); applying one copies everything it holds, so each
  operation copied all the clauses and dropped all but one, and a fused state clause was then
  partially applied once more. Profile (SW-2493, `tick`): about a third of an operation's 5.7 K
  instructions, plus 0.47 K more for an eight-operation ability. Each handler start built a
  closure per clause and the two partial applications.
- **Change.** `crates/rt/src/dispatch.rs`: in the runtime's lowering, the step becomes one closure
  of `o, k` (and `jump, s` for a fused state handler) whose body is `handlePlus`'s and `%elim`'s
  case trees with the clauses inlined in the arms; the forward, whatever its variant, is inlined in
  the `R` arm. Named `Owner/dispatchN` in profiles.
  Second commit: an `Unpack` names the fields its arm doesn't use, so native code frees a unique
  cell inline into the cell cache instead of out of line; the dispatch had exposed this (a clause's
  unused argument), and any `match` arm that ignores a field gains from it.
- **Why results stay the same.** The rewrite is β/η on the checked term in `crates/rt` only: kernel
  terms, hashes, the elaborator and JS are untouched; the effect loop does what it did. Machine
  steps (frames entered) fall by two per operation answered (D3440). The `Unpack` change frees
  the same values in the same order. Checked by rt (66), native (70), js (14), the effect/handler
  tests (80, both runtimes' allocation traces agreeing, with rebuilds checked too),
  `every_example_lowers`, the million-element shapes, and the hash tests (14).
- **Measured** (instructions, against `2cce80c5b`; dispatch alone, then both): expressions
  −23.8% / **−25.5%**, scan −29.7% / **−30.4%**, bridge −20.3% / **−21.2%**, disk −11.9% /
  **−13.8%**, matcher −4.1% / **−3.9%**, binary-trees and mapops (no handlers) −0.0% / −0.4%;
  geomean −13.6% / **−14.4%**. `bench:aoc` geomean −10.0% / **−11.0%**, 36 / 38 days moved over
  3%, 22 over 10% (up to −30.6%), none up more than 0.24%. The `Unpack` change alone is −1.2%
  geomean on AoC, between −9.8% and +2.3% per day. §6's estimate was −11.5% / −14.5% on the two
  parsers; the spike's call counts explain the difference (the new apply is the cache's fast path).
- **Not done / rejected.** JS keeps its lowering (D3440's third question; it copies nothing per
  operation). The runtime clause table and an elaborator change were rejected in the note (§2.7).
  Stages 2 (the loop calls the dispatch's code directly) and 3 (a jump as a return) are still open.
- **Links.** SW-2498, SW-2507, SW-2511, SW-2525;
  [../proposals/compiled-handler-dispatch.md](../proposals/compiled-handler-dispatch.md) ("Stage 1b
  results").

### SW-2531: inline a function for its context (a selector's result taken apart at once)

- **Status:** merged 9 Nov 2026 (748dc58a3). Opus.
- **Problem.** SW-2513 target 2 (and SW-2371's "cause 2"): `Map.Tree.balance`
  is `rebuild (shape l r) l key value r`. `shape` (65 IR nodes) and
  `rebuild` (38) were too big for the inliner's 24-node limit, so every
  level of an insert made two calls: `shape` worked out the sizes and
  returned a `Shape` constant, and `rebuild` tested it and worked the sizes
  out again to build the node. The brief's premise, that the old node's cell
  was not reused because the `Bin` is built in another body, no longer holds:
  SW-2391's reuse across calls already passes the token down to
  `rebuild[reuse]`, and an alloc trace of the pattern allocates no more than
  the fused version, before and after this change. What was left was the
  calls and the `Shape` round trip: in the SW-2513 profile (after the record
  fix) `shape` and `rebuild` are 1.7 G + 1.4 G of 12.6 G instructions. A
  hand-fused `insertWith` measured 9.39 G (SW-2513).
- **Change.** `opt.rs`, GHC's "interesting context" discount, in two rules
  with their own caps (`CONTEXT_SIZE` 80 nodes for the function,
  `KNOWN_PUSH_SIZE` 96 for what case of case copies):
  - a non-recursive function whose leaves are all constructors of trivial
    fields (a *selector*, like `shape` or a `compare`) is inlined where its
    result is bound and taken apart at once, if the arms its leaves would
    take come to at most 96 nodes;
  - a non-recursive function whose body is a match on a parameter (like
    `rebuild`) is inlined where that argument's constructor is known, or is
    a call of such a selector, or an inlined one;
  - case of case into leaves that are all constructors is costed by the arm
    each leaf takes (the copy keeps only that arm), not by the whole match
    times the leaves.
  `balance` becomes one 126-node body that tests the sizes once and builds
  the unrotated node itself (and gets a reuse copy, `balance[reuse]`); the
  rotations stay calls. No std source changed.
- **Why results stay the same.** Inlining and case of case are the
  simplifier's existing rules, applied in more places; everything they move
  is pure and total. Kernel terms are untouched (hash tests pass). Checked by
  every `bench:instructions` and `bench:aoc` answer (all ok), rt and native
  lane tiers, `alloc_trace`/`reuse::`, `every_example_lowers`; a new IR test
  (`reuse::balance_builds_its_node_itself`, fails before) and an alloc-trace
  test against a hand-fused tree.
- **Measured.** `bench:instructions --runs 3`: mapops 12.66 -> 9.67 G
  (-23.6%; the hand-fused version is 9.39 G), dijkstra -4.7%, disk -3.6%,
  rbmap -0.2%, binary-trees -0.2%, bridge -0.1%, expressions -0.05%; geomean
  -5.0% over the seven. `bench:aoc`: geomean -1.30% over 55 days, all ok; 9
  days moved more than 3%, all down: 2020/08 -17.5%, 2020/14 -9.9%, 2020/01
  -7.8%, 2021/05 -6.3%, 2020/09 -5.5%, 2024/06 -4.7%, 2021/14 -4.4%, 2021/15
  -4.2%, 2024/05 -4.0%. The largest rise is +0.63% (2025/06, whose IR is
  unchanged: noise).
- **Code size (measured, IR nodes after reuse copies).** +2.09% over the 55
  AoC days and three bench programs (397,316 -> 405,621); most programs
  unchanged, the largest 2021/15 +11.9%, 2024/16 +8.9%, 2024/09 +6.0%,
  mapops +5.3%.
- **Not done.** `balance` itself (126 nodes) is still a call from
  `insertWith`; inlining it there too would take mapops towards the fused
  9.39 G (estimated a further 2-3%) at about 250 more nodes per Map
  instance, and needs a rule of its own (inlining a big function into a body
  that holds a reuse token it would use). Not tried.
- **Links.** SW-2531, SW-2513 target 2, SW-2371 cause 2, SW-2391 (reuse
  across calls).

### SW-2530: borrow inference stage B0, measured (dry run, no behaviour change)

- **Status:** merged pending review (`lane/SW-2530`). Sonnet. Measurement only.
- **Problem.** The note [../proposals/borrow-inference.md](../proposals/borrow-inference.md)
  estimated 3.5-5.5% of mapops and 5-12% of dijkstra from borrowed parameters, from earlier
  profiles; D3441 made building B1 depend on a measurement (gate: 3% on mapops or
  dijkstra, or 1% median on bench:aoc).
- **Change.** A dry-run inference over the bytecode (`crates/rt/src/borrow.rs`) and a machine
  counter behind cargo feature `borrow-counts` that counts the increments and decrements
  borrowing would remove or add (`borrow/shadow.rs`); `dev/borrow-counts` and
  `dev/borrow-counts-report` run and tabulate. Off in every shipped and test build.
- **Why results stay the same.** The counter only observes; answers of all runs matched.
- **Measured** (counts exact, instruction conversion estimated from a native micro-benchmark:
  13.5 per counted inc/dec, 5 per plain; counts validated at 2 increments per lookup level):
  mapops 6.75% (rules as written), 9.1% (O6 dropped); dijkstra 2.5%; disk 2.0/3.2%;
  memory-game 0/13.8%; const-fold 1.7%; binary-trees 1.8%; the rest under 0.6%. bench:aoc
  sample of 27 days: median 0.74% (b1), 0.87% (O6 dropped), 1.51% (with owned copies), max 21-29%.
  No geomean change measured (nothing changed in the compiler).
- **Verdict.** Gate passes on mapops: build B1, with O6 dropped. dijkstra is below 3% alone.
  Rejected finding: O6 as written leaves the specialised `get` walk's tree owned, because the
  optimiser lifts the `match` on `compare` into a function taking the node's value as an owned
  parameter.
- **Links.** SW-2530, SW-2518; note section 11.

### SW-2514: a record update takes a unique record's fields apart first

- **Status:** merged (`44beef6e9`). Opus.
- **Problem.** `{ w | f = g w.f }` on a uniquely held record read the field and
  kept `w` alive while `g` ran, so `w.f` was shared and every in-place reuse
  inside `g` was lost. Profile (SW-2513,
  [../reviews/SW-2513-mapops-profile.md](../reviews/SW-2513-mapops-profile.md)):
  `mapops` (Std.Map, 24.2 G instructions, 2.38 s against Lean's 0.31 s) is 48%
  too slow for this alone; measured by rewriting the program without the
  update. It affects every program that keeps state in records, which is AoC's
  house style.
- **Change.** `opt.rs` `take_apart`: an expression that reads a field of a
  one-constructor variable and uses the variable again gets one `match`
  around it, so a unique record gives up its fields unshared and its cell is
  reused.
- **Why results stay the same.** Only sharing changes: the match binds the same
  fields the projections read, and a shared record takes the same path as
  before. Checked by rt (66), native (70), hash snapshots,
  `every_example_lowers`, the million-element shapes and extraction (80).
- **Measured.** mapops 24.23 -> 12.65 G (-47.8%); bridge -4.5%, disk -1.9%,
  expressions -1.8%. `bench:aoc` geomean -2.59%, 14 days over 3% (up to
  -18.7%), none up more than 0.38%.
- **Not done.** The SW-2513 profile also found a fused balance worth a further
  -25.6% of mapops (measured by hand): filed as SW-2515 (inline balance into
  insertWith/remove so the old node's cell is reused). Read-only walks
  (SW-2516) stopped at design: no library-only fix, since an accessor fails
  the termination check and a nested match folds back into one unpack; the
  answer is borrow inference
  ([../proposals/borrow-inference.md](../proposals/borrow-inference.md), est.
  4-5% of mapops).
- **Links.** SW-2513, SW-2514; [../reviews/SW-2513-mapops-profile.md](../reviews/SW-2513-mapops-profile.md).

### SW-2523: rbmap-ck got 16% slower at unchanged instructions (accepted regression)

- **Status:** accepted regression, investigated, not fixed. The cause is
  SW-2502's side effect below; SW-2502 stays.
- **Evidence.** Overmind job 36: `rbmap-ck` native 1.55 -> 1.80 s (+16.2%)
  between `7d137b9d7` and `11f9f73ca`, instructions identical, `rbmap`
  unchanged. Bisect (job 37): first bad merge `0fdc931a7` (SW-2502). Cycles
  4.68 -> 5.11 G (+9%), IPC 2.27 -> 2.08, LLC misses flat, L1 misses +3%.
  `perf record` (job 38): about 80% of the extra cycles are one load in
  `value::free` (the child cell's count, before freeing it). `free`'s code is
  identical and `sw_static_closure` has no samples, so it is not the shared
  closure path.
- **Reading (orchestrator).** A data-layout effect: closures are no longer
  allocated per call, so the allocator hands out a different block pattern, and
  freeing the kept versions walks colder cells. About 30-38% of
  `rbmap-ck`'s cycles are in `value::free`, much of it the final teardown.
- **Decision.** Accept: SW-2502 is a net win everywhere else. Follow-up
  SW-2524 (skip freeing the live heap at process exit, as Lean does) addresses
  the cause for any program that ends with a big structure; l2 counters not
  yet taken.
- **Lesson (orchestrator's reading).** Instruction counts can hide a time regression when allocation
  patterns change; check the wide set's time on Overmind after allocation
  changes.
- **Links.** SW-2523, SW-2524; job 36 in docs/reviews/SW-2295-comparative-speed.md; the job 37 bisect and job 38 profile are on SW-2523.

### SW-2512 and SW-2481: checking speed (elaborator, not native code)

- **Status:** both merged (`11ed0d905`, `c0a70bcff`). Opus.
- **SW-2481 problem.** Deep `Fin` case chains cost about k^3-k^4 to check:
  `families::enter` substituted through the whole context at each `FSucc` step
  (k=20 0.3 s, 64 about 2 s, 100 about 9 s, 200 over 3 GB with an unknown
  bound).
- **Change.** `check::Rebuild` rebuilds substituted values keeping sharing
  (nodes stay identical), with a memo for spines and budget steps.
- **Why safe.** It touches trusted code (`check.rs` substitute,
  `unify_index::solve`), so an independent Opus review
  ([../reviews/SW-2481-rebuild-review.md](../reviews/SW-2481-rebuild-review.md))
  found no soundness bug and asked for fixes F1 (unchanged parts kept, which
  would otherwise undo SW-1106), F2 (spine memo, else exponential on shared
  spines), F3 (budget steps), F5 (tests, including a memo-off failure
  check); all merged. Values are node-identical, hashes unchanged.
- **Measured.** 256-arm `Fin` table 86 s -> 12 s (known bound), 200 arms with
  an unknown bound out-of-memory -> 15 s (36 s for 256). Ordinary code within
  1%.
- **SW-2512 problem.** A chain of shared lets followed by a `match` was
  exponential, on `main` before SW-2481 too: the equation generator
  (`equations.rs` `find_rhs`/`read_leaf`) substituted lets into a right side of
  about 2^n nodes before its size rule turned it down.
- **Change.** `zeta_size` counts first; `READ_CAP` of 65,536 nodes (and 10x the
  arm) skips before building, with a new skip reason (`docs/syntax.md`).
  Not trusted code.
- **Measured.** 16 lets 1.1-1.8 s -> 0.21 s; 20 and 40 lets (OOM) -> 0.21 and
  0.26 s.
- **Accepted loss.** Rows with a small branch of a huge let body (13-15 lets)
  lose their equation; keeping them needs lets kept through branch steps
  (filed, SW-2520).
- **Dropped: SW-2505.** `check_case` builds the scrutinee's display string for
  every case (about 8% of a deep table's time per a profile). Made lazy on
  `keep/SW-2505-lazy-scrutinee` (`503b8bcb3`): no measurable gain on a 64-arm
  table (0.36 s both), and printing after `enter` could show a solved
  metavariable differently. Dropped for no measured benefit.

### SW-2510: R7 merged; reusing the moved resumption's cell not merged

- **Status:** R7 merged (`6475d6c5d`, commit `bffe9030c`); cell reuse not
  merged.
- **Problem and change.** After SW-2499, forwarding an operation through a
  handler rebuilt a new operation cell each level (R7 in
  [effect-runtime-allocation.md](../proposals/effect-runtime-allocation.md)).
  Rebuilt forwarded operations now reuse the cells of the one they rebuild.
- **Why safe.** Only allocation changes; rt (65), native (70), effect/handler/
  resumption tests (79) pass; allocation traces agree.
- **Measured.** expressions -0.90%, scan -0.32% (estimate was -1.2 to -1.5%
  expressions: under the bar).
- **Not merged.** Reuse of the moved resumption's own cell (R3-style), commit
  `080bdf710` on `keep/SW-2510-cell-reuse`: -0.1 to -0.4%, native-only, and it
  needs a thread-local holding an emptied cell. Complexity for a gain inside
  the noise.

### SW-2502: capture-free lambdas built once

- **Status:** merged (`0fdc931a7`). Stage 1a of
  [../proposals/constant-hoisting.md](../proposals/constant-hoisting.md).
- **Problem.** A lambda with no captures was rebuilt at every use: `optional`
  builds nine per start, at 159 instructions each. Every program pays.
- **Change.** `Instr::StaticClosure`: a capture-free lambda is built on first
  use and shared for the run. The statics table holds a reference, so
  in-place reuse never touches the shared closure.
- **Why safe.** A capture-free closure is a pure value; sharing it changes only
  allocation counts (the orchestrator's call: stage 1a cannot change results,
  effects or step counts, so it did not wait on D3438/D3439). rt (65), native
  (70), hashes (14). JS unchanged.
- **Measured.** expressions -5.25%, scan -4.89%, bridge -5.31%, disk -3.61%
  (estimate expressions -3.5 to -3.9%); `bench:aoc` geomean -2.07%, 17 days
  over 3%, none slower than 0.08%.
- **Cost.** rbmap-ck time +16% at equal instructions (SW-2523 above,
  accepted).
- **Later stages** (1b literal folds, 2 floating pass, 4 unrolling `pick`)
  wait for Matt's D3438/D3439.

### SW-2499: a resumption nothing else holds has its fields moved

- **Status:** merged (`4dd2beaa8`). From SW-2493.
- **Problem.** `sw_resume_begin` copied the fields of a resumption even when
  nothing else held it. SW-2493
  ([../reviews/SW-2493-parse-operation-cost.md](../reviews/SW-2493-parse-operation-cost.md))
  accounts one Parse operation at 12-17 K instructions and 17-24 objects
  (5.7 K floor at depth 0, forwards +1.4-2.1 K each) and ranked this cut.
- **Change.** `Resume::take_unique` moves an unshared eager resumption's fields
  (the cell is left as `DoneK`), in native `sw_resume_begin` and in the
  machine, whose allocation traces must agree. The unsafe read was checked in
  review: fields are inline and the cell is forgotten.
- **Why safe.** Uniqueness is the same test every in-place reuse uses; shared
  resumptions still copy. rt (65), native (70), effects (79).
- **Measured.** expressions -3.36%, scan -2.59%, bridge -1.24%, disk -0.68%
  (estimate -3 to -5% and -2 to -4%).
- **Follow-up.** SW-2509: the value census counted a moved resumption as
  allocated `Fun::Resume` but freed as `Fun::DoneK`; per-kind balance fixed.
- **Not done here.** R7 and cell reuse (SW-2510, above).

### SW-2507: compiled handler dispatch spike (held for Matt)

- **Status:** measurement only, not merged. Prototype on
  `keep/SW-2507-dispatch-spike`; the measurement section is in
  [../proposals/compiled-handler-dispatch.md](../proposals/compiled-handler-dispatch.md).
  Stage 1b (SW-2511) waits for Matt's decision (D3440): shipping lowers step
  counts, which is user-visible.
- **Problem.** SW-2493: reaching a clause through `handlePlus` + `%elim` of 8
  clauses costs 1.85 K of the 5.7 K instruction floor per operation.
- **Spike.** Compile dispatch to a direct jump on SW-2493's scratch loops.
  Go criterion: Tick <= 5,080 instructions per operation and the eight-
  operation ability within 100 of Tick.
- **Measured.** Tick 5,671 -> 3,458; eight-operation ability within 17 of
  Tick; forward levels unchanged; outputs match. On the real programs:
  expressions 235.80 -> 177.99 G (-24.5%), scan 263.47 -> 186.92 G (-29.1%).
- **Open.** The prototype lacks tests, snapshots, profile names, machine/native
  agreement and the extra cell per route (SW-2511). A prior-art review is
  running (SW-2525).

### SW-2495: `pick` notes all its words in one operation

- **Status:** merged (`1486073cb`). Library-only. From SW-2492 target 3
  ([../reviews/SW-2492-expressions-scan-profiles.md](../reviews/SW-2492-expressions-scan-profiles.md)).
- **Problem.** `pick` noted its failure words one operation each.
- **Change.** One `Literals` note with all the words. The new internal
  constructor `Parse.Problem.Literals` is deliberately not user-facing API
  (nothing outside `Parse.sw` matches on `Problem`).
- **Why messages stay identical.** `shown` returns a list; the order was
  checked in review (expected is reversed then concat-mapped). 171 tests
  (hashes, std self-test, parse) and 4 `pick`-using AoC namespaces.
- **Measured.** scan -5.69%, expressions -0.88%, disk and bridge about 0.
  `bench:aoc` geomean -0.27% (2020/04 -4.3%, 2024/03 -5.7%), none slower.
  Estimate was scan -7 to -13.6%, expressions -3 to -6%: under it.

### SW-2494 (dropped) and SW-2497: literal character lists built once

- **Status:** SW-2494 dropped; its general form is SW-2497, a design note
  (`a1ab95d71`) and then SW-2502 above.
- **Problem.** `Parse.text`/`pick`/`literal` run `Text.toList` on a literal per
  try (3.28 M times on scan, 6.02 M on expressions). Hoisting by hand at the
  call site measured scan -5.8%, expressions -3.9%.
- **Tried.** The lane first stopped at 5 min: a library-only fix is
  impossible, since `text`/`pick` are plain calls with no per-parser value to
  hold the list. Option A (a new Parse operation `literalText` that walks the
  `Text` with `uncons`): expressions +0.92%, scan -3.23%; the walk costs about
  2 K per call, about what `toList` did. Net loss, dropped; diff in the
  orchestrator scratchpad.
- **Left.** Option B (native `Text.stripPrefix`) not tried. Option C, a
  compiler that lifts closed constant subterms (SW-2497), is the general fix
  and helps all code; stage 1b of the note.

### SW-2491 and SW-2487: `many` reuses marks and builds no closures per round

- **Status:** merged (`940382185`, `5707dc374`). Library-only.
- **Problem.** SW-2484 (disk and bridge profiles,
  [../reviews/SW-2484-disk-bridge-profiles.md](../reviews/SW-2484-disk-bridge-profiles.md),
  target 5): each round of `many` set a mark, then `optional` set another at
  the same state. SW-2491 swept every Parse combinator for the same kind of
  redundant operation.
- **Change.** SW-2487: `manyFuel` passes its round's mark to `optionalFrom`
  (`optional p = optionalFrom mark() p`, same state). SW-2491: each round's
  closing mark is the next round's opening mark, and a round's `rest`/`end`
  are arguments, not closures.
- **Why safe.** Statements `readsMany`/`runsMany` unchanged; helper lemmas
  replaced (`manyFrom` versions, `runsFromBindAt`); statements checked by the
  orchestrator (D2436). Audit Std.Parse 297/297, std self-test, 130
  parser-using AoC namespaces checked.
- **Measured.** SW-2487: disk 78.46 -> 72.66 G (-7.38%), bridge 102.23 ->
  96.20 G (-5.90%). SW-2491 on top: disk -12.2%, bridge -9.4% (both totals);
  `bench:aoc` geomean -4.12%, 22 days over 3% (up to -21.7%), none slower than
  1.2%.

### SW-2488 (dropped): `replicate k x ++ rest` without the copy

- **Status:** dropped before building (stopped at the bar as briefed).
- **Why.** Profiled after SW-2485: `List.append` is 1.0% of disk (2.1% before
  minOr) and `replicate` 1.3%, and disk's `blocksFrom` proofs rewrite against
  the `replicate ++` shape, so a std function would cost proofs and docs for
  at most 1%. Estimate had been -2 to -3%.
- **Revisit with** a general append-fusion rule, which gets it for free.

### SW-2486: a fused `natToken` operation (held for Matt)

- **Status:** built, not merged (`lane/SW-2486`, `da350645d`, worktree kept).
- **Problem.** SW-2484 target 2: bridge is 83% parsing, and a `token nat` is
  three marks and three spans.
- **Change.** A Parse operation `spacedNat` (one pass: spaces, digits, spaces)
  and public `Parse.natToken`; 22 proof arms (Reads 9, Runs 13), state-level
  theorem `spacedNatBySpans`, 16 hash snapshots; statements unchanged.
- **Measured.** Bridge 102.18 -> 80.56 G (-21.2%); disk +0.56% (the longer
  operation table).
- **Why held.** New user-visible std API, and the gain needs every `token nat`
  call site rewritten to `natToken`, including bridge's own source (2024 day
  7): a benchmark sped up by editing it, the over-fitting Matt warned about.
- **Recommendation.** Keep the operation and make `token nat` itself use it
  (specialise `token` on `nat`) so unchanged code gets the gain, plus
  Reads/Runs lemmas. Rebase on SW-2487/SW-2491 and regenerate snapshots
  (`task snap:hashes`) if it goes ahead.

### SW-814 (dropped): fused Map balance

- **Status:** dropped. Attempt on `keep/SW-814-fused-balance` (`69e17c6b2`).
- **Idea.** A fused `balanceL`/`balanceR` as in Data.Map, estimated about 30%
  fewer instructions per level. Scope: fused balance only; an Int/Nat-keyed
  IntMap not now.
- **Measured.** Statements unchanged. `bench:aoc` geomean -0.17% (best -2.9%),
  dijkstra -0.66%, the rest noise.
- **Why dropped.** Eight new definitions and lemmas for about 0.2%, and shapes
  can differ on unbalanced input. Revisit only with native `Map.Tree`
  `get`/`insertWith` (SW-1825) or a Std.Map benchmark. The `mapops` benchmark
  (SW-2503) now exists, and SW-2513 measured a fused balance at -25.6% of it
  *after* the SW-2514 record fix: that is SW-2515, so the verdict depends on
  the benchmark and should be re-judged there.

### SW-2485: `Map.Tree.minOr`/`maxOr` build the result once

- **Status:** merged (`aee351720`). Library-only. SW-2484 target 1.
- **Problem.** Each level of the walk built `Some (k, v)`; disk's profile
  showed 105.5 M cells.
- **Change.** `minFrom`/`maxFrom` carry key and value as two arguments, with
  `rfl` lemmas `minFromOr`/`maxFromOr`; `minOnto`/`maxOnto` statements
  unchanged.
- **Why safe.** The new function computes the same value (rfl lemmas); hash,
  pinned and prelude-bound tests (14) and the 35 AoC namespaces using min/max
  check clean.
- **Measured.** Disk 95.98 -> 78.19 G (-18.53%; wall 6.42 -> 5.28 s). Cells
  105.5 M -> 53.9 M.
- **Left.** `nearestBelow`/`nearestAbove` have the same pattern on one branch.

### SW-2474: timing builds were not like-for-like (finding, merged)

- **Status:** merged (`ba85fc928`).
- **Problem.** The same commit ran `expressions` in 320.5 G instructions built
  plainly and 310.7 G built in a lane worktree through kache (-3.1%), so lanes'
  numbers and Overmind's could differ for identical source.
- **Cause.** The devShell's `CARGO_PROFILE_RELEASE_INCREMENTAL=true`
  (`flake.nix`) builds `libstitchwort_standalone.a` in 256 codegen units
  without cross-unit inlining; kache strips the flag.
- **Change.** `bench:compare`, `bench:compare:check`, `native:bench` and
  `profile:native` build non-incrementally into `target/bench`. History in
  `history.toml` notes a one-off step of about 3%.
- **Open.** Overmind (job 32) showed no step even with the flag, so why only
  macOS builds differ is unexplained (musl target? linker? kache?).

### SW-2463 and SW-2462: effect-runtime allocation stages 1-3 (R1-R3)

- **Status:** merged (`f4c31a30b`, `37ad36ae5`). Stages of
  [../proposals/effect-runtime-allocation.md](../proposals/effect-runtime-allocation.md)
  (SW-2444: about 14 runtime objects per operation); each kept only if it
  delivered at least 60% of its estimate.
- **R1 (SW-2462).** A resumption is one object, its fields inside the `Fun`, not
  an `Rc<Resume>` plus a wrapper. Measured expressions -1.68%, scan -1.59%,
  matcher -0.36%, bridge -0.75% (5 runs, like-for-like builds); it cleared the
  bar. About 100 instructions saved per object, not the 140 assumed; later
  estimates use 100. `translate` gets `Fun::TranslateK` (two objects). Tests:
  rt 65, native 70, 113 effect/handler/resume.
- **R2 (SW-2463).** The loop reuses the `Bind` node as the pending cell.
  Measured expressions -3.40%, scan -3.20%, bridge -2.87%, matcher -0.69%.
  Pending cells 46.4 M -> 0.5 M.
- **R3.** A skipped forward reuses its `Call` cell: -1.81%, -1.45%, -0.67%,
  -0.39%; skip Calls 29.1 M -> 0. R2 + R3 together: expressions -5.15%, scan
  -4.61%, bridge -3.52%, matcher -1.07%. About 200 instructions saved per
  cell.
- **Why safe.** Only object counts and reuse change; counts of steps, effects
  and results are unchanged (the tickets are labelled "changes no counts").
- **Consequence.** R4 now saves one cell per perform, not two (re-estimate in
  the note, section 4.3). Later stages (R4 onward) are not done.

### SW-2452, SW-2468, SW-2482: freeing a deep value no longer overflows the stack

- **Status:** merged (`68c3a81aa`, `c417f0dc5`, `8674d0437`). Found by the
  elaborator fuzzer (`fuzz:elab`) in compute mode.
- **Problem.** Dropping a very deep `Value` chain recursed (drop glue): case
  531 of seed 0x2451 (a ~10M-deep `Rc<Unfolding>` chain) and case 2415 of seed
  0x246f (a stuck `Spine`), then every other type owning values.
- **Change.** `Drop for Unfolding` and `Spine` go through the iterative
  `free_iteratively` (SW-2452, SW-2468); `DataArgs`, `Shared` (Pi domain,
  NatAdd base, Eq parts) and `Unfolding.base` chains free by ordinary
  recursion down to `NESTING_LIMIT = 128` levels (about 64 KB), then
  iteratively (SW-2482). Six million-deep tests run on a 256 KB thread.
- **Rejected.** The first SW-2482 version always freed iteratively: +1.3-1.6%
  on `check --no-cache`. The depth-counter version is +0.2-0.6% on two files,
  level on one (noise about 0.5%); accepted as the orchestrator's call.
- **Not covered.** `Value::Resumption(Rc<Capture>)`.

### SW-2441: compact values, register dilation experiment (E not built)

- **Status:** experiment done on Overmind, never merged (patch `b28667004` on
  `origin/lane/SW-2441`).
- **Question.** Whether option E of
  [../proposals/compact-values.md](../proposals/compact-values.md) (an 8-byte
  header then two-word values) clears its gate: 1.10x decision-set geomean and
  1.25x on binary-trees. The cost model (SW-2429) predicted 1.088x and 1.21x,
  just under, so the experiment carried a fourth unused word per value
  register to mirror the spill cost.
- **Result.** Mirror reading 1.165x binary-trees, 1.090x decision set: misses
  the gate (clears only with every input at its high value).
- **Decision.** D3435 (Matt, 8 Nov): proceed to C then E only if E clears.
  E is not built; C alone is worth about 1% and waits with E. Related
  measurements: [../reviews/SW-2295-comparative-speed.md](../reviews/SW-2295-comparative-speed.md)
  and the V0-V4 notes in the proposal (E removes 7.0% of native instructions
  on the decision set; the parsers' low IPC is store-buffer and store-
  forwarding stalls, V2).

---

## 8 Nov 2026 and earlier (pointers)

Merged before this log began; figures are from the merge commits and tickets.

- **SW-2443**: freeing a cell with no deep fields skips the worklist
  (`d73ad4e06`): expressions -2.2%, scan -2.1%, octopus -2.3%. The one-slot
  pending variant measured +2.1 to +3.3% and was rejected (as was a
  thread-local and a `SmallVec` in SW-2421's A/B).
- **SW-2440**: native uniqueness tests compare the strong count only
  (`01fa1938c`): binary-trees -1.9%, octopus -1.3%, expressions -0.4%.
- **SW-2433**: one shared `JumpK` per thread (`bcf91079d`): expressions -0.8%,
  scan -1.0%.
- **SW-2398 and SW-2399**: Nat-shaped types, `Fin` as machine numbers and
  `Fin.toNat`/`Fin.ofNatLt` as pinned identities (`8fdfdf30d`, `a3261c779`):
  2025 day 3 -4.0% then -6.0% more, 2021 day 9 -4.3% then -4.1% more; steps
  and results unchanged.
- **Allocation by cause, census and counters** (SW-2422, SW-2425, SW-2461,
  SW-2475, SW-2479) in [../reviews/](../reviews/): the data these entries are
  chosen from.

### SW-2559 confirmed on Overmind (job 44, 9 Nov 2026)

Time on Linux x86-64, median of 5, against 9cc3fa3b8 (before SW-2511):
rbmap -7.0% (SW-2511 alone had been +1.2%), binary-trees -14.5%,
rbmap-ck -13.9%, memory-game -1.3%, mapops -20.6%. `CellCache::full`, 15.3%
of binary-trees' cycles before, is gone from every profile; LLC load misses
fell 54% on binary-trees and from 3.8 M to 0.89 M on rbmap. The 0.3% more
instructions measured on macOS buy this. Data on Overmind, job 44.

### SW-7275: the size budget at a handle site counts from the site (19 Dec 2026)

SW-7250's review (finding 6): `rewrite_sites` started the budget
([`BUDGET`], 300 nodes) at the size of the whole enclosing body, so in a
large function every continuation at a site was outlined from the start.
It now counts from the site's computation, as a twin counts from its own
body. Measured with `task bench:instructions` (3 runs, instructions
retired, native, expressions ×180 and scan ×200, one binary per variant):
expressions 57.66 G to 57.63 G (-0.06%), scan 53.82 G to 53.83 G (+0.01%);
answers equal. Neutral on both, so kept as the principled rule. Finding 5
(quadratic let-chain scans) left alone: nothing measured here suggests it.

### SW-7369: handler removal, stage 2: where scan, bridge and disk still fall back, and the accounting (20 Dec 2026)

- **Problem.** Stage 2 of
  [../proposals/handler-removal.md](../proposals/handler-removal.md) §7 was
  to reach whatever scan, bridge and disk run that stage 1 left on the
  effect runtime (`sectionLineFrom`, other `Std.Parse` functions), and to do
  the accounting: the twins' allowance and its profile line, §4's size and
  start-up table, twin names in profiles.
- **Where the fallbacks are (measured).** A new `STITCHWORT_DIRECT_RESIDUALS`
  lists each twin's residual folds and what they run. On the real inputs
  the machine's profile shows **0 operations routed through the effect
  runtime** (2 binds, from `main`'s own handler) for scan (Day 3 of 2024),
  bridge (Day 7) and disk (Day 9), and for expressions: every parser
  operation is already answered directly. The residual folds that remain
  are 4 to 12 per program, all in cold code (`Std.Text.toText`, a `Local`
  computation passed to `List.find`/`List.map` lambdas, `Parse.eachLine`'s
  `%match1`). `sectionLineFrom` is a handler that changes `stop`, which is
  stage 3's layers, and no benchmark reaches it (none of the four
  parses a section), so there was no stage 2 code change to make for
  coverage. Stop rule applied: nothing to change, nothing polished.
- **Scan against the prediction.** The note's 15.6 G is at stage 0's scale;
  at SW-7250's x200 it is 15.6 x (170.1 / 50.8) = **52.2 G**. Stage 1 left
  scan at 53.2 G, and now it is **53.18 G** (53.09 G on the same tree
  before the accounting changes), so 1.9% above the scaled prediction and
  well inside the stop (111 G). What is left over the hand-written twin
  (13.0 G, 43.5 G scaled) is not a fallback but the mechanical-against-
  hand-written gap that stage 5 and SW-7248's `findAll` fix are for: the
  machine profile of Day 3 is `stripPrefixBy` 18%, `List.find[handled]` 14%,
  `State.note` 11%, `List.map` 9%, all direct code.
- **Bridge and disk (reported, not gated).** Neither is parse-bound any
  more. Bridge's profile is `List.any`, `lengthOnto`, `canMake`,
  `reverseOnto`: 70% of it is arithmetic and list code; disk's is
  `Map.Tree` and `List.filterMap`. Their parsing runs wholly direct (0 operations
  routed), so what handler removal could still gain there is only what
  scan's twins have left; the machine profile doesn't make parsing the hot
  part, and SW-6653's shares (80% and 44%) were measured before this work,
  so they are stale. Not separated further: the shares weren't remeasured.
  25.58 G to 25.64 G (bridge) and 33.30 G to 33.30 G (disk).
- **Change (accounting only).**
  - *The allowance.* Twins may add at most the program's own size, or
    32,768 IR nodes, whichever is more (§4), counted as the size of the
    originals twins are asked for. Past it a call is a residual fold, as
    past the old 4,096-twin cap. No program here comes near it (the
    largest, scan, makes 29 twins of 3,832 nodes). Nothing that compiled
    before stops compiling: a refused twin is today's runtime.
  - *The profile line* (`run --machine --profile`), after the array copies:
    `handler removal: 29 twins (3,832 nodes, allowance 32,768), 9 residual
    folds in twins`, with `; N twins refused: the allowance ran out` when it
    did, and the effect runtime's operations routed and binds. Native
    sampled profiles don't have it.
  - *Twin names in profiles.* A twin's row keeps its mark
    (`Std.List.find[handled]`) beside its original's, where before both
    were `Std.List.find`.
- **Size and start-up** (this tree, `STITCHWORT_DIRECT=0` against the
  default; native executable by `build --native`; start-up is `run
  --native` on three lines (200 characters for scan and disk) with a warm
  cache folder per variant, instructions retired, gross):

  | program | twins (nodes) | exe bytes off / on | start-up off / on |
  |---|---:|---:|---:|
  | scan (Day 3) | 29 (3,832) | 2,197,248 / 3,025,576 (+38%) | 2.57 G / 3.23 G |
  | expressions (Day 18) | 25 (2,183) | 2,129,392 / 2,710,384 (+27%) | 2.38 G / 2.83 G |
  | bridge (Day 7) | 9 (1,179) | 2,061,456 / 2,390,544 (+16%) | 2.31 G / 2.83 G |
  | disk (Day 9) | 14 (1,476) | 2,312,224 / 2,643,112 (+14%) | 2.98 G / 3.47 G |

  The proposal's "less than a quarter" for code size was exceeded on scan
  and expressions (bytecode 3.9 and 5.6 times, SW-7250), but the native
  executables, which include the runtime, grow by 14 to 38%.
- **Measured** (`instructions.py` on each program's native build, one run:
  deterministic, spread 0.00%; main's release binary at this lane's start
  against the lane's; same answers as `expected.txt`):

  | program | before | after |
  |---|---:|---:|
  | scan (x200) | 53.09 G | 53.18 G (+0.17%) |
  | bridge (x150) | 25.58 G | 25.64 G (+0.23%) |
  | disk (x45) | 33.30 G | 33.30 G (0.00%) |
  | expressions (x180) | 56.87 G | 56.90 G (+0.05%) |

  The +0.1% on three is the new marker constant and shifted global
  numbers, not a decision of the pass; unexplained beyond that.
- **Tests.** `handler_direct::twins_past_the_allowance_are_residual_folds_and_agree`
  (an allowance of nothing, of 40 nodes and unlimited all print the same on
  the machine and natively, with the refusals counted), the 22 other
  `handler_direct::` tests, `profile::tests` (the twin names, the profile
  line).

### SW-7371: handler removal, stage 5 twin first: specialised twins of expressions and scan (20 Dec 2026)

- **Problem.** Before building stage 5 of
  [../proposals/handler-removal.md](../proposals/handler-removal.md) §7
  (December's specialiser on twins), measure what it would buy.
- **Change.** New twins `bench/compare/expressions-specialised` and
  `scan-specialised`: the mechanical twins with their combinators copied for
  known closures, literal lists of alternatives unrolled, and results matched
  at once not built; the library's data unchanged. No compiler change.
  Details: [../reviews/SW-7371-stage5-twin.md](../reviews/SW-7371-stage5-twin.md).
- **Measured** (`instructions.py`, native, one run, `main` at `a4c33c4bf3`;
  same answers as `expected.txt`):

  | program | compiled | mechanical | specialised | plain |
  |---|---:|---:|---:|---:|
  | expressions (x180) | 56.84 G | 43.18 G | 37.95 G | 13.58 G |
  | scan (x200) | 53.19 G | 42.60 G | 36.33 G | 19.48 G |

  Compiled against specialised: 1.50 and 1.46 times. The mechanical twin
  already goes through the optimiser (and December's specialiser), which
  the compiled twins, made after it, never do: that accounts for 1.32 and
  1.25 times; unrolling and matching at once for 1.14 and 1.17 more.
- **Prediction for a build** (a fifth off, stop under half the saving):
  expressions 41.7 G or less (stop above 49.3 G), scan 39.7 G or less (stop
  above 46.4 G).
### SW-7374: handler removal, stage 5 step 1: the optimiser over the twins (20 Dec 2026)

- **Status:** in review. Stopped by the stop rule on scan; not polished.
- **Problem.** Handler twins are made after `optimize` (`lower.rs`:
  `optimize`, then `direct::apply`) and were never optimised again. SW-7371
  measured the mechanical twins, which are ordinary code the optimiser
  does run over, at 1.32 and 1.25 times the compiled programs.
- **Design point** (the note's §7, stage 5): the second run sees only the
  handler twins, and runs inside `direct::apply` after they're made and
  before SW-7245's `{Partial}` twins exist, so no `%tick()` is in the
  program for a rule to drop; handler twins are of code at the closed row,
  as total as what the first run saw.
- **Change** (`opt::optimize_twins`; `STITCHWORT_DIRECT_OPT=0` switches it
  off). The optimiser simplifies globals from the first twin on, reading
  every other body as the first run left it (`Cx::note`). Differences from
  the first run: no new lambdas for closures (a direct entry finds a twin
  by lambda); `%directEntry` of a known closure or function with the
  constant table is taken at compile time, to `Entry` of its twin (its
  closure-building captures bound first, so the twin partly applied is of
  trivial values and the apply is a call) or `NoEntry`; a lookup counts as
  an application for Lean's rule (`only_applied`), and as a reason to copy
  a function that isn't recursive (`looked_up`); a known argument only
  passed on is no reason to copy a twin (`used_here`); twins up to 800
  nodes may be copied (`TWIN_COPY_SIZE`; 200 copied none of Day 18's hot
  loops, whose twins carry each lookup's fallback fold); and copies spend
  what is left of the twins' allowance (§4), not `COPY_BUDGET`.
- **Prediction** (SW-7371, from the mechanical twins): expressions 56.84 G
  to 45.9 G or less, stop above 51.4 G; scan 53.19 G to 44.7 G or less,
  stop above 48.9 G.
- **Measured** (`instructions.py --runs 1`, native, deterministic; one
  release binary, `STITCHWORT_DIRECT_OPT=0` against the default, a code
  cache folder each; same answers as `expected.txt`):

  | program | off | on | change | prediction | stop |
  |---|---:|---:|---:|---:|---:|
  | expressions (x180) | 56.80 G | **50.40 G** | -11.3% | 45.9 G | 51.4 G |
  | scan (x200) | 53.31 G | **50.62 G** | -5.0% | 44.7 G | 48.9 G |
  | bridge (x150) | 25.62 G | 24.61 G | -3.9% | (reported) | |
  | disk (x45) | 33.30 G | 33.23 G | -0.2% | (reported) | |

  Expressions is inside its stop line but short of the prediction; scan is
  above its stop line, so per the rule this is written up, not polished.
  Steps on the way: the second run with only the first run's rules gave
  55.11 G and 50.66 G (local simplification: aliases, known constructors,
  inlining small callees into twins); taking lookups at compile time and
  copying for them gave expressions its 50.4 G; copying scan's `findAll`
  loop for a closure it only passes on cost scan 2.7% (52.03 G), hence
  `used_here`.
- **Where the instructions went** (`run --native --profile`, 1 ms samples,
  expressions x90, scan x40, off against on, self time). Expressions: the
  `many` loop (`λ113[handled]`, misnamed, SW-7371's finding 1) 8.0% to 3.6%
  and `chainLeft`'s step (`λ48[handled]`) 7.4% to 5.9%, now copied for
  their closures and calling those closures' twins directly (no lookup,
  no fallback); what is left on top is `pick.λ68[handled]` 12.9%,
  `List.map` 10.3% (`operators.map` on each try, `eachLine`), `level`
  7.0%, the generic `Parse.oneOfFrom` 7.0%. Scan's profile barely moves:
  `pick.λ92[handled]` 29.9%, `findAllFuel[handled]` 12.8%,
  `instruction.λ123[handled]` 12.3%, `State.note` 10.2%,
  `oneOfFrom[handled]` 5.4%. Its parsers sit in lists of alternatives
  (`oneOf [mul, do, don't]`, `pick`'s words), which no closure is known
  from, so the copy rules have nothing to work on: that is step 2 (literal
  lists unrolled). Also not removed: each twin call's `Direct.Step` cell,
  built and matched by the caller in a `let` of a `match` that is then
  matched again, which case of case doesn't reach through the `let`
  **[estimated, not counted]**. So SW-7371's split of the gap (1.32 and
  1.25 times "the optimiser over twins") overstated what this optimiser
  reaches in twins, most on scan.
- **Size and start-up** (`build --native` bytes, off / on; start-up is
  `run --native` on three lines with a warm cache, instructions retired;
  it varies by about 10% run to run, and no change is visible within
  that): Day 3 of 2024 3,025,608 / 2,992,232 (-1.1%), Day 18 of 2020
  2,710,424 / 2,876,344 (+6.1%), Day 7 2,390,568 / 2,374,248 (-0.7%), Day
  9 2,643,160 / 2,609,736 (-1.3%); start-up 2.6 to 3.5 G either way, as in
  SW-7369's table.
- **Tests.** `handler_direct::twins_the_optimiser_simplifies_agree_with_the_run_off`
  (a `many` loop over a closure of closures: the twins' code shrinks, and
  the reference runner, the machine and native code print the same with
  the run on and off), the other `handler_direct::` tests (which now run
  with it on), `partial_direct::`, `n4::` handler agreement, the copy
  audits.

### SW-7375: handler removal, stage 5 step 2: literal lists of alternatives unrolled (20 Dec 2026)

- **Status:** in review. Inside both stop lines, short of both
  predictions; written up, not polished.
- **Problem.** After step 1, scan's parsers sat in lists of alternatives
  (`oneOf [mul, do, don't]`, `pick`'s words), from which the specialiser
  knew no closure: `oneOfFrom[handled]` and `List.find[handled]` looked
  each alternative's twin up at run time, on every try.
- **Change** (`opt.rs`: `Simp::spine`, `unaliased`, `small_data`;
  `STITCHWORT_UNROLL=0` switches it all off). A chain of at most eight
  constructors of one type with at least one element (a literal list)
  is a shape a recursive function is copied for where it takes that
  argument apart; the copy's match takes one arm and the call on the rest
  gets its own copy, down to the end, so each element is known where it's
  used. Functions among the elements are copied for though they change
  each round (Lean's "fixed" rule is waived while a chain bounds the
  copies); the cost and `Own` checks still refuse a copy that builds the
  list again. Supporting: a `let` of a small literal is split into
  `let`s of its parts (as records of functions already were), so a match
  on it takes its arm; and in the second run the analyses read a twin
  through `unaliased`, since an unsimplified twin binds its parameters
  to other names and no rule saw them used (this alone also lets step 1's
  rules copy more in twins). General, not named after `Parse`: the same
  rule unrolls `List.map`, `stripPrefixBy`, `lengthOnto` and users'
  functions over literal lists.
- **Prediction** (SW-7371, whole stage 5): expressions ≤ 41.7 G (stop
  above 49.3 G), scan ≤ 39.7 G (stop above 46.4 G).
- **Measured** (`instructions.py --runs 1`, native, deterministic; one
  release binary, `STITCHWORT_UNROLL=0` against the default; answers as
  `expected.txt`):

  | program | off (step 1) | on | change | prediction | stop |
  |---|---:|---:|---:|---:|---:|
  | expressions (x180) | 50.61 G | **48.50 G** | -4.2% | 41.7 G | 49.3 G |
  | scan (x200) | 50.65 G | **43.19 G** | -14.7% | 39.7 G | 46.4 G |
  | bridge (x150) | 24.58 G | 24.04 G | -2.2% | | |
  | disk (x45) | 33.19 G | 32.68 G | -1.5% | | |
  | octopus | 9.22 G | 9.22 G | 0.0% | | |
  | Collatz, N = 300,000 (`CollatzPartial.sw`) | 7.620 G | 7.621 G | +0.01% | | |

  Before `unaliased` was switched with the rest, a run with only it on
  measured expressions 48.67 G and scan 49.31 G: so on expressions
  most of the gain is step 1's rules seeing twins' parameters, and on
  scan most is the unrolling (49.31 G to 43.19 G).
- **Fix after merge.** As first built, `append` unrolled over `[x, x]`
  in `flatMap single` hid from `trmc` the tail the recursive call is
  fused into, so `flatMap` over 3,000,000 elements recursed past the
  frame limit (rt `machine::list_builders_dont_grow_the_stack`). A list
  is no longer unrolled where another argument of the call is a
  computation rather than a variable or constant. Remeasured with it,
  off / on: expressions 50.41 / 48.45 G, scan 50.60 / 43.15 G, bridge
  24.56 / 23.98 G, disk 33.18 / 32.64 G, octopus 9.22 G both: the gains
  stand.
- **Where the rest is** (from the IR, not profiled). Day 18's `operand`
  is unrolled (its second alternative's twin called directly), but
  `operator`'s `pick` is over `operators.map …`, a list built per try,
  which no compile-time rule unrolls; with the `Step` and `Option` cells
  the small combinators build and their callers match at once (SW-7371's
  third kind of specialising) that is most of the distance to the
  hand-specialised twin **[estimated]**. Scan's `pick` and `oneOf` are
  unrolled; what's left there is the library's data (each try builds
  `Parse.Literal` from text and notes failures), as SW-7371 found in the
  hand-specialised twin.
- **Size** (`build --native` bytes, off / on): Day 18 of 2020 2,875,824 /
  3,092,592 (+7.5%, the second run copying more twins once it sees their
  parameters), Day 3 of 2024 2,991,728 / 2,991,872 (0.0%), Collatz
  1,569,192 both.
- **Tests.** `handler_direct::literal_lists_of_alternatives_unroll_and_agree`
  (plain code and twins: failing alternatives, an empty list, a list
  built at run time, alternatives that abort, a list of ten alternatives,
  over the limit; reference, machine and native agree with the rule on
  and off, and copies are made with it on). `handler_direct::a_slot_bound_at_one_handle_site_is_not_read_at_the_next`
  edits `runBoth`'s IR by hand and now lowers with the rule off, since
  unrolled `runEach` calls copies of `runBoth` instead.

### SW-7383: functions nothing reaches are dropped after the optimiser (20 Dec 2026)

- **The problem.** The optimiser's rejected and superseded copies, the
  originals an inlined or specialised call stops using, and the
  `{Partial}` and handler twins' originals stayed in the program after
  the last pass that adds or drops references (SW-7375's review: 45 to 69
  globals in one probe). `specialise::reachable` runs before the
  optimiser, so it can't see them.
- **The change.** `prune::apply` (`crates/rt/src/prune.rs`) runs in
  `lower` right after `direct::apply`: it keeps what the entry, the
  requested definitions (`lower_definitions`' `ids`) and the
  `%directBudget` marker reach through `Global`, `Call`, `PartialApp`,
  closures (so lambdas) and reuse links, renumbers the globals, and
  rewrites each direct-entry index, which lists places by global number.
  A lambda no live closure makes keeps its slot with an `Unreachable`
  body. `STITCHWORT_PRUNE=0` turns it off. Not traceable means kept: a
  reference this can't follow isn't one the IR has.
- **Functions** (globals in the lowered IR, `STITCHWORT_DUMP_IR='*'` on
  `run --machine`, off / on, **measured**): Day 18 of 2020 362 / 148,
  Day 3 of 2024 342 / 132, Day 7 296 / 109, Day 9 409 / 141.
- **Size** (`build --native` bytes, off / on): expressions 3,092,408 /
  3,077,800 (-0.5%), scan 2,991,656 / 2,993,112 (+0.05%), bridge
  2,273,800 / 2,257,112 (-0.7%), disk 2,609,352 / 2,593,032 (-0.6%). The
  native back end already compiled only what was called (the code cache
  file is the same size to within 0.5%), so the gain is only what the
  passes after and the metadata carried.
- **Compile time** (`build --native`, check cache warm, code cache cold,
  twice each, seconds, off / on): expressions 1.28, 1.37 / 1.17, 1.11;
  scan 1.09, 1.08 / 1.32, 1.17; bridge 1.11, 0.81 / 0.73, 0.83; disk
  0.95, 0.94 / 0.94, 0.96. Within noise but expressions: about 1 s a
  build whichever way.
- **Instructions** (`instructions.py`, 1 run, own build each, off / on):
  expressions 48.04 G / 48.03 G; scan 42.56 G (42.58 G on a rerun) /
  42.21 G (42.20 G): -0.9%, deterministic. I didn't find why scan moves;
  the unreached code can't run, so the passes after (probably `reuse`,
  which makes copies for what its callers want) were deciding on callers
  that no longer exist.
- **Tests.** `lower::a_function_nothing_reaches_is_dropped` (fails with
  the pass off). The tests that read the optimiser's copies off the
  printed IR by name now lower with it off (`lower_unpruned`): `main`
  inlines most of what they look at, so with it on the copies aren't
  there. `profile::a_lambda_is_charged_to_the_definition_that_makes_it`
  now expects `Std.List.map.λ`: `Main.shifted`, which it named, was dead
  code.
### SW-7377: case of case through a combinator's rewrapped `Direct.Step` (20 Dec 2026)

- **Status:** measured, not built (under the 5% bar on both benchmarks).
- **Problem.** A small combinator's twin rewraps its parser's result and
  its caller takes the new cell apart at once: `let v = {match step {
  Done(x, s) => Done(Some(x), s), Raised(op, s) => … Done(None, s') …
  Raised(op, s)}}; match v {Done(..) => …, Raised => v}` (`many`'s
  `optional`, in every `chainLeft` round on expressions). Case of case
  already pushes a match into a single-use `let` of constructor leaves,
  but not here, for three reasons: the leaves' fields aren't variables
  (`Some(x)`, `L(%fatal(e))`); the match reads `v` again (`Raised => v`),
  so `v` is read twice; and the arm each leaf takes is counted whole
  against `KNOWN_PUSH_SIZE` (96), though the copy for `Done(Some(x), s)`
  keeps only the `Some` arm of the `Option` match inside it.
- **Prototype** (not merged; patch kept in the lane's scratch folder):
  under a switch (`STITCHWORT_CASE_THROUGH=0`), leaves of any fields
  (bound to `let`s first, the constructor then simplified in their
  scope so `learn` sees through a field that became an alias), more
  reads of `v` allowed when every leaf is a constructor, and the size
  counted as the arm taken and, inside it, only the arms taken on fields
  known to be constructors. It's correct on the five programs (same
  answers); building it found one latent trap worth knowing: a `let` of
  a constructor whose field `let`s become aliases leaves the constructor
  naming the dead alias (`let_all`'s constructor split has the same
  shape, safe today only because its fields are never projections).
- **Measured** (`instructions.py --runs 1`, native, one dev-feature
  release binary, the switch off against on, a code cache folder each):

  | program | off | on | change | on, push limit 160 |
  |---|---:|---:|---:|---:|
  | expressions (x180) | 48.51 G | 48.17 G | -0.7% | 47.97 G (-1.1%) |
  | scan (x200) | 43.22 G | 42.19 G | -2.4% | 42.20 G (-2.4%) |
  | bridge (x150) | 24.03 G | 23.79 G | -1.0% | 23.80 G |
  | disk (x45) | 32.66 G | | | 32.02 G (-2.0%) |
  | octopus | 9.22 G | | | 9.22 G (0) |

  Size (`build --native`, off / on): Day 18 of 2020 3,089,960 /
  3,238,536 bytes (+4.8%), Day 3 of 2024 2,989,160 / 3,071,992 (+2.8%).
- **Why so little.** The cells are few against the work around them.
  The machine's profile of one copy of each input counts 60,201 twin
  calls on expressions (of 603,587 calls) and 30,111 on scan (of
  317,040): about 10.8 M and 6.0 M `Direct.Step` results a benchmark
  run, at roughly 4,500 and 7,000 instructions of other work each. The
  rewraps the rule reaches are a subset of those, and the results the
  twins return (`let v4 = twin(…); match v4`) are built by the callee,
  which no case of case can reach: that is stage 6's ground (results
  without a cell), and these counts put its allocation saving alone near
  1 to 2% **[estimated]**. The top of both profiles is `stripPrefixBy`
  (17% and 22% self), the library's own text matching.
- **Seen on the way.** A release binary built without
  `--features stitchwort-cli/dev` (`cargo build --release -p
  stitchwort-cli` alone, the standalone crate left as the dev build had
  made it) measured 46.41 G (expressions) and 40.48 G (scan) with the
  rule off, 4% and 6% under the dev build of the same source. The
  benchmark's figures all come from dev builds, so they agree with each
  other, but the gap is unexplained (SW ticket filed from this lane's
  report).

### SW-7388: a text literal's characters are a constant, and a literal's comparison is known (20 Dec 2026)

- **The problem.** After stage 5, `Std.List.stripPrefixBy` was 17%
  (expressions) and 22% (scan) of native self time. The machine's
  profile of scan (input ×20) showed why: 685,063 calls, from the twins
  of `instruction`, `pick` and `findAllFuel`, each building the
  literal's characters from text (`%TextToList("mul(")`, a native that
  makes the list) and calling `Text.sameChar` through the closure in
  `Parse.Literal` once per character (655,600 calls, 7.9% on its own).
  The record `%mk(%TextToList(…), Std.Text.sameChar)` has a field that
  isn't trivial, so the optimiser didn't learn it and the comparison
  stayed unknown. In expressions, `pick`'s words are `Operator.spaced`
  texts read from data, so only `(` and `)` are literals there.
- **The change** (`crates/rt/src/opt.rs`). `%TextToList` of a text
  literal is `Lit::Chars`, a constant of the pool, built once. A record
  with a known function among fields that aren't trivial (`Parse.Literal`
  of characters made at run time) has those fields bound to `let`s first,
  as records of functions already were, so the function read from it is
  known and `stripPrefixBy` gets a copy that compares directly
  (`stripPrefixBy[0](rest, chars"mul(")`). A request (`Call(L(op),
  done-k)`) is never split so: with `%literal(%mk(chars"do()", …))` now
  all trivial, the existing split for small literals bound the request's
  parts to `let`s, handler removal made no twin of scan's `instruction`
  (18 twins instead of 19), 762,944 operations went back to the effect
  runtime, and scan rose to 70.59 G. Excluding `Effect.Comp` put it back.
- **Prediction and stop line** (stated before building): scan −12%,
  expressions −7%; stop under half (−6%, −3.5%).
- **Instructions** (`instructions.py`, 1 run, own dev-feature build each,
  before / after, **measured**): expressions 48.48 G / 46.78 G (−3.5%,
  at the stop line: its operators aren't literals); scan 42.86 G /
  31.86 G (−25.7%); bridge 23.78 G / 23.77 G; disk 32.67 G / 32.63 G;
  octopus 9.21 G / 9.20 G.
- **Left.** Expressions still turns `" + "` and `" * "` into lists on
  every try: matching a `Text` without a list needs `Parse.Literal` (or
  `Parse.text`) to carry the text, a std change. A literal's list isn't
  a known spine, so `stripPrefixBy` loops over `chars"mul("` rather
  than being unrolled, and `lengthOnto(chars"mul(", 0)` is still a call
  on every success (692,062 in scan ×20).
- **Tests.** `lower::a_literal_and_its_comparison_are_known` (fails
  before the change: `%TextToList("ab")` and a generic
  `stripPrefixBy`), `profile::an_operation_on_a_literal_stays_off_the_effect_runtime`
  (a small day 3 parser routes no operation; fails with requests split,
  47 routed). `handler_direct::literal_lists_of_alternatives_unroll_and_agree`
  now asks unrolling for at least as many copies of `oneOfFrom`, not
  more: with the literals known it is copied with unrolling off too.

### SW-7394: `oneOf` past its first alternative in a twin (20 Dec 2026)

- **Status:** measured, not built (estimate under the 2% bar on both
  parser benchmarks).
- **The question.** The SW-7388 review found the test's four-alternative
  `oneOf` unrolled only for its first alternative inside a handler twin,
  the rest left to the generic `oneOfFrom[handled]`, which calls each
  alternative through a closure.
- **Measured first** (IR from `STITCHWORT_DUMP_IR='*'` and the machine's
  `--profile` call counts, one copy of each real input, release build
  without dev features). Both benchmarks' `oneOf`s have two
  alternatives (Day 3's `instruction`, Day 18's `operand`), and both are
  already unrolled all the way in their twins: the first alternative is
  inlined, and the second is reached through `oneOfFrom[_][Nil][handled]`,
  a one-line copy calling the alternative's twin directly
  (`instruction.λ124[closure][handled]`, `operand.λ84[closure][handled]`,
  or inlined into `level[handled]`). No twin calls the generic
  `oneOfFrom[handled]`; it isn't in either program. The closure calls to
  alternatives the ticket is about: 0 on scan and on expressions. What's
  left is the one-line copy's call, 9,573 a copy of Day 3's input
  (about 1.9 M on scan ×200, a few instructions each: under 0.1% of
  30 G) **[estimated]**.
- **Prediction and stop line.** Under 0.1% on both against the 2% bar,
  so not built.
- **Where the gap is** (a probe with three alternatives parsed by
  `Parse.many` in a recursive function). The continuation of
  `valueOr (optional first) (() => oneOfFrom next rest)` has a twin of
  its own, `oneOfFrom.λ30[closure][handled](next, rest, found, state)`,
  which isn't inlined (it is a loop breaker with `oneOfFrom[handled]`)
  and only passes `next` and `rest` on. The specialiser copies a chain
  only for a function that takes it apart itself (`used_here`), and in a
  twin skips a known function that is only passed on, so the call
  `λ30[…](alt2, [alt3], …)` gets no copy, and `oneOfFrom[handled]`
  receives the rest as a run-time value. The two-alternative case
  escapes this because `λ30` is inlined there. A fix would copy a
  non-recursive forwarder for a chain it passes unchanged to a function
  that takes it apart; worth doing only if a benchmark or AoC day with
  three or more alternatives in a hot `oneOf` shows the closure calls.
- **Baseline** (`instructions.py --runs 1`, release build, no dev
  features): expressions 44.85 G, scan 30.08 G, bridge 23.10 G, disk
  31.80 G, octopus 9.12 G.

### SW-7379: does the first optimiser run lose a loop's `[reuse]` variant when it copies it for a closure? (20 Dec 2026)

- **Answer: no, by construction.** `reuse::apply` runs after the optimiser,
  the handler twins' run, TRMC and dead parameters (`lower.rs`), over the
  final program, and plans each global, copies for closures included, on
  its own body. The copies made for a closure are ordinary globals by then,
  so each gets a `[reuse]` variant where its body (or a call down it)
  builds a cell of a size some caller holds a token for. The dump of scan
  has `[reuse]` variants of `find[...][2]`, `find[...][3]`, `text.λ141[6]`,
  `oneOfFrom[7]` and `findAllFuel.%match1[37]`, all copies for closures.
  What SW-7374 saw in twins (the copy of `findAll` costing 2.7%) is
  therefore not a lost variant, and `used_here`'s special case stays as it
  is: its comment's reason is not what it says, but the guard still
  measured as a gain there (SW-7374).
- **The one loss found: the growth cap.** `MIN_GROWTH` (2,000 nodes) is
  the budget of a program under 8,000 nodes. Only scan reaches it: 23
  copies, 1,985 nodes added, `capped: true` (expressions 24 copies, 1,579
  nodes; bridge 22, 1,463; disk 25, 1,733; octopus 14, 1,217; none capped).
  With `MIN_GROWTH` at 8,000 scan gets 30 copies (2,623 nodes) and
  30.13 G becomes 30.05 G (-0.27%, one run) **[measured]**: under the
  0.5% bar, so not changed.
- Measured with a temporary print of `reuse::Stats` in `lower.rs` (not
  committed); baseline scan 30.13 G on this build.
### SW-7392: a short character literal is unrolled over (20 Dec 2026)

- **The problem.** After SW-7388 a text literal's characters are a
  constant, `chars"mul("`, but the optimiser couldn't take one apart:
  `stripPrefixBy[0](rest, chars"mul(")` looped over the literal, and
  `lengthOnto(chars"mul(", 0)` was a call on every match. The machine's
  profile of scan (input ×20): `stripPrefixBy` 685,063 calls, 12.5% self;
  `lengthOnto` 692,062 calls, 7.8%.
- **The change** (`crates/rt/src/opt.rs`). A match on a character list
  literal takes its arm: `Cons` of its first character (`MkChar(109)`)
  and a literal of the rest, still a shared constant of the pool (never
  built, never unique), or `Nil`. A literal of at most seven characters
  (`UNROLL_CELLS` with its end, as SW-7375's chains) is a chain a copy is
  unrolled over, and the copy is inlined where it was made, so
  `lengthOnto(chars"mul(", 0)` is `4` and `stripPrefixBy` compares
  `%Nat.equal(109, code)` and so on in straight-line code. Longer
  literals stay loops. SW-7375's guard (no unrolling where another
  argument computes, so `trmc`'s constant-stack builders keep their tail)
  now lets `Nat` arithmetic through (`lengthOnto`'s count): it calls
  nothing, so it hides no recursion. `STITCHWORT_UNROLL_CHARS=0` turns
  the rule off. Copies made in the run over handler twins, which counts
  copies from 0 again, are kept apart from the first run's names (a copy
  of `Std.List.decEq` was named `[34]` twice in the library).
- **A stack regression, fixed** (found in review). A list builder that
  starts a literal again (`| [] => build m "ab".toList (k + 1)`) was
  unrolled into copies that call themselves through a `let` between
  their cells, or call one another round a ring (`build[4]` → `[5]` →
  `[6]` → `[4]`); `trmc` sees neither, so 4,000,003 elements ran out of
  the machine's 2,000,000 frames where the function's own loop runs in
  constant stack. One variant (`['a', 'b']`, from SW-7375) already failed
  on main. Now, in a function that builds its result around a call of
  itself (`builds_around`), a chain is unrolled within the function only
  over the rest of the chain its copy was made for (`Simp::restarts`), so
  the restarting call stays the function's own and `trmc` makes it a
  loop. Chosen over teaching `trmc` to look through a `let` and to twin
  rings of copies: that is a new kind of loop for `trmc` (several
  functions, a cell's index carried round) for no measured gain, since
  scan and expressions have no such builder. Restricting it to builders
  matters: refusing every restart cost expressions 2.4% (45.27 G), whose
  precedence levels start again inside brackets, a recursion as deep as
  the brackets, not a loop. A copy that calls itself is not inlined where
  it's made.
- **Prediction and stop line** (before building): scan −2.8%
  (`lengthOnto` ~2.1%, `stripPrefixBy` ~0.7%), expressions small; stop
  under −1.4% on scan.
- **Instructions** (`instructions.py`, 1 run, release builds, before /
  after, **measured**): expressions 44.80 G / 44.21 G (−1.3%); scan
  30.12 G / 29.69 G (−1.4%, at the stop line); bridge 23.09 / 23.09;
  disk 31.80 / 31.82; octopus 9.12 / 9.12. Day 3 executable the same
  size, day 18 +1 KB. Machine profile of scan ×20: 0.888 s → 0.832 s,
  `stripPrefixBy` 214,081 calls (from 685,063), `lengthOnto` 589,522.
- **Left.** The remaining `lengthOnto` and `stripPrefixBy` calls are
  `pick`'s words (`"do()"`, `"don't()"`), turned into lists at run time
  inside `List.find`'s twin, where the pair isn't known (SW-7394's
  ground). Inlining every small copy where it's made, not only those
  for a literal, measured −1.9% scan and −1.5% expressions, but a copy
  for a literal list of constructors that inlined the next built more
  than the original and was refused as worse (`a_lambda_capturing_variables`
  lost its folded `map`).
- **After the stack fix** (same measure): expressions 44.20 G (−1.3%),
  scan 29.65 G (−1.6%), bridge 23.09, disk 31.80, octopus 9.12.
- **Tests.** `machine::list_builders_restarting_on_a_literal_dont_grow_the_stack`
  (the review's five variants, 4,000,003 elements each, default frames;
  failed before the fix) and `handler_direct::builders_restarting_on_a_literal_agree_in_few_frames`
  (machine and native, characters unrolled and not, 10,000 frames).
  `lower::a_short_literal_list_is_unrolled` (fails with the
  rule off), `handler_direct::character_literals_unroll_and_agree`
  (machine, native, rule on and off, with and without handler removal:
  empty, non-ASCII, seven and eight characters, `pick` of words).
  `lower::a_literal_and_its_comparison_are_known` now looks for the
  compared character rather than the literal, which is gone.

### SW-7399: a chain's records of constants are known to its copies (20 Dec 2026)

- **The problem.** After SW-7392, `pick`'s first word in 2024 day 3
  (`"do()"`) was matched in straight-line code, but the second
  (`("don't()", Dont)`) was not: `List.find`'s twin was unrolled over the
  rest of the list, `[("don't()", Dont)]`, but a chain's element that
  isn't a function was left open, so the copy took the pair as a
  parameter and called the generic `pick.λ92[handled]`, which made the
  word's characters from its text on every try. Machine profile of scan
  (input ×20): 190,982 `%TextToList`, `stripPrefixBy` 214,081 calls. In
  native code that lambda was 28% of scan's samples (`sample`), most of
  it making and freeing the seven-cell list.
- **The change** (`crates/rt/src/opt.rs`). A chain's element that is a
  record of constants (literals, globals and constructors of them,
  through the variables bound to them; `SHAPE_DEPTH` deep) is kept in the
  shape rather than left open (`Simp::chain`, `Simp::closed_data`), and
  is then read from a constant made for it, one per value
  (`Simp::element_constants`), so the copy takes it apart at compile time
  and, where it uses it whole (`Some(choice)`), loads it rather than
  building it. `pick`'s lambda is then copied for the known pair, and
  `%TextToList("don't()")` is `chars"don't()"`, unrolled. The same rule
  makes the `MkChar`s of `newline`'s `['\r', '\n']` constants.
- **Prediction and stop line** (before building): scan −2% (1.9 M tries
  at ~300 instructions of 29.6 G), others flat; stop under −1% on scan.
- **Instructions** (`instructions.py --runs 1`, two `task build:base`
  builds, main de4b6cc22b / the change, **measured**): scan 30.35 G /
  23.12 G (**−23.8%**); expressions 45.25 / 44.96 (−0.6%); bridge
  23.38 / 23.41 (+0.1%); disk 32.03 / 32.33, rerun with 3 runs each
  31.96 / 32.02 (+0.2%; the base's own runs spread 0.45%: noise, and
  disk's changed functions, its line-break parsers, run about once);
  octopus 9.16 / 9.16. The prediction was 12× too low: it costed the
  conversion at the machine's price, but native code makes and frees the
  list through the runtime's generic `Value` paths (`chars_of`,
  `drop_glue`, `mi_malloc`/`mi_free`), about 3,800 instructions a try.
  Native scan ×200 (one run, wall): 2.78 s / 1.98 s. Machine profile ×20:
  `%TextToList` 190,982 → 0, `stripPrefixBy` 214,081 → 19,500.
- **Left.** `lengthOnto` is still 584,482 calls on scan ×20: they are
  `natDigits`' and `span`'s lengths of run-time lists, not words (SW-7392
  had them as `pick`'s). The copy for `"don't()"` still calls
  `lengthOnto[28](0)` on success rather than knowing 7 (rare).
- **Stack.** No new unrolling: the chains copied are the same, with
  fewer values open. A builder restarting on a list of records
  (`[(1, "ab"), (3, "cde")]`, 4,000,003 elements) runs to the end on the
  machine and natively, before and after.
- **Tests.** `lower::a_records_text_in_an_unrolled_chain_is_known`
  (`pick` of two words in `findAll`: the lambda `find`'s copy calls has no
  `%TextToList`; on main it is the generic one, which has).

### SW-7391: bind a scrutinised constructor's fields so the match takes its arm (20 Dec 2026)

- **Status:** measured, not built (under the 2% bar on every benchmark).
- **Problem.** `learn` knows a constructor only when its fields are
  trivial, so `let v9 = Some(call); match v9 {…}` (`Std.List.filterMap`
  on Day 9) still builds the `Some` and matches it.
- **Prototype** (not merged; patch in the lane's scratch folder). In
  `let_with`, a constructor (not a request) whose fields aren't all
  trivial takes the existing split into `let`s of its fields, simplified
  by `let_all` in their scope (SW-7390's path), when the `let`'s body is
  a data match on the bound slot. Switch `SW_BIND_FIELDS`, one binary.
- **Measured** (`instructions.py --runs 1`, native, release build
  without the dev feature, base = `main` at e50b2c5be0):

  | program | base | switch off | switch on | change |
  |---|---:|---:|---:|---:|
  | expressions | 45.25 G | 45.25 G | 45.11 G | -0.3% |
  | scan | 30.34 G | 30.34 G | 30.27 G | -0.2% |
  | bridge | 23.38 G | 23.37 G | 23.17 G | -0.9% |
  | disk | 32.03 G | 32.02 G | 31.70 G | -1.0% |
  | octopus | 9.15 G | 9.15 G | 9.15 G | 0 |

- **Why so little.** The `Some` cell avoided per element is a small
  allocation among the thousands of instructions of work each element
  carries; the rule fires, but only a percent shows on the two programs
  that use `filterMap`-shaped code most. The prototype is correct on
  these five programs (same answers).

### SW-7404: `Parse.nat` reads its digits in one pass, with no list (20 Dec 2026)

- **The problem.** `Parse.nat` was `span isDigit`, then `map digitValue`
  and `Nat.fromDigits`: each number built the run of digits as a list
  (`spanOnto`, then `reverseOnto`), counted it for the handler's offset
  (`lengthOnto`), mapped it and folded it. The machine's profile of day 18
  put this at about a quarter of the run (docs/proposals/parse-literal-text.md
  §7). On native code it is less: the baseline's sample of expressions
  (busy thread, 2,865 samples, **measured**) had `spanOnto` +
  `reverseOnto` 63 samples (2.2%), nat's `lengthOnto` 12 to 20 and its
  `map` copy up to 94, so about 4 to 6% **[estimated from the samples]**.
- **The change** (std only, `Parse/Chars.sw`). `nat` takes a mark, walks
  its input with `Parse.digitRun` (a tail-recursive loop that keeps the
  value, the count and the rest; a digit's value is `code - 48`), and
  resets to the mark past the digits, or fails with "expected a number"
  where it started. Inside a handler twin `mark` and `reset` are reads
  and writes of the state, so a number costs one loop and one
  `DigitRun` record. Every statement about `nat` is unchanged
  (`readsNat`, `runsNat`, `declinesNat`, `runFromNatThere`), with new
  proofs; the new lemmas are `Parse.digitRunAppend`,
  `Parse.runFromNatAbsent`, `Parse.readsNatSplit` and
  `Char.digitValueOfAsciiDigit`. No input is read differently: the same
  digits, the same value, the same error at the same column.
- **Prediction and stop line** (stated before building): expressions −3
  to −5%; stop if under −2%.
- **Instructions** (`instructions.py`, 1 run, `task build:base` of `main`
  and of each version, before / after, **measured**): first version
  (`digitValue.getOrElse 0` per digit): expressions −5.66%, bridge
  −0.82%, disk −0.90%, scan −0.10%, octopus −0.08%. Final version
  (`code - 48`): expressions 45.27 G / 42.46 G (−6.22%); scan 30.37 G /
  30.34 G (−0.11%); bridge 23.42 G / 22.90 G (−2.21%); disk 32.28 G /
  32.02 G (−0.78%); octopus 9.16 G / 9.15 G (−0.08%); geomean −1.91%.
- **Left.** `digitRun` itself is about 2% of expressions' busy samples
  (62 of 2,898, **measured**, the machine loaded). The largest list work
  left in day 18 is `operator`'s `operators.map` on every try (§7's second
  finding, a `Parse.pickBy` combinator). `natDigits` still spans; it
  counts its digits before deciding, so the same change there needs its
  own lemma work.
- **Tests.** `lower::nat_reads_its_digits_without_a_list` (no
  `spanOnto`, and one `lengthOnto`, the start state's, in a program that
  runs `nat`; fails on `main`'s std), std's `Parse: nat` tests and a new
  `Parse: nat, leading zeros`.

### SW-7409: `Parse.natDigits` reads its digits in one pass, as `nat` does (20 Dec 2026)

- **The problem.** After SW-7404, `Parse.natDigits atLeast atMost` still
  took its digits with `span isDigit` (`spanOnto`, `reverseOnto`), counted
  them with `length`, and mapped and folded them, before checking the
  count. `scan` (2024 day 3) reads every `mul(X,Y)`'s numbers with it.
  The baseline's samply profile of scan (busy thread, 1,639 samples,
  **measured**): `spanOnto` 0.5%, `reverseOnto` 0.6%, the digit fold
  0.4%, with `lengthOnto` (4.0%) and `List.map` shared with other callers.
- **Prediction and stop line** (stated before building): scan −0.5 to
  −1.5%, the others flat; stop if every benchmark moves under 2%.
- **The change** (std only, `Parse/Chars.sw`). `natDigits` takes a mark,
  walks the input with `Parse.digitRun`, and if the count fits resets
  past the digits and gives the value; otherwise it fails with
  `natDigitsFailure` where it started (no reset needed, as nothing was
  read). No input is read differently. `readsNatDigits` and
  `runsNatDigits` keep their statements, with new proofs; new lemmas
  `Parse.runFromNatDigitsFits`, `Parse.runFromNatDigitsMisfit` and
  `Parse.readsNatDigitsSplit`.
- **Instructions** (`instructions.py`, 1 run, `task build:base` of `main`;
  the change is std only, so the same binary was run with
  `STITCHWORT_STD_DIR` at the changed std, **measured**): scan 23.05 G /
  22.26 G (**−3.43%**), more than predicted; expressions 38.26 G / 38.24 G
  (−0.05%), bridge 22.88 G / 22.90 G (+0.09%), disk 32.05 G / 32.04 G
  (−0.03%), octopus 9.16 G / 9.15 G (−0.11%).
- **Tests.** `lower::nat_digits_reads_its_digits_without_a_list` (no
  `spanOnto`, one `lengthOnto`, in a program that runs `natDigits 1 3`;
  fails on `main`'s std), std's `Parse: natDigits` tests, the accept and
  reject examples, and checks of 2024 days 3 and 17.
### SW-7407: freeing a list of shared items needs no work list; a text's characters look up the ASCII cells once (20 Dec 2026)

- **The question.** SW-7399 found native code paid about 3,800
  instructions to turn a seven-character text into a list and drop it.
  Where else do compiled programs build short lists at run time, and what
  makes it so dear?
- **Profile** (`sample` of the five native executables of `main` at
  eac7e0d5c9, busiest thread, `profile:tree`, **measured**). Shares are of
  the thread's samples:

  | program | samples | generic drop (`sw_drop_words`, `sw_drop_reuse`) | of it, `value::free`'s work list | `%TextToList` (`chars_of`) | `sw_prim` in all |
  |---|---:|---:|---:|---:|---:|
  | scan | 1,262 | 29% | 18% (`State.note` dropping `expected`, 12.5%) | 0.2% | 8.6% (5.3% handler entry) |
  | expressions | 2,364 | 25% | 14% | 9.3%, all `pickBy`'s run-time words | 18.7% |
  | bridge | 1,431 | 17% | 14% | 6.3% (`List.map` of texts) | 12.7% |
  | disk | 3,052 | 18% | | 0.4% | 0.4% |

  Octopus's report had no threads (the run ended before `sample`
  attached), so it isn't ranked.
- **Why a short list is dear.** Building: each character was a
  thread-local lookup of the cached ASCII cells (`char_value`: TLS,
  `RefCell` borrow, check, clone) and a `mi_malloc`; the lookup was 36% of
  `chars_of`, `malloc` 35%. Dropping: a `List Char` cell has two deep
  fields (the character is a shared cell), so `Fields::drop` took the
  general path, a heap `Vec` work list grown as it went, pushing every
  character only to give up its reference later; `free_chain`, the path
  without a work list, only took cells with one deep field. Also each
  `sw_prim` call collected its argument pointers into a heap `Vec`.
- **The change** (`crates/rt`, runtime library only; native code and the
  machine both use it):
  - `value.rs`: a cell being freed leaves its first *shared* deep field in
    place (`take_owned_from`, `owned_fields`), to be given up with the
    cell: only a decrement, provided the cell goes before anything taken
    out of it is freed. The walks already drop a value before its
    children; `Fields::drop`, which frees the taken fields before the
    cell's own `Rc` drops it, now gives the shared field up first
    (`give_up_shared`). Without that, a chain of cells each holding the
    next value twice freed the next one inside the cell's drop, nested,
    and overflowed the stack (the new test caught it in the first
    version, which the A and B counts below measured). Only one may stay:
    a second shared field goes to the work list as before. A list of
    shared items (characters, constants, shared records) is then freed
    along `free_chain`. Closures and arrays keep the old rule. Cells are
    freed in the same order; only when a shared item's count goes down
    moves (with its cell, not after all of them).
  - `value.rs`: the work list is a `SmallVec` of eight on the stack
    (`WorkList`), borrowed by `free`.
  - `prims.rs`: `chars_of` looks the ASCII cells up once per text.
  - `native_abi.rs`: `sw_prim`, `sw_test` and `sw_prim_owned` gather
    their arguments in a `SmallVec` of four.
- **Prediction and stop line** (before measuring): the drop change
  expressions −2 to −4%, bridge −1 to −2%, disk about −1%, scan −0.5%;
  the rest expressions about −3% more, bridge −2%; stop if no benchmark
  moves 2%.
- **Instructions** (`instructions.py --runs 1`, `task build:base` builds,
  **measured**): main eac7e0d5c9 / A, the first drop change alone /
  B, everything in its first version / final (d4933fd59f, with
  `give_up_shared`): scan 23.09 G / 22.81 / 22.44 / 22.63 (**−2.0%**);
  expressions 38.24 / 36.96 / 34.70 / 34.98 (**−8.5%**); bridge 22.89 /
  22.02 / 21.39 / 21.54 (**−5.9%**); disk 32.04 / 31.30 / 31.06 / 31.25
  (**−2.5%**); octopus 9.15 / 9.17 / 9.20 / 9.22 (**+0.8%**; base and B
  three runs each, spread 0.05%, so real; not chased: octopus's report
  had no threads to look at). Every run's output matched `expected.txt`.
- **Left.** The `%TextToList` calls themselves remain: expressions'
  `pickBy` words are run-time texts (D4136's fusion would remove them);
  bridge's come from a `List.map` over texts. Scan's largest remaining
  list work is `State.note` building and dropping `Literals` lists on
  every failed try (std Parse, `noteWords` maps the words each time).
  `sw_prim`'s `handlers::entry` (5% of scan) is untouched.
- **Tests.** `value::tests::a_shared_item_is_given_up_with_its_cell`
  (the alloc trace: a shared item's reference goes before the last
  cell's free; on `main` all its `dec`s come after) and
  `value::tests::shared_fields_are_freed_without_recursing` (two million
  cells of one shared item, and a chain of cells each holding the next
  twice, which would overflow the stack if both stayed in place).

### SW-7415: Parse's expected words made lazily: slower, not kept (20 Dec 2026)

- **The question.** SW-7407 found scan's `State.note` dropping its
  `expected` list at 12.5% of samples: `pick` and `pickBy` note
  `Literals (words mapped)` on every failed try, which scan's `findAll`
  makes at nearly every position, and the next position's note drops it.
  Would noting the words without building them pay?
- **Profile** (`profile:check --stdin` of the native scan of `main` at
  bd8ae3676d, 1,225 samples, **measured**): `State.note` 205 samples
  (16.7%), 174 of them `sw_drop_reuse` freeing the old `expected`;
  `List.map` (noteWords' words) 60 (4.9%). Per position the dropped list
  holds about six cells: two conses, `Literal "mul("`, `Literals`, and the
  map's two conses.
- **The change tried** (std only): `Literals (texts: () → List Text)`, the
  texts made by `Parse.Problem.shown`/`widest` only when a failure is
  shown; `noteWords` and `pickByFound` note `Literals (() => …map…)`.
  Every statement kept, the same messages; `Parse.pickByIsPick` and
  `runsNoteWords` checked unchanged (the `rewrite List.mapMap` works under
  the lambda).
- **Prediction and stop line** (before measuring): scan −5 to −8%,
  expressions −1 to −3%, the rest about 0; stop if no benchmark moves 2%.
- **Instructions** (`instructions.py --runs 1`, the `build:base` binary of
  bd8ae3676d, std from the worktree by `STITCHWORT_STD_DIR`, **measured**):
  scan 21.86 G → 22.61 G (**+3.4%**), expressions 34.97 → 34.30
  (**−1.9%**), bridge 21.54 / 21.54, disk 31.28 / 31.27, octopus 9.22 /
  9.22. The map is gone from scan's profile, but `State.note`'s drop grew
  (174 → 223 samples), with a new `Rc<Fun>::drop_slow`, and
  `_mi_malloc_generic` under `sw_prim` went from 11 to 53 samples.
- **Why.** A native closure is a `Fun::Closure` in an `Rc` with its
  captures in a `Box<[Value]>`: two Rust allocations, freed by
  `drop_slow`, against the two small cons cells of a two-word map. Scan
  pays about 210 more instructions per position (0.75 G over 3.59 M).
  Expressions' `pickBy` maps longer word lists, so there the thunk wins,
  but under 2%.
- **Not kept.** Stop line reached. A lazy constructor for `pickBy` alone
  (keeping `pick` eager) would break `Parse.pickByIsPick`: the two would
  note different problems, so the states differ. What would pay instead:
  a cheaper native closure (one allocation, captures inline), or `pick`'s
  words as a constant when its choices are (specialising `pick` on a
  constant list, so the optimiser lifts `choices.toList.map .fst`).

### SW-7418: native operations read their arguments in place (20 Dec 2026)

- **Question** (SW-7407 review, follow-up 1): SW-7407 made `sw_prim`,
  `sw_test` and `sw_prim_owned` gather their arguments in a
  `SmallVec<[_; 4]>` instead of a `Vec`, and octopus went +0.7%. The
  argument array native code passes (`pointer_array`: an 8-aligned stack
  slot of at least one word, holding `n` pointers to spilled live values)
  already is a `&[&Value]`. Does reading it in place pay?
- **The change**: `sw_prim` and `sw_test` take
  `slice::from_raw_parts(args.cast::<&Value>(), n)` (`arg_refs`), with no
  copy. `sw_prim_owned` owns its arguments, so a borrowed slice doesn't
  fit; it hands `eval_owned` the lazy reading iterator instead of
  collecting into a `SmallVec` first, since `eval_owned` collects again
  itself (or, for a consuming array native, reads them one by one).
- **Prediction and stop line** (before building): octopus −0.5 to −1%,
  the others −0.1 to −0.5%; stop if no benchmark moves 0.5% and octopus
  doesn't recover.
- **Instructions** (`instructions.py --runs 3`, medians, `build:base`
  binaries of b03785f266 and b6d3409ef7, **measured**): octopus 9.22 G →
  9.13 G (**−1.0%**, below SW-7407's start), scan 21.89 → 21.64
  (**−1.1%**), expressions 35.32 → 34.43 (**−2.5%**; the base's spread
  was 1.1%, its minimum 35.23, so at least −2.3%), bridge 21.63 → 21.41
  (**−1.0%**), disk 31.26 → 31.25 (0.0%).
- **Kept.** More than predicted on every program but disk: besides the
  copy, the `SmallVec` was a stack value of about five words to set up,
  with a spill check per element, on every call (estimated, not
  profiled), and `sw_prim_owned`'s argument list was built
  twice.
### SW-7420: a closure keeps up to two captures inline (20 Dec 2026)

- **The question.** SW-7415 found a native closure costs two allocations,
  an `Rc<Fun::Closure>` and a `Box<[Value]>` for its captures, so a
  one-capture closure costs more than a two-cell list. Would one
  allocation pay?
- **Profile** (`profile:check --stdin` of the five native executables of
  `main` at 354bc76f27, busiest thread, **measured**): closures are a
  small share of the benchmarks. Scan has no `sw_closure` samples at all
  and `Fun`'s drop is 7 of 1,606; expressions has `sw_closure` at 65 of
  4,179 (1.6%, `mi_malloc` half of it) and `Rc<Fun>::drop_slow` 33 (0.8%);
  bridge `sw_closure` 9 of about 1,790. A probe (2M one-capture closures,
  `x => x + k`, made into a list, then each called and dropped; 20 rounds
  of 100,000) is where it shows: `sw_closure` 27% of samples,
  `Rc<Fun>::drop_slow` 33%, and within that `Fun`'s drop 16% setting up
  and walking an empty work list for captures with nothing deep in them.
- **The change** (`crates/rt`, `crates/native`): `Fun` is 64 bytes for
  its larger variants (`Resume`, `Jumped`), and a closure used 24. Its
  captures are now a `Captures`: a `repr(C)` union of two inline values or
  a boxed slice, then the count (56 bytes, so `Fun` stays 64). A closure
  of up to two captures is one allocation. Native code's `Captured` knows
  the lambda's capture count (the same for every closure of it,
  `Program::validate`), so for a small closure it reads at a fixed offset
  in the closure, with no load of an address; a closure of three or more
  is as before. `probe_layout` checks both layouts. Also: a closure whose
  captures hold nothing deep returns from its drop at once (the call
  counts are unchanged: an empty walk isn't counted). The thin-DST and
  separate header options weren't tried: both take closures out of `Fun`,
  which every apply path matches on, for no more saving than this at one
  or two captures.
- **Prediction and stop line** (before measuring): expressions −0.5 to
  −1.5%, bridge −0.3%, the rest about 0; the probe −15 to −25%. Stop if
  no benchmark moves 2% and the probe gains under 20%.
- **Instructions** (`instructions.py --runs 1`, `task build:base` builds,
  **measured**; probe by `/usr/bin/time -l`): main / A, inline captures
  alone / D, the early drop alone (on main) / B, both (kept):

  | | main | A | D | B |
  |---|---:|---:|---:|---:|
  | probe | 1.567 G | 1.413 (−9.8%) | 1.384 (−11.7%) | 1.222 (**−22.0%**) |
  | scan | 21.87 G | +1.68% | −0.03% | +0.08% |
  | expressions | 34.99 G | +0.62% | −0.49% | **−0.94%** |
  | bridge | 21.55 G | +0.65% | −0.07% | 0.00% |
  | disk | 31.27 G | +0.15% | +0.09% | −0.04% |
  | octopus | 9.23 G | −0.09% | −0.10% | −0.07% |

  A's scan regression went away with the early drop, so it was probably
  in how `Fun`'s drop was compiled, not in the layout: scan makes almost
  no closures (not chased further). A third
  try, copying the inline captures with one `copy_nonoverlapping`, made
  the probe 1.2% slower than B (a call to `memcpy` for a variable count)
  and was dropped. Every run's output matched `expected.txt`.
- **Kept**: the probe clears its line (−22%), the benchmarks move under
  2%. What it buys is for code that makes closures: lazy values and
  continuation-style std (SW-7415's lazy `Literals` lost to the two
  allocations).
- **Left.** A `Pap` is still two allocations (`args: Box<[Value]>`); a
  pap of one argument would fit beside its head the same way. `sw_closure`
  still pays the `Fun`'s `mi_malloc`; that is the cost of any cell.
- **Tests.** `value::tests::few_captures_are_in_the_closure` (zero to two
  captures sit inside the `Fun`'s allocation, three don't; fails on
  `main`), `value::tests::closure_chains_are_freed_without_recursing`
  (1M-deep chains of closures of one, two and three captures, holding the
  next once or twice), `native_abi::tests::the_layout_probe_passes` (both
  layouts), and the census's byte count for a two-capture closure.

### SW-7421: a call whose every argument is known data is a constant made at compile time (20 Dec 2026)

- **The problem.** SW-7415 found `pick`'s failure note
  (`noteWords`: `Literals (words.toList.map .fst)`) mapped its literal
  choices on every failed try: in scan's IR, `pick`'s lambda calls
  `Std.List.map[empty][9](Cons(v2, v4))` with the pairs built from
  literals, at nearly every position of the input (about 3.6 M on the
  benchmark). Its profile had `List.map` at 4.9% of samples and
  `State.note` dropping the old `expected` (whose cells include the
  map's two conses) at 14%. The specialiser already makes a copy of a
  recursive function for a literal list (SW-7399's chains, with records of
  constants among the elements), but refused a call whose *every*
  argument is known with nothing open: such a copy takes no parameters.
- **Measured before building** (`STITCHWORT_DUMP_IR` with a trace of
  the refused calls, on the five benchmarks' days): scan has one such
  call (`map` of `pick`'s two pairs), expressions one site (`pickBy`'s
  operator words, `" + "` and `" * "`, three folds), bridge, disk and
  octopus none.
- **The change** (`crates/rt/src/opt.rs`, `Simp::folded_call`). A copy
  for a call with every argument known and nothing open is made as a
  *constant*, simplified at once (as early copies are), with its
  chains' bookkeeping so that its call on the rest of the chain is a
  fold of its own. If its value comes to closed data (a literal, a
  constant, or a constructor of these that `note_constant` knows) of at
  most `FOLD_SIZE` (64) nodes, counting the constants it reads
  (`Simp::data_size`), the call is that value, or a load of the
  constant; otherwise the constant is emptied and left unused (pruned),
  and the call gets a copy for the functions and dictionaries among its
  arguments without the data (`Simp::plain_data`), as it would have
  before the data was known: in `examples/accept/nat-shaped.sw`, `map
  label` of a list `filterMap` now folds is still copied for `label`
  (without that fallback the copy was lost and the machine took 260
  steps, not 258; with it, 252). So nothing is computed at run time that
  wasn't: a constant computed when first used would keep its value for
  the run and could compute it where the call didn't. At most 32 tries
  per function (`FOLDS_PER_FUNCTION`); the copies' existing bounds
  (`EARLY_DEPTH`, `UNROLL_CELLS`, `SHAPE_DEPTH`) bound the rest. It is
  general: any function called on literal data, not only Parse's.
  `pick`'s note becomes `Literals(Std.List.map[empty][9].%300)`, a
  load of the constant list `["do()", "don't()"]`.
- **Prediction and stop line** (before measuring): scan −5 to −9%,
  expressions −1 to −3%, the others flat; stop if no benchmark moves 1%.
- **Instructions** (`instructions.py --runs 3`, medians, `build:base`
  binaries of main 14f4138782 and the change a0fe194f11, **measured**):
  scan 21.70 G → 19.28 G (**−11.1%**), expressions 35.18 → 34.22
  (**−2.7%**), bridge 21.51 → 21.44 (−0.3%; the base's spread was
  1.9%), disk 31.41 → 31.32 (−0.3%), octopus 9.16 → 9.14 (−0.2%);
  geomean −3.0%. The final commit b741828560 (with the fallback below),
  against the same base: scan 19.28 G (**−11.1%**), expressions 34.20
  (**−2.8%**), bridge 21.42 (−0.4%), disk 31.23 (−0.6%), octopus 9.13
  (−0.3%); geomean −3.1%. Every run's output matched `expected.txt`.
  More than predicted on scan: besides the map, the lambda no longer
  builds the three cells of the pairs' list on every try. Building
  scan natively takes the same time (1.2 s / 1.1 s, two runs each).
- **Code size** (`stitchwort build --native` of each day, final commit,
  **measured**): executables scan 0 bytes, expressions +32, bridge,
  disk and octopus −112 (the version string and padding); native
  instructions (`STITCHWORT_NATIVE_SIZES`, summed) scan 6,073 → 6,061,
  expressions 7,221 → 7,211, the others unchanged.
- **Tests.** `lower::a_call_on_a_literal_list_is_a_constant` (`map .fst`
  of a literal list of pairs in a loop: no call of `map`, no pair
  built; on main both are there) and `lower::a_large_value_is_not_folded`
  (a list of 14 folded, one of 56 left a call); both fail with the fold
  turned off. Three IR snapshots changed the same way, a call on a
  literal list now a constant (`a_lambda_capturing_variables`,
  `a_pure_use_of_map_has_no_row_dispatch`, `recursion_on_lists`), and
  `nat_shaped_types_agree_on_every_runner`'s least step limit went from
  258 to 252.

### SW-7425: a pap keeps one argument inline (22 Dec 2026)

- **The question.** SW-7420 left a `Pap` as two allocations, the `Fun`
  and a `Box<[Value]>` of its arguments. Would a pap of few arguments
  inside its `Fun` pay, as closures of few captures did?
- **Census first** (`value-census` runtime library, the five native
  executables of main bc5923d982, **measured**): paps are only in
  expressions, 5,314,323 of them (about 8% of its 65M allocations) with
  7,298,645 arguments; the other four make 3 each. Of expressions'
  paps, 3.33M have one argument and 1.98M two (from the census's byte
  totals before and after the change); none more. `sw_pap` makes 1.47M,
  the rest are `direct::handlers::entry`'s twin paps (`DirectEntry`).
- **The change** (`crates/rt`): `Captures` becomes `Held<N>`, the same
  `repr(C)` union of `N` inline values or a boxed slice, then the count;
  `Captures` is `Held<2>` (56 bytes) and a pap's `args` a `PapArgs`,
  `Held<1>` (32 bytes, beside its 24-byte head: `Fun` stays 64). Two
  arguments inline would need 80 bytes. Native code never reads a pap's
  arguments (`sw_apply_prepare` and the slow apply do, in Rust), so no
  native offset or `probe_layout` check changes. The machine's pap
  (`from_exact` of its registers' drain), `sw_pap` and `entry` build one
  with no second allocation; the slow apply's under-application still
  goes through its argument vector (none on expressions). Second:
  a pap whose head is shared (a global's or a twin's function value)
  gives the head up first, a decrement, then frees its arguments as a
  closure's drop does, without a work list when at most one is deep.
- **Prediction** (before measuring the second part): expressions −1 to
  −2%, the others flat.
- **Instructions** (`instructions.py --runs 3`, `task build:base` builds,
  base and lane runs alternated, two rounds, **measured**):

  | | main | inline only (a6c54db168) | both (eb8ed2ebab) |
  |---|---:|---:|---:|
  | expressions | 33.86 G | −0.23 to −0.29% (5 runs) | **−2.14 / −2.29%** |
  | scan | 19.27 G | | −0.14 / −0.18% |
  | bridge | 21.42 G | | +0.01 / −0.10% |
  | disk | 31.23 G | | +0.21 / +0.03% |
  | octopus | 9.14 G | | −0.02 / +0.05% |

  A first base run gave expressions 34.45 G and bridge 21.69 G, 1-2%
  above every later run of the same binary; alternating rounds settled
  it. A probe (20 rounds of a list of 100,000 one-argument paps
  `add3 k`, each applied to `1 2`), `/usr/bin/time -l`, two runs each:
  2.527 G → 2.328 G (−7.9%) inline only, 2.023 G (**−20.0%**) both; peak
  memory 19.5 MB → 16.3 MB (−16%). Every benchmark run's output matched
  `expected.txt`.
- **Tests.** `value::tests::few_pap_arguments_are_in_the_pap` (zero to
  three arguments, made from a vector, an iterator and moved from memory
  as `sw_pap` does: up to one sits inside the `Fun`; doesn't compile on
  main, where a pap's arguments are always boxed) and
  `value::tests::pap_chains_are_freed_without_recursing`.

### SW-7417: closures and paps give up one shared value with themselves (22 Dec 2026)

- **The question.** SW-7407 let a cell keep one shared field in place
  and give it up with itself, a decrement, instead of pushing it on a
  work list; SW-7425 did it for a pap's shared head at the root. Do
  closures and arrays have the same chance?
- **Counts first** (`call-counts` runtime library with temporary
  probes, the five native executables of main 21801313b8,
  **measured**). Arrays: none. Only octopus frees arrays with several
  deep elements (4,333), and none of them would lose its work list.
  Closures and paps: only expressions. Of its 3.02M closure frees,
  837,900 freed at the root with several deep captures took a work
  list, and for 234,000 of them every deep capture but one was shared.
  Inside work-list walks, 4.39M shared values were pushed only to be
  popped and given up: 1.44M closure captures and 2.95M pap arguments
  (of paps whose head is not shared, so SW-7425's path doesn't apply).
  The other four benchmarks have fewer than 600 closures and 3 paps
  each. Estimate before the change: expressions −0.4 to −0.5%.
- **The change** (`crates/rt/src/value.rs`): `Fun::take_children`
  keeps a closure's first shared capture in place
  (`take_owned_from`, as for a cell), and a pap's shared head or else
  its first shared argument; `Fun::drop` gives the kept value up
  (`give_up_kept`) before freeing what it took out. `Fun::drop` frees a
  closure, or a pap whose head is given up or not deep, through
  `owned_fields`: no work list when at most one deep value is unshared.
  `free_chain` uses `owned_fields` for closures too, so a chain of
  closures each capturing a shared value beside the next link has no
  work list. Arrays are unchanged.
- **Effect on the walks** (expressions, call counts, **measured**):
  work-list walks 9.70M → 6.83M, values taken off them 30.25M →
  24.47M; closure frees with a child to move out 1.34M → 0.84M, paps
  3.84M → 1.47M.
- **Instructions, first measurement** (`instructions.py --runs 3`,
  base and lane alternated, two rounds; disk and octopus two more
  rounds of 5 runs, **measured**). Both sides were *incremental*
  release builds without dev features: main 21801313b8 by `task
  build:base`, which keeps the dev shell's
  `CARGO_PROFILE_RELEASE_INCREMENTAL=true`, and 065353d0db by `cargo
  build --release -p stitchwort-cli -p stitchwort-standalone` inside
  `nix develop` with the compiler wrapper unset (so also incremental):

  | | main | lane |
  |---|---:|---:|
  | expressions | 33.16 / 33.12 G | **−1.78 / −1.63%** |
  | scan | 19.26 / 19.25 G | −0.16 / −0.10% |
  | bridge | 21.42 / 21.42 G | 0.00 / 0.00% |
  | disk | 31.11 / 31.31 / 31.29 / 31.24 G | +0.96 / +0.06 / +0.42 / +0.54% |
  | octopus | 9.14 / 9.14 / 9.15 / 9.14 G | −0.55 / −0.55 / −0.66 / −0.55% |

  Expressions gained four times the estimate: the 4.39M pushes cost
  more than the ~35 instructions each assumed, or the shorter walks
  saved more. Disk, which frees no closures or paps, rose about 0.4%
  (its base runs spread 0.6%, so roughly within noise, but the lane's
  were above every base round); it must come from the shared code of
  `free_chain` or `free`, whose cell paths are unchanged in source.
  Marking `Fun::take_children` `#[inline(never)]` (so `free`'s loop
  doesn't inline the larger pap and closure arms) left disk at +0.38 /
  +0.16%, and was dropped.
- **Instructions, matched non-incremental builds** (after the Opus
  review, docs/reviews/SW-7417-review.md, which found `build:base`
  incremental and traced disk's rise to `free_chain`'s cell loop being
  merged with the closure loop; **measured**). All three sides built
  inside `nix develop` with `CARGO_PROFILE_RELEASE_INCREMENTAL=false`
  exported and no compiler wrapper, `cargo build --release -p
  stitchwort-cli -p stitchwort-standalone`: main 21801313b8 and the
  lane at 16c83a6ad3 (runtime as 065353d0db) by `task build:base`
  under `env CARGO_PROFILE_RELEASE_INCREMENTAL=false`, variant C (the
  review's suggestion: `free_chain` scans inside each arm through an
  always-inlined `chain_child`, so the cell arm gets its own loop) by
  cargo into its own target folder. `instructions.py --runs 3`, base,
  lane and C alternated, two rounds:

  | | main | lane | C |
  |---|---:|---:|---:|
  | expressions | 32.94 / 32.94 G | **−1.12 / −1.06%** | −0.73 / −0.82% |
  | disk | 31.50 / 31.49 G | **−0.25 / −0.44%** | +0.16 / +0.19% |

  In the build users get, disk doesn't rise at all, and expressions
  gains about 1.1% (the incremental build's 1.7% was partly its own
  codegen). C is worse on both, so it was dropped. Every benchmark
  run's output matched `expected.txt`.
- **Tests.** `value::tests::chains_capturing_a_shared_value_are_freed_without_recursing`:
  million-link chains of closures (the shared value first or last
  among the captures) and paps (of a head owning nothing, and of one
  owning a cell, so each link takes a work list), each capturing one
  shared value beside the next link, with and without a reference to
  it outside the chain; it is given up once per link.
  `value::tests::a_kept_value_shared_only_with_what_is_taken_out_is_given_up_first`
  (the review's): the kept value's only other reference is inside what
  is taken out, in four shapes (closure through `free_chain` and
  through the work list, pap of a deep head and of a head that isn't
  deep); with the give-up moved after the frees in `Fun::drop` it
  aborts with a stack overflow, as committed it passes.

### SW-7433: constructors built from constants alone are constants (22 Dec 2026)

- **The problem.** SW-7421's review saw closed constructor values bound by
  `let` inside function bodies (`MkPair("do()", Do)` in scan's
  `instruction` lambda) built on every call. SW-7399 and SW-7421 make
  constants only where the specialiser copies or folds a call.
- **Measured before building** (`STITCHWORT_DUMP_IR='*'` of the five
  benchmarks' days, and `run --machine --profile` call counts on scan's
  real input). Every day's functions build such values, mostly on a
  parser's failure paths: `Expected("a number")`, `Message("expected a
  digit")`, `Literal(")")`, `Literals(...)`, `Done(None)`,
  `L(%stop(UnitValue))`, and `instruction`'s pair. On scan's real input
  `instruction`'s handled twin runs 9,573 times (its pair once per call,
  `Literals` and the `%stop` request on each of its 8,845 misses) and
  `Parse.text`'s twin 10,259 (a `Literal` note per failed try). Estimated
  at 1-2% of scan's instructions, above the 0.5% bar.
- **The change** (`crates/rt/src/opt.rs`, `share_closed_data`, run in
  `lower.rs` after the direct pass and before pruning and TRMC). In every
  function and lambda body, a constructor with fields whose fields are
  literals, globals, constructors of these, or variables bound by a `let`
  to a global, becomes a load of a constant global. Equal values share one
  constant, keyed by the value's `Debug` form as SW-7399's
  `data_constants` are, and an existing constant of the same value (such
  as SW-7421's `["do()", "don't()"]`) is reused. Left alone: a field that
  is `Erased` (a cell's hole), `DoneK` (so a request's `Call(..,
  done-k)` is still built), closures and partial applications, the entry
  and constants' own bodies. Sharing can't be seen: the values are
  immutable, a cell is updated in place only when nothing else holds it,
  and a constant always does; arrays are never constructors. Constants
  made: scan 10 → 40, expressions 11 → 42, bridge 7 → 23, disk 7 → 25,
  octopus 9 → 21 (`const` lines in the dumps).
- **Instructions** (**measured**, `instructions.py --runs 3`, medians,
  base and lane alternated, two rounds). Base: main 20da7c3313 by `task
  build:base` (its own target folder, no kache,
  `CARGO_PROFILE_RELEASE_INCREMENTAL=false cargo build --release -p
  stitchwort-cli -p stitchwort-standalone`). Lane: 73a0578cbc built the
  same way in the worktree (`CARGO_BUILD_RUSTC_WRAPPER=`,
  `CARGO_PROFILE_RELEASE_INCREMENTAL=false`, `CARGO_TARGET_DIR=target/lanebench`,
  same cargo command, no dev features).

  | | base (round 1 / 2) | lane vs base, round 1 / 2 |
  |---|---:|---:|
  | scan | 19.20 / 19.22 G | **−17.99 / −17.99%** |
  | expressions | 32.57 / 32.57 G | **−3.44 / −3.42%** |
  | bridge | 21.42 / 21.41 G | −0.66 / −0.45% |
  | disk | 31.40 / 31.35 G | −0.71 / −0.68% |
  | octopus | 9.09 / 9.09 G | −0.02 / +0.02% |
  | matcher | 20.95 / 20.96 G | −0.23 / −0.27% |

  Geomean −4.07 / −4.03%. Every run's output matched `expected.txt`.
  Far more than estimated on scan: a note's value is kept in the parse
  state and dropped later, so a fresh `Literal` or `Literals` cost its
  allocation and its free; a constant costs a reference count each way.
- **Tests.** `lower::closed_data_built_in_a_body_is_a_constant` (a loop
  consing `Some p` with `p := ("do()", On)`, `Some ("don't()", Off)` and
  `Some (Nat.toText j, On)`: the first two are constants, the third is
  built; on main all three are built). Four IR snapshots changed the
  same way (`a_pure_use_of_map_has_no_row_dispatch`,
  `an_effectful_main_with_io`, `comparisons`, `text_and_int_natives`);
  `a_record_passed_on_is_not_rebuilt_in_a_loop` now tells a constant
  named after a copy (`Main.go[2].%40`) from a use of the copy; and
  `nat_shaped_types_agree_on_every_runner`'s least step limit went from
  252 to 254 (a constant's first use computes it in a frame of its own).

### 22 Dec 2026: the gap to Lean split by cause (SW-7456)

A measurement, no change to the compiler. Speedwell, the build users get of
`main` at `aa6e7e59d2`; cycles and instructions from `/usr/bin/time -l`.
The full account is [docs/proposals/native-gap.md](../proposals/native-gap.md).

- **Where we are.** Core ten 3.15 times Lean by time (3.31 by
  instructions), wide five 2.21 (2.66); the 18 December figure was 6.06 on
  Overmind, before effect handlers were compiled away.
- **The same Cranelift IR, compiled by clang `-O1` instead of Cranelift**
  (`docs/reviews/SW-7456-probes/clif2c.py`): binary-trees 5.34 G cycles to
  2.53 G (2.11 times), rbmap 4.39 G to 3.07 G (1.43 times, part of it a
  lighter helper), const-fold 3.65 G to 2.94 G (1.24 times, with another
  allocator).
- **Our design written by hand in C** (three-word values, our cell sizes,
  limit checks): binary-trees 1.77 G against Lean's 1.78 G; rbmap 1.53 G
  against Lean's 2.00 G.
- **Not the cause today:** limit checks off, 0 to 4% on five programs;
  Lean rebuilt with our cell sizes, +6% and +19%; return-address signing
  off, nothing.
- **Twins:** dijkstra written as the Lean port is, 2.19 G to 0.84 G
  (Lean 0.34 G).
