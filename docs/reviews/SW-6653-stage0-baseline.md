# Native push, stage 0a baseline (SW-6653)

12 Dec 2026, run on Overmind (8 cores, Linux), Sonnet, for the native-push plan in
[native-strategy-survey.md](../proposals/native-strategy-survey.md) §6 (D4058: measure first, then
specialise in the shared middle layer). Three measurements, each said to be **measured**:
the comparison against CPython, PyPy and Lean (`task bench:compare`), the instructions
retired (`task bench:instructions`), and where native code's time goes (`perf record`, see
the warning in section 3). Compared with [SW-2295](SW-2295-comparative-speed.md) (10 Nov
comparison) and [SW-2296](SW-2296-native-profiles.md) (7-8 Nov profiles).

Commits: the comparison ran on main at `29d2f6244` (13:07-14:54, the rolling check paused
and the machine otherwise quiet); the instruction counts and the perf profiles ran on
`39a701661` (15:09 onwards, with the rolling check running beside them, so their wall
times are rough and only counts and shares are used). 53 commits separate them.

## Summary

- **The comparison has not moved since 10 Nov.** Core ten, native / CPython **1.80x**,
  native / Lean **7.57x**, against 1.80x and 7.59x recomputed from the 10 Nov file (the
  reports print 1.83x / 7.67x and 1.82x / 7.67x, which use their own aggregation). Every
  core program's native time is within 9% of 10 Nov; CPython and Lean are within 1% of
  theirs, so the machine is the same. Recomputed from both JSON files; section 1.
- **Generated code is NOT over 65% of the time on most programs.** It is over 65% on 2 of
  the 10 (binary-trees 98%, memory-game 86%); 58-60% on dijkstra, octopus and matcher;
  49% on disk; 36% on bridge; 21% and 19% on expressions and scan; and 0.3% on pidigits
  (num-bigint is 97% of it). Average over the ten 49%; weighted by time 33%, because the
  two parsing programs are 57% of the total time. Section 3. This is a different tool
  from SW-2296's (warning there).
- **Expressions and scan** (24 s each, 29x and 28x CPython) are where it is not generated
  code: the effect runtime is 23%, freeing 25-27%, allocating 10-11%, apply/closures
  11%. Their native times are unchanged from 10 Nov (23.6 s -> 23.1 s, 23.3 s -> 24.1 s): not a
  regression since November. They were 37 s on 9 Nov (job 39); job 40 and later work took them
  to 23-24 s.
- **Instructions retired** are in section 2; they are deterministic (spread under 0.002%).
  There is no earlier count to compare with (SW-2295 says the 10 Nov run took none).

## 1. The comparison (measured)

`task bench:compare` at `29d2f6244`, host overmind, python 3.14.7, pypy 3.11.13, Lean
4.34.1, hyperfine 1.21.0, load 1.0 throughout. All answers checked. It took 107 minutes
because it timed six runners on 15 programs; the 10 Nov run had four runners (native,
cpython, pypy, lean: 2,018 s) and the interpreter `run` and `lean-run` are new since. The
raw files: `target/compare/2026-12-12T145452-overmind.json` and `.md` on Overmind. One cell is
not timed (const-fold under lean-run, reported as "Not timed"; I did not look into why, and `task bench:compare` exits 1 because of it).

Means of the runs (3 or 5), native against the 10 Nov file (`292a85385`,
`2026-11-10T095143-overmind.json`):

| Program | native 10 Nov | native 12 Dec | change | CPython 10 Nov | CPython 12 Dec | Lean 10 Nov | Lean 12 Dec | run 12 Dec | lean-run 12 Dec |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| pidigits | 1.28 s | 1.23 s | -4.0% | 3.73 s | 3.71 s | 1.97 s | 1.97 s | 1.55 s | 2.28 s |
| binary-trees | 2.14 s | 2.34 s | +9.3% | 9.87 s | 9.76 s | 977 ms | 966 ms | 32.06 s | 52.17 s |
| memory-game | 2.42 s | 2.26 s | -6.6% | 8.17 s | 8.11 s | 798 ms | 784 ms | 21.57 s | 21.19 s |
| dijkstra | 2.37 s | 2.35 s | -0.8% | 863 ms | 853 ms | 209 ms | 209 ms | 12.88 s | 7.83 s |
| octopus | 2.59 s | 2.64 s | +1.9% | 1.54 s | 1.53 s | 226 ms | 225 ms | 18.46 s | 26.14 s |
| disk | 7.06 s | 6.67 s | -5.5% | 2.26 s | 2.23 s | 760 ms | 755 ms | 35.29 s | 27.00 s |
| expressions | 23.57 s | 23.08 s | -2.1% | 2.16 s | 2.15 s | 665 ms | 662 ms | 61.45 s | 21.59 s |
| scan | 23.25 s | 24.13 s | +3.8% | 850 ms | 847 ms | 591 ms | 587 ms | 58.75 s | 13.96 s |
| matcher | 7.29 s | 7.25 s | -0.6% | 4.64 s | 4.59 s | 860 ms | 856 ms | 42.13 s | 32.97 s |
| bridge | 8.62 s | 8.36 s | -3.0% | 3.50 s | 3.46 s | 832 ms | 828 ms | 35.05 s | 12.66 s |
| spectral-norm | 6.69 s | 6.66 s | -0.4% | 9.45 s | 9.39 s | 4.49 s | 4.46 s | 30.96 s | 54.95 s |
| const-fold | 2.90 s | 2.83 s | -2.3% | 23.91 s | 23.83 s | 1.08 s | 1.06 s | 19.52 s | - |
| rbmap | 2.61 s | 2.66 s | +1.8% | 12.84 s | 12.73 s | 1.22 s | 1.21 s | 29.11 s | 32.58 s |
| rbmap-ck | 1.52 s | 1.56 s | +2.4% | 19.91 s | 19.15 s | 432 ms | 429 ms | 6.99 s | 6.71 s |
| mapops | 1.73 s | 1.67 s | -3.5% | 855 ms | 831 ms | 460 ms | 444 ms | 11.93 s | 14.55 s |

Geometric means, recomputed from both JSON files (means of the runs, native / other):

| Run | Set | native / CPython | native / Lean |
|---|---|---:|---:|
| 10 Nov | core (10) | 1.80x | 7.59x |
| 10 Nov | wide (5) | 0.31x | 2.58x |
| 12 Dec | core (10) | 1.80x | 7.57x |
| 12 Dec | wide (5) | 0.31x | 2.61x |

The reports print core 1.83x / 7.67x today and 1.82x / 7.67x on 10 Nov (from `compare.py`'s
own aggregation); both pairs agree to the digit I recompute. The match with 10 Nov is
real, not a reused baseline: today's native column was built from today's binary (the release
CLI and runtime library built at 13:09-13:12, each native executable rebuilt from 13:13), and
no program matches its 10 Nov time exactly (binary-trees +9%, memory-game -7%, disk -6%,
scan +4%, the rest within 3%). What it says is that a month of runtime and library work has
not moved the core native times.

## 2. Instructions retired (measured)

`task bench:instructions` (the compare shell, so `perf stat` counts), 5 runs each, saved as
`sw6653` (`target/bench/instructions/sw6653.json`), on `39a701661`:

| Program | instructions (median) | spread over 5 runs |
|---|---:|---:|
| pidigits | 9.44 G | 0.0000% |
| binary-trees | 21.27 G | 0.0000% |
| memory-game | 15.41 G | 0.0000% |
| dijkstra | 16.38 G | 0.0010% |
| octopus | 23.43 G | 0.0000% |
| disk | 49.65 G | 0.0008% |
| expressions | 159.02 G | 0.0003% |
| scan | 170.45 G | 0.0001% |
| matcher | 61.23 G | 0.0000% |
| bridge | 62.26 G | 0.0001% |
| spectral-norm | 74.41 G | 0.0000% |
| const-fold | 19.92 G | 0.0019% |
| rbmap | 25.59 G | 0.0000% |
| rbmap-ck | 10.01 G | 0.0004% |
| mapops | 9.62 G | 0.0000% |

## 3. Where native code's time goes

**Warning: not directly comparable with SW-2296.** `task profile:native` records with
samply, which refuses on Overmind (`/proc/sys/kernel/perf_event_paranoid` is 2, samply wants
1 or lower; the sysctl was left alone, as agreed). Instead `dev/perf_buckets.py` samples the
same native executables with `perf record -e cpu-clock:u -F 1999` (user space only, which
works at level 2) and puts each sample's symbol into a bucket by the rules below. It is self
time only (no call graph), so a function's callees are counted where they run. SW-2296 used
samply with its own buckets (generated code / allocation / rest of the runtime / `sw_*`
entry points / system); the buckets here are the six asked for, and the tool and the rules
differ, so shares agree roughly, not exactly. One concrete difference: SW-2296 called all of
`rt_loop`/`rt_resume`/`apply*`/`cross_*` generated code; here the effect loop is its own
bucket. If a share looks off, the symbols are listed so a samply cross-check can find it.

Shares of user time, 1999 Hz, `39a701661`:

| Program | user s | generated code | allocating | freeing | apply/closures | effect runtime | other runtime |
|---|---:|---:|---:|---:|---:|---:|---:|
| pidigits | 1.5 | 0.3% | 1.5% | 0.8% | 0.0% | 0.1% | 97.3% |
| binary-trees | 2.6 | 98.4% | 0.5% | 1.0% | 0.0% | 0.0% | 0.1% |
| memory-game | 2.5 | 86.1% | 0.0% | 3.9% | 0.0% | 0.0% | 9.9% |
| dijkstra | 2.5 | 58.1% | 7.0% | 16.9% | 12.7% | 0.2% | 5.0% |
| octopus | 2.8 | 60.2% | 8.7% | 17.5% | 8.5% | 0.0% | 5.1% |
| disk | 6.6 | 48.6% | 11.2% | 24.8% | 4.1% | 7.2% | 4.1% |
| expressions | 24.9 | 21.0% | 11.3% | 25.0% | 10.7% | 22.8% | 9.3% |
| scan | 26.1 | 18.9% | 10.1% | 27.3% | 11.2% | 22.8% | 9.7% |
| matcher | 8.5 | 58.5% | 9.2% | 16.3% | 10.0% | 2.4% | 3.7% |
| bridge | 9.4 | 36.0% | 11.0% | 23.0% | 8.7% | 14.0% | 7.3% |

(The runs under perf took 1.5 s to 26 s of user time. pidigits' "other runtime" is
num-bigint (`scalar_mul` 43%, `memcpy` 22%, `BigUint` add/shl/sub 25%): bignum arithmetic, not
the runtime's own code.)

**Is generated code over about 65% on most programs?** No: 2 of 10 programs.

| Over 65% | 49-60% | Under 40% |
|---|---|---|
| binary-trees 98%, memory-game 86% | dijkstra 58%, octopus 60%, matcher 59%, disk 49% | bridge 36%, expressions 21%, scan 19%, pidigits 0.3% |

The share moved up a lot since SW-2296's 7-8 Nov profile where it was measurable in the same
terms (SW-2296's generated code share against today's, different tools): binary-trees 47% ->
98%, memory-game 33% -> 86%, octopus 43% -> 60%, matcher 41% -> 59%, disk 25% -> 49%, bridge 23%
-> 36%, dijkstra 50% -> 58%, and unchanged on the parsing programs (expressions 22% -> 21%, scan
21% -> 19%). On the five that are mostly generated code the rest is freeing (3-25%),
allocating (7-11%) and apply/closures (4-13%); on expressions, scan and bridge the effect
runtime is 14-23% and freeing is 23-27%.

### The symbol-to-bucket mapping

The rules are in `dev/perf_buckets.py` (`BUCKETS`, first match wins; regex on the symbol
name):

| Bucket | Rule |
|---|---|
| effect runtime | `rt_loop`, `rt_resume`, `rt_text_fold`; `sw_eff_*`, `sw_resume_*`, `sw_state_step`, `sw_unwind*`; anything in `stitchwort_rt::effect::` |
| generated code | a name ending `#N` (a compiled body, named after its definition), `/value`, `cross_*` |
| freeing | `mi_free*`, a symbol with `free`, `drop_glue`, `::drop`, `drop_slow`, `take_children`, `sw_release*`, `sw_drop*`, `sw_cell_free`, `sw_regs_free`, `sw_dec` |
| allocating | `malloc`/`calloc`/`zalloc`, `mi_` heap/page/segment/arena/os/alloc/new, `__rust_alloc`, `sw_ctor*`, `sw_cell_new`, `sw_regs_new`, `sw_empty_cell`, `Vec` `with_capacity`/`reserve`/`grow` |
| apply/closures | `apply<N>`, `sw_apply*`, `sw_closure`, `sw_pap`, `sw_static_closure`, `sw_global*`, `sw_unary`, `Fun::new/call` |
| other runtime | everything else (the rest of `stitchwort_rt`, `memcpy`, num-bigint, std) |

To repeat it: `nix develop .#compare -c python3 -I dev/perf_buckets.py NAME...` (builds each
program's native executable with the release CLI under `target/bench`, so run `task
bench:compare`'s build first: `cargo build --release -p stitchwort-cli -p stitchwort-standalone`
with `CARGO_TARGET_DIR=target/bench`).

### The five largest symbols per program (self time)

**pidigits**: 42.8% `num_bigint::biguint::multiplication::scalar_mul` (other runtime); 22.1% `memcpy` (other runtime); 10.3% `<num_bigint::biguint::BigUint as core::ops::arith::Add<&num_bigint::biguint::Big` (other runtime); 8.9% `num_bigint::biguint::shift::biguint_shl2` (other runtime); 5.4% `<num_bigint::biguint::BigUint as core::ops::arith::Sub<&num_bigint::biguint::Big` (other runtime)

**binary-trees**: 67.1% `Main.Tree.check#28` (generated code); 31.0% `Main.Tree.make#27` (generated code); 0.4% `stitchwort_rt::value::free` (freeing); 0.3% `Main.checks#29` (generated code); 0.2% `sw_cell_new` (allocating)

**memory-game**: 52.0% `Aoc.Year2020.Day15.Starting.nextAfter#163` (generated code); 24.1% `Aoc.Year2020.Day15.Starting.numberSpoken/lambda79#288` (generated code); 10.0% `Std.Nat.iterate#57` (generated code); 7.8% `<alloc::vec::Vec<stitchwort_rt::value::Value>>::extend_with` (other runtime); 3.6% `core::ptr::drop_glue::<stitchwort_rt::value::Value>` (freeing)

**dijkstra**: 7.7% `Std.Map.Tree.balance[reuse]#376` (generated code); 6.3% `sw_apply_prepare` (apply/closures); 5.6% `Std.Map.Tree.insertWith.%match1[0][reuse]#364` (generated code); 3.9% `Std.Graph.IndexTable.get.%match1#248` (generated code); 3.8% `_mi_theap_malloc_zero` (allocating)

**octopus**: 15.5% `Std.Nat.sumFrom[sum]#239` (generated code); 15.1% `Aoc.Common.Position.countAround/lambda64/lambda63#337` (generated code); 9.4% `Aoc.Year2021.Day11.Flashed.lookup/lambda95#369` (generated code); 6.3% `Aoc.Common.Position.countAround/lambda64#338` (generated code); 5.0% `stitchwort_rt::value::free` (freeing)

**disk**: 6.8% `Std.Map.Tree.insertWith.%match1[0][reuse]#302` (generated code); 6.7% `Std.Map.Tree.balance[reuse]#312` (generated code); 5.7% `stitchwort_rt::value::free` (freeing); 5.7% `core::ptr::drop_glue::<stitchwort_rt::value::Value>` (freeing); 5.0% `_mi_theap_malloc_zero` (allocating)

**expressions**: 9.0% `sw_eff_step` (effect runtime); 6.2% `_mi_theap_malloc_zero` (allocating); 5.2% `core::ptr::drop_glue::<stitchwort_rt::value::Value>` (freeing); 5.1% `sw_apply_prepare` (apply/closures); 4.7% `stitchwort_rt::value::free` (freeing)

**scan**: 9.6% `sw_eff_step` (effect runtime); 5.8% `core::ptr::drop_glue::<stitchwort_rt::value::Value>` (freeing); 5.5% `sw_apply_prepare` (apply/closures); 5.1% `stitchwort_rt::value::free` (freeing); 4.9% `_mi_theap_malloc_zero` (allocating)

**matcher**: 22.2% `Std.Map.Tree.get.%match1#116` (generated code); 6.5% `Std.List.flatMap[empty][cells]#263` (generated code); 5.5% `Aoc.Year2020.Day19.leftAfterAllWith#214` (generated code); 5.3% `_mi_theap_malloc_zero` (allocating); 5.3% `sw_apply_prepare` (apply/closures)

**bridge**: 7.7% `Aoc.Year2024.Day07.canMake.%match1#165` (generated code); 6.5% `sw_eff_step` (effect runtime); 6.1% `_mi_theap_malloc_zero` (allocating); 5.1% `stitchwort_rt::value::free` (freeing); 4.5% `core::ptr::drop_glue::<stitchwort_rt::value::Value>` (freeing)

## 4. Notes on the run

- `compare.py` keeps every timing in memory and writes the report only at the end, so a stop
  or a crash would have lost all 107 minutes. It should write each program's timings as it
  goes (filed to the orchestrator).
- `perf` is in the `.#compare` shell, not in `nix develop`, so `task bench:instructions` fails
  in the default shell with "no instruction counter: needs macOS /usr/bin/time or Linux perf";
  run it as `nix develop .#compare -c task bench:instructions -- --save NAME`.
- The first `bench:instructions` run spent 6 minutes building, then failed on the missing perf;
  the second run took 19 minutes.


## 5. After stage 1a (SW-2135), added 12 Dec 2026 17:00

Stage 1a is on main at `23628d4c9`. Measured on Overmind (Linux, `perf stat`), the same way as
section 2, against the counts in section 2 (`39a701661`); the profiles repeat section 3 for the
three programs where it should show.

### Instructions retired (measured)

`task bench:instructions -- --save stage1a --against sw6653` at `23628d4c9`, 5 runs each
(deterministic, spread 0.00%), 16:11-16:35, in the compare shell:

| Program | `39a701661` | `23628d4c9` | change |
|---|---:|---:|---:|
| pidigits | 9.44 G | 9.44 G | +0.00% |
| binary-trees | 21.27 G | 21.26 G | -0.02% |
| memory-game | 15.41 G | 14.10 G | -8.44% |
| dijkstra | 16.38 G | 15.61 G | -4.67% |
| octopus | 23.43 G | 11.38 G | -51.44% |
| disk | 49.65 G | 49.45 G | -0.41% |
| expressions | 159.02 G | 159.05 G | +0.02% |
| scan | 170.45 G | 170.77 G | +0.19% |
| matcher | 61.23 G | 27.69 G | -54.77% |
| bridge | 62.26 G | 54.75 G | -12.06% |
| spectral-norm | 74.41 G | 65.04 G | -12.59% |
| const-fold | 19.92 G | 19.91 G | -0.02% |
| rbmap | 25.59 G | 25.58 G | -0.02% |
| rbmap-ck | 10.01 G | 10.00 G | -0.07% |
| mapops | 9.62 G | 9.62 G | -0.02% |

Geometric mean of the medians: **all 15 -12.01%**, **core ten -16.33%**,
**wide five -2.68%**. The six programs that moved by more than 4% (memory-game, dijkstra, octopus, matcher, bridge, spectral-norm)
have a geometric mean of **-27.32%**. The lane's Speedwell (macOS) number was -25.7% on six
programs: if its six are these, the Linux counts agree to within 1.6 points. Everything else is
within 0.5%: the parsing programs (expressions, scan), pidigits, disk and the five wide programs
other than spectral-norm did not move.

### Where the time goes now (perf, user space, 1999 Hz)

Octopus, matcher and dijkstra, rerun with `dev/perf_buckets.py` on `23628d4c9`'s binaries, the
machine otherwise quiet (the stage 0 profiles ran beside the rolling check). Same buckets and
caveats as section 3 (not samply; self time only). Each cell is stage 0 -> stage 1a:

| Program | user s | generated code | allocating | freeing | apply/closures | effect runtime | other runtime |
|---|---:|---:|---:|---:|---:|---:|---:|
| octopus | 2.8 -> 1.1 | 60.2% -> 65.1% | 8.7% -> 6.0% | 17.5% -> 9.8% | 8.5% -> 8.2% | 0.0% -> 0.0% | 5.1% -> 10.9% |
| matcher | 8.5 -> 3.1 | 58.5% -> 64.5% | 9.2% -> 9.3% | 16.3% -> 15.4% | 10.0% -> 2.7% | 2.4% -> 6.0% | 3.7% -> 2.1% |
| dijkstra | 2.5 -> 2.1 | 58.1% -> 62.6% | 7.0% -> 6.2% | 16.9% -> 15.3% | 12.7% -> 11.1% | 0.2% -> 0.2% | 5.0% -> 4.6% |

User seconds are not a clean comparison (stage 0's ran under load); the shares are. Generated code
is a larger share in all three (+4.5 to +6 points; octopus is now 65%, matcher 65%, dijkstra 63%);
octopus's freeing share fell from 17.5% to 9.8% and matcher's apply/closures from 10.0% to 2.7%,
while matcher's effect runtime went up (2.4% to 6.0%, a larger share of a smaller total). I did
not look into why. The five largest symbols per program now:

**octopus**: 28.0% `Std.Nat.sumFrom[19][32][sum]#265` (generated code); 11.9% `Std.Nat.sumFrom[18][31][sum]#264` (generated code); 8.0% `sw_global` (apply/closures); 6.7% `Std.List.map[empty][2][21][30][cells]#301` (generated code); 4.7% `<stitchwort_rt::value::Value as core::clone::Clone>::clone` (other runtime)

**matcher**: 16.0% `Std.List.flatMap[empty][23][32][cells]#299` (generated code); 15.4% `Std.Map.Tree.get.%match1[30]#262` (generated code); 8.7% `Aoc.Year2020.Day19.leftAfterWith.%match1[31][reuse]#311` (generated code); 8.3% `Std.List.flatMap[empty][22][33][reuse]#312` (generated code); 4.9% `_mi_theap_malloc_zero` (allocating)

**dijkstra**: 8.5% `Std.Map.Tree.balance[reuse]#411` (generated code); 6.9% `Std.Map.Tree.insertWith.%match1[2][reuse]#397` (generated code); 5.9% `sw_apply_prepare` (apply/closures); 4.8% `Aoc.Year2021.Day15.Cave.tiles/lambda96#514` (generated code); 4.1% `Aoc.Common.Position.%compare#270` (generated code)


## 6. After stage 1b (SW-6662), added 12 Dec 2026 18:40

Stage 1b (known dictionaries in non-recursive functions, instances built in place) is on main at
`93de3f761` (its review fixes `e09d963d7` included). Measured the same way as section 5 (`task
bench:instructions -- --save stage1b --against stage1a` in the compare shell, 5 runs, deterministic,
18:07-18:19) on `93de3f761`, against stage 1a at `23628d4c9`; the last column is against stage 0
(`39a701661`, section 2).

| Program | stage 0 | stage 1a | stage 1b | 1b vs 1a | 1b vs stage 0 |
|---|---:|---:|---:|---:|---:|
| pidigits | 9.44 G | 9.44 G | 9.44 G | -0.00% | +0.00% |
| binary-trees | 21.27 G | 21.26 G | 21.26 G | -0.00% | -0.02% |
| memory-game | 15.41 G | 14.10 G | 14.10 G | +0.00% | -8.44% |
| dijkstra | 16.38 G | 15.61 G | 12.20 G | -21.83% | -25.48% |
| octopus | 23.43 G | 11.38 G | 10.82 G | -4.88% | -53.81% |
| disk | 49.65 G | 49.45 G | 46.76 G | -5.43% | -5.81% |
| expressions | 159.02 G | 159.05 G | 159.05 G | +0.00% | +0.02% |
| scan | 170.45 G | 170.77 G | 170.81 G | +0.02% | +0.21% |
| matcher | 61.23 G | 27.69 G | 27.69 G | +0.01% | -54.77% |
| bridge | 62.26 G | 54.75 G | 53.90 G | -1.56% | -13.42% |
| spectral-norm | 74.41 G | 65.04 G | 65.04 G | +0.00% | -12.59% |
| const-fold | 19.92 G | 19.91 G | 19.91 G | +0.00% | -0.02% |
| rbmap | 25.59 G | 25.58 G | 25.58 G | +0.00% | -0.02% |
| rbmap-ck | 10.01 G | 10.00 G | 10.00 G | -0.00% | -0.07% |
| mapops | 9.62 G | 9.62 G | 9.62 G | +0.00% | -0.02% |

Geometric mean of the medians, stage 1b against stage 1a: **all 15 -2.42%**, core ten
**-3.61%**, wide five **+0.00%**. Against stage 0: all 15 -14.14%, core ten
-19.35%, wide five -2.68%. Four programs moved by more than 0.1%: dijkstra (-21.83%), octopus (-4.88%), disk (-5.43%), bridge (-1.56%).
Dijkstra gained most (-21.8%); expressions, scan and matcher did not move (their changes are
under 0.03%), so stage 1b did nothing for the parsing programs.

### Where the time goes now: dijkstra and octopus (perf, user space, 1999 Hz)

Same method and caveats as section 3 and 5 (not samply; self time only; the machine was quiet).
Each cell is stage 1a -> stage 1b:

| Program | user s | generated code | allocating | freeing | apply/closures | effect runtime | other runtime |
|---|---:|---:|---:|---:|---:|---:|---:|
| dijkstra | 2.1 -> 1.6 | 62.6% -> 68.9% | 6.2% -> 6.4% | 15.3% -> 15.5% | 11.1% -> 5.5% | 0.2% -> 0.2% | 4.6% -> 3.4% |
| octopus | 1.1 -> 1.1 | 65.1% -> 65.1% | 6.0% -> 4.8% | 9.8% -> 11.3% | 8.2% -> 9.3% | 0.0% -> 0.0% | 10.9% -> 9.6% |

The five largest symbols per program now:

**dijkstra**: 11.0% `Std.Map.Tree.balance[reuse]#427` (generated code); 8.9% `Std.Map.Tree.insertWith.%match1[2][37][reuse]#422` (generated code); 5.9% `Aoc.Year2021.Day15.Cave.tiles/lambda96#530` (generated code); 4.1% `Aoc.Common.Position.%compare#270` (generated code); 4.0% `Aoc.Common.boxNumbering/lambda89#523` (generated code)

**octopus**: 30.9% `Std.Nat.sumFrom[21][38][sum]#271` (generated code); 12.5% `Std.Nat.sumFrom[20][37][sum]#270` (generated code); 9.3% `sw_global` (apply/closures); 5.7% `Std.List.map[empty][2][23][36][cells]#308` (generated code); 4.6% `Std.List.withIndexFrom[cells]#283` (generated code)


## 7. Measurements for the speed push's stage 2 (SW-6723), added 12 Dec 2026 19:20

Four measurements for `docs/research/speed-stage2.md` §4, on `origin/main` at `69911169c` (stage 1b
included). Items 1 and 2 were done by a Sonnet lane on Overmind, items 3 and 4 by me. The
instruction counts the note asked for as its fifth row are section 6.

### 7.1 D4072's gate: operations in place on the two parsers

SW-2493's `Tick` and `next` scratch loops, rerun (`perf stat -e instructions:u`, native builds,
(I(N) - I(0)) / N at N = 1 M, checked at 3 M; `tick` gave 3,232 at both, `next` 5,586 and 5,686, a 2%
drift from the 3 M-character input list). Instructions per operation:

| | today | SW-2493 (Nov) |
|---|---:|---:|
| `Tick.tick`, one-clause Nat state handler, as written | 3,232 | 5,680 |
| `Tick` in place (clause through a function value, record returned) | 137 | 342 |
| the same, the rest of the loop a closure applied by an unknown function | 1,081 | 1,595 |
| `Parse.next` as written, under `Parse.run` | 5,587 | 8,915 |
| `next` in place (`Parse.State.next` direct, four-capture closure for the rest) | 3,018 | 3,651 |
| one forward through `optional` (two and four deep agree: 1,185 and 1,173) | 1,180 | 1,430 to 2,070 |
| one extra bind of a sub-parser | 550 | 1,230 |

The `next` rows include 323 per character for building the input list, the same in both. The
first "closure" emulation compiled to the direct one (the optimiser inlined the closure), so the
applier was made to depend on a run-time value.

The saving, the way speed-stage2.md §2.2 computes it: per operation at `runFrom`, as written minus
in place, 2.15 K (`Tick` with the closure) to 3.10 K (`Tick` bare; `next` gives 2.57 K); per forward 0.9
to 1.0 of today's cost, 1.06 to 1.18 K; per extra bind 0.6 to 0.73 of today's, 0.33 to 0.40 K (the
fractions SW-2493 measured). Operation counts, re-measured with `call-counts` on a tenth of the
input, times ten: expressions 13.32 M operations and 23.24 M forwards (SW-2493: 13.55 M, 23.66 M),
scan 20.53 M and 19.35 M (22.43 M, 21.25 M). **Extra binds are carried over from SW-2493**
(21.2 M and 14.65 M); that term is at most 5 points.

| | operations | forwards | binds | total | of today's total |
|---|---:|---:|---:|---:|---:|
| expressions, low | 28.6 G | 24.6 G | 7.0 G | 60.3 G | **37.9%** of 159.05 G |
| expressions, high | 41.3 G | 27.4 G | 8.5 G | 77.2 G | **48.5%** |
| scan, low | 44.1 G | 20.5 G | 4.8 G | 69.5 G | **40.7%** of 170.81 G |
| scan, high | 63.6 G | 22.8 G | 5.9 G | 92.3 G | **54.0%** |

**The gate (25% or more on both) passes**, with a lower saving than SW-2493's 42 to 62%, because the
floor itself is lower now. Margin notes:
- **Expressions' margin rests on skipping the forwards too.** Operations alone at the low end give
  18.0% on expressions (25.8% on scan); operations plus forwards at the low end give 33.5% on
  expressions.
- The emulations have no handler-stack lookup or consumer-link check. Adding 0.5 K per operation for
  them costs about 4 points; both parsers stay at 34% or more.
- The in-place figures are hand-written emulations, not a built stage C and D (as in November); the
  prediction is in instructions, not time, and assumes the same instructions per cycle. `Parse.next`
  stands in for `mark`, `literal`, `note` and `reset`, which were not re-measured.

### 7.2 Frees by kind and the work list (speed-stage2.md §2.1)

New counters behind `call-counts` (`crates/rt/src/call_counts.rs`, hooks in `value.rs`; no
behaviour change). They count drops of a last reference through `Drop`; a "walk" is a free that had a
deep child, so one work-list `Vec` is allocated even if the child is shared. They miss cells the
native code recycles inline through the cell cache (disk has 12.3 M of those) and arrays.

| | frees | with a work list | share | values per walk | walks of one value | walks over 4 |
|---|---:|---:|---:|---:|---:|---:|
| disk | 53.57 M | 5.54 M | 10.3% | 6.45 | 56% | 415 K |
| expressions (tenth) | 23.72 M | 3.67 M | 15.5% | 3.24 | 48% | 180 K |
| scan (tenth) | 27.07 M | 3.90 M | 14.4% | 3.78 | 39% | 382 K |
| dijkstra | 8.23 M | 0.89 M | 10.8% | 6.72 | 65% | 0.4 K |
| matcher | 19.60 M | 6.93 M | 35.4% | 1.40 | 92% | 7.7 K |
| octopus | 5.14 M | 0.45 M | 8.7% | 6.66 | 96% | 9.0 K |

Expressions and scan are at a tenth of the input, so compare ratios only. By kind: disk's frees are
mostly two-field cells (24.5 M, almost none with a child), five-or-more-field cells (11.1 M) and
one-field cells (9.9 M, 2.2 M with a child); 632 K walks take off nine or more values (probably list
tails). Expressions: closures 3.2 M (2.58 M with a child), `StateK` and `Jumped` 1.33 M each, never a
child. Matcher: 11.0 M one-field cells, 6.07 M with a child (single-child chains). So the work list
is under a sixth of frees on disk and expressions, which puts step 1 of §2.1 under 2% there and step 2
first; matcher is the exception, and a fast path for a single deep child with no `Vec` would remove
most of its work lists (and covers 48 to 96% of the walks elsewhere).

### 7.3 `sw_global`'s share, and 7.4 the by-instruction split

`dev/perf_parts.py` (new: `perf record -e cpu-clock:u -F 1999` of the native build with `--pc-map`,
each sample's offset in its body folded into the parts of `dev/profile_top.py`'s `--by-instruction`).
All ten core programs, unmodified `bench/compare` inputs, run at nice 19 beside a rolling check, so
the sample counts (and seconds) are higher than section 6's quiet runs (octopus 5,018 samples against
2,157) but the shares are what matter. Parts are shares of all samples; the last column is the
`check` part's share of compiled-body samples only.

| Program | `sw_global` | compiled bodies | work | inc | dec | call | check | prologue | return | untagged | check, of bodies |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| pidigits | 0.0% | 0.7% | 0.4% | 0.0% | 0.2% | 0.0% | 0.0% | 0.1% | 0.0% | 0.1% | 0.0% |
| binary-trees | 0.0% | 98.5% | 50.5% | 0.4% | 7.5% | 5.2% | 11.8% | 10.1% | 4.9% | 8.3% | 12.0% |
| memory-game | 0.0% | 89.2% | 61.9% | 4.2% | 5.6% | 3.6% | 2.6% | 3.9% | 0.8% | 6.7% | 2.9% |
| dijkstra | 0.7% | 70.4% | 35.6% | 6.4% | 6.6% | 4.6% | 2.1% | 6.0% | 1.0% | 7.9% | 3.0% |
| octopus | 7.8% | 67.6% | 26.0% | 3.6% | 7.6% | 3.9% | 2.3% | 3.7% | 0.7% | 19.9% | 3.4% |
| disk | 0.1% | 44.3% | 21.3% | 3.9% | 3.2% | 2.8% | 1.5% | 4.4% | 0.4% | 6.6% | 3.4% |
| expressions | 0.2% | 20.4% | 10.3% | 1.1% | 1.3% | 0.8% | 0.8% | 3.3% | 0.3% | 2.4% | 4.0% |
| scan | 0.2% | 17.9% | 8.8% | 1.3% | 1.3% | 0.7% | 0.4% | 2.9% | 0.2% | 2.3% | 2.5% |
| matcher | 0.2% | 67.0% | 26.0% | 6.3% | 4.8% | 6.5% | 3.4% | 10.0% | 1.0% | 8.6% | 5.1% |
| bridge | 0.4% | 37.3% | 15.9% | 2.1% | 2.8% | 2.7% | 1.6% | 5.6% | 0.6% | 5.9% | 4.4% |

- **`sw_global`** is 7.8% on octopus (the only program where it matters; section 6 had it at 9.3%),
  0.7% on dijkstra, 0.4% on bridge and 0.2% or less on the other seven. Inlining a global read
  would be worth about 8% on octopus and nothing measurable elsewhere. Which global octopus's hot
  copy reads was not looked into.
- **`check`** (the per-call checks in generated code, speed-stage2.md candidate 4) is 11.8% of
  binary-trees (12.0% of its compiled bodies), 2.6% of memory-game, 3.4% of matcher, 2.3% of octopus
  and 2.1% of dijkstra, under 2% on disk, bridge, expressions and scan. Only binary-trees would gain
  noticeably, and it is not one of the programs the push is aimed at.
- `inc` and `dec` together are 3 to 10% of samples; `prologue` is 10% of binary-trees and matcher.
- Samples inside compiled bodies are only 18 to 20% of expressions and scan (their time is in the
  runtime), so a part's share there is small by construction; pidigits runs almost entirely in the
  big-number runtime (0.7% in bodies).
- Method limits: user-space `cpu-clock` sampling at 1999 Hz, skid of a few instructions, self
  time only; parts are the pc-map's own classification, and `untagged` (up to 20% on octopus) is
  code the map doesn't attribute to a part.

## 8. Profiling operations in place, stage C (SW-6766), added 12 Dec 2026 23:30

D4073: before deciding on stage C (SW-6733, `lane/SW-6733` at `0722a4538`, the machine only,
behind `STITCHWORT_IN_PLACE=1`), find where the time goes with it off and on. Stage C cuts the
effect loop's steps 2.3× on `expressions` and 3.2× on `scan`, but time did not move. Run on
Speedwell (Apple silicon, macOS), the bytecode machine (`run --machine`), release builds, the real
inputs repeated 18 times (`expressions`) and 20 times (`scan`) as in operations-in-place.md
§12.1. Answers were identical with the switch off and on. All figures are **measured** except
where marked.

### 8.1 Time, instructions and the profile

Time, CPU instructions and cycles: `/usr/bin/time -l`, three interleaved runs each at a 1-minute
load of 4 to 5, with the means given. The profile: samply at 4 kHz, using the `trace` profile
(release with line tables), with inlined frames resolved to source functions by
`dev/samply_by_source.py`. A function's share counts samples with it anywhere on the stack. The
effect counts are SW-6733's (§12.1).

| | expressions off | expressions on | scan off | scan on |
|---|---:|---:|---:|---:|
| time | 3.03 s | 2.99 s (−1.4%) | 2.88 s | 2.89 s (+0.1%) |
| CPU instructions | 40.13 G | 39.99 G (−0.3%) | 38.99 G | 39.13 G (+0.4%) |
| cycles | 9.65 G | 9.59 G | 9.24 G | 9.26 G |
| effect-loop steps | 10.65 M | 4.61 M | 10.48 M | 3.28 M |
| operations answered in place or aimed | 0 | 1.16 M | 0 | 2.05 M |
| **the effect loop** (`eff_run`, with everything it calls) | **14.8%** | **6.0%** | **16.1%** | **5.1%** |
| **the in-place path** (`perform`, `lookup`, `in_place_result`, `aimed`) | 0 | **10.6%** | 0 | **16.5%** |
| effect natives (`effect`: bind, starting folds) | 5.2% | 6.5% | 6.3% | 7.2% |
| all of the effect machinery (any of the above) | 19.0% | 22.4% | 21.3% | 27.3% |

Top entries by self time. Each sample is charged to the innermost function, so `machine:run`
is the interpreter's dispatch and the parts of the instructions not under an arm label; "mimalloc" is its
`mi_prim_tls_slot` symbol alone.

| expressions off | | expressions on | | scan off | | scan on | |
|---|---:|---|---:|---|---:|---|---:|
| `machine:run` | 24.6% | `machine:run` | 25.6% | `machine:run` | 23.1% | `machine:run` | 23.6% |
| `run/Unpack` | 7.2% | `run/Unpack` | 7.2% | `run/Unpack` | 7.0% | `run/Unpack` | 7.1% |
| `Value` clone (refcounts) | 6.8% | `Value` clone | 6.1% | mimalloc | 6.1% | `Value` clone | 6.4% |
| mimalloc | 5.2% | mimalloc | 5.0% | `Value` clone | 5.9% | mimalloc | 5.6% |
| `release` | 3.4% | `release` | 3.2% | `release` | 2.9% | **`perform`** | **3.5%** |
| `eff_call` | 2.2% | `value:drop` | 2.4% | `run/Ctor` | 2.8% | `release` | 2.9% |
| `push` | 2.1% | `value:free` | 2.3% | `eff_call` | 2.7% | `value:drop` | 2.8% |
| `eff_run` | 2.1% | **`perform`** | **2.0%** | `value:drop` | 2.5% | `value:free` | 2.5% |

The largest changes in self samples, off to on (each sample is about 0.22 ms):

| | expressions | scan |
|---|---:|---:|
| `eff_call`, `eff_run`, `state_step` (both), `pair`, `take_unique`, `begin`, `skipped` | −597 | −813 |
| `apply_program` | −115 | −67 |
| `perform` | +269 | +453 |
| `class_of` | +156 | +185 |
| `lookup`, `in_place_result`, `resumed`, `aimed`, `ret_linked`, `end` | +210 | +307 |
| `machine:run` (the `Perform` instruction and the linked calls) | +177 | +136 |
| `value:free`, `take_from`, `take_children`, `is_deep` (freeing) | +163 | +76 |
| memmove and memset (`libsystem_platform`) | +88 | +83 |
| all falls / all rises | −1,244 / +1,401 | −1,509 / +1,816 |

### 8.2 Answers

**1. Where the time goes.** With the switch off, the effect loop is 14.8% of `expressions` and
16.1% of `scan`, and all the effect machinery is 19 to 21%. The rest is the interpreter's own
work (`machine:run` and its instruction arms, about 40%), refcounting, allocating and freeing
values (about 25%), and loading the program (5 to 7%). With the switch on, the loop falls to 6.0% and 5.1%.
The in-place path takes 10.6% and 16.5%, so the effect machinery as a whole rises to 22.4% and
27.3%, and the rest of the run shrinks to match (total time is flat).

**2. What the removed steps cost.** About **44 ns per step (140 cycles, about 590 CPU
instructions)** on both programs: the loop's share fell by 8.8 points (0.27 s) for 6.04 M fewer
steps on `expressions`, and by 11.0 points (0.32 s) for 7.20 M fewer on `scan`. The loop as a
whole costs the same per step with the switch off (0.45 s for 10.65 M; 0.46 s for 10.48 M). That
is 230 ns per operation taken off the loop on `expressions` and 155 ns on `scan`. The steps were
not cheap one by one, but **the whole loop was only 15 to 16% of the run**. Even if the in-place
path cost nothing, stage C could have saved at most the 9 to 11 points it removed.

**3. What the in-place path costs.** **274 ns per operation on `expressions` and 232 ns on
`scan`**: 1.2 and 1.5 times what the loop spent on the same operations. Within `perform`
(shares of the samples with it on the stack, `expressions` / `scan`):
- refcounting and freeing values (`Value` clone, `take_from`, `free`, `drop`): 24% / 26%;
- `perform`'s own lines: 23% / 28%. About half of that is one line,
  `self.regs[at] = Value::Erased`, which frees the `Call o DoneK` cell that the program built
  only to hand to `Perform`;
- working out each handler's clause class from its text table (`class_of`, `forwarded`, `hex`,
  `ascii`), once per entry looked at (2.5 entries per operation on `expressions`, 1.8 on `scan`):
  18% / 15%;
- pushing the clause's arguments (7%), allocating (6%), memmove for
  `entries.split_off`/`append` (3%), the lookup loop itself (7% / 4%), and the clause's frame
  (`apply_program`, `enter`: 2 to 4%).

Every operation also allocates a `Box<InPlaceRet>`, a split-off `Vec` of entries, an `InPlaceK`
closure (folds), and a `Done y` cell for the result, which the caller then takes apart. The
remaining bind with a `Done` on the left goes through the `effect` native (5.2 → 6.5%,
6.3 → 7.2%). So stage C swaps the loop's pushes, pops and routes for about the same number of
cells, boxes and refcount changes, plus a text lookup, and the allocating and freeing that the
emulations behind the D4072 gate left out is still there.

**4. Stage D's native saving, predicted.** **About zero on both parsers, −5% to +5%**
**[estimated]**, confidence moderate: I'd put about 70% on stage D as designed saving under 5%
on each. The reasoning:
- Native code spends its time on these two programs in the same kind of runtime work as the
  machine: compiled bodies are only 18 to 20% of the samples (§7.3). The effect runtime is 22.8%,
  freeing 25 to 27% and allocating 10 to 11% (§3).
- Stage D runs the same in-place mechanism through the shared runtime bodies (the lookup, the
  set-aside entries, the boxed return, the `Call`/`Done` cells). So its cost per operation should
  carry over roughly as measured here, while the loop work it replaces is the same kind of Rust
  in both backends.
- Ceiling: if the in-place path were free, removing 60 to 70% of the native effect runtime (the
  share stage C removed from the machine's loop) would save 14 to 16% **[estimated]**. That is a
  third of the D4072 figure (38 to 54%) and of the "2–3×" in the stage table. The gap is the
  allocating and freeing that the hand-written emulations didn't do.
- What could make me wrong: native's loop may cost more per step than the machine's
  (`sw_eff_step` alone was 9% self, §3), which would raise the saving. Native closures and nodes
  are made in compiled code, which C's bind savings would touch differently.

**5. Recommendation: back stage C out.** Don't merge it, and don't build stage D on this
design. Keep `lane/SW-6733` and this section as the record. Stage C works and cuts steps as
designed, but steps were not where the time was. Its net effect on the machine is zero. Its
ceiling, even with a free in-place path, is 9 to 11% here and an estimated 14 to 16% native. Of
its per-operation costs, only some are cheap to cut: the class decoding (a per-handler byte table
at handler entry), the `split_off` (an index instead of moving entries), and the `Box` and
`InPlaceK` (a side stack, a shared closure). Those are under half of the path, which would leave
a net saving of a few percent for a soundness-sensitive mechanism (the consumer link, the aimed
unwind). Better levers are what the profile shows is large: the cells, closures and refcounting
that effectful code makes whether or not an operation is answered in place. That means
operations-in-place.md's stage E ("closures only when something pauses") and the freeing work in
speed-stage2.md §2.1. Measure them first on the machine against the real programs, as here,
rather than with emulations. One caveat: the stage table says E depends on D, because before D
most binds see a `Call`. If E is wanted, that dependency should be re-examined rather than
taken as a reason to keep C.

### 8.3 Reproducing

From the SW-6733 worktree, with its `target/release/stitchwort` and
`target/trace/stitchwort` (+ `target/trace/deps/stitchwort-*.dSYM`) copied to `$S`. Make the
inputs from the real AoC files, repeated 18 and 20 times with a newline between copies (2020
day 18's file has no trailing newline, so a plain `cat` repeat would join its last and next
first lines):

```sh
for i in $(seq 18); do cat aoc/inputs/2020/day18.txt; echo; done > $S/expr18.txt
for i in $(seq 20); do cat aoc/inputs/2024/day03.txt; echo; done > $S/scan20.txt
```

Then:

```sh
nix develop -c cargo build --profile trace -p stitchwort-cli
cd aoc
# times (repeat 3×, interleaving off and on):
STITCHWORT_IN_PLACE=0 /usr/bin/time -l $S/stitchwort run --machine Aoc.Year2020.Day18.main < $S/expr18.txt
STITCHWORT_IN_PLACE=1 /usr/bin/time -l $S/stitchwort run --machine Aoc.Year2020.Day18.main < $S/expr18.txt
# profiles:
STITCHWORT_IN_PLACE=1 nix shell nixpkgs#samply -c samply record --save-only --unstable-presymbolicate \
  -r 4000 -o $S/expr-on.json.gz -- $S/stitchwort-trace run --machine Aoc.Year2020.Day18.main < $S/expr18.txt
cd ..
nix shell nixpkgs#python3 -c python3 -I dev/samply_by_source.py crates/rt/src $S/expr-on.json.gz \
  $S/stitchwort-trace --union 'machine:eff_run;machine:perform,machine:in_place_result,machine:lookup,machine:aimed'
nix shell nixpkgs#python3 -c python3 -I dev/samply_by_source.py crates/rt/src $S/expr-on.json.gz \
  $S/stitchwort-trace --focus machine:perform --lines perform
```

`scan` is the same with `Aoc.Year2024.Day03.main` and `scan20.txt`. Method limits: one profile
per configuration (the four were also taken once under a load of 30 to 60, giving shares within
a point of these). Sampled self time has skid, so a line's share is approximate. Converting a
share to nanoseconds assumes samples spread evenly over the run, and to instructions assumes an
even instructions-per-cycle.
