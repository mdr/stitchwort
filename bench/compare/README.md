# Stitchwort against CPython, PyPy and Lean

The harness for the plan in
[docs/proposals/comparative-speed.md](../../docs/proposals/comparative-speed.md)
(epic Comparative speed). It runs each program in each language, checks that
every one prints the same answer, and times them. It is a manual measurement
on a quiet machine, not a test.

## Running it

```
task bench:compare:check                     # every runner once, answers only
task bench:compare                           # check, then time with hyperfine
task bench:compare -- --runs 3 pidigits      # options and program names after --
task bench:compare -- --all                  # also `run --js` and `run --native` (the JIT)
task bench:compare -- --instructions         # also instructions retired (second table, JSON "instructions")
task bench:compare -- --runners native,cpython,pypy,lean   # only these runners (a slow machine skips `run`, `lean-run`)
task bench:cycles                            # cycles, instructions, peak memory against Lean (below)
```

Both tasks build `stitchwort` and its native runtime library, then run
`compare.sh` in `nix develop .#compare` (the default shell plus Lean 4,
hyperfine and PyPy). Output goes to `target/compare/<YYYY-MM-DD>T<HHMMSS>-<host>.json` and
`.md`.

The build is the one users get: `cargo build --release -p stitchwort-cli -p
stitchwort-standalone` without `--features stitchwort-cli/dev` (`native` is a
default feature, so `build --native` works). The dev feature set turns on
`stitchwort-rt/alloc-trace`, whose hooks are compiled into the runtime library
the native executable links (`libstitchwort_standalone.a`, found beside the
`stitchwort` that built it), and measured 1-7% more instructions (octopus +0.9%, disk +2.5%, bridge +3.1%, expressions +4.5%, scan +6.6%) on the
bench programs (SW-7389). Don't compare a count with one from a
`task build` binary.

The stamps are chosen when the run starts, and the JSON is rewritten with
`"partial": true` after each program finishes (a temp file renamed over it, so
a stop never leaves half a file). If a run stops, crash or is killed, restart
it with `--resume target/compare/<stamp>.json`: the programs and runner pairs
already timed there are kept, the rest are checked and timed, and the markdown
is written at the end from the merged numbers. A partial result from another
commit is refused, since it describes other code; `--resume-any-commit`
overrides that. The `.md` is only written when a run completes. Partial writes
and `--resume` are tested by `python3 -I bench/compare/test_compare_partial.py`.

On Linux the `compare` shell also carries `perf` (nixpkgs' top-level `perf`,
the kernel's perf tool; its version need not match the running kernel for
`perf stat` of hardware counters). It needs `kernel.perf_event_paranoid` of
2 or lower to count one's own processes; 2 is the upstream kernel default and
NixOS doesn't set it, so it normally works. Check with
`cat /proc/sys/kernel/perf_event_paranoid` (3 or more, as some hardened
kernels set, makes the cells `n/a`; lower it with
`sudo sysctl kernel.perf_event_paranoid=2`). A virtual machine without
exposed performance counters also gives `n/a`.

`--instructions` adds a second table after timing: for each program and
runner one more run, apart from hyperfine, counts instructions retired
(macOS: `/usr/bin/time -l`; Linux: `perf stat -e instructions -x,`, needs
`perf` on PATH and a kernel that allows it, else the cell is `n/a`). The
null program's count is subtracted as startup is. Use it where wall time is
noisy (a loaded laptop); the count barely moves with load. It is not
comparable across CPUs or languages as a measure of time, only as a steady
proxy for one machine. Raw counts (startup not subtracted) are in the JSON
under `instructions`. Parsing is tested by
`python3 -I bench/compare/test_instructions.py`.

### Cycles against Lean: `task bench:cycles`

```
task bench:cycles -- --build-only                                  # build everything first
dev/quiet ask LANE 10 && dev/quiet run LANE -- task bench:cycles   # then measure, in a quiet window
task bench:cycles -- --set core --runs 3                           # one set (plain twins come along)
task bench:cycles -- --sw base=/path/to/base/stitchwort scan       # another compiler beside this one
task bench:cycles -- --optimize yes                                # only the --optimize builds
```

`cycles.py` builds each program with each compiler, ordinarily and with
`--optimize` (columns `new` and `new+opt`; `--sw LABEL=PATH` adds more), and
prints three tables, cycles, instructions and peak memory, each with its
ratio to Lean, and the means below under the first two. Each program is run
`--runs` times (5), the runners taking turns within each round, every run's
output checked. A figure is the least of the runs; the `null` program's is
taken off cycles and instructions, not off memory. Without names it runs
every program that has a Lean side. It needs macOS (`/usr/bin/time -l`), and
it warns when it is not in a `dev/quiet` window: instructions and memory hold
on a busy machine, cycles don't. Output goes to `target/cycles/`. The
bookkeeping is tested by `python3 -I bench/compare/test_cycles.py`.

### Before and after a change: `task bench:instructions`

```
task bench:instructions -- --save before                 # all programs, 5 runs each
task bench:instructions -- --against before              # after the change: % change of medians + geomean
task bench:instructions -- --set wide --runs 3 --save wide-before
task bench:instructions -- --machine --runs 3 --save machine-before   # the bytecode machine, not native
task bench:instructions -- pidigits binary-trees --runs 2
```

Builds like `bench:compare` (non-incremental, into `target/bench`), builds
each program's native executable once, runs it `--runs` times (default 5)
under the instruction counter above, checks every run's output against
`expected.txt`, and prints min, median, max and spread
((max - min) / median) per program. `--machine` runs each program with
`stitchwort run --machine` instead, on the same input, so the bytecode
machine's instructions can be measured and compared before and after a change
to it; nothing is built natively, but `stitchwort` is still built first. A
saved run records the mode, and `--against` refuses a save from the other one,
since native and machine counts are not comparable. `--save NAME` writes
`target/bench/instructions/NAME.json` (not committed); `--against NAME`
adds each median's change against that file and the geometric mean of the
changes. Counts include startup (the null program is not subtracted), which
cancels in a comparison. `--sw BIN` must name a binary beside its
`libstitchwort_standalone.a` (the runtime library `build --native` links, in
the same folder); the script exits 2 naming the expected path when it is
missing, since counts taken without it come out about 7% high. Compare only
runs made on the same machine and the same kind of build. The comparison and
mean are tested by `python3 -I bench/compare/test_instructions.py`.

The runners, named as in the table:

| Runner | Command |
|---|---|
| `run` | `stitchwort run` (the bytecode machine) |
| `native` | the executable from `stitchwort build --native` |
| `js`, `jit` | `run --js`, `run --native` (only with `--all`) |
| `cpython`, `pypy` | `python3`, `pypy3` on `<name>/main.py` |
| `lean` | the `lake build` executable |
| `lean-run` | `lean --run` on the Lean file |

The headline pairs (D3340) are `native` against `cpython` and `lean`; `run`
against `cpython` is reported too. No targets (D3341). Each language uses its
own natural data structures (D3342): Python's `dict` is not hobbled to match
our persistent `Map`.

## How it works

1. Build: `lake build` for the Lean programs, `stitchwort build --native` for
   each Stitchwort entry. Build times are reported apart, never in run times.
2. Check: each runner is run once on the program's input and its standard
   output compared byte for byte with `<name>/expected.txt`. A runner that
   disagrees, fails or doesn't build is marked FAIL and is **not timed**. A
   runner with no port or tool is SKIP. The check task exits 1 on any FAIL.
3. Time: `hyperfine --warmup 1 --runs N` per runner (3 runs for anything whose
   check run took over 30 s). The `null` program, which prints `ok`, is timed
   the same way; its median is the runner's startup and is subtracted from
   every row. A spread (max - min) over 5% of the median gets a `*`: rerun it.

Startup of `run` and `native` is measured on `null/main.sw`, a file, while the
AoC programs run as functions of the `aoc/` project, which loads the project
first. The AoC rows' startup is therefore a little more than the null row's.

## Styles

**The fairness rule:** each side is written as a competent user of that
language would write it, with the same algorithm and the same kind of data
structure, and like is paired with like; a pair that mixes two kinds is shown
but not counted as like for like
([docs/proposals/lean-benchmarks.md](../../docs/proposals/lean-benchmarks.md) §2).

Every entry in `programs.toml` has a `style`, ours/theirs, from three letters:

| Letter | The side is |
|---|---|
| P | plain: the algorithm written out over numbers, constructors, lists, arrays or a container, including Lean's `Id.run do` loops with `let mut` |
| E | written through abilities (`State`, `Fail`, a `Parse` parser) or, in Lean, a monad that stands for them |
| L | a library's work: the library runs the algorithm (`Graph.distances`), or the program is little but calls into one container (`mapops`) |

`P/P`, `E/E` and `L/L` are like for like; anything else is **mixed**, marked
in the tables. An ability pairs with the monad a Lean programmer would use for
the same job, and one Lean has no counterpart for (a handler that resumes
twice) is always mixed. Today `expressions` and `scan` are `E/P` (our
`Std.Parse` against hand-written loops over bytes), `bridge` is `E/P` (it
reads its input with `Std.Parse`, about 60% of its cycles, where Lean splits
it) and `dijkstra` is `L/P` (std's search against a written-out one). The letters don't say everything:
`octopus` is `P/P` although ours is a grid of lists and Lean's a flat array,
and `matcher` is `P/P` although ours looks rules up in a `Map` and Lean's in a
`HashMap`, and reads its input with `Std.Parse` (3% of its instructions).

## Sets and geometric means
(For the twin programs' own ratios, see "Twins" below.)

`programs.toml` gives each program a `set`: `core` (the default) is the
original ten, `wide` is the programs added to catch over-fitting to them
(SW-2450, docs/reviews/SW-2450-benchmark-breadth.md), and `general` is the
second comparison set (docs/proposals/lean-benchmarks.md §4). A **twin** is a
program named another plus `-plain`, `-mechanical`, `-specialised`, `-hash`
or `-array` (the same program of ours against a Lean one on a hash map, or on
arrays where ours uses lists); it is in none of the means below, except where the like-for-like mean takes it.

After the tables, `compare.py` (and `cycles.py`) prints:

- the geometric mean of native / CPython and native / Lean over `core`, over
  `wide`, over `general` where there is one, and over `core` and `wide`
  together, mixed pairs included;
- beside them, `core, like for like`: the core mean with each mixed program
  replaced by its `-plain` twin (`expressions-plain`, `scan-plain`,
  `dijkstra-plain`, `bridge-plain`), and any mixed one with no such twin left out, saying so;
- a mean against Lean for each set and style, over like-for-like rows only;
- the mixed programs, named and in no style mean.

Each cell says how many programs it covers (a skipped or failed runner leaves
a program out of that cell), so a run of one program gives a mean of one. With
`--instructions` the same is printed for the instruction counts. The `core`
mean is the one `history.toml` records; a run that times the wide set adds
`wide_*` keys beside the core ones (format in `history.toml`'s header).

## Adding a program

1. A folder `bench/compare/<name>/` with `expected.txt` (the answer, byte for
   byte; for a generated input, all languages must agree before it is
   committed) and `main.py` (Python, natural structures, same algorithm).
   The `general` set needs no Python port: `bigfact`, `generic` and `buyers`
   have none, so those runners show SKIP.
2. An entry in `programs.toml`: `set` (`general` for the second comparison
   set, `wide` for anything else beyond the original ten; default `core`),
   `style` (required, "Styles" above), `stitchwort` (an `aoc/` function such as
   `Aoc.Year2020.Day15.main`, or a `.sw` file), and `input` / `args` if any.
   An AoC day is run from `aoc/` as it is; if it needs a size, give it an
   `IO.args()` entry as 2020 day 15 has.
3. Optionally the Lean port, `lean/Compare/<CamelCaseName>.lean` with a
   `main`, and a `[[lean_exe]]` in `lean/lakefile.toml` named `<name>` with
   `-` as `_`. An entry that shares another's Lean program names it instead:
   `lean = "Compare.Scan"`.
4. `task bench:compare:check -- <name>`.

A program should take at least 0.3 s in its fastest language and at most about
60 s in its slowest.

## What is here

`null`, `pidigits` and `binary-trees` (the Benchmarks Game classics, at 10,000
digits and depth 18) and `memory-game` (2020 day 15, part 2 at 30,000,000
turns) have all four languages. `spectral-norm` (the wide set's first program, a float benchmark at N = 1000;
see its README) has all four too. `dijkstra`, `octopus`, `disk`, `expressions`,
`scan`, `matcher` and `bridge` (AoC days) have Stitchwort, Python and Lean.
`const-fold`, `rbmap` and `rbmap-ck` (wide set; Lean's own const_fold, rbmap and
rbmap_checkpoint, see "Lean's programs" below) have all four.
`mapops` (wide set; a mix of inserts, lookups, updates and removes on std's `Map`, against
Python's `dict` and Lean's `Std.TreeMap`, see its README) has all four.

Most of the AoC days run a scaled copy of the real input so that Lean takes
0.4 to 0.6 s, not the 20 to 60 ms of the real one. `programs.toml` gives each a
`source`, a `repeat` and a `scale`; the harness writes the copy to
`target/compare/inputs/` on every run and hands it to every runner, so nothing
scaled is committed. `expressions` repeats the real input 180 times, `scan`
200 and `bridge` 150; `matcher` keeps the rules once and repeats the messages
16 times; `disk` repeats the disk map 45 times with a `0` between copies, so
files and gaps still alternate. `octopus` is the real grid tiled 2 by 2; its part 2
finds the first all-flash step (353), so it stops far short of the programs'
10,000-step limit. A 30 by 30 cavern never
flashes all at once with plain tiling, and one that does takes `run` over two
minutes.
After changing a scale, regenerate `expected.txt` from the Lean program and
check that the other runners agree.

Lean's compiler merges repeated identical pure calls, so a port must not make
the same call twice where the others build two separate values. `binary-trees`
passes a `salt` that differs between the two `Tree.make` calls, as Lean's own
benchmark does. The other ports' generated C (`lean/.lake/build/ir/Compare/*.c`)
was read for removed or hoisted work: only small closed constants (numerals,
an empty `Array`) are hoisted to start-up, and no function makes the same call
twice.

## Twins (SW-7242)

`dijkstra-plain` is the written-out twin of `dijkstra`: the Lean program's
flat array and packed queue, with std's `Set` for Lean's `TreeSet`, on the
same input (from docs/reviews/SW-7456-probes). The building warns
`W-ARRAY-COPY` on it, wrongly: `stitchwort run --machine --profile` counts no
array copies. `bridge-plain` is `bridge`'s: the same search, with the input
split into lines, at ':' and at spaces as the Lean program does it.

`expressions` and `scan` each have three Stitchwort-only twins that read the
same scaled input and print the same answers (the same `expected.txt`), so a
run can split their gap to Lean in two (docs/proposals/native-performance-rethink.md
§4 step 2; sources from docs/reviews/SW-7238-probes and SW-7241-twins):

| Entry | What it is |
|---|---|
| `expressions-plain`, `scan-plain` | plain functions over a list of characters, fuel for termination, no abilities: the algorithm of the Lean programs |
| `expressions-mechanical`, `scan-mechanical` | the original's `Std.Parse` code with its handlers removed by hand, as a copying pass would (SW-7241, docs/reviews/SW-7241-mechanical-twins.md) |
| `expressions-specialised`, `scan-specialised` | the mechanical twin with its combinators copied for their known closures and literal lists of alternatives unrolled, as handler removal's stage 5 would compile them (SW-7371, docs/reviews/SW-7371-stage5-twin.md) |

They have no `main.py`, so those runners show SKIP, and they are in no set's
mean; their `set = "wide"` only says which `--set` runs them. The `-plain`
ones run their original's Lean program (`lean = "Compare.Scan"`); a program
with no port is simply skipped.

Run a twin with its original, `task bench:compare -- expressions
expressions-plain expressions-mechanical`, and `compare.py` adds a table after
the geometric means, from native times net of startup (a cell is `-` where a
timing is missing, so the original must be run too):

| Column | Ratio | Reads as |
|---|---|---|
| backend gap | `X-plain` / Lean's `X` | the same plain algorithm, Stitchwort's compiler against Lean's: what the backend costs |
| abstraction tax | `X` / `X-plain` | idiomatic against plain, both Stitchwort: what `Std.Parse` and its handlers cost |
| handlers' share | `X` / `X-mechanical` | what removing the handlers alone buys |
| left over | `X-mechanical` / `X-plain` | the tax that handler removal does not touch (the library's own structure: marks, closures, state) |

The abstraction tax is the handlers' share times what is left over. The
original runs as a function of the `aoc/` project and the twins as files, so
their startup differs a little; it is small beside these programs' times.

## Lean's programs (wide set)

`const-fold`, `rbmap` and `rbmap-ck` are `tests/compile_bench/const_fold.lean`,
`rbmap.lean` and `rbmap_checkpoint.lean` of the Lean 4 repository, from the
reference-counting paper's suite (SW-2455). The Lean files in
`lean/Compare/` are theirs, with these changes:

- `Rbmap.lean` and `RbmapCk.lean`: a comment line at the top, nothing
  else. (Lean 4.34's `Array.mkArray` rename does not touch them.)
- `ConstFold.lean`: `main` also takes a second argument, a number of rounds
  (`round` builds the tree whose leaf values start at the round's number, so
  no round repeats another's work for the compiler to merge), and `unsafe` is
  dropped from `main`. Lean's `LEAN_STACK_SIZE_KB=4194304` is not set: at
  depth 20 the default stack is enough.

Sizes differ from Lean's benchmark sizes:

| Program | Lean's size | Here | Why |
|---|---|---|---|
| `const-fold` | depth 23, one round | depth 20, five rounds | native code stops at 2M frames of recursion (reassociating makes a chain of 2^depth additions); five rounds bring it to seconds |
| `rbmap` | 2,000,000 inserts | the same | |
| `rbmap-ck` | 2,000,000, every version kept | 400,000, every version kept | Stitchwort's tree nodes take about 160 bytes each, so 1,000,000 kept versions need over 4 GB |

The Stitchwort and Python ports write the tree out as Lean's does (a `Tree`
type, `balance1`/`balance2` as `balanceLeft`/`balanceRight` with the same
cases in the same order); neither uses `Map` or `dict`. Python's tree is
nested tuples, with a deep-recursion thread stack in `const-fold` only.
`rbmap-ck/main.sw` repeats `rbmap/main.sw`'s tree, as Lean's two files do.
