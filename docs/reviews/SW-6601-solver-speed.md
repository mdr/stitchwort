# SW-6601: how much faster could the constraint solver be?

Matt's question: how much faster could the `Aoc.Common` constraint solver
(`aoc/src/Aoc/Common/Constraints.sw`: store, propagation network, agenda) be, measured on
AoC 2026 day 9? Size it first; proofs (`aoc/src/Aoc/Common/Proofs`) can be redone later if
the gain is big.

**Short answer (measured).** Three small changes to the existing solver, with modest proof
impact, give **1.6x** on part 1, **1.6x** on the part 2 reading-order search, and **8x** on
part 2 as `main` solves it (pockets). Rewriting the solver's insides over arrays gives
**2.9x** on part 1 alone and **5x** with the small changes and O(1) grid lookups. On the
reading-order search the array prototype gives **2.4x**, less than on part 1, because
search copies the array store at every branch.

## How it was measured

- **Benchmarks.** All read `aoc/inputs/2026/day09.txt` on stdin and print the right answer
  in every variant:
  - **P1**: parse, then day 9's `solvePart1` (`deduce`; answer 7991196083).
  - **RO**: the AoC session's `Spike09.runReadingOrder`, search in reading order with the
    chain-walking propagator `noEarlyLoop` (answer 8684207471).
  - **PK**: `Spike09.runPockets`, which is `main`'s `solvePart2`: many small pocket
    problems, each solved with `solutions` (answer 8684207471).

  Spike09 is at `/Users/Shared/sw-day09-spike/Spike09.sw`, the AoC session's file; it
  isn't committed here.
- **Builds and timing.** Native executables (`stitchwort build --native`) from the lane's
  release build. Three runs each with `/usr/bin/time -l`, and the table gives the median
  **user CPU time**. Another lane ran beside this one, and the load average moved between 4
  and 43, so wall time was noisy; user time stayed within about 3% across load. At load 5,
  wall time matched user time.
- **Profiles.** samply plus `dev/profile_top.py`.
- **Variants.** Changes to `Constraints.sw` were applied to a copy in the worktree, built,
  and then reverted. The array solver is a separate prototype. All are kept in
  `dev/prototypes/SW-6601-solver/` (see the end), outside every project's sources. Year
  2026's code is unchanged.

## Baselines

| Benchmark | User time | Peak memory |
|---|---|---|
| P1 | 3.71 s (3.88 s in an earlier batch) | 111 MB |
| RO | 16.86 s | 145 MB |
| PK | 28.74 s | 136 MB |

**P1** has 19,028 variables (at most 6 shapes each), 36,694 `Constraint.link`s with
`Propagator.full` (`WhenNarrowed`), and 78,476 candidates. Parsing takes 0.05 s. The time
goes to `deduce` (88%), applying prunings (28%) and waking (`Agenda.add`, 21%). By self
time: `Position.%compare` 8.8%, `Pair.compareWith` 8% (the agenda's `(Nat, Nat)` keys), and
`Map.Tree.balance` 7.2%.

**RO**, from the AoC session's profile: `walkChain` 65% and `Store.value` 50% (inclusive).
`Store.value` calls `count` then `candidates`, each a `domains.get` plus a `problem.values`
call, so about four tree lookups per read. `Position.%compare` is 27% of self time.

**PK**: every pocket problem's `values` is `getCandidateShapes` filtered by the known
neighbours. That walks the grid's row lists and looks up a `Map`, and today it runs on
every store read.

## Options

User seconds, median of 3, with the speed-up against that benchmark's baseline from the
same batch. "Common" means `aoc/src/Aoc/Common`.

| # | What changed | P1 | RO | PK |
|---|---|---|---|---|
| — | baseline | 3.71 | 16.86 | 28.74 |
| O1 | Variables numbered `row * width + column` (`Nat`) instead of `Position`; the day changes, the solver doesn't | 3.74 against 3.88 (1.04x) | — | — |
| O2 | Declared values read into the store once (SW-6600): `store` starts each `Among` variable as `Within`, and `candidates`/`count` call `problem.values` only for a variable without a domain | 3.43 (1.08x) | 12.64 (1.33x) | 4.74 (**6.1x**) |
| O3 | The agenda keeps a `changed` set only for propagators that read it. Proxied by "only `WhenSettled` ones", which is exact for both programs: `Propagator.full` ignores it, and `noEarlyLoop` reads it. Built for real, a propagator would say so itself | 2.74 (**1.35x**) | 16.35 (1.03x) | 29.9 (1.0x) |
| O7 | `Store.value` as a single `domains.get` when the variable has a `Within` domain (the AoC session's suggestion) | 3.83 (1.0x) | 13.07 (1.29x) | 22.12 (1.30x) |
| O2+O7 | | 3.41 (1.09x) | 10.52 (1.60x) | 4.96 (5.8x) |
| **O2+O3+O7** | all three small changes | **2.38 (1.56x)** | **10.73 (1.57x)** | **3.53 (8.1x)** |
| O4 | **Array solver** (`SolverArr`): variables 0..n-1; domains in an `Array (Option (Set d))` holding the declared values from the start; propagators in an array numbered in run order (by scope length, then place), so a key is one `Nat`; watchers in an array; the agenda's queue a `Set Nat` and `changed` a `Map Nat (Set Nat)`; the store threaded uniquely, so `set` is in place | 1.28 (2.9x) | — | — |
| O4+O3 | | 1.05 against 3.88 (3.7x) | — | — |
| O4+O5 | plus O(1) grid reads (`Tiles`, below) | 1.01 (3.7x) | — | — |
| O4+O3+O5 | | **0.73 against 3.88 (5.3x)** | — | — |
| O4+O3+O5+O7 | `SolverArr2`: the array solver with search and `holds`, and Spike09's reading order ported to it (variable `row * width + column`, obstructed cells left empty) | — | **7.16 (2.35x)**, but 392 MB | not ported |
| O5 | Grid reads in O(1): `Grid.at` walks the row lists, and `Grid.contains` works out the width (the first row's length) on every call. About 0.3 s of P1's set-up, measured by difference within O4 | about 1.08x (estimated) | small | part of O2's gain (pocket `values` calls `getCandidateShapes`) |
| O6 | Candidates as a bit mask over each variable's declared list, on top of O4 (`SolverBits`) | 1.21 against 3.88, 1.09x over O4 | — | — |

**Every option keeps the answer right.** The reading-order port and its baseline print the
same 8684207471.

Some readings:

- **The changes pay off per benchmark.** O3 is P1's change (the agenda's sets),
  O7 is RO's (store reads), and O2 is PK's. PK's pocket problems have expensive `values`
  functions, which today run on every read. Together the three small changes help all three
  benchmarks: 1.6x, 1.6x and 8x.
- **Search and arrays don't mix for free.** The array solver gains less on RO than on P1
  (2.35x against 2.9x) and needs 2.7x the memory. Every search branch keeps its parent's
  store, so the array is copied, 19,600 cells at each of about 950 branches (the runtime's
  copy note counts them). A search-heavy solver over arrays would need an undo trail, or a
  persistent array, to keep P1's factor.
- **O6 isn't worth it.** Bit masks gain 9% over O4 and lose `Unrestricted` and `Excluding`.

### Proof impact and cost to build

| # | What `Common/Proofs` needs | Build cost (agent time) |
|---|---|---|
| O2 | `StoreCounts` and `storeWellFormed`: the initial domains aren't empty any more, though `size` and `unbounded` are unchanged and `WellFormed` still holds, since `Within all` is within `all`. Lemmas that unfold `candidates` or `count` (Propagation, PropagatorLaws) follow the nested match. Est. a few dozen lines | 30-45 min Sonnet |
| O3 | A field on `Propagator` (or a `Wake` variant) saying whether it reads `changed`; `everything`, `wake` and `Agenda.add` honour it. The laws already allow "whatever it is told changed", so soundness is untouched; the agenda invariants (`foldKeepsQueued`, `wakeKeepsQueued`, `everythingHas`) need the new case. Est. small | 45-60 min Sonnet |
| O7 | A lemma that the fast path agrees with `count`/`candidates`; `Store.value`'s users mostly go through `settledGet`. Est. small | 20-30 min Sonnet |
| O5 | `Grid` proofs (`Grid.sw`, `GridCells.sw`) if `Grid` holds arrays; none if only the width is cached | 30-60 min Sonnet |
| O4 | A rewrite. `Store`, `Network`, `Agenda` and `propagate` change type, so most of the solver's ~3,400 proof lines are redone (Propagation 794, PropagatorLaws 566, Search 1,431, Settling 208, StoreCounts 398), over `Array` lemmas (`Array.getOrSetOther` and kin exist). Plus an answer to search's copies | implementation 2-3 h Opus; proofs several sessions |

### Stitchwort-side options (estimated from the profiles, not built)

A runtime hack needs a 3-minute release build per try, and the profiles bound the gain, so
these are estimates.

| # | Change | Estimated effect | How general |
|---|---|---|---|
| S1 | Faster derived `compare` on records, and `Pair.compareWith` | P1: at most about 4%. O1 removed every `Position` comparison and gained 4%. RO spends 27% of its self time in `Position.%compare`, so up to about 1.2x there if comparing were free, less after O7, which cuts the lookups | every `Map`/`Set` keyed by a record or pair: most AoC days |
| S2 | Cheaper allocation and drop (`sw_drop_words`, `free`, `Fields::drop`, mimalloc) | 25-30% of self time in every variant, the array prototypes included; halving it would give about 12-15% | every program; a runtime job (Opus) |
| S3 | `Map.Tree.balance`/`insertWith` (7-9% self) | at most about 5% | every `Map`/`Set` user |

The large factors are in the solver's data structures and in what it recomputes, not in
the runtime.

## Findings (worth tickets)

1. **A local `def` that uses a `let` from the enclosing body recomputes the `let` on every
   call** (Stitchwort, compiler). Reproducer, on the machine with `--profile`:

   ```
   def counted (n: Nat): Nat :=
     let table := (0 ..< n).map (i => i * i)
     def lookup (i: Nat): Nat := table.getOr i 0
     (0 ..< n).foldLeft 0 (total i => total + lookup i)
   ```

   `counted 3000` calls `List.map` 9,006,000 times, because the table is rebuilt for every
   `lookup`. It made this lane's prototypes 12x slower in set-up twice before the `let` was
   passed as a parameter. The guide says a `let` is computed once. Day 9 doesn't hit it,
   since its local defs capture only parameters and match bindings. Worth a sweep of
   `aoc/` once it's fixed.
2. **An array copy I couldn't explain** (Stitchwort, runtime or compiler). The first array
   prototype kept `changed` as `Array (Set Nat)` in the agenda record, taken apart and passed
   on in a tail-recursive `propagateParts`. It copied the array at every step: 21,524 copies
   on a 30-row input, reported in `propagateParts.%match1[reuse]`. A small probe of the same
   shape made no copies. The reproducer is
   `dev/prototypes/SW-6601-solver/SolverArrCopies/Solver.sw` with `SolverArr/Main.sw`
   (`stitchwort run --machine` on the input's first 30 lines). It's for Opus.
3. **`Grid.contains` and `Grid.width` take O(width) per call**, and `Grid.at` O(row +
   column) (Aoc.Common, AoC-wide). That's O5. Caching the width is a cheap first step.
4. **`W-ARRAY-COPY` gave false alarms** at `foldLeft` callbacks that thread a record
   holding an array ("may keep the array"), and at `deduce`'s call of `propagate`. The runs
   reported no copies there.

## Recommendation

1. **Build O2, O3 and O7 now**, in the current solver. That's 1.6x on part 1, 1.6x on the
   reading-order search and 8x on part 2's pockets, for every client. The proof changes are
   local; the propagator laws don't change. These are two or three Sonnet lanes (O2 is
   SW-6600). O3 should be the real thing, a propagator declaring that it reads `changed`, not
   the `WhenSettled` proxy measured here.
2. **Fix finding 1.** It's a general trap that silently turns O(n) into O(n²).
3. **O5** next: cache the grid's width, or read rows into arrays. It's cheap and AoC-wide.
4. **The array solver (O4)** gives a further 2-3x on propagation, but search copies the
   array at every branch (2.35x on RO, with 2.7x the memory). The design needs an undo
   trail or a persistent array, and the variables numbered through an index (std's
   `Graph.Index`) so days keep naming them by `Position`. It's a rewrite of the solver and
   of ~3,400 proof lines. That's Matt's call, and I'd decide it after 1-3 land, with fresh
   measurements: **D4051**.

**D4051: after O2, O3 and O7 land, rewrite the constraint solver over arrays (O4, with an
undo trail for search), redoing `Aoc.Common.Proofs`' solver proofs? [rec: not yet. The small
changes give most of the practical gain on part 2 (8x on `main`'s pockets), and part 1 goes
3.7 s → 2.4 s. The rewrite would take part 1 to about 0.7-1.0 s and the search 2-3x
further, for several proof sessions. Revisit if a day needs it, or if the solver becomes a
std library.]**

## Prototype code

`dev/prototypes/SW-6601-solver/` (not in any project's sources, so it isn't checked). To
rerun a prototype, copy it to `aoc/src/Aoc/Scratch/<Name>/`, and Spike09 to
`aoc/src/Spike09/`.

- `common-o2-o3-o7.patch`: O2, O3 (the `WhenSettled` proxy) and O7 on `Constraints.sw`, as
  measured. The first hunk is O2's `candidates`/`count` with O7's `Store.value`, the second
  O2's initial domains, and the last two O3.
- `SolverBase/Main.sw`: the P1 entry point.
- `SolverNat/Main.sw`: O1.
- `SolverArr/Solver.sw`, `Main.sw`: O4, with `runPart1Fast` (O5) and set-up-only timers.
- `SolverArr2/`: O4 with O3, `holds` and search, and Spike09's reading order ported
  (`runReadingOrder`; it imports `Spike09` and `SolverArr`'s `Tiles`).
- `SolverBits/Solver.sw`: O6. Its `Main.sw` is `SolverArr/Main.sw` with the namespace
  changed.
- `SolverArrCopies/Solver.sw`: finding 2's reproducer.
