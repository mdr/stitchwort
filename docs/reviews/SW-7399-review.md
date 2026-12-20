# SW-7399 review: a chain's records of constants become constants

Opus review of commit 359de77a56 (`Simp::chain`, `Simp::closed_data`,
`Simp::element_constants` in `crates/rt/src/opt.rs`), 20 Dec 2026.

## Verdict: merge

The rule is sound. "Record of constants" is exactly closed data, the
constants are only ever read, never updated in place, and the dedup key is
exact structural equality. Every probe gives the same output on main's
binary and the lane's, on the machine, natively and on the reference
evaluator, except one open-goal probe. There the lane now *agrees* with the
reference evaluator where main didn't. Code size and compile time stay
bounded by the existing copy budget, and the stack is unchanged at 4M
elements. The recount confirms the gain: scan −23.5%, expressions −0.8%,
disk flat. There are no blocking findings and two small notes.

## Q1. Is "record of constants" exactly closed data?

`closed_data` accepts `Lit`, `Global`, `Erased`, nullary constructors, and
constructors of these, at most `SHAPE_DEPTH` (3) deep. It also looks
through a `Local` bound to `Known::Ctor`, `Known::Data` or `Known::Alias`,
where every field must again be closed. Anything else gives `None`:

- `Closure` (a lambda, even one that captures nothing)
- `PartialApp`
- `DoneK`
- `Call`, so a request `Call(L(op), done-k)` is never a field
- `Captured`
- any other `Local`

`element_constants` checks `closed(&f)` again before it makes a constant.
So no captured local, request or lambda gets in.

`Erased` is accepted, as `closed`, `lift` and `constant` already accept it.
An erased field is one erasure proved isn't read at run time. A constant
holding it is the same value the call site would have built.

**Variables.** The IR is first-order and single-assignment. A `let` slot
isn't rebound inside its scope, and `env` is the same environment
`same_type` and `shape` already read. A variable bound to a known
constructor is that value, so it is safe to read it through the variable.
The `Alias` and `Data` recursion doesn't step `depth`, but `same_type` and
`shape` recurse the same way, and lets don't form cycles.

**Mutation in place.** A constant global is never handed out as a unique
reference. The machine keeps each constant once it has computed it
(`machine.rs`, "Constants are computed when first used, then kept"), so a
load is always a shared reference. This is the same mechanism that user
constants and `Cx::lift`'s constants (SW-5164) already rely on. `reuse` and
`[reuse]` variants decide at run time by the reference count, so a load is
never reused.

Probes (`probes/a_records.sw`, `probes/i_reuse.sw`):

- records with `Text` (non-ASCII), `Nat`, `Int`, a `List Nat` and an
  `Option (Nat, Text)`, rebuilt with changed fields and with their lists
  reversed, twice;
- a list of 4 and 6 records built from the constants `MkPair(1, "ab")` and
  `MkPair(3, "cde")`, then mapped with `%TextAppend(v6, "!")` (text append,
  which works in place on a unique text) and `reverse`d;
- the original list read again afterwards.

All of these print the same on both binaries and all three runtimes. The
`"ab"` read again after `"ab!"` and `"ab!!"` shows the constant's text was
not appended to in place.

A record holding an `Array` can't be closed data: an array is made by a
call, not a literal. So `set` on an array field never reaches a constant.

## Q2. Dedup by "distinct value"

The key is `format!("{f:?}")` of the closed `Expr`. `Expr` and `Lit`
derive `Debug`, so the key is exact structural equality:

- `TypeId` and constructor index included;
- `Lit::Text` and `Lit::Chars` are different variants, so they never merge;
- texts are printed escaped, so no two values give the same key;
- `Float` is compared by its canonical bits.

Two texts with equal characters from different places do merge. That is
safe because values have no identity: the runtime never exposes pointer
equality.

It is deterministic. `data_constants` is used only to look keys up, never
iterated. Global ids come from `add_global` in the order of the traversal,
and `Cx` only appends globals during its lifetime, so no stored id can go
stale. The IR dumped twice for each of `b_pick`, `e_size` and `a_records`
is byte-identical.

Each constant is named after the first function that needed it
(`Std.NonEmptyList.find[Ops][Total][handled].%246`). A later function that
needs the same value reuses that constant, even though its name says
otherwise. This is cosmetic.

## Q3. Code size and compile time

Constants are made only for a chain's elements. A chain is at most
`UNROLL_CELLS` (8) constructors, and only where `specialise` is already
copying for it. So the count is bounded by the copies the existing budget
allows (`COPIES_PER_FUNCTION`, `Cx::budget`), times 8 at most, less what
dedup merges.

There are some orphans. `element_constants` runs before `copy_for` decides
whether to make the copy, so a refused copy leaves constants nothing
reads. They don't reach the output program, and they cost only global-id
numbering (`append[cells#16]` becomes `#18`).

Measured, with instructions retired for `run --machine` (compile plus run),
dev builds of main (de4b6cc22b) and the lane (359de77a56):

| Probe | Records | Main | Lane | Constants made |
|---|---|---|---|---|
| `g_size10`: 10 `pick`s of 3 words | 30 | 3.92 G | 3.74 G | 20 (2 per `pick`, the words after the first) |
| `f_size`: 200 `pick`s of 3 words | 600 | 66.17 G | 66.15 G | 0 (copy budget spent first, IR differs by 16 lines) |
| `e_size`: 300 `find`s on 3-record lists, pure code | 900 | — | — | 0 (no twin, no chain) |

There is no compile-time cost, and the size stays bounded.

## Q4. Evaluation order, stack, results

All runs on the machine, natively and with `--reference`, main and lane:

| Probe | Result |
|---|---|
| `b_pick` (`pick` of `do()`, `don't()`, `münz`, `日本` with `Mul n`, `findAll`) | 4921 everywhere |
| `a_records` (Nat/Int/Text/nested ctors, non-ASCII) | identical everywhere |
| `i_reuse` (constants then in-place text append, reverse) | identical everywhere |
| `d_stack` (4M-element builders, three forms) | identical, runs to the end on the machine and natively, both binaries |
| `h_goalpick` (`pick [("do()", On), (goalT, Off)]`, `goalT := ?`) | all six stop at `goalT` |
| `c_goal` (`[("a", 1), (goalT, 2), ("c", 3)].find (p => p.snd == 1)`) | reference: stops at `goalT`. **Main**, machine and native: prints `a`. **Lane**, machine and native: stops at `goalT`. |

**Stack.** In `d_stack`, the lane makes the two pairs of `build`'s
`[(1, "ab"), (3, "cde")] ++ acc` constants, and `append[0]` drops from 3
parameters to 1. The 4M-cell list then shares two records, which uses less
memory. No new recursion or unrolling was added.

**Open goals.** A constant is computed when first read, so a `?` inside a
record element is now reached when the element is read, not when the list
is built. This is the D4135 class (SW-7402), observable only in a program
that reaches a `?`. In the one probe where the binaries differ, the lane
moved *towards* the reference evaluator. I couldn't build a probe where
the lane skips a `?` the reference evaluator reaches: `pick` with a goal
word still reaches it, as `findAll` tries every word. I'd add the
constant-on-first-read case to SW-7402's scope rather than block on it.

## Q5. Recount

Command: `instructions.py --runs 3`, with `task build:base` release builds
of main de4b6cc22b and the lane 359de77a56, each binary beside its runtime
library.

| Program | Main (min / median / max) | Lane (min / median / max) | Median change |
|---|---|---|---|
| scan | 30.30 / 30.31 / 30.33 G | 23.09 / 23.18 / 23.21 G | **−23.5%** |
| expressions | 45.23 / 45.26 / 45.33 G | 44.88 / 44.91 / 44.99 G | −0.8% |
| disk | 32.07 / 32.07 / 32.08 G | 32.01 / 32.07 / 32.11 G | 0.0% |

This matches the lane's −23.8%, −0.6% and +0.2% within noise.

The "built in" times (scan 1.5 s on main against 12.6 s on the lane) are
std's check cache: main's commit had been built before, the lane's was
new. They are not lowering time. `f_size` and `g_size10` above show the
optimiser costs nothing more.

## Code notes

- `specialise` now re-borrows `body` after `element_constants`, because
  `add_global` pushes to `globals`. The body at index `i` is unchanged, so
  `analysed` and `unaliased` read the same body as before. Correct.
- `element_constants` recurses into every constructor field, not only a
  chain's. A non-chain `Ctor` with a closed, non-empty field arises only
  from `closed_data`: `open` never returns a `Ctor` with fields, and
  `fixed_value` admits only nullary ones. So the rule fires only where
  `chain` kept a record. Consistent.
- Note 1 (not blocking). The orphan constants could be avoided by making
  them in `copy_for` once the copy is accepted. It isn't worth the churn:
  they never reach the output.
- Note 2 (not blocking). The lane copy of `a_records` keeps
  `%IntSub(int(4), int(5))` unfolded, where `Nat` arithmetic on known
  values folds. It is a tiny constant-folding gap, separate from this
  lane: `Int` primitives on literals aren't folded.

## Tests run

Each was run once, with `STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2
nice -n 19`, through `task test:one`.

| Selection | Result |
|---|---|
| `package(stitchwort-rt) & binary(it) & !test(/every_example_lowers\|examples_agree\|aoc_agrees\|every_aoc_main_lowers/)`, including the lane's new `lower::a_records_text_in_an_unrolled_chain_is_known` | 176 passed, 5 skipped |
| `package(stitchwort-rt) & kind(lib)` | 87 passed |
| `package(stitchwort-native) & binary(it) & !test(/examples_agree\|aoc/)` | 132 passed, 19 skipped |
| `package(stitchwort-cli) & binary(running) & test(/copy_model\|run::/)` | 55 passed |

The probe files and outputs are in the review's scratch folder
(`SW-7399r/probes`), not committed.
