# SW-7117 review: closure environments as shared blocks plus a tail

Fable, 19 Dec 2026. Reviewed: `lane/SW-7117`, commits `fbff67df77` and
`92e4ea696c` (`git diff main...lane/SW-7117 -- crates docs`), against the
earlier review ([SW-7117-env-unsafe-review.md](SW-7117-env-unsafe-review.md))
and the design note (`docs/proposals/persistent-environment.md`).

## Verdict: merge

No counterexample and no fix needed before merging. The index arithmetic is
right at every length, nothing is changed while shared, environment
identity (`ptr_eq`, `address`, `is_shared`) is the same as before allocation
for allocation, and the reference-count heuristics cannot change a result
or a step count (argument in section 3, stronger than "no probe moved").

Two small follow-ups, neither blocking:

1. `search_match::a_long_chain_of_arrows_is_searched_promptly` no longer
   guards anything, and its doc comment is now wrong ("still quadratic ...
   46 M values"). Recalibrated bounds are in section 5.
2. An optional fourth case for the deep-free test (section 4).

## 1. Indexing

Read by hand, `crates/core/src/value/closure_env.rs`, with `b` blocks and a
tail of `t` values (`t` is 1 to 32, or 0 only when empty):

- `blocks_under(len) = (len - 1) >> 5` (0 for 0): 31 → 0, 32 → 0 (tail 32),
  33 → 1 (tail 1), 64 → 1 (tail 32), 65 → 2, 1056 → 32 (tail 32). `build`
  and `prefix` both use it, so both give the shape `extend` gives.
- `var(ix)`: `ix < t` reads `tail[t - 1 - ix]`. Otherwise `j = ix - t`
  counts back from the end of the blocks: level `32b - (j + 1)`, block
  `level >> 5`, slot `level & 31`. If `j + 1 > 32b` the subtraction wraps
  to a number near 2^64, whose block index is far past `b`, and the slice
  index panics. With `ix = usize::MAX` and `t = 0`, `j + 1` itself wraps to
  0 in a release build; then `level = 32b`, block `b`, out of range, panic
  (and `t = 0` means `b = 0` anyway). No path reads a neighbour.
- `level(l)`: `blocks.get(l >> 5)`, else `tail[l - 32b]`; the `None` arm
  means `l >= 32b`, so no underflow, and the tail index is bounds-checked.
- `prefix(k)`: asserts `k <= len`; keeps `(k - 1) >> 5` blocks and takes
  the remaining 1 to 32 values from the next block, or from the tail when
  there is no next block (`rest <= t` follows from `k <= len`). `k = 0`
  gives `spine: None`, empty tail. `k = 32` on a long environment gives no
  spine and a full tail copied from block 0; `k = 33` shares block 0. The
  spine is never `Some` of nothing (`spine_of`).
- `extend`: tail under 32 copies the tail plus the value on the same spine;
  a full tail becomes a new block on a new spine, new tail of one. Note
  that the new block is a copy, so two extensions of one full-tailed
  environment make two equal blocks rather than sharing one. Correct;
  a little sharing lost for siblings at exactly that length.
- `unshared_copy`: a new node, same spine, tail cloned.

The model test does cover these. `every_length_agrees_with_a_plain_list`
grows one environment a value at a time to 1,057 with every stage kept
(so every extension across a boundary, with sharing), and checks every
length 0 to 100 and 32k − 1, 32k, 32k + 1 up to 1,056: every level and
every index, `iter` both ways, `to_vec`, the shape invariants, three ways
of building, `unshared_copy`, prefixes (every cut up to 100; around 0, 32,
n/2, n − 32 and n beyond), and three extensions of each prefix, which
crosses a boundary from a cut of 30, 31 and 32. `reading_past_either_end_panics`
covers the out-of-range reads including `usize::MAX`.
`random_histories_agree_with_plain_lists` covers prefixes of prefixes and
mixed histories up to 300 long. All seven tests pass (section 5).

## 2. Sharing and `ptr_eq`

- Mutation: the module has no `make_mut`; its only `get_mut`s are the three
  in `take_node` (node, spine, each block), each of which succeeds only for
  the last holder, and no weak references are ever made. Nothing is written
  while a second holder could read it. `#![forbid(unsafe_code)]` is at the
  module's top.
- Identity: before, each of `from`, `extend`, `prefix` and `empty` made one
  new allocation and `ptr_eq` compared those. Now each makes one new node
  and `ptr_eq` compares nodes; blocks and spines are never compared. So the
  identity graph is the same, allocation for allocation. `ptr_eq` true still
  means the same node, hence equal contents; it can't be true for different
  contents (a node is immutable while held), and it isn't false anywhere it
  was true.
- `eval_ends`: on `main` it called `eval(g, env.as_slice(), …)`, and `eval`
  does `env.into()`: a fresh environment per end. `eval_shared(g,
  env.unshared_copy(), …)` is a fresh node per end, so no end's closures
  are `ptr_eq` to the caller's or to another end's, exactly as before. The
  argument holds.
- `address()` now points at the node, not the first value; still one
  address per live allocation, and its users (`below`, the hash cache's
  `Part::Closure`, `elab/src/trace.rs`) only need that.
- Measured: with the counters on, the lane's deep probes report the same
  number of extensions and the same number "of an environment nothing else
  held" before and after (d400: 6,964,670 and 1,992,413 both times), which
  is `Env::is_shared` agreeing on every extension.

## 3. Reference-count heuristics

`Spine::shared_key` and `Values::is_shared` gate the memo tables in
`Rebuild` (`check.rs` ~2762-2842), and `Rebuild::visit` spends a budget
step per node, so a different gate answer could in principle change step
counts (never a result: the memo is a pure cache). It cannot here:

- A count test is made by code that itself holds the allocation through
  something that isn't an environment. I read the four `shared_key` and
  `is_shared` sites in `check.rs` and the two in `trace.rs` (the only
  users, by grep over `crates`): `Rebuild` walks values from `&[Value]`
  slices and their fields, spines, data arguments and `Eq` parts, never an
  environment's slots; `trace.rs` walks clones on its work list. The other
  count tests in `core` (`make_mut`, `get_mut`, `try_unwrap`,
  `into_unique`) I listed but didn't read one by one; each acts on a value
  the machine has in hand or is freeing, so the same holds.
- Let `h` be the non-environment holders (at least 1, by the above).
  Before, the count was `h` plus one per live environment containing the
  value; now it is `h` plus one per block or tail containing it. The same
  environments are alive in both versions (section 2), and a value is in a
  live environment's blocks or tail exactly when it was in that
  environment's flat list. So "count > 1" and "count == 1" give the same
  answer in both: `h >= 2`, or some live environment holds it.

So the counts are lower, but no test of them changes its answer; steps,
results and the choice between mutating in place and copying are all
unchanged. `trace.rs` only uses the key to skip repeats in a yes/no search.
This agrees with the probes: 23,519 declarations here and the lane's two
deep probes, no step, node, read-back or frame count moved.

## 4. Freeing

- Every level of nesting still passes a counted drop (`Env::drop`,
  `Values`, `Spine`, `Shared`), and `NESTING_LIMIT` is 8, so recursion is at
  most 8 levels; a level through an environment now has a few more frames
  (node, spine, block, value). Beyond that, `take_node` moves the tail's
  values and each uniquely held block's values to the work list.
- A block held by a second environment is skipped and freed by whichever
  holder goes last, again through `take_node`; I found no order in which a
  block reaches zero holders with its values untaken outside the 8-level
  recursive path.
- Wide: an environment of n values is freed with a loop over n/32 blocks.
- The placeholder left behind is one per thread, and `Env::drop` returns
  early for it (empty tail), so taking apart allocates nothing.
- The 30,000-deep test on a 64 KiB stack is representative of the
  mechanism: it puts the nested closure in a block, in the tail, and in a
  block kept alive by a second environment on the same spine, and the 8
  recursive levels fit in 64 KiB. Not covered at depth: a block shared by
  two environments with different spines (an environment of 65 values and
  the same extended past 96). The code treats it the same way (`get_mut`
  per block), and `blocks_are_shared_and_every_value_is_released_once`
  covers it for counts; a fourth case would make it complete.

One cost to know of, not a defect: growing an environment to n copies the
spine's pointers at every 32nd extension, n²/2048 pointer copies in all
(78 at depth 400; 4.9 M at 100,000). Stage 3 of the note is where that
would go if it ever shows.

## 5. What I ran

In the worktree, each with `STITCHWORT_TEST_THREADS=2 NEXTEST_TEST_THREADS=2
nice -n 15 nix develop -c`:

- `task test:one -- -E 'package(stitchwort-core) & kind(lib) &
  test(/closure_env::/)'`: 7 passed.
- `task test:one -- -E 'package(stitchwort-driver) & binary(library) &
  test(/search_match::a_long_chain_of_arrows/)'`: passed. With
  `--no-capture`: 1,657,868 values copied at 1,000 arrows alone, 1,658,138
  with 30 candidates, 853,232 at 500 arrows. The bounds allow 75,000,000,
  500,000 more for candidates, and a ratio of 4.5; the copying is now
  linear in the chain (ratio 1.94), about 100 openings at 16.5 values an
  arrow. Proposed: `one_opening = ARROWS * 33 / 2` (16,500), then
  `alone < 150 * one_opening` (2,475,000; measured 100 openings),
  `with_candidates - alone < one_opening` (measured 270), and
  `with_candidates < 5 * half / 2` (measured 1.94), with the doc comment
  saying linear and 1.66 M.
- Probes, the lane's `sw-final` against its `sw-base`, `check --no-cache
  --timings=all` with `STITCHWORT_JOBS=2` on eleven `examples/accept`
  files: quot-protomap, omega-certificates, nested-data-induction,
  decreasing-match-fact, handlers, pattern-guard-equations,
  proof-irrelevance, nested-data-derived, indexed-families, walk,
  mutual-data-derived. Same exit code and same diagnostics on each; of
  23,519 declaration rows (std's included), none differs in steps, nodes,
  read-back or frames.
- These examples hardly reach a block: in nested-data-derived, 337 of
  3,177,855 extensions (0.01%) were of an environment of 32 or more. So
  they test the tail path, which is nearly all real use. The block path's
  evidence is the unit tests, the lane's shadow run, and its deep probes,
  whose logs I re-compared: d400 1,021 rows, n400 1,020 rows, no
  difference (27% of d400's extensions are of 64 values or more).

Not checked: that `sw-final` was built from the branch's head (built 19:04,
last commit 19:05); the lane's `env-shadow` run and its timings, which I
took from its report.
