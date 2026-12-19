# SW-7317: charging the unifier's alike walks: risk and plan

Paper lane, Fable, 19 Dec 2026. Study only: no code changed, nothing built.
Measurements used main's release binary (tree of 5ec6c359c7), copied to
scratch.

## Summary

- **Recommendation: (a)**, charge a budget step per pair of layers, as
  SW-6802 did for the kernel, with every limit left as it is.
- **Can it refuse a program accepted today?** In principle yes, like any
  change that adds steps: an attempt that ends within a few percent of its
  cap would run out. In what I measured, nothing is near: the largest
  `rewrite` used 7% of its 1,000,000 (3,269 rewrites in two project runs,
  5,887 across 14 example runs). The two tightest limits (10,000 a bounded
  comparison, 100,000 an unconfirmed check) have no per-attempt figure
  today, so their margin is unmeasured; the build lane adds one.
- **How much it adds** is an estimate, not a measurement: no counter
  records the unifier's walks. From the code, an alike pair costs at most
  about what comparing its arguments cost before the walks existed
  (SW-6785, from 13 December), and a pair not alike costs the layers up to
  its first difference, once per maximal pair of calls at the top of a
  comparison and once every 32 nested levels. The kernel's identical
  design measured +0.3% to +0.5% in total, +7.1% at worst for one
  declaration (SW-6802 review, section 3).
- **One D question** for Matt, below: whether "none in the corpora" is
  enough to merge, as it was for SW-6802.
- **Plan:** one Opus build lane (about 30 min) that charges and prints a
  line per limited attempt; then old against new on Overmind over every
  corpus: verdicts, diagnostics, hashes, outcome lines, steps.

## 1. What is uncharged

`alike_calls` (`crates/elab/src/unify/calls.rs:637`) is

```rust
alike_depth(g).is_multiple_of(ALIKE_EVERY) && stitchwort_core::value::same_value(a, b)
```

`same_value` (`crates/core/src/value.rs:9301`) is `identical_within(first,
None, None)`: no budget. The kernel's `alike` (`value.rs:6843`) calls
`identical_charged` (`9357`), which is `identical_within(first, None,
Some(g))` and takes `budget.step()` per pair popped (`9382`).
`identical_charged` is private to core.

Five asking points:

| Where | Pair | On "not alike" |
|---|---|---|
| `calls.rs:530` (`same_calls`) | two glued calls of one definition | `same_arguments_solving_nothing`, then unfoldings |
| `structure.rs:517` | sealed calls (proofs, hidden opaque, group members) | spines, in a nested run |
| `structure.rs:542` | calls blocked or stuck on a pending unknown | spines, in a nested run |
| `structure.rs:565` | calls that open by their case trees | spines, then trees |
| `structure.rs:602` | partially applied definitions | spines by `unify_pair` |

**When a walk runs.** `alike_depth` is the count of open `nested` runs
(`unify/mod.rs:248`). The work list doesn't nest, so at depth 0 every pair
of same-definition calls the list reaches (the sides of an equation, a
constructor's fields) is walked: the maximal pairs of calls, which are
disjoint, so one comparison's depth-0 walks total at most the pair's size
in memory. Below that, arguments are compared in nested runs, where the
walk is asked only at depths 32, 64, and so on. When arguments differ and
the calls unfold, the unfoldings are compared at the same depth, so their
calls are walked too.

**What the unifier charges today.** One step per task popped
(`unify/run.rs:64`; also `mod.rs:338`, `solve.rs:567`, `zonk.rs:285`), plus
whatever evaluation it forces. So comparing two alike values by their
arguments costs at least a step per pair of parts.

**So the charge lands in two ways.**

- *A walk that answers "alike"* costs nothing now and would cost its pairs
  of layers, with parts at one address skipped. Comparing the same pair by
  arguments, which is what ran before SW-6785/6788/6794 added the walks,
  costs at least a step per pair of parts and usually more (closures are
  applied and their bodies compared, where the walk compares terms). So for
  alike pairs the charge gives back at most about what these programs paid
  under the same limits a week ago: the walks date from 13 December (SW-6785), the 1,000,000 from 20 October, the 100,000 from 6 November and the 10,000 from 4 December (`git log -S`).
- *A walk that answers "not alike"* is new cost, followed by the same
  charged comparison as now. It stops at the first difference, but it looks
  at the last argument first, and the argument comparison at the first. So
  `f x big` against `f y big′`, with `big` and `big′` alike but built
  apart, walks all of `big` and then fails on `x` against `y` in a few
  steps. This is the case that can add a lot to one attempt. Solved
  unknowns aren't looked through (`g` is `None`), so a walk stops at a
  rule's unknown.

Pairs past the first 64 of a walk are recorded and met once
(`IDENTICAL_UNRECORDED`), so a walk is bounded by the pair's size in
memory, not as a tree.

## 2. The limits it lands on

Every `Budget::limited` call in `crates/elab/src` and `crates/core/src`
(20 sites), by limit. "Unifier" says whether the unifier runs under it.

| Limit | Steps | Sites | Unifier | Running out means |
|---|---|---|---|---|
| A declaration (`budget.rs:434`) | 10,000,000,000 | everything | yes | `E-RESOURCE` |
| `cases` search (`cases.rs:213`) | 20,000,000 | `cases.rs:659` | yes | the search's "ran out" error |
| One `rewrite` (`SEARCH_BUDGET`, `rewrite.rs:81`; `search_budget`) | 1,000,000, shared by all of one rewrite's attempts | `rewrite.rs:1257` (by hypothesis), `3075` (each candidate), `3931` (round trip), `4065` (holds by computing), `4204` (folded goal: kernel `conv`), `4247` (checks without rewriting); `rewrite/under.rs:341`; `rewrite/repeatedly.rs:1893`, `1911` (per rule) | yes | `E-REWRITE-BUDGET`, or the as-written route with `W-REWRITE-UNCONFIRMED`; in the helper checks, "no" |
| `match` as written (`first_budget`, `matching/as_written.rs:227`) | the larger of 1,000,000 and 8 a node of the goal | `matching/as_written.rs:260`, `313`, `783` | yes | falls back to the usual test (slower, same verdict expected, terms may differ) |
| Unconfirmed check (`UNCONFIRMED_BUDGET`, `rewrite.rs:88`) | 100,000 | `rewrite/as_written.rs:666`; `matching.rs:3535` | yes | the `rewrite` or `match` fails |
| One bounded comparison (`BOUNDED_COMPARISON`, `rewrite.rs:1931`) | 10,000 | `rewrite.rs:3075` under `Compare::Bounded` | yes | the candidate is "not an occurrence", silently; the unbounded pass follows only if the bounded one kept nothing |
| Read-back with a fallback (`READ_STEPS`, `check/messages.rs:1274`) | 2,000,000 | `messages.rs:1288` (about a dozen callers, reads and `force`); `check/compare.rs:1266` (`unify_within_read_steps`) | only `compare.rs:1266` | a cheaper read, or "didn't unify" |
| Mixed normal forms (`matching.rs:1704`) | 50,000 | `matching.rs:1756` | no (eval, read-back) | not affected |
| Forcing a scrutinee (`matching/untouched.rs:48`) | 20,000 | `untouched.rs:64` | no | not affected |
| Printing (`core/src/pretty.rs:395`) | its own | one | no | not affected |

The two that matter are the last two with "yes": 100,000 and 10,000.
They are the only ones where a few hundred added steps are a visible
fraction, and the bounded comparison is the only one whose running out is
silent and changes which occurrences a rewrite replaces. Both are reached
only on the as-written unconfirmed route (a goal too large to compute, or
a search that already ran out), which warns.

## 3. Evidence

**What is exposed.** `STITCHWORT_REWRITE_METRICS=1` prints, per `rewrite`,
the steps its whole search used (`rewrite-metrics: … steps=N`, against the
1,000,000) and the outcome of each as-written attempt;
`STITCHWORT_MATCH_METRICS=1` prints outcomes for `match` but no steps.
`--timings=all` and `STITCHWORT_STEP_PHASES` are per declaration.
Nothing prints steps per limited attempt, per bounded comparison, or
anything about walks (how many, how long, alike or not).

**Measured** (`check --no-cache`, `STITCHWORT_JOBS=2`, both metrics on;
each run reports every rewrite it elaborated, and I didn't separate the
library's from the file's):

| Run | Rewrites | under 1,000 | 1,000 to 10,000 | 10,000 to 100,000 | over 100,000 | Largest | Share of 1,000,000 |
|---|---|---|---|---|---|---|---|
| `Aoc.Year2024.Day22` | 1,176 | 1,005 | 165 | 6 | 0 | 69,384 | 6.9% |
| `Fmt.GlueProofs` (tools/fmt) | 2,093 | 1,794 | 240 | 59 | 0 | 28,491 | 2.8% |
| 14 examples (`omega-certificates`, `quot-protomap`, `case-tree-chains`, `function-equations`, `match-induct`, `parse-lex-then-parse`, `map-set`, `rewrite-near-miss-bounded`, `rewrite-as-written`, `rewrite-deep-folded-goal`, `rewrite-deep-nested-calls`, `rewrite-large-side`, `walk`, `nested-data-induction`), the library's repeated in each | 5,887 | 5,136 | 672 | 79 | 0 | 28,491 | 2.8% |

All runs exit 0. 87% of rewrites use under 1,000 steps. In the two project
runs together: 3,269 rewrites, 3,181,361 steps, 2,100 unifying comparisons
in 963 of them (at most 35 in one).

**Known heavier ones, not rerun.** `docs/aoc-2025.md:2354` records day 2
part 2's rewrites at 100,000 to 550,000 steps: up to 55% of the cap. The
`cases` limit's largest measured search was 5.6 million of 20 million
(`cases.rs:210`, 17 Nov).

**The tight route.** Four accepted examples take it
(`rewrite-near-miss-bounded`, `rewrite-large-side`, `as-written-unconfirmed`,
`as-written-unconfirmed-slow-check`; `large-hypothesis-match` warns for a
`match`). Their rewrites' totals: 20,154 steps (`rewrite-near-miss-bounded`,
2 comparisons, 2 cache hits), 26 and 13. In the first, the near miss is
meant to run past 10,000, which charging only brings sooner; the true
occurrence and the checks after it took the rest, at most about 10,000 of
the 100,000. How many steps the true occurrence's own comparison took of
its 10,000 isn't printed. I don't know how many rewrites in `aoc/`,
`games/rogue` and `tools/fmt` take this route: no `.sw` file there mentions
the warning, but that doesn't show none is emitted.

**Estimate of the added steps** (not measured):

- By analogy: the kernel's walk has the same stride, the same
  `identical_within`, and the same asking points by kind. It measured
  +0.34% to +0.49% in total, +7.1% at most for a declaration over 1,000
  steps.
- From the code, for a `rewrite`: each unifying comparison is one top-level
  comparison of a candidate with the rule's left side, both built apart.
  Its depth-0 walks total at most the left side's size in memory, and stop
  at the rule's first unknown. If that is around 100 pairs (an assumption),
  2,100 comparisons add about 210,000 to 3.18 million, under 7%, and at
  most 3,500 to the busiest rewrite.
- To run out, a rewrite at 7% of its cap would need its steps to rise
  fourteenfold; day 2's at 55% would need +80%.

So for the 1,000,000, 20,000,000 and 10 billion limits the risk is low and
of the kind SW-6802 accepted. For 10,000 and 100,000 it is probably low
(the route is rare and its walks are over goals written small) but
unmeasured.

## 4. The options

| | What | Refuses something accepted today? | Risk | Verdict |
|---|---|---|---|---|
| (a) | A step per pair of layers, limits unchanged | Possible in principle: an attempt within a few percent of its cap. None expected in the corpora; the comparison in section 6 would show it | Step-count pins and benchmarks move; a silent change of occurrences under the 10,000 | **Recommended** |
| (b) | (a), with limits raised by a measured margin | Fewer, not none: raising the 10,000 makes each near miss cost more of the 100,000 around it, which can itself run out | Limits bound time; raising them for work that is real time undoes part of the point. No measured margin exists to raise by | Only as a repair, for a limit the comparison shows a real program crossing |
| (c) | One step per walk | Practically never | A walk of a million pairs for one step: the budget still doesn't bound the time, which is the defect | No |
| (d) | A separate walk budget per attempt | Depends on what running out does. As an error: a new way to refuse, a new message, a new number to tune. As "give up and compare the long way": no refusal, but the 2,000-deep chains the walks exist for go back to recursing and hit the stack guard | A second budget to explain and keep in step with the first | No |

Why (a): it is the rule the kernel already has ("a step per pair of layers,
as the memos' lookups do", `docs/core.md` rule C), so one sentence
describes both; it makes the tight limits bound what they were made to
bound; and for alike pairs it restores about the cost these programs had
before the walks, under the same limits.

## 5. Decision for Matt

**D____ (orchestrator to number): charge the unifier's alike walks a step
per layer with limits unchanged, merging if the corpus comparison shows no
changed verdict, diagnostic or hash? [rec: yes]**

- *The problem.* The elaborator's "is this pair exactly alike" walk is
  free, so the step limits on `rewrite`, `match` and `cases` attempts,
  which exist to bound time, don't count it.
- *The change.* Count it, a step per layer, as the kernel does since
  SW-6802.
- *What it should do.* Nothing visible: estimated under 1% more steps in
  total. A program outside our corpora whose attempt sits within a few
  percent of a limit could get "search ran out" (or, on the rare warned
  route, a rewrite that leaves a near miss unreplaced) where it was
  accepted. SW-6802 was merged on the same footing as the orchestrator's
  call; this one touches tighter limits, so it is put to Matt once.
- If the comparison does show a program flipping, that is a second
  question with the cases listed, and the options are (b) for that limit
  or reshaping the walk's order (first argument first, so a failed walk
  costs no more than the comparison after it).

## 6. Staged plan

**Stage 1: build lane, Opus (the unifier is core language, D2506), about
30 min agent time.**

- Core: export `same_value_charged(g, a, b) -> Result<bool>` beside
  `same_value` (`false` with the shortcuts off; `identical_charged`
  otherwise).
- Elaborator: `alike_calls` and `alike_stuck` return `Result<bool>`; the
  five asking points take `?`. Running out inside a limited attempt is then
  that attempt's `Ok(None)`, as for any step; outside, the declaration's
  `E-RESOURCE`. The walk solves nothing, so there is nothing to undo.
- A metric, kept: `STITCHWORT_LIMIT_METRICS=1` prints a line per
  `Budget::limited` attempt (a site label, the cap given, steps used,
  whether it ran out) and, per attempt, the walks asked, alike, not alike,
  and pairs walked. This is the per-attempt figure missing today, and what
  the comparison reads margins from. The bounded comparison (`rewrite.rs:3075`)
  must be its own labelled line.
- Tests: the unifier's analogue of
  `kernel::a_neutral_pair_that_is_not_alike_is_walked_at_a_step_a_layer`
  (a pair not alike, met `k` times, costs at least `k` times its layers),
  shown failing without the change; and a `rewrite` with a small
  `rewrite_budget` that a walk alone exhausts, giving `E-REWRITE-BUDGET`.
  Lane tests by name only: those two, `rewrite::.*budget` in the driver's
  `proofs`, and the four unconfirmed-route examples.
- `docs/core.md` rule C: "no walk is remembered" holds for neutral pairs;
  for two glued calls `CallMemo` records the pair by its unfolding cells
  (review N2). The unifier's charge is elaborator behaviour, so core.md
  needs no more than that.
- Out of scope, noted for a follow-up: the other uncharged `same_value`
  calls (`structure.rs:1183`, `check/checking.rs:341`, `348`, `2550`).
  `348` is a lookup over a list of entries, the shape the kernel's memo
  lookups are charged for.

**Stage 2: comparison, on Overmind (or the verifier for the small parts),
not in a lane.** Main's binary before the merge against the branch's, each
over all of: `examples/` (accept, reject, goals, soundness), the library,
all of `aoc/`, `games/rogue`, `tools/fmt`, uncached.

1. Verdicts and full diagnostic output: identical, warnings included (a
   new `W-REWRITE-UNCONFIRMED` or `W-MATCH-UNCONFIRMED` is a rewrite that
   ran out of its 1,000,000).
2. Hash snapshots (`hash_stability`: prelude, examples, projects):
   identical. A changed hash with the same verdict is a route that flipped
   (a `match` that fell back, a bounded candidate left unreplaced).
3. Outcome lines of `STITCHWORT_REWRITE_METRICS` and
   `STITCHWORT_MATCH_METRICS`: the same count of each outcome name per
   file. Cheaper than hashes at finding which attempt flipped.
4. Steps per declaration (`--timings=all`): none down; the total rise and
   the ten largest relative rises reported.
5. From the branch's `STITCHWORT_LIMIT_METRICS`: per site, the
   distribution of used over cap, and every attempt above 80%. This is the
   margin for programs outside the corpora, and the number option (b)
   would need.

Pass: 1 to 3 identical. Then merge; step-count pins and the performance
log's step figures are re-recorded by the lane that merges.

**Stage 3, only if stage 2 fails.** A Fable paper note with the flipping
attempts, choosing between raising that one limit and walking first
argument first; then the second D question.

Estimates: stage 1 about 30 min (Opus); stage 2 two whole-corpus runs on
Overmind, each about one rolling-check cycle (under an hour), plus about
10 min of the orchestrator's time to read the diff; stage 3 about 25 min
if needed.

## Not checked

- No count of the unifier's walks or their lengths: not exposed, and this
  lane built nothing. Section 3's figure for added steps is an estimate.
- Only one AoC day, one formatter namespace and 17 examples were run. The
  library, the rest of `aoc/`, the roguelike and the rest of `tools/fmt`
  are stage 2's.
- Steps per `match` attempt and per `cases` search: no metric.
