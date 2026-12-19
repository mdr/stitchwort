# SW-7339: where a whole context is copied into a new environment

19 Dec 2026, Fable paper lane. No code changed, nothing built. Follows
[SW-7335](SW-7335-induct-kernel-remainder.md), which found the first such
site (`Rebuild::read_back`, now SW-7337). Tags: **[measured]** a command
run for this note; **[read]** seen in code; **[derived]** arithmetic on
measured figures; **[estimated]** a prediction.

## Summary

- **Ordinary code doesn't pay for this.** On an AoC proofs namespace with
  the standard library it loads (20,121 samples), building environments
  of more than 32 values is 2 samples, 0.01%. Contexts there are rarely
  longer than one block, and a copy of under 32 values is what an
  extension costs anyway.
- **It matters only where a context is long and something runs once per
  variable or branch**: derived code over hundreds of constructors, and
  bodies of thousands of `let`s. There are four sites, in this order:

| # | site | 400×3 derive probe | 4,000-`let` probe | owner |
|---|---|---|---|---|
| 1 | kernel substitution: `Rebuild::read_back` → `eval` | 278 samples, 3.7% of the run | 0 | SW-7337, running |
| 2 | elaborator: `Ctx::eval`, `Ctx::define`, and five closures built from `cx.env` | about 30, 0.4% | 114, 7.9% | new (stage C) |
| 3 | kernel: `Slots` drops its shared copy at every bind | 20, 0.3% | 59, 4.1% (two thirds of that declaration's kernel time) | SW-7118, in the backlog |
| 4 | kernel: `refine_branch`'s `eval(&g, &cx.env, goal_term)` | 1 | 0 | fold into 3 |

- **The ticket's own example (4) is not a cost**: one copy a branch,
  400 × 405 values on the probe. It is a one-line change once 3 is done.
- **`refine_branch`'s three substitutions** build the identity environment
  three times (65 samples, 0.9%, on the derive probe; 5 of 20,121 on the
  AoC file) and don't share what they have seen. The elaborator's
  `refine_in` already does all three with one `Rebuild`; the kernel should
  do the same. The sharing's own gain could not be measured without a
  build; its ceiling on the probe is 2.3% of the run.
- **The counter gap is three sites, not one**: `closure_env::build` (every
  `From`), `enter_run` and `Control::Tree` copy without counting. A
  separate "values copied by whole builds" figure fixes it and gives the
  stages below a guard that doesn't depend on time.
- **Exactness.** Stage B keeps every environment's identity as it is
  now, so steps are identical. SW-7337 and stage C make closures share an
  environment that were given copies before; equality's shortcut on "same
  body, same environment" can then fire where it didn't, so **steps can
  fall, never rise**, and results are the same unless a step-limited
  attempt changes its answer (section 5). Their lanes compare steps and
  hash snapshots.
- **Two findings outside the subject**: the shadow lint is quadratic in
  bindings of one name in sibling scopes (30% of the 4,000-`let` probe),
  and a chain of 500 `let`s each a `match` on the one before runs out of
  budget (4.3 s).

## 1. Method

Main's release binary (built 20:24), copied to scratch. Note that **main
does not have SW-7322** (its branch is at review), so the derive probe
here is the generator before it; SW-7335's sample, taken with SW-7322's
binary, is re-read below with the same script and ranks the sites the
same way.

`STITCHWORT_JOBS=2 STITCHWORT_ENV_METRICS=1 nice -n 15 … check --no-cache
--timings=all`, with `sample <name> <secs> 1 -wait` started first; one run
each, the machine otherwise in use. Symbols through `c++filt -n`. An awk
script (`evalcost.awk`, in the lane's scratch folder) walks the call tree
and, for each frame of a chosen symbol, gives its samples to its caller.
Three readings were taken with it:

- **eval's own cost**: samples in `value::eval` that are not under the
  machine (`run`), which is building the environment and cloning the term;
- **whole builds**: samples in `closure_env::block` and the spine's
  `from_iter_exact`, which only an environment of over 32 values has;
- **`Slots::shared`'s initialiser**.

| run | what | wall s (sampled) | samples on the working threads |
|---|---|---|---|
| n400 | SW-7299's 400 × 3 `List Node` probe | 13.1 | 7,435 |
| d13 | `Aoc.Year2024.Day13.Proofs`, its day and std (4 namespaces, 2 jobs) | 17.4 | 20,121 |
| lcm | `examples/accept/let-chain-match.sw` (the longest body in `accept`, 40 lines) | 1.0 | 510 |
| lam4000 | 4,000 lines of `let x{i} := ((y: Text) => y ++ a) x{i-1}` | 2.9 | 1,436 |

The last is this lane's probe for the elaborator's sites, since nothing in
the repo has a long enough context to show them (`gen.zsh` in the scratch
folder; `lam` at 1,000 lines elaborates in 0.05 s, at 4,000 in 1.75 s).

Seconds are not given per site: sampled runs were up to 2× slower than
quiet ones, so shares of the run are quoted, and converted only in the
predictions.

## 2. What copies **[read]**

`eval(g, env: &[Value], term)` (`value.rs:1289`) does `env.into()`, which
is `closure_env::build`: every value cloned into fresh blocks. `eval_shared`
takes an `Env` and copies nothing. The callers:

- **Kernel `Ctx::eval`** (`check.rs:216`) is already right:
  `eval_shared(self.env.shared())`, with `Slots` caching the shared copy.
  But `Slots::push`, `truncate` and `set` all drop the copy
  (`check.rs:74`), so checking under k binders rebuilds it k times: site 3.
- **Kernel, around the cache**: `refine_branch` (`check.rs:2086`) and the
  number case's `refined` (`check.rs:2253`) call `eval(&g, &cx.env, …)`
  on the goal: site 4. The other `eval`s there run in `field_env` (a
  constructor's parameters and fields), which is short.
- **Kernel `Rebuild`** (`check.rs:2947`): once per value read back, in
  `rho`, the whole context: site 1. Every entry point goes through it:
  `substitute_in`, `refine_in` (the elaborator's refinement, through
  `kernel.rs:528`), `substitute`, `reread`, `reread_in`, and
  `determined.rs:218, 339`.
- **Elaborator `Ctx::eval`** (`check/ctx.rs:897`): 389 calls of `cx.eval(`
  end here, and it has no cache. `env_for` trims the slice for a term of
  under 256 nodes with no binder, `case` or `let` (`reach`), and for a
  context of 32 or fewer; otherwise the whole context is copied per call.
  `Ctx::define` (`ctx.rs:537`) does the same for each `let`'s value.
- **Elaborator, direct**: 23 calls of `eval(&g, &cx.env, …)` in nine
  files (`lib.rs`, `matching.rs`, `checking.rs`, `abstract_types.rs`,
  `rewrite.rs`, `numbers.rs`, `dot.rs`, `ctx.rs`), and five closures made
  with `env: cx.env.as_slice().into()` (`check/infer.rs:769`,
  `check/apply.rs:2353`, `effects.rs:6620`, `pipe.rs:119`; the fifth is
  `lib.rs:618`, a record's columns, short).
- **Inside the evaluator**: `enter_run` (`value.rs:1411`) takes
  `closure.env.to_vec()` to apply a closure to a run of arguments, and
  `Control::Tree` an `env.to_vec()`; both are in
  `docs/proposals/persistent-environment.md` as known and small.
  `reference.rs:719, 728` is the reference evaluator, used by tests.

## 3. Measured **[measured]**

Samples, by site (whole builds unless said):

| site | n400 (7,435) | n400, SW-7322's binary (8,218) | d13 (20,121) | lam4000 (1,436) |
|---|---|---|---|---|
| 1. `read_back` → `eval`, building | 278 | 293 | 7 (tails) | 0 |
| 2. elaborator `eval`s: `define` | 0 | 0 | 0 | 47 |
| 2. … `infer_typed_lambda`'s `cx.eval` | 0 | 0 | 0 | 39 |
| 2. … `infer_typed_lambda`'s closure (`infer.rs:769`) | 0 | 0 | 0 | 30 |
| 2. … every other elaborator caller, eval's own cost | about 30 | about 25 | about 75 | 2 |
| 3. `Slots::shared` rebuilt (`infer_pi`, `result_type`, `check_let_value`, `infer_ann`) | 20 | 22 | 0 | 59 |
| 4. `enter_branch`'s goal `eval`, whole builds | 1 | not split | 0 | 0 |
| `enter_run` and the machine's own `Env::from` | 34 | | 184 | 3 |

Notes:

- **Site 1** is the same before and after SW-7322 (3.7% and 3.6% of the
  run), as SW-7335 found. Frees of what it builds are extra and not split
  here (SW-7335: about 0.12 s against 0.29 s of building).
- **Site 2 outside the probe is tails.** On d13 the elaborator's `eval`s
  spend 102 samples (0.5%) outside the machine in all, across 25 callers
  (`zonk_solved` 15, `insert_with` 9, `implicits` 7, …), of which 2
  samples are block builds. That is the allocation any evaluation makes,
  not a copy that a cache would remove.
- **Site 3** on lam4000 is 59 of the roughly 90 samples of the kernel's
  check of `f` **[derived from 184 ms of 2.85 s]**: the kernel is
  quadratic in a `let` chain's length through this alone.
- **Site 4**: the 49 samples under `enter_branch`'s `eval` on n400 are the
  field types evaluated in `field_env` (27 in `node` and `sized`, the
  small constructors), not the context.
- **`enter_run`** is the largest row on ordinary code (0.9% of d13), but
  as allocations of short environments: an `extend_many` that shares the
  blocks would still allocate once a call. Not worth a stage.
- **lcm** has nothing: 1 sample in all.

Substitution as a whole **[measured]**: `substitute_in` is 974 samples on
n400 (13% of the run on main's generator) and 206 on d13 (1.0%); within
it `read_back` is 735 on n400. `identity_in` is 65 on n400 and 5 on d13.

## 4. Fixes

### Site 1: SW-7337 (running), one request

`Rebuild` holds `rho` as an `Env` built on first use; `read_back` calls
`eval_shared`. One thing to check in its review: that the shared
environment lives on `Rebuild`, not in `substitute_in` alone, so
`refine_in` (the elaborator's branches), `reread_in`, `substitute` and
`determined.rs` gain too. Nothing below repeats it.

### Stage B: the kernel's context keeps its shared copy (SW-7118, widened)

SW-7118 plans `Slots` as an `Env` outright (`push` is `extend`,
`truncate` is `prefix`, `set` a new `replace`). A lighter change gets the
same time and touches nothing that reads `cx.env` as a slice:

- `Slots::push`: if the shared copy exists, replace it with
  `copy.extend(value)` (at most 32 values copied); `truncate`: with
  `copy.prefix(len)` (`closure_env.rs:295`, already there); `set`: drop
  it, as now.
- `refine_branch` and the number case evaluate the goal with
  `eval_shared(&g, cx.env.shared(), goal_term)` (site 4).
- `refine_branch`, the number case and `determined.rs` substitute the
  values, the types and the goal with **one** `Rebuild`, as `refine_in`
  does (`check.rs:2360`): one identity environment, one `Unchanged`, one
  memo of shared fields and spines.

Exactness **[read]**: the cached `Env` holds the same values at the same
levels as `Env::from(&values)` at every moment (the invariant to test,
against a plain rebuild, with a debug assertion or a property test).
Which evaluations share one environment is as now: all those between two
changes of the context. So the equality shortcut fires exactly where it
did, and terms, messages and steps are identical. The one-`Rebuild` part
is different: the memo is valid across the three lists because the
substitution (`x`, the value, `rho`) is the same, but `Rebuild` counts a
budget step per node visited, so **steps fall** by the nodes no longer
visited twice. Results are the same.

Predicted **[estimated]**: lam4000's kernel time for `f` 184 ms → about
80 ms (the 59 samples and their frees); n400 −0.3%, about 0.03 s; nothing
on ordinary files. The one-`Rebuild` part: at most 2.3% of n400's run
(what `substitute_in` spends outside `read_back` and `identity_in`), of
which `identity_in`'s two spare builds are 0.6%; the fall in steps is the
measurement.

Overlap with SW-7337: the same file, different functions (`Slots` at
lines 30 to 90, `refine_branch` at 2074). SW-7337 changes `Rebuild::new`'s
callers' neighbourhood, so B goes after it merges.

### Stage C: the elaborator's context gets the same cache

The elaborator's context values get the kernel's `Slots` (moved to where
both can use it, or a copy of its forty lines): a shared `Env` made on
first use, extended on a bind, cut on an unbind, dropped on a write to a
slot (`set_values`, `narrow`, refinement). Then:

- `Ctx::eval` and `Ctx::define` call `eval_shared` with it; `env_for`
  and `reach` go (a walk of up to 256 nodes per evaluation that existed
  only to make the copy smaller);
- the four closures built from `cx.env.as_slice().into()` take the
  shared copy;
- the 23 direct `eval(&g, &cx.env, …)` calls become `cx.eval`, where the
  context is the whole of `cx.env` (those that evaluate in a prefix or a
  changed list stay).

Exactness: every value is the same. The difference is identity: today
each evaluation gets its own environment, and after it all those between
two context changes share one. Section 5 says what that can change.

Predicted **[estimated]**: lam4000's elaboration of `f` 1.75 s → about
1.5 s (the 114 samples at 2 ms, plus frees); n400 under 0.05 s; ordinary
files nothing measurable (their contexts are under 33 values, where the
cache saves one small allocation per evaluation and removes `reach`'s
walk). This stage is for bodies of thousands of lines, and worth doing
only on the judgement that such bodies matter (generated code, the
`l4000` family of probes); the remaining quadratic parts of lam4000 are
elsewhere (the shadow lint, 30%, below).

### Stage D: the counter

"Values copied" counts `Env::extend` alone (`value.rs:2306`).
`closure_env::build` (every `From<&[Value]>`, `From<Vec>`, `collect`),
`enter_run`'s and `Control::Tree`'s `to_vec` are not counted, which is how
65 M copies went unseen in SW-7335.

- Count whole builds separately, in `build` itself: the number of builds
  and the values they copied, process-wide and per thread
  (`values_built()` beside `values_copied()`), behind the same
  `env_metrics::on()` test. `enter_run` and `Control::Tree` add to the
  same pair.
- The report line gains "…; N values copied by M whole builds". Keep
  "values copied" meaning extensions, so `search_match.rs`'s threshold
  and the log's history keep their meaning.
- Tests reading that line are the verifier's to pick (output shape).

It goes first: stages B and C and SW-7337's guard tests can then assert
"a substitution of k function types in a context of n makes one whole
build, not k", and "checking n nested binders makes no whole build after
the first".

## 5. What sharing an environment can change

An environment's identity is read in four places **[read]**:

- `value.rs:9414` and `elab/check.rs:545`: two closures with the same
  body and the same environment are equal without looking further;
- `value.rs:729, 8976` and `elab/trace.rs:266`: walks that visit each
  environment once, by address;
- `Env::is_shared`, for the metrics alone;
- `Rebuild`'s memo is by the address of fields and spines, not
  environments.

So when closures that used to own copies share one environment (SW-7337,
stage C; not stage B), a comparison or a walk can stop earlier. It gives
the same answer, in fewer steps. "Steps identical" therefore doesn't hold
for those two; "steps equal or lower" does. Two consequences to check in
their lanes, not assume:

- a check that ran out of budget could now pass (the direction no one
  minds);
- the elaborator's step-limited attempts (`unify::cheaply` and its kind)
  give up on a count; an attempt that gave up could now finish and the
  elaboration take the other route, which is a different term. Nothing
  suggests one sits on such an edge, but it is why stage C's lane
  re-records nothing and runs the hash snapshots: a moved hash is a
  finding to report, not to re-record.

Both are inside D3447 if hashes hold (steps fall, results unchanged).

## 6. Plan

Agent time. D first, then B after SW-7337 merges, then C.

| stage | what | model | est. | predicted |
|---|---|---|---|---|
| (SW-7337) | running; review checks the shared `Env` is on `Rebuild` | | | n400 kernel −0.3 to −0.4 s |
| D | whole-build counter and report line; unit test | DeepSeek | 15 min | no time change; SW-7335's 65 M shows |
| B | SW-7118 as section 4: `Slots` keeps its copy across `push` and `truncate`; goal `eval`s shared; one `Rebuild` per branch in `refine_branch`, the number case and `determined.rs`; guard tests on D's counter; steps of n400 and lam4000 before and after; perf-log entry | Opus (kernel); small Fable review | 25 min + 10 | lam4000 kernel of `f` 184 → ~80 ms; n400 about −0.03 s plus up to 2% from the shared memo; steps equal or lower |
| C | the elaborator's context cache; `env_for` and `reach` removed; the five closure sites; hash snapshots unchanged; perf-log entry with lam4000, l4000 and n400 | Sonnet (Opus review: it is the elaborator's core context) | 35 min + 10 | lam4000 elaboration 1.75 → ~1.5 s; nothing on ordinary files. Stop rule: under 0.1 s on lam4000, report and drop |

Not proposed: `enter_run` (allocations, not copies), and SW-7118's full
form (`Slots` as an `Env`), which stage B makes unnecessary unless memory
for the second copy of the context is ever measured as a cost.

## 7. Findings to file

- **Shadow lint, same name in sibling scopes.** `lint_shadow::Scopes::find`
  (`lint_shadow.rs:70`) scans every earlier binding of the name from the
  newest back, testing each for being an ancestor. 4,000 lambdas each
  binding `y` in a `let` chain: 428 of 1,436 samples, 30% of the run.
  SW-7296's index made the distinct-name case fast; this is the
  same-name case. Probe: `gen.zsh lam 4000`.
- **A `let` chain of matches runs out.** 500 lines of `let x{i} := match
  x{i-1} with | 0 => a | _ => x{i-1} + 1` fail in 4.3 s with "no answer
  within the limits" (`gen.zsh match 500`); not looked into.
- **Main's binary is before SW-7322.** SW-7335's figures (kernel 2.78 s)
  are for SW-7322's branch; on main the same probe has 1,869,302 nodes
  and 43.9 M values copied against 1,555,381 and 17.6 M.

## 8. Not done, and caveats

- One sampled run a file, machine in use; shares, not seconds.
- No counters, so call counts are read from the code. Frees of copied
  environments are not attributed to sites.
- `Unchanged::check` is inlined, so the cost of `refine_branch`'s
  unshared `seen` sets is bounded (2.3% of n400), not measured.
- Only `examples/accept`'s longest body and one AoC namespace stand for
  ordinary code; `tools/fmt`'s proofs, which have the longest hypotheses
  lists in the repo, were not sampled.
- The 23 direct elaborator `eval`s were counted by pattern, not read one
  by one; stage C's lane decides each.
