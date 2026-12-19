# SW-7335: the kernel time derived `induct` still costs after SW-7322

19 Dec 2026, Fable paper lane. No code changed, nothing built. Follows
[SW-7300](SW-7300-deriving-profile.md) and
[SW-7323](SW-7323-derived-ord-profile.md). Tags: **[measured]** a command
run for this note; **[read]** seen in code; **[derived]** arithmetic on
measured figures; **[estimated]** a prediction.

## Summary

- **The gap is one thing: `T.%cases%induct`.** Its n-armed `case` stands
  under the n cases, whose types are function types. Entering each branch,
  the kernel reads back and re-evaluates every one of them, because
  `Unchanged::look` gives up on a function type. That is n² re-reads
  (160,000 at 400 constructors), and with freeing what they build it is
  **95% of the 1.17 s** and all of the 10 M values copied.
- **A third of that time is cubic, and it is a plain inefficiency, not the
  rule.** Each re-read ends in `eval(g, rho, term)`, which copies the
  whole context (405 values here) into a new environment for the one
  closure it makes: 65 M value copies that the "values copied" counter
  doesn't count.
- **Not the cost:** `inductMem`'s n adapters and `induct`'s own body
  (together at most 0.05 s), and `%hyp%induct`, `%step%induct`, the sizes
  and their lemmas (0.055 s between them).
- **Cheapest change (stage 1):** the substitution builds its environment
  once and shares it (`eval_shared`, as `Ctx` already does). Results
  identical. Predicted **−0.3 to −0.4 s** of kernel time on the probe.
- **Then the n² itself (stage 2):** `Unchanged` accepts a function type
  whose captured environment is clean. Predicted a further **−0.6 s**, so
  kernel 2.78 s → about 1.75 s and wall 9.6 s → about 8.6 s, level with the
  `List Nat` probe. It needs a short design note first (what is displayed
  for such a hypothesis inside a branch can change in one corner). The
  generator-only alternative gets the same time but adds n² nodes.

## 1. Method

SW-7322's release binary (built 19:39), copied to scratch as `sw7322`.
Probes from the SW-7299 log entry's generator: n400, n200 (`K_i (a: Nat)
(b: Text) (c: List Node)`) and f400, f200 (`c: List Nat`, which derives no
`induct`). `STITCHWORT_JOBS=2 STITCHWORT_ENV_METRICS=1 nice -n 15 … check
--no-cache --timings=all`, load about 5, one run each.

Quiet runs **[measured]**:

| probe | wall s | kernel ms | steps | nodes | values copied |
|---|---|---|---|---|---|
| n400 | 9.64 | 2,780 | 74.19 M | 1,555,381 | 17,608,736 |
| f400 | 9.13 | 1,613 | 74.15 M | 1,574,854 | 7,584,733 |
| n200 | 4.06 | 778 | 32.68 M | 659,781 | 6,400,768 |
| f200 | 4.25 | 623 | 34.36 M | 667,854 | 4,013,933 |

The gap, List Node less List Nat **[derived]**:

| | kernel | values copied |
|---|---|---|
| 200 | 0.155 s | 2.39 M |
| 400 | 1.167 s | 10.02 M |
| 200 → 400 | 7.5× | 4.2× |

Copies are quadratic; time is between quadratic and cubic (section 3 says
why).

Profiles: `sample sw7322 20 1 -wait`, started before the check, one of
n400 (8,218 samples on the working thread) and one of f400 (7,928). The
sampled runs were slower (n400's kernel 4.84 s against 2.78 s quiet), so
samples are converted through the gap itself: the samples n400 has and
f400 hasn't (below) are 1,132, for 1.167 s, **1.03 ms a sample**
**[derived]**.

`sample` truncates the deep stacks, which here is useful: `%cases%induct`,
`induct` and `inductMem` are bodies under 400 lambdas, so their samples
lose their outer frames and appear as extra roots of the thread
(`check::check`, `check::check_form`). n400 has **1,079** such samples;
f400 has none. Everything else under `derive_nested` (not deep) is 54
samples in n400 and 1 in f400. Outside these, the two profiles agree:
`enter_branch` is 474 samples in n400 and 484 in f400 **[measured]**.

Not done: no counters (no builds), so the call counts are read from the
code and checked against the scaling and the copy counter.

## 2. Attribution of the 1.17 s

**[measured; seconds derived at 1.03 ms a sample]**

| where | samples | seconds | share |
|---|---|---|---|
| deep stacks, `enter_branch → substitute_in → Rebuild::read_back` | 832 | 0.86 | 73% |
| … `quote_folded` of the case types | 493 | 0.51 | |
| … `eval` of the read-back | 306 | 0.32 | |
| … … of which building the environment (`closure_env::block`) | 281 | 0.29 | |
| deep stacks, freeing after each branch (closures and their environments 116, terms about 80) | ~200 | 0.20 | 18% |
| deep stacks, the rest (`check_app` 33, `result_type` 25, `infer_pi` 17, …): the branch bodies, `induct`'s body, `inductMem`'s adapters | ~47 | 0.05 | 4% |
| not deep: `define_inducts` 27 (`%hyp%induct`, `%step%induct`, `%m1%induct`, building the terms), `define_induct_mem` 13, size lemmas 12, sizes 2 | 54 | 0.055 | 5% |

The ticket's candidates, one by one:

- **`T.%cases%induct`: yes, 91% with its frees.** Only it has a `case`
  under deep lambdas, so every deep `enter_branch` sample is its.
- **`inductMem`'s n adapters: no.** They are n arguments of one call of
  `induct`, each a small lambda checked once against its case type, with
  no `case` **[read]**; with `induct`'s body they are inside the 47
  samples.
- **The `%hyp%induct` conjunctions: no.** Its `case` stands under `motive`
  alone; all of `define_inducts` outside the deep stacks is 27 samples.
- **Other: nothing found.** f400's kernel time outside these is the same
  as n400's to within the sampling.

## 3. What the kernel does at each branch

**[read]** `refine_branch` (`crates/core/src/check.rs:2074`) substitutes
the constructor value for the matched variable in every value and every
type in scope (`substitute_in`, three calls). `Rebuild::read_back` asks
`Unchanged::check` first, and keeps a value it accepts; otherwise it
writes the value out (`quote_folded`) and evaluates it again.
`Unchanged::look` (`check.rs:3099`) refuses `Value::Pi` and `Value::Lam`
outright.

`T.%cases%induct`'s context is the parameters, `motive`, the n cases,
then `x` and `ih`. Each case's type is a function type, `(a: Nat) (b:
Text) (c: List Node) → List.All motive c → motive (K_c a b c)`. So each of
the n branches re-reads n function types that cannot mention `x`:

- **n² read-backs**, each writing four binders. Each binder extends a
  closure's environment, copying its tail (16 values on average of at
  most 32): 160,000 × 4 × 16 = 10.2 M, against the 10.0 M measured, and
  40,000 × 4 × 16 = 2.6 M against 2.4 M at 200 **[derived]**. So the
  copy counter's whole gap is this.
- **n² environment builds of n values: the cubic part.** `read_back`
  ends with `eval(self.g, self.rho, &term)` (`check.rs:2947`), and `eval`
  (`value.rs:1289`) takes a slice and does `env.into()`: `closure_env::
  build` copies every value of the context into fresh blocks. The sample
  shows it directly under `eval` (`eval + 156 → Rc<[Block]>::
  from_iter_exact`). At 400 that is 160,000 builds of 405 values, 65 M
  value clones (0.29 s), and as many released when the branch is left
  (most of the 0.12 s of closure frees). It is not in "values copied",
  which counts `Env::extend` only.

The n² part at 400 is about 0.75 s and the n³ part about 0.4 s, which
fits a ratio of 7.5× from 200 no better than roughly (it predicts 0.24 s
at 200 against 0.155 s measured, one run) **[derived]**.

This is general, not derived code's alone: any `match` re-reads every
function-typed variable in scope at every branch, and every re-read costs
the length of the context. It only shows when both counts are large,
which outside derived `induct` is rare. The elaborator's own refinement
(`refine_in`, with `substitution_reach`) has the same rule: `_ => return
None` for a function type **[read]**.

## 4. Options

**Stage 1. Build the substitution's environment once.** `Rebuild` keeps
`rho` as a shared `Env`, made on first use, and `read_back` calls
`eval_shared` with a clone of it (a reference count). `Ctx` already does
this for the context (`check.rs:218`, `self.env.shared()`). Every closure
of one substitution then shares one environment instead of owning a copy.
Nothing a value means changes, and no term, hash or message can: an
environment's identity is only ever used as a shortcut for equality.
Whether "nothing else holds it" (which lets an extension happen in
place) differs for these closures, so the copy counter may move a little
either way.

Predicted **[estimated]**: the 0.29 s of builds and most of the 0.12 s of
frees go, **−0.3 to −0.4 s**: n400 kernel 2.78 s → about 2.4 s; n200
about −0.03 s; f400 unchanged (its re-reads are few and its contexts
short).

**Stage 2 (recommended end state). `Unchanged` accepts a closure whose
environment is clean.** A `Pi` or `Lam` is a body term and a captured
environment; the body is closed apart from that environment, so the
closure mentions `x` only if a captured value does. `look` would walk the
environment's blocks (through `first`, so a block shared by many closures
is looked at once per substitution) and its tail. For the probe that is
13 blocks and 400 tails a branch, about 2.6 M values looked at in all, in
place of 160,000 read-backs **[derived]**.

Soundness is the easy half: a value that doesn't mention `x` is its own
substitution. The half that needs the design note is the doc comment's
own reason for refusing closures: a re-read closure has its body
normalised, so "a call in it that steps at once is then stored unfolded,
which shows" in `quote_shown`. Kept, the hypothesis would be displayed
inside the branch as it is outside it. The same trade was already made
for a glued call that steps at once (the "one exception" in `Unchanged`'s
doc). The note has to settle:

- whether display is the only difference (the comment says `quote` reads
  back the same term; `quote_folded`, which every elaborated term uses,
  must be shown to as well, or hashes move);
- `substitution_reach` and `refine_in`'s debug assertion, which must
  agree with `look` ("two walks that must agree");
- the other refusals that a closure's environment could hide (a `Zero`
  constructor of `Nat`, `NatAdd`, a metavariable): the walk applies the
  same tests to captured values, so these stay refused;
- whether the kernel's and the elaborator's refinement both change, or
  the kernel's alone (nothing elaborated is built from the kernel's
  context).

Predicted after stage 1 **[estimated]**: the 0.51 s of read-back, the
rest of `eval` and the term frees go, less the walk (0.02 to 0.05 s):
**−0.6 s**, kernel about **1.75 s** (f400's is 1.61 s), values copied
17.6 M → about 7.6 M, wall 9.6 s → about 8.6 s. n200: kernel about 0.65 s.

**Alternative to stage 2, generator only (not recommended).** Bind the
cases after the `case`, behind a hidden plain definition so the goal
stays a glued call:

```text
T.%Cases%induct [params] motive (R: Prop): Prop := (case0: C0) → … → R
T.%cases%induct [params] motive [indices] x (ih: T.%hyp%induct motive x)
    : T.%Cases%induct motive (motive indices x)
  := case x of K_c fields => (splits of ih) (case0 … case{n-1} => case_c fields hyps)
T.induct … := T.%step%induct motive (is x ih => T.%cases%induct motive is x ih case0 …) is x
```

The context at the `case` then holds one function type (`motive`), and
`%Cases` is not a case tree, so its call is never written out
(`matches_at_once`) **[read]**. About the same time as stage 2 (n²
binders checked, 0.1 to 0.25 s, in place of the walk). But every branch
carries n lambdas: **n² more nodes**, 160,000 at 400 (+10%), in a term
that SW-7322 just made linear, and only derived `induct` gains. Any shape
that gives each of n branches one of n hypotheses has this choice (the
hypotheses in scope, n lambdas a branch, or a tree of pairs), so the
kernel is the right place. Keep it as the fallback if stage 2's note
finds a difference that isn't display.

## 5. Plan

Estimates are agent time.

| stage | what | model | est. | predicted n400 kernel |
|---|---|---|---|---|
| 1 | `Rebuild` shares one `Env` for `rho` and evaluates with `eval_shared`; guard test that a substitution of k function-typed values in a context of n builds one environment, not k; perf-log entry with n200/n400/f400 before and after. Implementation only: no rule changes, no `docs/core.md` change. Stop rule: under 0.15 s gained on n400, report instead of tuning | Opus (kernel internals); small review by Fable as a kernel change | 20 min + 10 min | 2.78 → ~2.4 s |
| 2a | Design note in `docs/proposals/`: `Unchanged` and `substitution_reach` accept closures with clean environments; the four questions of section 4; any change to displayed hypotheses stated with an example, for Matt if one exists | Fable, paper | 25 min | |
| 2b | Build it: `look`, `substitution_reach`, the debug assertion, tests (a closure capturing `x` is still substituted; one capturing a `Zero` still re-read), hash snapshots unchanged, `examples::soundness`, `docs/core.md` where it describes refinement | Opus | 40 min | ~2.4 → ~1.75 s |
| 2c | Review of 2b | Fable | 20 min | |
| alt | The generator shape of section 4, only if 2a rules stage 2 out | Opus (generates kernel terms) | 35 min | ~1.8 s, +160 K nodes |

After stages 1 and 2 the List Node probe's kernel time is within about
0.15 s of the List Nat probe's, and what is left of derived `induct` is
linear.

## 6. Not done, and caveats

- One quiet run and one sample a probe, load about 5. The sampled n400
  run's kernel time was 1.74× the quiet run's, so seconds here are scaled
  from the measured gap, not from the sampling interval.
- No counters: the 160,000 re-reads and the 405-value builds are read
  from the code. They match the copy counter (10.2 M predicted, 10.0 M
  measured) and the sample's call chain.
- The split of the ~200 "freeing" samples between closures, their
  environments and terms overlaps in the call tree; the total is good to
  about ±20 samples.
- Stage 2's claim that only display differs is taken from `Unchanged`'s
  doc comment, not verified; that is stage 2a's job.
- `eval` copying its whole slice environment on every call was only
  measured on this path. Other callers with a long context (for one,
  `refine_branch`'s `eval(&g, &cx.env, goal_term)` at each branch) were
  not looked at.
