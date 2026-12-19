# SW-7300: where deriving on 400 constructors spends its time, and a plan

19 Dec 2026, Fable paper lane. No code changed, nothing built. Tags as in
the SW-7117 review: **[measured]** a command run for this note; **[read]**
seen in code; **[derived]** arithmetic on measured figures; **[estimated]**
a prediction.

## Summary

- **The probe is mostly not about `==`, `<` or the field readers.** Before
  SW-7117, 6.5 s of the 15.3 s (43%) was the kernel checking one group:
  `Node.induct` and its helper `Node.%m1%induct`, the induction principle
  made because every constructor has a `List Node` field
  (`derive_induct.rs`, `define_inducts`). The same type with `List Nat`
  fields takes 9.6 s and copies 75 times fewer environment values
  **[measured]**.
- **Lead 1 (environment copies) is real and was understated**: copying,
  cloning and freeing environment values was about 36% of the run, not
  17%, nearly all of it inside that one check. SW-7117 (chunked
  environments, finished on its lane while this ran) takes the probe from
  15.3 to 10.5 s and that check from 6.5 to about 2.0 s **[measured]**.
- **Lead 2 (3,663 extensions at each length) is real but is not "a few
  thousand environments grown one at a time".** It is three n³ costs in
  checking `induct`'s body, accounted for below to within 2% of the 565 M
  values. Chunking covers the copying; the n² work under it remains.
- **Lead 3 (`eval_ends`) is not real**: 19 of 12,365 samples (0.15%)
  **[measured]**.
- **After SW-7117 the 10.5 s is: derived `<` 3.75 s, derived `==` 3.4 s,
  `induct` 2.0 s, update lemmas 0.7 s, the rest 0.65 s.** No single cut
  reaches 8 s. The cheapest next step is in the elaborator, not the
  kernel: `zonk`'s attempt to fold each `let`'s value back reads back
  10,000 nodes and gives up, about 0.8 s in `==` alone. Then `induct` in
  a form whose recursive calls don't pass the n cases (about 1 s).
  Together: about 8.3 to 8.8 s **[estimated]**.
- The ticket's leftovers (`%PF`/`%getP`, stage 2 of `<`'s nodes, the
  constructor-count threshold) are not on the profile; see section 6.

## 1. Method, and what to distrust

Probes: the SW-7299 log entry's generator (`K0 … K{n-1}`, each `(a: Nat)
(b: Text) (c: List Node)`), called n100, n200, n400 here, and a variant
with `(c: List Nat)`, f200 and f400, which has no nested field and so no
derived induction principle. `STITCHWORT_JOBS=2 nice -n 15 … check
--no-cache --timings=all`, with `STITCHWORT_ENV_METRICS=1` for the counts.

Three binaries:

| name | what | used for |
|---|---|---|
| stale | main's `target/release/stitchwort`, built 08:31, before SW-7008 | first profiles (section 2, 3) |
| base | SW-7117 lane's build of current main (`SW-7117b/sw-base`) | check that stale isn't misleading |
| after | SW-7117 lane's final build (`SW-7117b/sw-final`) | what SW-7117 leaves (section 4) |

Stale against base on n400 **[measured]**: steps 86.02 M against 85.06 M,
extensions 4.254 M against 4.230 M, values copied 564.87 M against
564.84 M, nodes identical. The stale profile stands.

Profiles are macOS `sample` at 1 ms, demangled with `c++filt`, summarised
by two scripts kept in the lane's scratch folder (not committed). Four
things make the samples less exact than the timers:

- **The machine was busy** (load 5 to 47, other lanes' builds). Wall times
  from loaded runs are not quoted; quiet-run timers and user CPU are.
- **A sampler attached by PID misses the first second or two**, which is
  where derived `==` runs. The first samples put `==` at 4%; a sampler
  started first with `-wait` puts it at 33% of the after-SW-7117 run.
  Shares below come from the `-wait` sample or are calibrated against the
  timers, and say which.
- **`sample` truncates very deep stacks.** `induct`'s body is 400 lambdas
  deep, and on the after binary (two frames a level) its stacks lose their
  root; they are identified by what is left (kernel `check` frames with no
  elaborator above).
- **Samples over-weight the kernel a little**: 62% of samples against 54%
  of timed wall on the same quiet run. Seconds below are samples scaled to
  the timers, kernel and elaboration separately.

One run each unless said; the SW-7117 lane's two interleaved quiet runs
are used for the before/after wall times.

## 2. Before SW-7117: attribution

Quiet runs, stale binary **[measured]**:

| probe | wall s | elab s | kernel s | steps | values copied |
|---|---|---|---|---|---|
| n100 | 2.34 | 1.25 | 0.42 | 16.0 M | 11.4 M |
| n200 | 5.06 | 2.76 | 1.61 | 35.6 M | 75.2 M |
| n400 | 15.3 | 6.32 | 8.28 | 86.0 M | 564.9 M |
| f200 (`List Nat`) | 4.30 | 2.99 | 0.63 | 34.4 M | 4.0 M |
| f400 (`List Nat`) | 9.59 | 7.11 | 1.67 | 74.1 M | 7.6 M |

- Values copied grow 6.6× and 7.5× per doubling: **cubic**. Kernel time
  5.1× from 200 to 400.
- Without the nested field the copies are gone (7.6 M) and kernel time is
  1.67 s; elaboration is the same or more.
- Steps hardly differ between n400 and f400 (86 M against 74 M): the cost
  is per step, which is why "kernel ms per step didn't fall".

By phase, n400, 15.3 s **[derived: samples scaled to the timers; `==`
from the `-wait` sample of the after binary, whose elaboration is
unchanged]**:

| phase (`after_data`'s callee) | elab s | kernel s | total | share |
|---|---|---|---|---|
| `derive_nested` → `define_inducts` (`induct`, `%m1%induct`) | 0.0 | 6.5 | 6.5 | 43% |
| `derive_data_ord` (`<`, `compare`, laws) | 3.3 | 0.5 | 3.8 | 25% |
| `derive_data_eq` (`==`, laws, readers, `%C%k`) | 2.3 | 1.1 | 3.4 | 22% |
| `derive_update_lemmas` | 0.7 | 0.0 | 0.7 | 5% |
| `derive_data_show`, sizes, `inductMem`, other | 0.3 | 0.1 | 0.4 | 3% |
| outside the unit (parse, core load) | | | 0.4 | 3% |

Cross-check: n400's kernel time less f400's is 6.6 s **[measured]**.

Top self time, quiet whole-run sample (9,856 samples, missing the first
second): `Rc<[Value]>::from_iter_exact` 24.4%, `drop_glue<Value>` 7.5%,
`Value::clone` 7.4%, `Rc<[Value]>::drop_slow` 2.1%: 41% of samples, about
36% of the run after the kernel over-weighting, about 5.5 s **[derived]**.
Callers of the copy: `conv`'s `codomains` 68%, `quote`'s `visit` 24%,
`check::result_type` 6%, all under `define_inducts` **[measured]**.

## 3. What checking `induct` does (the 3,663)

**[read]** `define_inducts` builds, for n constructors:

```text
Node.induct motive case0 … case{n-1} x :=
  case x of
    K_c a b c => case_c a b c (Node.%m1%induct motive case0 … case{n-1} c)
Node.%m1%induct motive case0 … case{n-1} items := … two more such calls
```

So n + 2 calls, each passing all n cases: n² argument nodes, and for the
kernel:

1. **The result type** (`check_app` → `result_type`): each argument enters
   the callee type's codomain, an environment one longer each time.
2. **Each argument against its domain** (`check_form` → `conv` →
   `codomains`): `case_j`'s type and the domain are both
   `(a) → (b) → (c) → List.All motive c → motive (K_j a b c)`, four
   binders, compared by entering both. The domain side's environment has
   j + 1 values.
3. **Each branch refines the whole context** (`refine_branch` →
   `substitute_in`, `check.rs:2134`): every type in scope has `x := K_c a
   b c` substituted. `Unchanged::look` gives up on any `Value::Pi`
   (`check.rs:3099`, deliberately: read back and evaluated again, a
   closure's body can come back stored differently), so all n case types
   are read back and evaluated again in every one of the n branches,
   though none mentions `x`. The reading back enters four binders at
   length about j; the evaluating again is in the full identity
   environment, so the case types' closures now hold about 403 values
   whatever j was, and item 2's other side copies 403 each time.

Counts this predicts at n = 400, with 407 calls **[derived]**, against the
counters **[measured]**:

| source | extensions at each length ≤ 404 | values copied |
|---|---|---|
| 1. result type, 1 a call | 407 | 33 M |
| 2. `conv`, domain side, 4 a call | 1,628 | 133 M |
| 3. substitution's read-back, 4 × 400 branches | 1,600 | 128 M |
| sum | 3,635 (counter: 3,663) | |
| 2. `conv`, case-type side, 4 × 400 × 407 at length ~403 | 651 K in 256-511 (counter's surplus: ~640 K) | 262 M |
| total | | 556 M (counter: 565 M) |

The sample agrees: of the copies under `define_inducts`, `conv` 69%
(predicted 71%), read-back 25% (23%), result type 6% (6%). The 66%
"nothing else held it" is the second to fourth binder of each side: 6 of
9. So lead 2's "grown one value at a time" is item 1 only, 6% of the
copies; the rest is short runs of four on environments that are long
because the hypotheses are many.

Time inside `define_inducts`, 6.5 s **[derived from the quiet sample]**:
arguments' `conv` 57% (3.7 s), branch substitution 28.5% (1.85 s), result
type 7% (0.45 s), other 7.5% (0.5 s). Copying and freeing environments is
68% of it (4.4 s).

## 4. After SW-7117: what is left

SW-7117 lane's quiet runs, base and after interleaved, n400
**[measured, by that lane]**: wall 15.47 and 15.42 s to 10.50 and 10.83 s;
kernel 8.18 and 8.22 s to 3.67 and 3.86 s; elaboration 6.1 to 6.5 s both.
Values copied 564.8 M to 45.1 M (run for this note). f400 is unchanged in
kind: 7.6 M copies before and after, so about 9.6 s still **[derived]**.

The review's estimate for chunking was 11 to 12.5 s, from the copy's 17%;
the clone and free beside it were as much again.

By phase, after binary, `-wait` sample of the whole run (10,583 samples,
load about 26; kernel share 35% of samples, 36% by the quiet timers)
**[measured; seconds derived on a 10.5 s run]**:

| phase | samples | seconds | what is in it |
|---|---|---|---|
| `derive_data_ord` | 35.7% | 3.75 | elaboration 3.3: `check_tree` → `apply_args_postponing` 1.9 (unify 0.55, instances 0.2), `zonk_reporting` 0.65 (`fold_back` 0.3), `compile_top` 0.3; kernel 0.45 |
| `derive_data_eq` | 32.6% | 3.4 | `zonk_reporting` → `zonk_let` → `fold::cheaply` → `quote` 0.85; `check_tree` 0.9; kernel check of `==` and laws 0.45; kernel check of the `%C%k` accessors 0.57 (all in `enter_branch`); `compile_top` 0.2 |
| `define_inducts` (truncated stacks) | 19.3% | 2.0 | `conv` 0.67, branch substitution 0.66, result type 0.18, frees and unattributed 0.5 |
| `derive_update_lemmas` | 6.7% | 0.7 | `signature` |
| show, other, outside | 5.7% | 0.65 | |

Three things stand out:

- **`zonk_let`'s fold-back attempt, 0.85 s in `==`.** `zonk_let` computes
  each `let` value's normal form "cheaply" (`fold.rs`, `cheaply`: an
  attempt with `size: 10_000`) to fold later occurrences back to the
  variable. The timings' read-back column for `N400.Node` is 10,001: the
  attempts run to the size limit and are thrown away. 89% of the `quote`
  time under `derive_data_eq` is this path **[measured]**. Which `let`s
  (derive's own `let_in`, `derive.rs:3359`, or the matcher's) and how many
  was not traced: the next lane's first step. `<`'s `zonk_reporting`
  (0.65 s) is partly the same code.
- **The `%C%k` accessors' kernel check, 0.57 s**: 3n declarations of n
  arms, kept as full matches by SW-7299 for run-time speed; each arm is a
  branch entry. This is the 3 n² the SW-7299 log entry names.
- **`induct` is still 2.0 s**, a third each the n² `conv`s, the n²
  read-backs on branch entry, and the rest.

## 5. Answers

**(a) Which leads are real.**

| lead | verdict | size |
|---|---|---|
| 1. environment copies | real, larger than thought | ~5.5 s of 15.3 with clone and free; SW-7117 took 4.8 s |
| 2. environments grown one at a time | real as n³ in `induct`'s check, wrongly pictured | 6.5 s before, 2.0 s after SW-7117 |
| 3. `eval_ends`' three copies per `J` | not real here | 0.15% of samples; the derived `at` casts are not hot |

**(b) The cheapest change towards 8 s**, from 10.5 s after SW-7117:

1. **Stop the wasted fold-back attempts in `zonk_let` for derived
   definitions.** Elaborator only, results unchanged where the attempt
   fails today (a failed attempt folds nothing). Prediction: `==` −0.85 s
   and some of `<`'s 0.65 s, so 10.5 → about 9.3 to 9.6 s **[estimated]**.
   It also helps f400 and any large derived `==`, which SW-7117 does not.
   Stop rule: if a counter shows fewer than a few hundred attempts hitting
   the limit at n = 400, the cost is elsewhere in `zonk_let`; report
   instead of changing.
2. **`induct` in step form.** A hidden `T.%Hyp motive x : Prop` (one
   `case`, each arm that constructor's hypotheses), helpers that take one
   `step : (x: T) → T.%Hyp motive x → motive x` instead of n cases, and
   `T.induct` (statement unchanged) a wrapper that builds `step` with one
   n-arm `case`. Calls then pass 3 arguments, not n + 2: n² nodes and n²
   `conv`s become n. Prediction: `conv` 0.67 + result type 0.18 + some
   frees, about −1.0 s **[estimated]**; also about −160 K nodes. The
   wrapper's `case` still sits under n hypotheses, so item 3 of section 3
   (0.66 s) stays.

Both: about 8.3 to 8.8 s **[estimated]**. Getting under 8 s needs one
more of: the branch-substitution cost (kernel; 0.66 s here), or the
elaboration of `<` (1.9 s in `apply_args_postponing`, not yet profiled
below that).

**(c) SW-7117 and this.** It covers lead 1 and the copying half of lead 2
(15.3 → 10.5 s), and nothing else is needed from it. It does not touch
elaboration (6.2 s, now 59% of the run), the n² work in `induct`, or
types without nested fields. The items in (b) are separate from it and
from each other; none conflicts with its files (`value.rs`'s `Env`).

**(d) Plan.** Estimates are agent time.

| stage | what | model | est. | predicted n400 |
|---|---|---|---|---|
| 0 | SW-7117 merged (done on its lane) | | | 10.5 s [measured] |
| 1 | `zonk_let` fold-back attempts on derived definitions: count attempts and limit hits first, then cut; log entry | Sonnet | 25 min | ~9.4 s |
| 2 | `induct` step form in `derive_induct.rs`; `inductMem` and `proof_of` follow; statements of `T.induct`/`T.inductMem` printed before and after; guard test on nodes of `induct` at 50 and 100 | Opus (generates kernel terms) | 45 min | ~8.5 s |
| 3 | Profile `derive_data_ord`'s `apply_args_postponing` (1.9 s) and `derive_update_lemmas`' `signature` (0.7 s) below this note's depth, on f400 as well as n400 | Sonnet, paper + probe | 20 min | plan only |
| 4, optional | Kernel: don't substitute into a context type that can't mention the matched variable (see below) | Opus, Fable review | 40 + 10 min | −0.66 s here |

Stage 4 is a kernel change and not clearly worth it. `Unchanged` refuses
function types on purpose: read back and evaluated again, a closure can
come back stored differently, and keeping the old one could change step
counts or how a type prints. It would need the argument that a value with
no free occurrence of `x` may be kept as it is, and a shadow run. Its
gain is confined to a many-armed `case` under many function-typed
hypotheses, which outside derived induction principles is rare. Stage 2
in a different shape (the selecting `case` outside the hypotheses' scope)
might remove the same cost from the deriving side; that is worth ten
minutes of thought inside stage 2, not a stage of its own.

## 6. The ticket's leftovers

- **`%PF`/`%getP` for proof fields, reordering `derive_rebuild`**: the
  readers (`derive_at_in`, `field_family`, `derive_rebuild`) are under 2%
  of this probe, which has no proof fields. No evidence here either way;
  it needs its own probe before any work.
- **Stage 2 (`<` adds ~1.5 n² nodes)**: `<` is the largest phase after
  SW-7117, but its time is elaboration (`apply_args_postponing`), not
  measured against node count here. Stage 3 above decides.
- **The comment on `read_by_tag`'s unreachable checks**: a one-line fix
  for whichever lane next edits `derive.rs`.
- **Constructor-count threshold**: nothing here bears on it.
- **`%C%k` as full matches**: 0.57 s of kernel time at n = 400, bought
  for 1.84× at run time (SW-7299). Leave.

## 7. Not done

- No sample of n200 (the sampler lost the 5 s run), so per-phase scaling
  is from totals only.
- The after-SW-7117 phase table is from one sample on a loaded machine;
  its kernel share matches the quiet timers, its split of elaboration
  between `==` and `<` could be off by a few points.
- `zonk_let`'s attempts were identified by call path and the 10,001
  read-back figure, not counted.
- Nothing was measured on a real program: the largest derived type in the
  repo was not looked for. The probe's `List Node` in every constructor is
  the worst case for `induct`.
